# Formalization of `arXiv:2209.01449v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of:

- **Title**: Counting stabiliser codes for arbitrary dimension
- **Authors**: Tanmay Singal, Che Chiang, Eugene Hsu, Eunsang Kim, Hsi-Sheng Goan, Min-Hsiu Hsieh
- **Source**: `arXiv:2209.01449v2` (2022, v2 2023), published in *Quantum* 7, 1048 (2023), DOI `10.22331/q-2023-07-06-1048`

## Scope

Every compiled definition, lemma, proposition, theorem, corollary, and concrete evaluation in `main.tex` (`arXiv:2209.01449v2`) is formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorem axioms, and zero additional conjecture hypotheses.

Four minor literal-text statement and proof discrepancies identified in the compiled LaTeX source (missing center-disjointness in Eq. (23), sign in Appendix C isotropic extension, Section 4 `T(2n, k, Z_d)` factor decomposition and Appendix D error-shift formula, and intermediate proof constants/steps in Corollary 4 / Appendix D.2) are verified with concrete standard-Lean-axiom counterexamples and repaired formulations under which every main theorem and counting formula holds unconditionally; see [Formalization Notes](#formalization-notes).

## Module Map

### Paper Formalization (`namespace Papers.arxiv_2209_01449`)

- [../arxiv_2209_01449.lean](Papers/arxiv_2209_01449/): root module exporting all seven paper submodules.
- [LinearZMod.lean](Papers/arxiv_2209_01449/LinearZMod.lean): Definition 1, Corollary 2 (i)–(iv), Appendix B basis extension over `ZMod d`, and the Remark on Galois qudits / Appendix E group-structure contrast between `ZMod (p ^ m) × ZMod (p ^ m)` and `GaloisField p m × GaloisField p m` (`not_nonempty_addEquiv_zmod_pow_galoisField`, `grossCounterexampleVec`, `exists_nonzero_not_linearIndependent_of_composite`).
- [PauliStabilizer.lean](Papers/arxiv_2209_01449/PauliStabilizer.lean): Section 2.3 generalized single-qudit and $n$-qudit Weyl–Heisenberg Pauli group over `ZMod d` (`gOp`, `gOpUnitary`, `pauliGroup`), symplectic commutation law, Pauli center `⟨χ(d) I⟩`, and Clifford-to-symplectic homomorphism `cliffordToSymplectic`.
- [SubgroupStructure.lean](Papers/arxiv_2209_01449/SubgroupStructure.lean): Section 3 and Appendix C $4 \times 4$ block partition (`sympBlockEquiv`), `tnkSubgroup` ($\mathrm{T}(2n, k, \mathbb{Z}_d)$, Theorem 1), Appendix C symplectic block conditions, explicit inverse formula, and check-matrix right-coset invariance.
- [StabilizerCodes.lean](Papers/arxiv_2209_01449/StabilizerCodes.lean): Section 2.4 check matrices (`CheckMatrix`, `StabilizerCode`), Hilbert-space stabilizer code spaces (`codeSpace`, `codeProjector`), `eqCondition2_counterexample` and repaired characterization `IsStabilizerSubgroup`, dimension `finrank_codeSpace_eq` (`d ^ k`), $d^{n-k}$ mutually orthogonal code spaces per code spanning the Hilbert space, and Appendix C symplectic extension (`prop_ten_four`, `eq987_sign_counterexample`, `exists_symplectic_extending_checkMatrix`).
- [TnkDecomposition.lean](Papers/arxiv_2209_01449/TnkDecomposition.lean): Section 4 elementary subgroups (`symUnipotentSubgroup`, `glCheckSubgroup`, `spLogicalSubgroup`), canonical error factor `canonicalErrorMatrix`, discrepancy witnesses (`eq572_factor_two_discrepancy`, `literalBA_symplectic_counterexamples`, `unipotentSubgroup_nonabelian`, `eq1109_missing_HK_term`), split exact sequence for `unipotentSubgroup`, unique 4-factor decomposition (`tnkEquivProd`, `tnk_decomposition_unique`, Corollary 3), $k = 0$ specialization, exact order `natCard_tnkSubgroup`, and Appendix D Theorem 3.
- [CodeCounting.lean](Papers/arxiv_2209_01449/CodeCounting.lean): Section 5 coset bijection (`stabilizerCodeEquivQuotient`, Lemma 1), Chinese Remainder factorization (`tnkSubgroupZModEquivPiPrimePow`), prime-power and prime counting formulas (`nStab_prime_pow`, Lemma 2), ordered check-matrix count (`natCard_checkMatrix`, Appendix E), general-$d$ counting theorem (`nStab_real`, Theorem 2), and concrete evaluations for $d \in \{2, 4, 6\}$.
- [AsymptoticBounds.lean](Papers/arxiv_2209_01449/AsymptoticBounds.lean): Appendix D.2 Euler-product bounds (`weierstrass_prod_one_sub_inv_pow_two`, `zetaFactor_lt_512_div_147`, `zetaFactor_lt_four`, `zetaFactor_lt_exp_157`), proof-note witnesses (`robin_138_counterexample`, `exp_157_gt_two_rpow_217`), and Corollary 1 / Corollary 4 (`nStab_order_bounds`, `nStabSpaces_order_bounds`, `nStabStates_order_bounds` for all $d \ge 2$, $k \le n$, with $c = 2.17$).

### Reusable Shared Foundations Added

- [../../PaperLib/LinearAlgebra/GeneralLinearGroup/ZModCard.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/GeneralLinearGroup/ZModCard.lean): Chinese remainder decomposition and exact cardinality of $\mathrm{GL}_r(\mathbb{Z}/d\mathbb{Z})$ (`Matrix.GeneralLinearGroup.natCard_zmod_prime_pow_eq_prod`, `Matrix.GeneralLinearGroup.natCard_zmod_eq_prod`).
- [../../PaperLib/LinearAlgebra/SymplecticGroup/PrimePowerCard.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/SymplecticGroup/PrimePowerCard.lean): Hensel-type surjectivity, congruence kernel parametrization, Chinese remainder decomposition, and exact cardinality of $\mathrm{Sp}_{2n}(\mathbb{Z}/d\mathbb{Z})$ (`Matrix.SymplecticGroup.natCard_zmod_prime_pow`, `Matrix.SymplecticGroup.natCard_zmod`).

## Building and Checking

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2209_01449
```

## Source & Attribution

- **Title**: *Counting stabiliser codes for arbitrary dimension*
- **Author(s)**: Tanmay Singal, Che Chiang, Eugene Hsu, Eunsang Kim, Hsi-Sheng Goan, Min-Hsiu Hsieh
- **Copyright**: Copyright © 2022 Tanmay Singal, Che Chiang, Eugene Hsu, Eunsang Kim, Hsi-Sheng Goan, Min-Hsiu Hsieh (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2209.01449> (`arXiv:2209.01449v2`); DOI: <https://doi.org/10.22331/q-2023-07-06-1048>; *Quantum* 7, 1048 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint, translating the mathematical definitions, statements, and proofs into Lean 4 alongside documented counterexample witnesses and repairs. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

During formalization of `main.tex` (`arXiv:2209.01449v2`), four minor literal-text statement and proof discrepancies were identified. Each discrepancy is verified with a concrete counterexample witness and a sharp repair under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), under which every main theorem and counting formula of the paper holds unconditionally.

### 1. Missing Center-Disjointness Hypothesis in Eq. (23) (`main.tex` lines 369, 383–384, §2.4)

- **Compiled statement**: `main.tex` lines 369, 383–384 (`arXiv:2209.01449v2`) defines an `[[n, k]]_d` stabilizer group `S = ⟨g₁, …, g_{n-k}⟩ ≤ 𝒫_n^(d)` via commuting generators with `+1` in each generator's spectrum and `|S| = d^{n-k}`, asserting in Eq. (23) (`main.tex` lines 383–384) that `|S| = d^{n-k} ↔ |span {a_j}_{j=1}^{n-k}| = d^{n-k}`.
- **Discrepancy**: When `d` is composite (or when generators differ by a nontrivial phase scalar), a subgroup generated by `n - k` commuting Pauli operators with `+1` eigenvalues and cardinality `d^{n-k}` can contain nontrivial elements of the center `Z(𝒫_n^(d)) = ⟨χ(d) I⟩`, causing the phase-vector span in `(ZMod d)^{2n}` to have cardinality strictly smaller than `d^{n-k}` and the fixed-point code space `C(S)` to collapse to `{0}`.
- **Lean witness**: `Papers.arxiv_2209_01449.eqCondition2_counterexample` (`StabilizerCodes.lean`) — for `d = 4, n = 2, k = 0`, taking `g₁ = X₁` and `g₂ = ω X₁` in `pauliGroup 4 2` gives commuting elements satisfying `g₁⁴ = g₂⁴ = 1` (each having a nonzero `+1`-eigenvector) and `|⟨g₁, g₂⟩| = 16 = 4^(2 - 0)`, while `ω I ∈ ⟨g₁, g₂⟩ ∩ Z(𝒫₂⁽⁴⁾)` is nontrivial, `dim_ℂ C(S) = 0 ≠ 1`, and the phase span `{pauliPhaseVec g₁, pauliPhaseVec g₂}` has cardinality `4 ≠ 16`.
- **Repair**: Requiring `S ∩ Subgroup.center (pauliGroup d n) = ⊥` (`Papers.arxiv_2209_01449.IsStabilizerSubgroup`, `Papers.arxiv_2209_01449.natCard_closure_eq_iff_linearIndependent_of_disjoint_center`) restores the exact equivalence between `|S| = d^{n-k}`, linear independence of `{a_j}`, and `dim_ℂ C(S) = d^k` (`Papers.arxiv_2209_01449.finrank_codeSpace_eq`).

### 2. Sign in Appendix C Isotropic Extension (`main.tex` line 987, Appendix C)

- **Compiled statement**: In the inductive construction of a symplectic basis extending a check matrix (Appendix C, `main.tex` line 987, `arXiv:2209.01449v2`), line 987 defines `a_n := a' - ∑_{j=1}^{n-1} (w_jᵀ Λ a') a_j - ∑_{j=1}^{n-1} (a_jᵀ Λ a') w_j`.
- **Discrepancy**: Because `w_jᵀ Λ a_j = 1`, skew-symmetry gives `a_jᵀ Λ w_j = -1`. With a minus sign on the second sum, `a_jᵀ Λ a_n = 2 (a_jᵀ Λ a')` instead of `0`, which fails isotropy whenever `2 (a_jᵀ Λ a') ≠ 0 (mod d)`.
- **Lean witness**: `Papers.arxiv_2209_01449.eq987_sign_counterexample` (`StabilizerCodes.lean`) — at `d = 3, n = 2` with `a₀ = Z₁`, `w₀ = X₁`, and `a' = 2 X₁ + X₂`, the triple `![a₀, w₀, a']` is linearly independent with `w₀ᵀ Λ a₀ = 1`, yet the literal minus-sign formula yields `a₀ᵀ Λ a_lit = 2 ≠ 0` in `ZMod 3`.
- **Repair**: Changing the second minus sign to `+` (`+ ∑_{j=1}^{n-1} (a_jᵀ Λ a') w_j`) enforces `a_jᵀ Λ a_n = w_jᵀ Λ a_n = 0` for all `j`, completing the full inductive symplectic extension theorem (`Papers.arxiv_2209_01449.exists_symplectic_extending_checkMatrix`).

### 3. Section 4 Decomposition of `T(2n, k, ZMod d)`, `B_A`, and Appendix D Error-Shift Formula (`main.tex` lines 545–590, 1109, 1111, §4 & Appendix D)

- **Factor-of-2 discrepancy in Eq. (43) (`main.tex` line 572) and swapped identity block dimensions (`main.tex` lines 546–572)**:
  In `M = M_T M_E M_S M_L` (Eq. (38)), Eqs. (39)–(42) (`main.tex` lines 546–570) invert the diagonal identity block subscripts `I_k` vs. `I_{n-k}` relative to the `(n - k, k, n - k, k)` block layout of Eq. (27) (Section 3, `main.tex` line 473), and Eq. (43) (`main.tex` line 572) sets `K_S = M₃₁ Aᵀ + A M₃₁ᵀ` and `K_A = M₃₁ Aᵀ - A M₃₁ᵀ`. Multiplying those literal factors yields `(3, 1)` block `2 • M₃₁` instead of `M₃₁` (`Papers.arxiv_2209_01449.eq572_literal_product_block₃₁`), which disagrees with `M₃₁` for every `d ≥ 2` and `k < n` (`Papers.arxiv_2209_01449.eq572_factor_two_discrepancy`).
- **Symplectic condition, closure, and commutativity of `B_A` (`main.tex` lines 584, 1111)**:
  The text asserts that matrices `M_E` with antisymmetric `K_A` equal to `Nᵀ L - Lᵀ N` (`main.tex` line 584) or `Lᵀ N - Nᵀ L` (`main.tex` line 1111) satisfy the symplectic condition and form an abelian subgroup `B_A` commuting with `B_S` and whose product gives a direct-style unique decomposition. In `Papers.arxiv_2209_01449.literalBA_symplectic_counterexamples` (`TnkDecomposition.lean`):
  1. For `d = 2, n = 3, k = 1`, `N = !![1, 0]`, `L = !![0, 1]`, *no* antisymmetric matrix `K_A` makes `literalErrorMatrix` symplectic;
  2. For `d = 3, n = 3, k = 1`, `K_A = Lᵀ N - Nᵀ L` (`main.tex` line 1111) fails symplectic membership;
  3. For `d = 5, n = 3, k = 1`, *both* `K_A = Nᵀ L - Lᵀ N` (`main.tex` line 584) and `K_A = Lᵀ N - Nᵀ L` (`main.tex` line 1111) fail symplectic membership;
  4. Even at `d = 3`, literal symplectic `M_E` matrices fail closure under multiplication and fail to commute. Moreover, the unipotent kernel `U` (`block₃₃ = 1 ∧ logicalSubmatrix = 1`) is non-abelian whenever `(2 ≤ d ∧ 1 ≤ k ∧ 2 ≤ n - k)` or `(3 ≤ d ∧ 1 ≤ k ∧ 1 ≤ n - k)` (`Papers.arxiv_2209_01449.unipotentSubgroup_nonabelian`).
- **Missing `H (Lᵀ N)` term in Appendix D (`main.tex` line 1109)**:
  Right-multiplying a symplectic extension `M` by `canonicalErrorMatrix hk N L` shifts the error columns to `E + L_X N + L_Z L + H (Lᵀ N)`, not `E + L_X N + L_Z L`. For all `d ≥ 2, 1 ≤ k, 1 ≤ n - k`, `Papers.arxiv_2209_01449.eq1109_missing_HK_term` witnesses that the two differ; however, since the extra term `H (Lᵀ N)` lies inside `checkColSpan hk M`, it shifts the error operator only by a stabilizer element (`Papers.arxiv_2209_01449.thmE_canonicalError_errorCoset`, `Papers.arxiv_2209_01449.thmE_canonicalError_gOp`), preserving the conclusion of Theorem 3.
- **Repair**: Taking `K_E = Lᵀ N` (`Papers.arxiv_2209_01449.canonicalErrorMatrix`) yields a canonical symplectic matrix in `tnkSubgroup d n k hk` over *all* commutative rings (including `d = 2`) with no division by `2`, a split short exact sequence `1 → symUnipotentSubgroup → unipotentSubgroup → Multiplicative (Mat × Mat) → 1`, unique 4-factor decomposition `Papers.arxiv_2209_01449.tnkEquivProd` / `Papers.arxiv_2209_01449.tnk_decomposition_unique` (Corollary 3), and the exact order formula `Papers.arxiv_2209_01449.natCard_tnkSubgroup`.

### 4. Intermediate Proof Notes in Corollary 4 (`main.tex` lines 685–726, 1192–1193, §5 & Appendix D.2)

- **Rounded Robin 1983 constant (`main.tex` lines 719–725)**: The proof of Corollary 4 cites Robin (1983, Theorem 11) with rounded constant `c₂ = 1.38`, writing `r(d) ≤ 1.38 * log d / log (log d)` for `d ≥ 3`. That inequality fails at the primorial `d = 223092870 = 2 · 3 · 5 · 7 · 11 · 13 · 17 · 19 · 23` (where `r(d) = 9 > 1.38 * log d / log (log d) ≈ 8.981`), as formalized in `Papers.arxiv_2209_01449.robin_138_counterexample` and `Papers.arxiv_2209_01449.not_robin_138_bound` (`AsymptoticBounds.lean`).
- **`d = 2` exponent step (`main.tex` lines 711, 725)**: `main.tex` line 725 justifies the `d = 2` case of Corollary 4 by citing the `e^{1.57}` bound on `main.tex` line 711, yet `e^{1.57} ≈ 4.807 > 4.500 ≈ 2^{2.17}` (`Papers.arxiv_2209_01449.exp_157_gt_two_rpow_217`).
- **Euler-function notation (Appendix D.2, `main.tex` line 1193)**: `main.tex` line 1193 writes `∏_{j=0}^∞ (1 + 2^{-j}) = φ(1/2)` whereas in Apostol's convention `φ(x) = ∏_{m=1}^∞ (1 - x^m)` (`∏_{j=0}^∞ (1 + 2^{-j}) = 2 φ(1/4) / φ(1/2) ≈ 4.7685`, matching the numerical value `4.768` reported on `main.tex` line 1193).
- **Repair (all corollary statements hold unconditionally)**: Directly bounding `∏_{t=1}^{n-k} (1 - 2^{-t}) > 147 / 512` via a finite Weierstrass product (`Papers.arxiv_2209_01449.weierstrass_prod_one_sub_inv_pow_two`) gives `zetaFactor p n k < 512 / 147 < 4` (`Papers.arxiv_2209_01449.zetaFactor_lt_512_div_147`, `Papers.arxiv_2209_01449.zetaFactor_lt_four`), which settles `d = 2` (`4 < 2^{2.17}`) and every `d ≥ 3` with `r(d) = 1` (`4 < 3^{2.17}`). For `r(d) ≥ 2`, `d ≥ 2 · 3^{r(d) - 1}` yields `1.57 * r(d) < 2.17 * log d`, establishing `Papers.arxiv_2209_01449.nStab_order_bounds`, `Papers.arxiv_2209_01449.nStabSpaces_order_bounds`, and `Papers.arxiv_2209_01449.nStabStates_order_bounds` for all `2 ≤ d` and `k ≤ n` (`c = 2.17`).
