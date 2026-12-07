# Combinatorics of Integer Partitions with Prescribed Perimeter (`arXiv:2204.02879`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhicong Lin, Huan Xiong, and Sherry H.F. Yan, *Combinatorics of integer partitions with prescribed perimeter* (`arXiv:2204.02879`), including all recurrence, generating-function, injective, and bijective proofs, remark calculations, concrete examples, and TikZ diagram verifications from `main.tex`.

## Formalization Notes

The notes below record six statement discrepancies and boundary-condition clarifications identified while formalizing the staged compiled TeX source (`main.tex`) of Zhicong Lin, Huan Xiong, and Sherry H.F. Yan, *Combinatorics of integer partitions with prescribed perimeter* (`arXiv:2204.02879`, JCTA 2023, DOI `10.1016/j.jcta.2023.105747`). Each item includes a compiling counterexample and its amended theorem in `Papers.arxiv_2204_02879`.

### Summary of Statement Discrepancies

#### 1. Missing Case in the Complement Characterization of $\xi$ (`p:inject`, `main.tex:702`)

- **Source statement (`main.tex:699-704`)**: For all $n, d \ge 1$, the paper defines an injection $\xi : \mathcal{M}_{n,d} \to \mathcal{D}_{n,d}$ and claims
  $$\mathcal{D}_{n,d} \setminus \xi(\mathcal{M}_{n,d}) = \{(\lambda, i) \in \mathcal{D}_{n,d} : \lambda_{i-1} \equiv 1 \pmod{d+1},\; \lambda_i \not\equiv 1 \pmod{d+1}\}.$$
- **Note**: In the proof (`main.tex:724-730`), Case 1 of $\xi$ requires $\lambda_{i-1} - \lambda_i \le k - 2$, where $\lambda_{i-1} = l(d+1) + k$ ($2 \le k \le d+1$). When $d \ge 3$, a labeled partition $(\lambda, i) \in \mathcal{D}_{n,d}$ with $\lambda_{i-1}, \lambda_i \not\equiv 1 \pmod{d+1}$ can satisfy $\lambda_{i-1} - \lambda_i > k - 2$ (specifically, there is an integer $q$ such that $\lambda_i < q(d+1)+1 < \lambda_{i-1}$), in which case $(\lambda, i)$ cannot arise from Case 1 or Case 2 of $\xi$.
- **Counterexample (`InjectionExamples.erratum_p_inject_disproof`)**: At $(n, d) = (7, 3)$, we have $|\mathcal{D}_{7,3}| = 180$ (`card_D_seven_three`) and $|\mathcal{M}_{7,3}| = 170$ (`card_M_seven_three`), so $|\mathcal{D}_{7,3} \setminus \xi(\mathcal{M}_{7,3})| = 10$, whereas the stated right-hand side has cardinality `9` (`card_claimed_compl_seven_three`). In particular, $((6, 4), 2) \in \mathcal{D}_{7,3} \setminus \xi(\mathcal{M}_{7,3})$ even though $\lambda_1 = 6 \not\equiv 1 \pmod{4}$ (since $5 = 1 \cdot 4 + 1$ lies strictly between $4$ and $6$). The theorem also proves that no injection at all from $\mathcal{M}_{7,3}$ to $\mathcal{D}_{7,3}$ can realize the stated complement.
- **Amended theorems**:
  - `Injection.sdiff_image_xi_eq`: For all $n$ and $d \ge 1$,
    $$\mathcal{D}_{n,d} \setminus \xi(\mathcal{M}_{n,d}) = \{(\lambda, i) \in \mathcal{D}_{n,d} : \lambda_i \not\equiv 1 \pmod{d+1} \land \exists q,\; \lambda_i < q(d+1)+1 \le \lambda_{i-1}\}.$$
  - `Injection.sdiff_image_xi_eq_of_le_two`: For $d \in \{1, 2\}$, $0 \le \lambda_{i-1} - \lambda_i < d$ forces $q(d+1)+1 = \lambda_{i-1}$, so the sharp characterization coincides with `p:inject`.

#### 2. Boundary Condition and Swapped Bits in Section 4, Remark 1 (`main.tex:823, 828, 830, 832`)

- **Source statement (`main.tex:823, 832`)**: Section 4, Remark 1 states without restriction on $n$ vs. $d$ that
  $$\sum_{\lambda \in \mathcal{H}_n} \mathrm{dif}_d(\lambda) = (n-1)\cdot 2^{n-2} - (n-d-1)\cdot 2^{n-d-2}.$$
  Moreover, `main.tex:828` and `main.tex:830` write the 01-sequence condition as $w_i = w_{i+j} = 0$ and $w_{i+1} = \cdots = w_{i+j-1} = 1$.
- **Note**:
  1. The second term $(n-d-1)\cdot 2^{n-d-2}$ originates from $\frac{x^{d+2}}{(1-2x)^2}$ and contributes only for $n \ge d + 1$; for $1 \le n \le d$, the sum equals $(n-1)\cdot 2^{n-2}$. Evaluating the unguarded formula over $\mathbb{Q}$ gives $5/4 \ne 1$ at $(n, d) = (2, 3)$ and $1/4 \ne 0$ at $(n, d) = (1, 1)$.
  2. In `main.tex:828` and `main.tex:830`, the roles of `0` and `1` are swapped relative to $\widetilde{\mathrm{dif}}_d$ (`main.tex:757`): consecutive parts with difference $j$ correspond to $w_i = w_{i+j} = 1$ with $w_{i+1} = \cdots = w_{i+j-1} = 0$.
- **Counterexample (`InjectionExamples.erratum_remark4_1_disproof`)**: Verifies `∑ lam ∈ H 2, difCount 3 lam.2 = 1 ≠ 5 / 4`, `∑ lam ∈ H 1, difCount 1 lam.2 = 0 ≠ 1 / 4`, and `swappedSeqDifSum 3 1 = 1 ≠ 3 = ∑ lam ∈ H 3, difCount 1 lam.2`.
- **Amended theorems**: `Word01Stats.sum_difCount_H_of_gt` (for $d + 1 \le n$) and `Word01Stats.sum_difCount_H_of_le` (for $1 \le n \le d$).

#### 3. Diagonal Boundary Case in Grimaldi's Recurrence (`main.tex:354-356`)

- **Source statement (`main.tex:354-356`)**: States Grimaldi's recurrence
  $$C(n, k) = C(n-1, k) + \sum_{i=1}^k C(n - k - 2 + i, i)$$
  for all $n \ge 2$ (and $1 \le k \le n$), with $C(1, 1) = 1$.
- **Note**: Along the diagonal $k = n \ge 2$, the left-hand side is $C(n, n) = 1$ (realized by $\{1, \ldots, n\}$), whereas $C(n-1, n) = 0$ and every index $n - n - 2 + i = i - 2$ is at most $n - 2 < n$, making every term on the right-hand side vanish when extended by zero for $n < k$ or $n \le 0$.
- **Counterexample (`Recurrences.C_grimaldi_two_two_ne`)**: Proves at $(n, k) = (2, 2)$ that `C 2 2 = 1 ≠ 0 = C (2 - 1) 2 + ∑ i ∈ Finset.Icc 1 2, C (2 + i - (2 + 2)) i`.
- **Amended theorems**: `Recurrences.C_grimaldi_rec` proves Grimaldi's recurrence for $1 \le k < n$, and `Recurrences.CInt_recurrence` proves the derived 4-term signed recurrence (`main.tex:358-361`) for all $n \ge 2$ and $k \in \mathbb{Z}$ (including $k = n$).

#### 4. Base Case $n = 1$ in Remark 2.2 for $h_n(1)$ (`main.tex:435`)

- **Source statement (`main.tex:435`)**: The first bullet of Remark 2.2 asserts "$h_n(1) = 0$" without stating $n \ge 2$.
- **Note**: For $n = 1$, $\mathcal{H}_1 = \{(1)\}$ contains a single partition of length $1$, so $h_1(1) = -1 \ne 0$ (matching `main.tex:425`, which explicitly writes $h_1(p) = -1$).
- **Counterexample (`GenFunEvenApps.hPoly_one_at_one_ne_zero`, `GenFunEvenApps.hPoly_one_at_one`)**: Proves `hPoly 1 (1 : ℤ) = -1` and `hPoly 1 (1 : ℤ) ≠ 0`.
- **Formalized statement**: `GenFunEvenApps.hPoly_one_eval` establishes $h_n(1) = 0$ over any `[CommRing R]` for all $n \ge 2$.

#### 5. Lower Bound $n \ge 3$ in Proof Identities for Lemma `eq: B(n,k)` (`main.tex:335, 339`)

- **Source proof (`main.tex:333-345`)**: In proving the 4-term recurrence `eq: B(n,k)` for $n \ge 2$, the text applies case (iii) ($\lambda_1 \ge \lambda_2 + 2$, removing two boxes from $\lambda_1$) to deduce intermediate identities `eq: B'(n,k)` (`main.tex:335`) and `eq: B_1` (`main.tex:339`).
- **Note**: Removing two boxes from the largest part requires $\lambda_1 \ge 3$ (hence $n \ge 3$) to yield a nonempty partition. With the natural boundary convention $B(0, \cdot) = B_o(0, \cdot) = B_e(0, \cdot) = 0$, both `eq: B'(n,k)` and `eq: B_1` fail at $(n, k) = (2, 1)$ ($1 \ne 0$).
- **Counterexamples (`Recurrences.B'_2_1_ne`, `Recurrences.B_odd_1_0_ne`)**: Verify at $(n, k) = (2, 1)$ that $B(2, 1) = 1 \ne 0$ and $B_o(1, 0) = 1 \ne 0$.
- **Amended theorems**: `Recurrences.B_eq_B'_of_three_le`, `Recurrences.B_odd_rec_of_three_le`, and `Recurrences.B_even_rec_of_three_le` establish the intermediate identities for $n \ge 3$ and $k \ge 1$; `Recurrences.BInt_recurrence` proves the lemma `eq: B(n,k)` itself for all $n \ge 2$ and $k \in \mathbb{Z}$ by checking $n = 2$ directly.

#### 6. Recursive Call Typo in $\tilde\phi^{-1}$ in the Proof of `thm:bij` (`main.tex:525`)

- **Source proof (`main.tex:525`)**: In the first bullet defining $\tilde\phi^{-1}(w)$ for $w = 01 w_2 \cdots w_n$ ($n \ge 2$), the text writes that $\tilde\phi^{-1}(w)$ is obtained from $\tilde\phi(0 w_2 \cdots w_n)$ (rather than $\tilde\phi^{-1}(0 w_2 \cdots w_n)$) by inserting $0$ immediately after the initial $0$. (Compare with the general-$d$ version at `main.tex:795`, which uses $\tilde\phi_d^{-1}(0 w_2 \cdots w_n)$.)
- **Counterexample (`BijectionEven.tildePhiInv_misprint_disproof`)**: On $w = 01101$, the printed formula applies $\tilde\phi$ to $0101$, producing `00001`, whose $\tilde\phi$-image is `01111 ≠ 01101`; the intended inverse `tildePhiInvWord 1` produces `00011`, which satisfies `tildePhiWord 1 [false, false, false, true, true] = [false, true, true, false, true]`.
- **Amended definitions and theorems**: `BijectionEven.tildePhiInvWord`, `BijectionEven.tildePhiInvWord_tildePhiWord`, and `BijectionEven.tildePhiWord_tildePhiInvWord`.

## Source & Attribution

- **Title**: *Combinatorics of integer partitions with prescribed perimeter*
- **Author(s)**: Zhicong Lin, Huan Xiong, Sherry H.F. Yan
- **Copyright**: Copyright © 2023 Zhicong Lin, Huan Xiong, Sherry H.F. Yan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.02879 (`arXiv:2204.02879v1`); DOI: https://doi.org/10.1016/j.jcta.2023.105747; Journal of Combinatorial Theory, Series A (Rank #42)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Canonical Carriers

- **Staged source**: `main.tex` (no version suffix was provided in local staged source metadata; DOI `10.1016/j.jcta.2023.105747` corresponds to `arXiv:2204.02879`).
- **Canonical carriers**: Partitions and statistics are built directly on `Mathlib` (`Nat.Partition m`, `MvPowerSeries`, `PowerSeries`, `Polynomial`), `TauCeti` (`TauCeti.Nat.Partition.sort_parts_injective`, `TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one`), and `PaperLib` (`Nat.Partition.largestPart`, `Nat.Partition.numDistinctParts` from `PaperLib.Combinatorics.Enumerative.PartitionStats`).
- **Completeness & open remarks**: All compiled definitions, lemmas, propositions, theorems, corollaries, examples, and inline TikZ figures (`par:peri`, `01rep`, `par:peri2`) in `main.tex` are formalized. Open questions mentioned in passing in Remarks 2.2(i) (involution proof of `h_n(1) = 0`), 3.7 (generating-function proof of `thm:bijd`), 4.2 (joint generating function of `(dif_d, mod'_d)`), and 4.3 (unified generalization of `eq:wilf` and `eq:lxy2`) are open problems rather than proved results in the paper.
- **Generalizations & formalization notes repairs**: Several generating-function and bivariate polynomial identities are formalized over arbitrary commutative rings `[CommRing R]` or `[CommSemiring R]` without invertibility hypotheses, several bounds (`0 ≤ k ≤ n - 1`, `1 ≤ n` where $\mathcal{H}_0 = \emptyset$) are generalized to `ℕ`, and six boundary/statement discrepancies in `main.tex` are documented with compiling counterexamples and amended theorems in `## Formalization Notes`.

## Module Layout

| Module | Contents & Main Declarations | Source Correspondence |
|:--- |:--- |:--- |
| [`Papers/arxiv_2204_02879.lean`](Papers/arxiv_2204_02879/) | Public root module importing all 13 submodules | Complete paper (`arXiv:2204.02879`) |
| [`Defs.lean`](Papers/arxiv_2204_02879/Defs.lean) | `SizedPartition`, `partsList`, `perimeter`, `H`, `rep`, `evenCount`, `oddCount`, `modCount`, `modComplCount`, `difCount`, `MinPartDiffGe`, `repVal`, `evenVal` | Sec. 1, 2.2, 2.3, 3, 4 defs |
| [`Word01.lean`](Papers/arxiv_2204_02879/Word01.lean) | `LambdaSeq`, `equivLambdaSeq`, `card_H`, and 01-sequence statistic bridges (`seqRep`, `seqEven`, `seqModCompl`, `seqDif`, `seqRepVal`, `seqEvenVal`) | Sec. 2.3 (`lem:01sequence`), Sec. 3.3, Sec. 4 |
| [`Word01Stats.lean`](Papers/arxiv_2204_02879/Word01Stats.lean) | Run-start & block-decomposition API (`blocksToWord`, `diffsEquivLambdaSeq`), prefix/append lemmas, `sum_difCount_H_of_gt`, `sum_difCount_H_of_le` | Sec. 2.3, 3.3, Sec. 4 Remark 1 |
| [`Recurrences.lean`](Papers/arxiv_2204_02879/Recurrences.lean) | `AInt_recurrence`, `BInt_recurrence`, `IsExtraordinary`, `extraordinary_five_two`, `C_grimaldi_rec`, `CInt_recurrence`, `prop_A_eq_B_eq_C`, `th_multi_even_recurrence`, `thm_straub` | Sec. 2.1, `th:multi_even`, `thm:stra` |
| [`GenFunEven.lean`](Papers/arxiv_2204_02879/GenFunEven.lean) | `distEvenBivSeries_eq` (`gf:rep-even`, `eq:main`), `repEvenPeriSeries_eq`, `repPeriSeries_eq`, `evenPeriSeries_eq`, `sum_pow_rep_eq_sum_pow_evenCount` | Sec. 2.2 (`gf:rep-even`), `th:multi_even` |
| [`GenFunEvenApps.lean`](Papers/arxiv_2204_02879/GenFunEvenApps.lean) | `hPoly`, `powerSeries_hPoly_eq`, `hPoly_recurrence`, `hPoly_zero_eval_pentagonal`, `hPoly_one_eval`, `natAbs_hPoly_two`, `totalOddParts_eq`, `totalEvenParts_eq`, `diff_even_odd_avg` | Sec. 2.2 Remark 2.2 & `thm:diff_even_odd` |
| [`BijectionEven.lean`](Papers/arxiv_2204_02879/BijectionEven.lean) | `tildePhiWord`, `tildePhiInvWord`, `phiEven`, `rep_eq_evenCount_phiEven`, `sum_pow_rep_eq_sum_pow_evenCount_bijective`, `sum_pow_repVal_eq_sum_pow_evenVal_H`, `sum_pow_repVal_eq_sum_pow_evenVal_partition` (`eq:wilf`), Fig. `01rep` / `par:peri` / `par:peri2` checks | Sec. 2.3 (`thm:bij`), Sec. 4 Remark 3, Figs. 1–3 |
| [`BijectionGen.lean`](Papers/arxiv_2204_02879/BijectionGen.lean) | `modComplCount_phi_le_difCount`, `difCount_eq_zero_iff_modComplCount_phi_eq_zero`, `thm_bijd`, `tildePhiWord_two_examples`, `sum_modComplCount_le_sum_difCount_bijective`, `thm_fu_tang`, `thm_stra_of_fu_tang` | Sec. 3.3 (`thm:bijd`), `thm:ineq`, `thm:FT` |
| [`GenFunIneqMod.lean`](Papers/arxiv_2204_02879/GenFunIneqMod.lean) | `evalXY`, `modBivSeries_eq` (`gf:mod1`), `modComplPeriSeries_eq` (`gf:nmod1`) | Sec. 3.1 Lemma `le:gfm` |
| [`GenFunIneqDif.lean`](Papers/arxiv_2204_02879/GenFunIneqDif.lean) | `difBivSeries_eq`, `difPeriSeries_eq` (`gf:dif`) | Sec. 3.1 Lemma `le:gfd` |
| [`GenFunIneq.lean`](Papers/arxiv_2204_02879/GenFunIneq.lean) | `sumModComplPeriSeries_eq` (`eq:nmod1`), `sumDifPeriSeries_eq` (`eq:difd1`), `Delta`, `lem_bino`, `nonnegCoeffs_Delta` (`thm:ration`), `coeff_Delta_two`/`three`/`four`, `sum_modComplCount_le_sum_difCount_gf` | Sec. 3.1 (`thm:ration`, `lem:bino`), `thm:ineq` |
| [`Injection.lean`](Papers/arxiv_2204_02879/Injection.lean) | `D`, `M`, `xi`, `xi_mapsTo`, `xi_injOn`, `sum_modComplCount_le_sum_difCount_injective`, sharp complement `sdiff_image_xi_eq`, `sdiff_image_xi_eq_of_le_two` | Sec. 3.2 (`thm:ineq`, `p:inject` repair) |
| [`InjectionExamples.lean`](Papers/arxiv_2204_02879/InjectionExamples.lean) | `card_D_four_two`, `card_M_four_two`, `xi_nineteen_five_examples`, `sdiff_image_xi_six_two` (Ex. 3.5), `erratum_p_inject_disproof`, `erratum_remark4_1_disproof` | Sec. 3.2 examples & formalization notes counterexamples |
