# Improved Lower Bound, and Proof Barrier, for Constant Depth Algebraic Circuits

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.MFCS.2022.18`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of C. S. Bhargav, Sagnik Dutta, and Nitin Saxena, *Improved Lower Bound,
and Proof Barrier, for Constant Depth Algebraic Circuits*, 47th International Symposium on
Mathematical Foundations of Computer Science (LIPIcs MFCS 2022), Article 18,
doi:10.4230/LIPIcs.MFCS.2022.18.

## Source & Attribution

- **Title**: *Improved Lower Bound, and Proof Barrier, for Constant Depth Algebraic Circuits*
- **Author(s)**: C. S. Bhargav, Sagnik Dutta, Nitin Saxena
- **Copyright**: Copyright © C. S. Bhargav, Sagnik Dutta, Nitin Saxena (retained under CC BY 4.0).
- **Source**: `lipics-mfcs-2022-18`; DOI: https://doi.org/10.4230/LIPIcs.MFCS.2022.18; LIPIcs MFCS 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/lipics-mfcs-2022-18/Defs.lean`: Shifted Fibonacci sequence $F(n)$ (`fibOffset`),
  $G(n) = F(n) - 1$ (`fibGap`), $\mu(\Delta) = 1/G(\Delta)$ (`muExp`), depth-dependent
  Diophantine sequences $(b_m, c_m, p, q)$ and unbiased greedy words, Section 5 bit-matching
  polynomials $P_{(S, J_+, J_-, \pi, \tau)}$ (`matchedPoly`) and fractional-cost tower
  (`fracCost`, `bestDenom`, `bestNum`, `stopDepth`), plus recalls of Lemma 5 and Lemma 6 from
  `CslibFrontier`.
- `Papers/lipics-mfcs-2022-18/DiophantineSeq.lean`: Bounds (1)–(3) on $b_m, c_m, p, q$, greedy
  base-$b$ representation (4)–(6), Claims 8–10, and subset weight-imbalance lower bounds for
  depth-dependent words (including $\Delta = 2$).
- `Papers/lipics-mfcs-2022-18/MatchedPoly.lean`: Set-multilinearity and exact full relative rank
  of `matchedPoly`, depth-1 formula constructor, inductive partition-combination constructor, and
  depth-preserving distributed sum-of-products combination constructor.
- `Papers/lipics-mfcs-2022-18/FractionalCost.lean`: Elementary Dirichlet approximation, properties
  (C1) exponential decline and (C2) monotonicity, Claim 13 counterexample and sharp repaired
  partition, and Lemma 14 multi-weight greedy partition.
- `Papers/lipics-mfcs-2022-18/LowerBound.lean`: Lemma 7, Theorem 2 (set-multilinear formula and
  simple circuit lower bounds), golden-ratio bounds relating $F(2\Delta)$ to $(\varphi^2)^\Delta$,
  Theorem 1 (general constant-depth circuit lower bound, asymptotic $o(\log N / \log \log N)$
  form, and Remark regime), and concrete non-vacuity witnesses.
- `Papers/lipics-mfcs-2022-18/Barrier.lean`: Claim 12 counterexample and sharp repaired statement,
  Lemma 11, Claim 15, Theorem 3 (multi-weight proof barrier for $P_\Delta$ and $Q_\Delta$ as
  formulas and circuits maximizing relative rank), and concrete non-vacuity witness.
- `Papers/lipics-mfcs-2022-18.lean`: Umbrella module re-exporting all six submodules.

## Statement Map

| Paper Result | Source Location | Lean Declaration (`Papers.lipics_mfcs_2022_18.*`) |
|---|---|---|
| Definition 4 (Word polynomials) | `paper.md:91` | `Cslib.Circuits.Arithmetic.wordPoly`, `wordPolyAllSinks` (reused) |
| Lemma 5 (LST21 Lemma 8) | `paper.md:95` | `lemma5_wordPoly_of_imm` |
| Lemma 6 (LST21 Prop. 9 / Forbes Cor. 27) | `paper.md:99` | `lemma6_setMultilinearize` |
| Eq. (1)–(2) ($b_m, c_m$ bounds & congruence) | `paper.md:198,212` | `lbBaseB_le`, `lbBaseB_ge_half`, `lbCoeffAbs_le`, `lbCoeffAbs_ge_half`, `lbParamP_mul_lbBaseB_modEq` |
| Claim 8 | `paper.md:309` | `claim8_abs_sum_lt` |
| Claim 9 | `paper.md:311` | `claim9_abs_sum_ge` |
| Claim 10 | `paper.md:312` | `claim10_min_ge` |
| Eq. (3) (Diophantine distance bound) | `paper.md:286` | `diophantine_dist_bound`, `lbWord_subset_imbalance` |
| Lemma 7 (Set-multilinear relrk upper bound) | `paper.md:226` | `lemma7_relRank_le`, `lemma7_relRank_le_one`, `lemma7_relRank_le_two` |
| Theorem 2 (Set-multilinear lower bound) | `paper.md:50` | `theorem2_setMultilinear_formula_lower_bound`, `theorem2_setMultilinear_circuit_lower_bound`, `theorem2_nonvacuity` |
| Theorem 1 & Remark (General circuit lower bound) | `paper.md:45,57` | `theorem1_general_circuit_lower_bound_explicit`, `theorem1_general_circuit_lower_bound`, `theorem1_asymptotic_of_little_o`, `theorem1_remark_regime`, `theorem1_nonvacuity` |
| Properties (C1)–(C2) | `paper.md:371–372` | `fracCost_exponential_decline`, `fracCost_top_le`, `effDenom_mono`, `effNum_mono` |
| Claim 13 (Partition for two weights) | `paper.md:380–385` | `claim13_counterexample`, `claim13_partition` |
| Claim 12 (Two-weight barrier formula) | `paper.md:374` | `claim12_counterexample`, `claim12_two_weight_formula`, `claim12_two_weight_sumOfProd` |
| Lemma 11 (Two-weight barrier) | `paper.md:336` | `lemma11_two_weight_barrier` |
| Lemma 14 (Multi-weight partition) | `paper.md:435` | `lemma14_multiweight_partition` |
| Claim 15 (Multi-weight barrier formulas) | `paper.md:438` | `claim15_multiweight_formulas` |
| Theorem 3 (Multi-weight proof barrier) | `paper.md:64` | `theorem3_barrier`, `theorem3_nonvacuity` |

## Formalization Notes

1. **Claim 13 (`paper.md:380–385`, doi:10.4230/LIPIcs.MFCS.2022.18) — Singleton exception when $n_{\delta-1} = 0$ and small-$R$ constant**:
   - In the literal statement of Claim 13, condition 1 requires $|S_{i,+}| \le p_{\delta-1}$ and $|S_{i,-}| \le n_{\delta-1}$ for every part $S_i$ of the partition. When $\alpha$ is small enough that $n_{\delta-1} = \lfloor p_{\delta-1} \alpha \rceil = 0$ while $|S_-| \ge 1$, no partition of $S$ can satisfy $|S_{i,-}| \le 0$ for all $i$ (indeed, the proof itself at `paper.md:406` splits leftover negative elements into singletons with $|S_{i,-}| = 1$). We verify this obstruction concretely in `Papers.lipics_mfcs_2022_18.claim13_counterexample` ($d = 66, \Delta = 3, k = 10, \alpha = 1/10, \delta = 2$).
   - Furthermore, at $\delta = \Delta' + 1$ the inequality $2 p_\delta \mathrm{fc}(\delta - 1) + 3 \le 4 d^{\mu(\Delta)} + 3$ (`paper.md:425`) is bounded by $5 d^{\mu(\Delta)}$ when $d^{\mu(\Delta)} \ge 3$ (and always by $7 d^{\mu(\Delta)}$ for all $d \ge 1$).
   - **Sharp repair**: Allowing singleton parts ($|S_i| = 1$, which correspond to product-depth-$0$ single-variable formulas of size $1$) alongside parts with $|S_{i,+}| \le p_{\delta-1} \wedge |S_{i,-}| \le n_{\delta-1}$ gives `Papers.lipics_mfcs_2022_18.claim13_partition` with total weight sum at most $7 k d^{\mu(\Delta)}$ (and at most $5 k d^{\mu(\Delta)}$ whenever $d^{\mu(\Delta)} \ge 3$ or $\delta \le \Delta'$). Since the inductive combination step only sums over $2^m$ bits with $2 m \le \sum_i |w_{S_i}| \le 7 k d^{\mu(\Delta)}$, this suffices unconditionally for the exact exponent $5 k \delta d^{\mu(\Delta)}$ in Claim 12, Lemma 11, Claim 15, and Theorem 3.

2. **Claim 12 (`paper.md:374`, doi:10.4230/LIPIcs.MFCS.2022.18) — Omitted cardinality hypotheses $|S_+| \le p_\delta$ and $|S_-| \le n_\delta$**:
   - The conference statement of Claim 12 quantifies over arbitrary subsets $S \subseteq [d]$ with $|w_S| \le k$ and any $\delta \le \Delta' + 1$, omitting the inductive cardinality constraints $|S_+| \le p_\delta$ and $|S_-| \le n_\delta$ (which are explicitly stated in Claim 13 immediately below and satisfied at the sole top-level application $S = [d], \delta = \Delta' + 1$ in Lemma 11). Without these constraints, the statement fails already at $\delta = 1, S = [d]$, as verified in `Papers.lipics_mfcs_2022_18.claim12_counterexample` ($d = 256, k = 1, \Delta = 3$).
   - **Sharp repair**: Restoring the hypotheses $|S_+| \le p_\delta$ and $|S_-| \le n_\delta$ yields `Papers.lipics_mfcs_2022_18.claim12_two_weight_formula` and `claim12_two_weight_sumOfProd`, from which Lemma 11, Claim 15, and Theorem 3 follow in full.

3. **Set-multilinearization over arbitrary fields & circuit model**:
   - Following `CslibFrontier.Computability.Circuit.Arithmetic`, circuits and formulas are modeled via unbounded fan-in simple `SPCircuit` and syntactically set-multilinear `SPFormula`. Set-multilinearization (`lemma6_setMultilinearize`) uses Forbes's gate simulation (`SPFormula.smPart`), which holds over arbitrary fields (and hence in particular over any field of characteristic $0$ or $> d$, as stated in Theorem 1).
