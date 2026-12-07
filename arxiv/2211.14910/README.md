# Formalization of Burrell–Cocke–McCulloch (`arXiv:2211.14910v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On groups with few subgroups not in the Chermak--Delgado lattice* by
David Burrell, William Cocke, and Ryan McCulloch (`arXiv:2211.14910v1`).

## Source & Attribution

- **Title**: *On groups with few subgroups not in the Chermak-Delgado lattice*
- **Author(s)**: David Burrell, William Cocke, Ryan McCulloch
- **Copyright**: Copyright © 2022 David Burrell, William Cocke, Ryan McCulloch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.14910 (`arXiv:2211.14910v1`); DOI: https://doi.org/10.1007/s40598-023-00237-2; Arnold Mathematical Journal 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, proposition, theorem, corollary, sharpness remark, and subgroup-lattice diagram claim in `main.tex` (together with its active `\input` files `s3_alternative.tex`, `alternative_proofs.tex`, and `computation_conditions.tex`) is proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only, with no external megatheorems and no external GAP/MAGMA SmallGroups tables:

- The finite small-order searches performed via GAP/MAGMA in the preprint (orders $8, 16, 27, 32, 81, 243$) and the Berkovich–Janko citations in `thm: up` are replaced by self-contained algebraic Lean 4 proofs.
- Section 6 (Conclusion, `main.tex` lines 218–245) poses five open research questions (Questions 1–5); these are open problems rather than theorems and are not asserted as claims. The prose observation at line 241 that no nonabelian group satisfies $\delta_{\mathcal{CD}}(G) = 3$ is formalized as `Papers.arxiv_2211_14910.not_deltaCD_eq_three_of_not_isMulCommutative`.
- Three minor statement discrepancies in `arXiv:2211.14910v1` (which do not affect any main theorem) are accompanied by formal counterexamples, sharp repairs, and non-vacuity checks in `Papers/arxiv_2211_14910/Errata.lean` and documented in [Formalization Notes](#formalization-notes).
- One reusable upstream prerequisite — Lijian An's Chermak–Delgado interval theorem (`lem: interval`, `main.tex` lines 143–146) — is placed in `PaperLib.GroupTheory.Finite.ChermakDelgado.Interval`.

## Module Map

All paper-specific declarations live inside `namespace Papers.arxiv_2211_14910` and are re-exported by `Papers/arxiv_2211_14910.lean`:

| Module | Contents |
|---|---|
| `PaperLib.GroupTheory.Finite.ChermakDelgado.Interval` | An's Chermak–Delgado interval theorem (`lem: interval`): $\mathcal{CD}(H) = [[Z(H) : H]] \cap \mathcal{CD}(G)$ for $H \in \mathcal{CD}(G)$ |
| `Papers.arxiv_2211_14910.Defs` | Definition of $\delta_{\mathcal{CD}}(G)$, partition identity, witness bounds, abelian formula, cyclic evaluations & surjectivity, $V_4$ and $S_3$ evaluations |
| `Papers.arxiv_2211_14910.Preliminaries` | Section 2: center containment, trivial subgroup exclusion, McCulloch's lemma, nilpotent prime-divisor corollary, prime-order witnesses, generalized quaternion evaluations |
| `Papers.arxiv_2211_14910.Nilpotency` | Section 3: Sylow subnormality, at-most-one Sylow in $\mathcal{CD}(G)$, Sylow count lower bound, Theorem A (`thm: nil`), Erratum 1 witness (`DihedralGroup 9`) |
| `Papers.arxiv_2211_14910.NonNilpotentFiveStructure` | Section 4 (part 1): structure of non-nilpotent groups with $\le 5$ Sylow subgroups, Erratum 2 witness ($S_3 \times C_5$), `lem: 1_2_4_3` |
| `Papers.arxiv_2211_14910.NonNilpotentFive` | Section 4 (part 2): `lem:3_2_1_3`, `lem: H_3inCD`, Theorem B (`thm: s3`) |
| `Papers.arxiv_2211_14910.NilpotentReduction` | Section 5 (part 1): `lem: lt5->p-group` and sharpness evaluations ($Q_8 \times C_p$, $\mathrm{Mod}_{5, 0}$) |
| `Papers.arxiv_2211_14910.SubgroupConditions` | Section 5 (part 2): `lem: no_quaternion`, `lem: lt5_conds` (conditions 1–3), Erratum 3 witness |
| `Papers.arxiv_2211_14910.Recognition` | Modular maximal-cyclic $p$-group presentation recognition and prime-order subgroup counts for dihedral, semidihedral, quaternion, modular, and abelian $p$-groups |
| `Papers.arxiv_2211_14910.InductiveStep` | Theorem `thm: up`: inductive classification of $p$-groups of order $p^{k+1}$ from coatoms ($k \ge 4$ for odd $p$; $k > 4$ for all primes $p$) |
| `Papers.arxiv_2211_14910.ThreeGroups` | Order $27$, $81$, and $243$ classifications, higher modular lower bound, and Theorem `thm: lt53` |
| `Papers.arxiv_2211_14910.SmallTwoGroups` | Algebraic classifications at orders $8$ and $16$ under the subgroup conditions of `lem: lt5_conds` |
| `Papers.arxiv_2211_14910.AbelianClassification` | Abelian subgroup-count classifications for $\delta_{\mathcal{CD}}(G) \in \{3, 4\}$, $D_8$ evaluation ($\delta_{\mathcal{CD}}(D_8) = 5$), and $Q_8 \times C_2$ bound |
| `Papers.arxiv_2211_14910.TwoGroups` | Algebraic order-$32$ classification (`lem: 32`), higher $2$-power propagation, and Theorem `thm: lt52` |
| `Papers.arxiv_2211_14910.Classification` | Extraspecial order-$27$ exponent-$9$ characterization of $M_{27}$, Theorem C (`thm: lt5`), exact $\delta_{\mathcal{CD}} = 3, 4$ iff characterizations, Conclusion & Figure 3 remarks, joint non-vacuity witnesses |
| `Papers.arxiv_2211_14910.Errata` | Consolidated counterexamples, sharp repairs, and non-vacuity witnesses for Errata 1–3 |

## Source-to-Lean Correspondence

| Paper Item | Source Location (`arXiv:2211.14910v1`) | Lean Declaration |
|---|---|---|
| Definition of $\delta_{\mathcal{CD}}(G)$ & surjectivity | `main.tex:39` | `Papers.arxiv_2211_14910.deltaCD`, `surjective_deltaCD_cyclic_two_pow` |
| Theorem A (`thm: nil`) | `main.tex:42–44, 196–204` | `Papers.arxiv_2211_14910.isNilpotent_of_deltaCD_lt_five` |
| Theorem B (`thm: s3`) & Fig. 1 (`fig: S3`) | `main.tex:48–50`, `s3_alternative.tex:41–72` | `Papers.arxiv_2211_14910.nonempty_mulEquiv_perm_fin_three_of_not_isNilpotent_deltaCD_eq_five`, `deltaCD_perm_fin_three` |
| Theorem C (`thm: lt5`) | `main.tex:54–62`, `alternative_proofs.tex:122–126` | `Papers.arxiv_2211_14910.deltaCD_lt_five_classification`, `deltaCD_eq_three_iff`, `deltaCD_eq_four_iff` |
| Lemma 2.1 (`lem: contain_center`) | `main.tex:72–78` | `Papers.arxiv_2211_14910.center_le_of_isChermakDelgado` |
| Corollary 2.2 (`cor: p_gp_1_not_in_p`) | `main.tex:80–85` | `Papers.arxiv_2211_14910.not_isChermakDelgado_bot_of_isPGroup` |
| Lemma 2.3 (`lem: no_p_groups`) | `main.tex:89–91` | `Papers.arxiv_2211_14910.eq_bot_of_isChermakDelgado_bot_of_isPGroup` |
| Corollary 2.4 (`cor: 1_not_in_p`) | `main.tex:95–96` | `Papers.arxiv_2211_14910.not_isChermakDelgado_bot_of_ne_bot_isPGroup` |
| Lemma 2.5 (`lem:dir_prod`) | `main.tex:101–103` | `Subgroup.isChermakDelgado_prod_mk_iff` (`PaperLib.GroupTheory.Finite.ChermakDelgado.ProductHeight`) |
| Corollary 2.6 (`cor: no_p_groups_nil`) | `main.tex:107–113` | `Papers.arxiv_2211_14910.prime_dvd_natCard_of_isNilpotent_isChermakDelgado` |
| Lemma 2.7 (`lem: order_p_witnesses`) | `main.tex:120–128` | `Papers.arxiv_2211_14910.le_deltaCD_of_card_prime_order`, `natCard_prime_order_le_deltaCD` |
| Lemma 2.8 (`lem: quaternion`) | `main.tex:132–135` | `Papers.arxiv_2211_14910.natCard_quaternionGroup_two_pow`, `deltaCD_quaternionGroup_two`, `deltaCD_quaternionGroup_two_pow_of_gt` |
| Lemma 2.9 (`lem: interval`) | `main.tex:143–146` | `Subgroup.IsChermakDelgado.isChermakDelgado_subgroup_iff`, `ChermakDelgado.intervalOrderIso` (`PaperLib.GroupTheory.Finite.ChermakDelgado.Interval`) |
| Lemma 3.1 (`lem: subnormal-normal`) | `main.tex:153–160` | `Papers.arxiv_2211_14910.sylow_isSubnormal_iff_normal` |
| Lemma 3.2 (`lem: at_most_1`) | `main.tex:162–174` | `Papers.arxiv_2211_14910.normal_of_sylow_isChermakDelgado`, `eq_of_sylow_isChermakDelgado` |
| Corollary 3.3 (`cor: sylow_count`) | `main.tex:176–184` | `Papers.arxiv_2211_14910.natCard_nontrivialSylowSubgroups_le_deltaCD` |
| Lemma 4.1 (`lem: 1_2_4_3`) | `s3_alternative.tex:6–19` | `Papers.arxiv_2211_14910.five_lt_deltaCD_of_four_sylow_three_normal_sylow_two` |
| Lemma 4.2 (`lem:3_2_1_3`) | `s3_alternative.tex:21–26` | `Papers.arxiv_2211_14910.not_isChermakDelgado_bot_of_three_sylow_two_normal_sylow_three` |
| Lemma 4.3 (`lem: H_3inCD`) | `s3_alternative.tex:28–37` | `Papers.arxiv_2211_14910.isChermakDelgado_sylow_three_of_three_sylow_two_deltaCD_eq_five` |
| Lemma 5.1 (`lem: lt5->p-group`) & sharpness | `alternative_proofs.tex:5–21` | `Papers.arxiv_2211_14910.exists_isPGroup_of_isNilpotent_deltaCD_lt_seven`, `isPGroup_two_or_three_of_isNilpotent_deltaCD_lt_six`, `deltaCD_quaternionGroup_two_prod_zmod`, `modular_deltaCD_zero` |
| Lemma 5.2 (`lem: no_quaternion`) | `computation_conditions.tex:2–9` | `Papers.arxiv_2211_14910.no_quaternion_of_deltaCD_bounds` |
| Lemma 5.3 (`lem: lt5_conds`) | `computation_conditions.tex:13–45` | `Papers.arxiv_2211_14910.lt5_conds_one`, `lt5_conds_two`, `lt5_conds_three` |
| Lemma 5.4 (`lem: 32`) & Fig. 2 (`fig: 2-Venn`) | `alternative_proofs.tex:29–42` | `Papers.arxiv_2211_14910.order_32_cond_classification`, `subgroup_order_32_classification` |
| Theorem 5.5 (`thm: up`) | `alternative_proofs.tex:47–61` | `Papers.arxiv_2211_14910.nonempty_mulEquiv_cyclic_or_prod_or_modular_of_coatom` |
| Lemma 5.6 (order 243) | `alternative_proofs.tex:65–67` | `Papers.arxiv_2211_14910.subgroup_order_243_classification` |
| Theorem 5.7 (`thm: lt52`) & $D_8$ remark | `alternative_proofs.tex:71–83` | `Papers.arxiv_2211_14910.nonempty_mulEquiv_quaternionGroup_two_of_isPGroup_two_deltaCD_le_four`, `deltaCD_dihedralGroup_four` |
| Theorem 5.8 (`thm: lt53`) & Fig. 3 (`fig: M27`) | `alternative_proofs.tex:87–118` | `Papers.arxiv_2211_14910.deltaCD_ge_four_and_eq_four_iff_of_isPGroup_three`, `modular_three_zero_extraspecial_props`, `nonabelian_deltaCD_eq_four_mulEquiv_modular_three_zero` |
| Conclusion remark (no nonabelian $\delta_{\mathcal{CD}} = 3$) | `main.tex:241` | `Papers.arxiv_2211_14910.not_deltaCD_eq_three_of_not_isMulCommutative` |

## Formalization Notes

This note records three minor statement discrepancies in the compiled source of David Burrell,
William Cocke, and Ryan McCulloch, *On groups with few subgroups not in the Chermak--Delgado
lattice* (`arXiv:2211.14910v1`). All three are repairable without affecting any main theorem
(Theorems A, B, or C); formal counterexamples, sharp repairs, and intended-domain non-vacuity
checks under standard Lean axioms are consolidated in `Papers/arxiv_2211_14910/Errata.lean`.

### 1. Characterization of non-nilpotent groups with four Sylow subgroups

- **Source location**: `main.tex`, line 188 (`arXiv:2211.14910v1`).
- **Compiled claim**: "Hence if a finite group $G$ is not nilpotent, then it has at least four
  Sylow subgroups with equality if and only if $G$ is a $\{2, 3\}$-group and the Sylow
  $3$-subgroup is normal."
- **Issue**: The "if" direction omits the condition $n_2(G) = 3$. A non-nilpotent $\{2, 3\}$-group
  with a normal Sylow $3$-subgroup can have $n_2(G) > 3$.
- **Counterexample**: `DihedralGroup 9` (order $18 = 2 \cdot 3^2$) is non-nilpotent, has prime
  factors $\{2, 3\}$, and has a normal Sylow $3$-subgroup, yet has $10 \neq 4$ nontrivial Sylow
  subgroups ($n_2 = 9, n_3 = 1$).
  - Lean counterexample: `Papers.arxiv_2211_14910.erratum_nonNilpotent_four_sylow_counterexample`
- **Sharp repair**: A finite non-nilpotent group $G$ has exactly $4$ nontrivial Sylow subgroups if
  and only if $\lvert G \rvert$ has prime factors $\{2, 3\}$ with $n_2(G) = 3$ and $n_3(G) = 1$.
  - Lean repair: `Papers.arxiv_2211_14910.erratum_nonNilpotent_four_sylow_repair`
  - Non-vacuity check ($S_3$): `Papers.arxiv_2211_14910.erratum_nonNilpotent_four_sylow_inhabited`
- **Downstream impact**: None. The proof of Theorem A (`thm: nil`) uses only the forward direction
  (and $n_2(G) = 3, n_3(G) = 1$).

### 2. Prime-factor claim for non-nilpotent groups with four or five Sylow subgroups

- **Source location**: `s3_alternative.tex`, line 4
  (`arXiv:2211.14910v1`).
- **Compiled claim**: "If a finite group $G$ is not nilpotent, then it has at least four Sylow
  subgroups, and if $G$ has either four or five Sylow subgroups, then $G$ is a $\{2, 3\}$-group."
- **Issue**: A finite non-nilpotent group with $5$ nontrivial Sylow subgroups can also have three
  distinct prime divisors $\{2, 3, r\}$ ($r \ge 5$ prime) with Sylow counts
  $(n_2, n_3, n_r) = (3, 1, 1)$.
- **Counterexample**: $\mathrm{Sym}(\mathrm{Fin}\, 3) \times \mathrm{Multiplicative}(\mathbb{Z}/5\mathbb{Z})$
  (order $30$) is non-nilpotent and has $3 + 1 + 1 = 5$ nontrivial Sylow subgroups, yet its prime
  factors are $\{2, 3, 5\} \neq \{2, 3\}$.
  - Lean counterexample: `Papers.arxiv_2211_14910.erratum_nonNilpotent_five_sylow_counterexample`
- **Sharp repair**: Every finite non-nilpotent group with at most $5$ nontrivial Sylow subgroups
  satisfies either $\mathrm{primeFactors}(\lvert G \rvert) = \{2, 3\}$ with $(n_2, n_3) \in
  \{(3, 1), (1, 4)\}$, or $\mathrm{primeFactors}(\lvert G \rvert) = \{2, 3, r\}$ ($r \ge 5$ prime)
  with $(n_2, n_3, n_r) = (3, 1, 1)$. Under the ambient hypothesis $\delta_{\mathcal{CD}}(G) = 5$
  of Theorem B (`thm: s3`), the three-prime branch is eliminated (since a normal Sylow $r$-subgroup
  forces additional subgroups outside $\mathcal{CD}(G)$), restoring the $\{2, 3\}$-group reduction.
  - Lean repair: `Papers.arxiv_2211_14910.erratum_nonNilpotent_five_sylow_repair`
  - Non-vacuity check ($S_3 \times C_5$ and $S_3$):
    `Papers.arxiv_2211_14910.erratum_nonNilpotent_five_sylow_inhabited`
- **Downstream impact**: None once the three-prime branch is ruled out under
  $\delta_{\mathcal{CD}}(G) = 5$ (`not_three_one_one_of_deltaCD_eq_five`), which completes the proof
  of Theorem B (`thm: s3`).

### 3. Trivial-subgroup guard in Condition 2) of Lemma 5.3 (`lem: lt5_conds`)

- **Source location**: `computation_conditions.tex`, line 17
  (`arXiv:2211.14910v1`).
- **Compiled claim**: "For every $K \le G$ the following hold: ... 2) There is a subgroup
  $Z \le \mathbf{Z}(K)$ with $\lvert Z \rvert = p$ such that
  $\lvert \{H \le K : p^2 \le \lvert H \rvert \text{ and } Z \not< H\} \rvert \le 0$ ($p > 2$) or
  $1$ ($p = 2$)."
- **Issue**: The quantifier "For every $K \le G$" does not exclude the trivial subgroup $K = \bot$,
  whose center is trivial and therefore contains no subgroup $Z$ of prime order $p$.
- **Counterexample**: In $G = \mathrm{ModularMaximalCyclicGroup}\; 3\; 0$ (which is a finite
  nonabelian $3$-group with $\delta_{\mathcal{CD}}(G) = 4$), taking $K = \bot$ violates Condition
  2) because no subgroup of $\bot$ has order $3$.
  - Lean counterexample: `Papers.arxiv_2211_14910.erratum_lt5_conds_two_counterexample`
- **Sharp repair**: Restrict Condition 2) to nontrivial subgroups $K \ne \bot$.
  - Lean repair: `Papers.arxiv_2211_14910.erratum_lt5_conds_two_repair`
  - Non-vacuity check ($K = \top \le \mathrm{ModularMaximalCyclicGroup}\; 3\; 0$):
    `Papers.arxiv_2211_14910.erratum_lt5_conds_two_inhabited`
- **Downstream impact**: None. Every downstream application of Condition 2) evaluates it on
  subgroups of order $\ge p^2$.
