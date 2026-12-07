# Formalization of *Subgroup congruences for groups of prime power order* (`arXiv:2201.07504v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Stefanos Aivazidis and Maria Loukaki, *Subgroup congruences for groups of prime power order* (`arXiv:2201.07504v2`, `Revised.tex`), together with Lean counterexamples for two statements in the source text that do not hold as written: the converse direction of Theorem II (`Revised.tex:186-196`, `503-521`) and the application of Theorem II (2) to elementary abelian `2`-groups (`Revised.tex:791`). Despite the failure of the paper's proof step at `Revised.tex:791`, **Corollary III** (`Revised.tex:793-806`) itself holds for **all** nontrivial finite `p`-groups (all primes `p`, including `p = 2`, and all `k ≥ 1`, `e ≥ 0`) and is completely proved (`corollary_III`, `corollary_III_odd`, `corollary_III_two`) by an independent involution-counting and centralizer-index induction on `k`. All definitions, theorems, and counterexamples are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

## Formalization Notes

Reference source: `Revised.tex` (`arXiv:2201.07504v2`, Journal of Algebra, 2022, DOI `https://doi.org/10.1016/j.jalgebra.2022.08.002`).

---

### 1. Converse Direction of Theorem II (`Revised.tex:186-196`, `503-521`)

#### Statement in Source
Theorem II (`Revised.tex:186-196`) asserts that for a finite `p`-group `G` and a subgroup-closed class `X` of finite groups, `G` satisfies conditions `(A)`, `(B)`, `(C)` of Theorem I **if and only if** `G` satisfies:
1. Every maximal normal `X`-subgroup of `G` is also a maximal `X`-subgroup of `G` (`CondB1`), and
2. For each normal `X`-subgroup `H` of `G` and every integer `k` with `|H| ≤ p ^ k ≤ nsup_G(H)`, `c_{k, G}(H) ≡ 1 (mod p)` (`CondB2`).

#### Discrepancy and Root Cause
The forward implication `(A)/(B)/(C) → (1) ∧ (2)` is valid (formalized in `Papers.arxiv_2201_07504.theorem_II_forward`, `_of_condB`, `_of_condC`), and all downstream results in Section 3 use only this direction. However, the **converse implication `(1) ∧ (2) → (A)` (and hence the biconditional)** is false under all standing hypotheses.

In the proof of the converse (`Revised.tex:506-509`), for a non-normal `X`-subgroup `H` of `G`, the argument sets `N = N_G(H) < G`, uses `a_G(H) = a_N(H)`, and invokes the induction hypothesis on `N`. This step is invalid because hypotheses `(1)` and `(2)` are not inherited by proper subgroups `N < G`: a normal `X`-subgroup of `N` need not be normal in `G`, so `(2)` for `G` does not constrain `c_{k, N}(H)` for `H ◁ N`.

#### Counterexample and Formal Disproof
Take `p = 2`, `G = D_8 × C_4` (`DihedralGroup 4 × Multiplicative (ZMod 4)`, a finite `2`-group of order `32`, `Papers.arxiv_2201_07504.CounterexampleGroup`), and `X` to be the subgroup-closed class of finite groups that embed into `C_4 × C_2` (`Papers.arxiv_2201_07504.embedC4C2Class`).

- `G` has `48` `X`-subgroups, of which `18` are normal in `G` and `9` are maximal normal `X`-subgroups (`5` of order `8` and `4` of order `4`).
- Every maximal normal `X`-subgroup of `G` is a maximal `X`-subgroup of `G`, so `(1)` holds (`Papers.arxiv_2201_07504.counterexample_condB1`).
- For every normal `X`-subgroup `H ◁ G` and every `k` with `|H| ≤ 2 ^ k ≤ nsup_G(H)`, `c_{k, G}(H)` is odd, so `(2)` holds (`Papers.arxiv_2201_07504.counterexample_condB2`).
- For the non-normal `X`-subgroup `H = ⟨(sr 0, 1), (1, ofAdd 2)⟩ ≅ C_2 × C_2` of order `4`, `H` has exactly `2` index-`2` `X`-overgroups in `G`, namely `⟨(sr 0, 1), (1, ofAdd 1)⟩ ≅ C_2 × C_4` and `⟨(sr 0, 1), (r 2, ofAdd 1)⟩ ≅ C_2 × C_4` (the remaining index-`2` abelian overgroup is isomorphic to `C_2^3 ∉ X`), so `a_G(H) = 2 ≡ 0 ≢ 1 (mod 2)` (`Papers.arxiv_2201_07504.counterexample_not_condA`).

Formal theorems (standard Lean axioms only, in `Papers/arxiv_2201_07504/TheoremIIDisproof.lean`):
- Non-vacuity witness: `Papers.arxiv_2201_07504.theorem_II_counterexample_standing_hypotheses`
- Converse refutation: `Papers.arxiv_2201_07504.theorem_II_converse_disproof`
- Biconditional refutation: `Papers.arxiv_2201_07504.theorem_II_iff_disproof`

---

### 2. Application of Theorem II (2) to Elementary Abelian `2`-Groups (`Revised.tex:791`) and Corollary III for `p = 2` (`Revised.tex:793-806`)

#### Statement in Source
Following Laffey's (1980) Theorem 1 for both `p = 2` and `p > 2`, `Revised.tex:791` states:
> "Thus we can apply Theorem II (2) to the class `Y` (of elementary abelian subgroups) when `H = 1` to deduce the following [Corollary III]."

Corollary III (`Revised.tex:793-806`) then concludes, for all primes `p` (including `p = 2`) and all `1 ≤ k` up to Laffey's lower bound, that the number of elementary abelian subgroups of order `p ^ k` in `G` is `≡ 1 (mod p)` and that at least one elementary abelian normal subgroup of order `p ^ k` exists.

#### Discrepancy and Root Cause
For odd primes `p > 2`, Berkovich's (1998) Theorem 1 applies with `p ^ 1 = p > 2`, giving `CondA` and hence `CondB2` (Theorem II (2)) for elementary abelian `p`-groups. For `p = 2`, however, Berkovich's Theorem 1 requires `p ^ k > 2` (so exponent `2` is excluded), and Theorem II (2) is **false** for the class `Y` of elementary abelian `2`-groups.

#### Counterexample and Formal Disproof
On `G = D_8` (`DihedralGroup 4`, a finite `2`-group of order `8`) with `X = elemAbelianClass 2`:
- The two maximal normal elementary abelian subgroups of `D_8` both have order `4`, so `nsup_G(1) = 4` (`Papers.arxiv_2201_07504.dihedralGroup_four_elemAbelian_nsup_bot`).
- At `k = 2` (`1 ≤ 2 ^ 2 ≤ 4`), `D_8` has exactly `2` elementary abelian subgroups of order `4`, so `c_{2, G}(1) = 2 ≡ 0 ≢ 1 (mod 2)` (`Papers.arxiv_2201_07504.dihedralGroup_four_elemAbelian_cCount_two`).
- Hence `D_8` violates both Theorem II (2) and Theorem I `(A)` for `elemAbelianClass 2`:
  - `Papers.arxiv_2201_07504.elemAbelian_two_fails_theorem_II_cond2`
  - `Papers.arxiv_2201_07504.elemAbelian_two_fails_theorem_I_condA`

#### Complete Formal Proof of Corollary III (`p > 2` and `p = 2`)
Even though the paper's proof invocation of Theorem II (2) at `Revised.tex:791` fails for `p = 2`, the full statement of **Corollary III** (`Revised.tex:793-806`) is **true for all nontrivial finite `p`-groups (all primes `p` and all `k ≥ 1, e ≥ 0`)** and is proved in full:
- **Unified Corollary III (all primes `p`)**: `Papers.arxiv_2201_07504.corollary_III`, proving both `#E_{p^k}(G) ≡ 1 [MOD p]` and existence of a normal elementary abelian subgroup of order `p ^ k` for every `1 ≤ k ≤ corIIIBound p n e` (guarded by `hn : 1 ≤ n`, matching `corollary_III_odd` and `corollary_III_exists_normal`).
- **Full `p = 2` Corollary III (all `k ≥ 1`, `e ≥ 0`)**: `Papers.arxiv_2201_07504.corollary_III_two` (via `Papers.arxiv_2201_07504.elemAbelian_two_card_modEq_one_of_bound` in `ElemAbelianTwoGeneral.lean`). For `e ≤ 1`, `G` is elementary abelian; for `e ≥ 2`, induction on `k` double-counts inclusions `E ≤ K` (`|E| = 2 ^ k`, `|K| = 2 ^ (k + 1)`), reduces modulo `2` to normal `E ◁ G`, converts oddness of `a(E)` to `2 ^ (k + 1) ∣ |{x ∈ C_G(E) | x ^ 2 = 1}|`, and derives a contradiction against Laffey's bound `k * (3 * k - 1) + 2 * e * k ≤ 2 * n` using maximal normal elementary abelian `A ◁ M` (`E ≤ A`), maximal normal abelian exponent-`4` `B ◁ M` (`A ≤ B`), and quotient involution counting in `M / A`.
- **Odd primes `p > 2`**: `Papers.arxiv_2201_07504.corollary_III_odd` (via Berkovich's Theorem 1 and Theorem II (2)) and the unnumbered odd-prime corollary (`Revised.tex:808-818`): `Papers.arxiv_2201_07504.odd_order_elemAbelian_normal_of_exponent_le`.
- **Special-case and regime lemmas** (preserved for direct callers): `corollary_III_exists_normal`, `corollary_III_two_k_one`, `corollary_III_two_k_two`, `corollary_III_two_k_three`, `corollary_III_two_k_four`, `corollary_III_two_of_exponent_le_one`, `corollary_III_two_of_central_ohm_one_le`, `corollary_III_two_of_high_bound`, `corollary_III_two_of_high_bound_eight`, and `corollary_III_two_of_nsup_eq`.

---

### 3. Nontriviality and Division Guards in Corollary III (`Revised.tex:793-818`)

- **Nontriviality guard `hn : 1 ≤ n`** (`laffey_elemAbelian_rank_lower_bound`, `laffey_nsupX_elemAbelian_ge`, `corollary_III_exists_normal`, `corollary_III_odd`, `corollary_III`, `corollary_III_two_k_one`, `odd_order_elemAbelian_normal_of_exponent_le`): `Revised.tex` implicitly considers nontrivial finite `p`-groups `|G| = p ^ n` (`n ≥ 1`, hence `e ≥ 1`). On the trivial group `n = 0, e = 0`, `corIIIShift p 0` becomes `-1 / 6 < 0` (`p = 2`) or `-1 / 2 < 0` (`p > 2`), making `corIIIBound 2 0 0 = 1 / 3` and `corIIIBound p 0 0 = 1` (`p > 2`). Thus on `|G| = 1`, `corIIIBound p 0 0 ≤ 0` fails, `k = 1 ≤ corIIIBound p 0 0` holds (`1 ≤ 1`) for `p > 2` (despite `G` having no subgroups of order `p`), and `corollary_III_two_k_one` would evaluate to `0 ≡ 1 (mod 2)` (formally witnessed by `Papers.arxiv_2201_07504.corollary_III_trivial_group_counterexample`). Guarding with `hn : 1 ≤ n` restricts faithfully to nontrivial `p`-groups; `corollary_III_two`, `corollary_III_two_k_two`, `corollary_III_two_k_three`, `corollary_III_two_k_four`, `corollary_III_two_of_exponent_le_one`, `corollary_III_two_of_high_bound`, and `corollary_III_two_of_high_bound_eight` require no separate `hn` binder because their hypotheses already imply `1 ≤ n`.
- **Positive-divisor guard `hm : 1 ≤ m`** (`odd_order_elemAbelian_normal_of_exponent_le`, `Revised.tex:808-818`): guards Lean's totalized real division `(n : ℝ) / m` in `e ≤ n / m - (m - 1) / 2` against `m = 0` (`Revised.tex:816` assumes `m ≥ 1`).

---

### 4. Implicit `s ≤ e` Regime in Lemma I (`Revised.tex:623-629`)

- `Papers.arxiv_2201_07504.lemma_I_laffey` (`BurnsideExponent.lean`) states `Nat.card C / Nat.card ↥((⊤ : Subgroup C).ohm p s) ≤ Nat.card ↥((⊤ : Subgroup C).ohm p 1) ^ (e - s)` using natural-number division and subtraction. On the intended parameter range `s ≤ e` (assumed in `Revised.tex:658`: "repeat the argument `(e - s)` times"), `|Ω_s(C)| ∣ |C|` and `e - s` does not underflow, so the formalized inequality matches `Revised.tex:623-629` 1:1. Outside this regime (`e < s`), `|C| ≤ |Ω_s(C)|` gives `Nat.card C / Nat.card ↥(Ω_s(C)) = 1 ≤ |Ω_1(C)| ^ 0` by `Nat.sub` truncation, whereas literal real-exponent division `|C| / |Ω_s(C)| ≤ |Ω_1(C)| ^ (e - s)` would evaluate to `1 ≤ p ^ (e - s) < 1` for nontrivial `C` (e.g., `C = C_3`, `e = 1 < s = 2`).

## Source & Attribution

- **Title**: *Subgroup congruences for groups of prime power order*
- **Author(s)**: Stefanos Aivazidis, Maria Loukaki
- **Copyright**: Copyright © 2022 Stefanos Aivazidis, Maria Loukaki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.07504 (`arXiv:2201.07504v2`, `Revised.tex`); DOI: https://doi.org/10.1016/j.jalgebra.2022.08.002; Journal of Algebra
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied. See `README.md`.

## Module Structure

All paper declarations reside strictly inside `namespace Papers.arxiv_2201_07504`:

- `Papers/arxiv_2201_07504/Defs.lean`: Subgroup-closed classes (`FiniteGroupClass`, `IsSubgroupClosed`, `Revised.tex:230-236`), subgroup counting and minimal-maximal-order functions (`aCount`, `bCount`, `cCount`, `supX`, `nsupX`, `Revised.tex:242-262`), conditions `CondA`, `CondB`, `CondC`, `CondB1`, `CondB2` (`Revised.tex:160-166`, `191-194`), Remarks 1–4 (`Revised.tex:268-285`), and canonical classes (`abelianClass`, `abelianExpDvdClass`, `elemAbelianClass`).
- `Papers/arxiv_2201_07504/MainTheorems.lean`: Theorem I (`theorem_I`, `Revised.tex:155-168`: equivalence `(A) ↔ (B) ↔ (C)` via Möbius inversion and double counting) and the sound forward direction of Theorem II (`theorem_II_forward`, `Revised.tex:186-196`: `(A)/(B)/(C) → (1) ∧ (2)`).
- `Papers/arxiv_2201_07504/TheoremIIDisproof.lean`: Counterexamples of the Theorem II converse/biconditional on `D_8 × C_4` (`Revised.tex:186-196`, `503-521`) and of the `Revised.tex:791` claim on `DihedralGroup 4`.
- `Papers/arxiv_2201_07504/AbelianCorollaries.lean`: Berkovich (1998) Theorem 1 (`condA_abelianExpDvdClass`, `Revised.tex:534-541`), Corollary I (`corollary_I_isaacs_yanovski`, Isaacs–Yanovski Theorem C, `Revised.tex:557-564`), Yanovski's maximal abelian subgroup congruence (`yanovski_maximal_abelian_modEq_one`, `Revised.tex:566-576`), and Corollary II (`corollary_II_miller`, Miller's theorem, `Revised.tex:599-604`).
- `Papers/arxiv_2201_07504/BurnsideExponent.lean`: Lemma I (`lemma_I_laffey`, `Revised.tex:623-629`), Theorem III (`theorem_III_nat`, `theorem_III`, `Revised.tex:212-224`: Burnside-type exponent bound for maximal normal abelian subgroups of exponent `p ^ s`, `s ≥ 2`), and a sharpness/non-vacuity witness on `DihedralGroup 4` (`dihedralGroup_four_witness`).
- `Papers/arxiv_2201_07504/ElemAbelianTwoParity.lean`: Central-`Ω₁` and high-rank (`(k + 1) ^ 2 < 4 * m`, `(k + 3) ^ 2 < 8 * m`) odd-parity congruence theorems (`elemAbelian_two_card_disjoint_both_even`, `elemAbelian_two_card_modEq_one_of_central_le`, `elemAbelian_two_card_modEq_one_of_normal_rank_gt`, `elemAbelian_two_card_modEq_one_of_normal_rank_gt_eight`).
- `Papers/arxiv_2201_07504/ElemAbelianTwoEquality.lean`: Centralizer index bounds (`natCard_monoidHom_elemAbelian_two_le`, `two_mul_natCard_quotient_centralizer_le`, `natCard_quotient_centralizer_le_of_comm_le`) and the sharp Laffey equality odd-parity theorem (`elemAbelian_two_card_modEq_one_of_equality_bound`, via `℧₁(B) = A`).
- `Papers/arxiv_2201_07504/ElemAbelianTwoOrderEightAux.lean`: Sharpened Laffey index bound (`natCard_le_ohm_two_mul_index_pow`), twist subgroup construction (`twistSubgroup`), and the `r = 4, |Ω₁(Z(G))| = 4` subcase (`elemAbelian_two_order_eight_of_central_card_four`).
- `Papers/arxiv_2201_07504/ElemAbelianTwoOrderEight.lean`: Complete `p = 2, k = 3` (`|K| = 8`) odd-parity congruence under Laffey's inequality `12 + 3 * e ≤ n` (`elemAbelian_two_card_eight_modEq_one_of_bound`).
- `Papers/arxiv_2201_07504/ElemAbelianTwoOrderSixteenAux.lean`: Shared helper lemmas for the `k = 4` regime: `exists_normal_elemAbelian_not_le_centralizer_eq` and `exists_sq_notMem_centralizer_of_card_eight`.
- `Papers/arxiv_2201_07504/ElemAbelianTwoOrderSixteen.lean`: Complete `p = 2, k = 4` (`|K| = 16`) odd-parity congruence under Laffey's inequality `22 + 4 * e ≤ n` (`elemAbelian_two_card_sixteen_modEq_one_of_bound`).
- `Papers/arxiv_2201_07504/ElemAbelianTwoGeneralAux.lean`: Shared counting, conjugation-orbit sum parity (`sum_over_subgroups_modEq_normal`), centralizer involution formula (`natCard_involutions_centralizer_eq`), and Alperin centralizer-index bound (`maximal_normal_abelian_exp4_bound`).
- `Papers/arxiv_2201_07504/ElemAbelianTwoGeneral.lean`: Complete general `p = 2` odd-parity congruence for all `k ≥ 1` and `e ≥ 0` under Laffey's inequality `k * (3 * k - 1) + 2 * e * k ≤ 2 * n` (`elemAbelian_two_card_modEq_one_of_bound`).
- `Papers/arxiv_2201_07504/ElemAbelianCorollaries.lean`: Laffey (1980) Theorem 1 lower bound on `nsupX` for elementary abelian subgroups (`laffey_elemAbelian_rank_lower_bound`, `laffey_nsupX_elemAbelian_ge`, `Revised.tex:758-789`), unified Corollary III for all primes `p` including `p = 2` (`corollary_III`, `corollary_III_odd`, `corollary_III_two`, `Revised.tex:793-806`), normal elementary abelian subgroup existence (`corollary_III_exists_normal`), special-case `p = 2` parity results (`corollary_III_two_k_one`, `corollary_III_two_k_two`, `corollary_III_two_k_three`, `corollary_III_two_k_four`, `corollary_III_two_of_exponent_le_one`, `corollary_III_two_of_central_ohm_one_le`, `corollary_III_two_of_high_bound`, `corollary_III_two_of_high_bound_eight`, `corollary_III_two_of_nsup_eq`), the trivial-group `n = 0` boundary witness (`corollary_III_trivial_group_counterexample`), and the unnumbered odd-prime corollary (`odd_order_elemAbelian_normal_of_exponent_le`, `Revised.tex:808-818`).

### Supporting `PaperLib` Modules

Paper-independent finite group theory prerequisites from `PaperLib` (all proved under standard Lean axioms):

- `PaperLib.GroupTheory.Order.CyclicSubgroups`: Exact-order cyclic subgroup sets `Group.cyclicSubgroupsOfOrder` and the order-slice / totient sum identity `Group.natCard_eq_sum_divisors_totient_mul_cyclicSubgroupsOfOrder`.
- `PaperLib.GroupTheory.PGroup.AgemoOhm`: Power (`℧_s`) and omega (`Ω_s`) subgroup series and functorial properties on finite `p`-groups.
- `PaperLib.GroupTheory.PGroup.SubgroupCongruence`: Conjugation-orbit subgroup congruences, level-`p ^ k` subgroup congruences (`[bj1, Thm. 5.14]`), and Hall–Kratzer–Thévenaz Möbius function formulas on finite `p`-group subgroup lattices.
- `PaperLib.GroupTheory.PGroup.CyclicCongruenceTwo`: Berkovich Theorem 1.17 (`IsPGroup.even_natCard_cyclicSubgroupsOfOrder_two_pow`) for non-cyclic, non-maximal-class finite `2`-groups.
- `PaperLib.GroupTheory.PGroup.MaximalClassTwo`: Structural characterization of maximal-class `2`-groups (`IsMaximalClassPGroup.exists_isCyclic_index_eq_two`).
- `PaperLib.GroupTheory.PGroup.NormalAbelian`, `PaperLib.GroupTheory.PGroup.NormalAbelianExponent`: Central prime-order elements (`IsPGroup.exists_mem_inf_center_orderOf_eq_prime`), normal subgroup refinements, Alperin's theorem on `Ω_s(C_G(A)) = A`, and Berkovich's (1998) Theorem 1 on index-`p` abelian overgroups of bounded exponent.
- `PaperLib.GroupTheory.PGroup.CentralOmega`: Laffey (1974) Lemma 1, Corollary 1 (`Ω_i(G) = {x | x ^ (p ^ i) = 1}`), Corollary 2 (`d(G) ≤ d(Ω_1(G))`), Laffey (1980) Lemma 1, and Laffey (1980) Theorem 1 for both `p > 2` and `p = 2`.

## Scope

- **Scope**: Every verified definition, remark, lemma, theorem, and corollary in `Revised.tex` is proved faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including the complete **Corollary III** (`corollary_III`, `corollary_III_odd`, `corollary_III_two`) for all nontrivial finite `p`-groups (all primes `p`, including `p = 2`, and all `k ≥ 1, e ≥ 0`); the two genuinely false claims noted in `## Formalization Notes` are accompanied by formal counterexamples (`theorem_II_converse_disproof` / `theorem_II_iff_disproof` and `elemAbelian_two_fails_theorem_II_cond2` / `elemAbelian_two_fails_theorem_I_condA`).
