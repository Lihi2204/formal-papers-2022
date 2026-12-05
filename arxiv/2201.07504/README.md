# Formalization of *Subgroup congruences for groups of prime power order* (`arXiv:2201.07504`)

This directory contains a Lean 4 formalization of Stefanos Aivazidis and Maria Loukaki, *Subgroup congruences for groups of prime power order* (`arXiv:2201.07504`, `Revised.tex`), together with Lean counterexamples for two statements in the source text that do not hold as written: the converse direction of Theorem II (`Revised.tex:186-196`, `503-521`) and the application of Theorem II (2) to elementary abelian `2`-groups (`Revised.tex:791`), on which the `p = 2, k ≥ 2` congruence clause of Corollary III relies. All definitions, theorems, and counterexamples are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

## Formalization Notes

Reference source: `Revised.tex` (`arXiv:2201.07504` v2, Journal of Algebra, 2022, DOI `https://doi.org/10.1016/j.jalgebra.2022.08.002`).

---

### 1. Converse Direction of Theorem II (`Revised.tex:186-196`, `503-521`)

#### Statement in Source
Theorem II (`Revised.tex:186-196`) asserts that for a finite `p`-group `G` and a subgroup-closed class `X` of finite groups, `G` satisfies conditions `(A)`, `(B)`, `(C)` of Theorem I **if and only if** `G` satisfies:
1. Every maximal normal `X`-subgroup of `G` is also a maximal `X`-subgroup of `G` (`CondB1`), and
2. For each normal `X`-subgroup `H` of `G` and every integer `k` with `|H| ≤ p ^ k ≤ nsup_G(H)`, `c_{k, G}(H) ≡ 1 (mod p)` (`CondB2`).

#### Discrepancy and Root Cause
The forward implication `(A)/(B)/(C) → (1) ∧ (2)` is valid (formalized in `Papers.arxiv_2201_07504.theorem_II_forward`), and all downstream results in Section 3 use only this direction. However, the **converse implication `(1) ∧ (2) → (A)` (and hence the biconditional)** is false under all standing hypotheses.

In the proof of the converse (`Revised.tex:506-509`), for a non-normal `X`-subgroup `H` of `G`, the argument sets `N = N_G(H) < G`, uses `a_G(H) = a_N(H)`, and invokes the induction hypothesis on `N`. This step is invalid because hypotheses `(1)` and `(2)` are not inherited by proper subgroups `N < G`: a normal `X`-subgroup of `N` need not be normal in `G`, so `(2)` for `G` does not constrain `c_{k, N}(H)` for `H ◁ N`.

#### Counterexample and Formal Disproof
Take `p = 2`, `G = D_8 × C_4` (`DihedralGroup 4 × Multiplicative (ZMod 4)`, a finite `2`-group of order `32`), and `X` to be the subgroup-closed class of finite groups that embed into `C_4 × C_2` (`Papers.arxiv_2201_07504.embedC4C2Class`).

- `G` has `48` `X`-subgroups, of which `18` are normal in `G` and `9` are maximal normal `X`-subgroups (each of order `8`).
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

#### Scope of Formalization for Corollary III
- **Omitted dependent**: The `p = 2, k ≥ 2` congruence-modulo-`2` clause of Corollary III (`Revised.tex:793-806`), whose sole proof in the paper relies on the refuted `Revised.tex:791` application of Theorem II (2), is omitted (no conditional wrapper is introduced).
- **Proved sound results**:
  - Full Corollary III (both congruence modulo `p` and normal-subgroup existence) for all odd primes `p > 2`: `Papers.arxiv_2201_07504.corollary_III_odd`.
  - Existence of a normal elementary abelian subgroup of order `p ^ k` for **all** primes `p` (including `p = 2`) throughout Laffey's range (proved directly from Laffey's bound and normal-series interpolation between `⊥` and a maximal normal elementary abelian subgroup): `Papers.arxiv_2201_07504.corollary_III_exists_normal`.
  - The `p = 2, k = 1` congruence clause (`#E_2 ≡ 1 (mod 2)`): `Papers.arxiv_2201_07504.corollary_III_two_k_one`.
  - The unnumbered odd-prime corollary (`Revised.tex:808-818`): `Papers.arxiv_2201_07504.odd_order_elemAbelian_normal_of_exponent_le`.

## Source & Attribution

- **Title**: *Subgroup congruences for groups of prime power order*
- **Author(s)**: Stefanos Aivazidis, Maria Loukaki
- **Copyright**: Copyright © 2022 Stefanos Aivazidis, Maria Loukaki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.07504 (`arXiv:2201.07504` v2, `Revised.tex`); DOI: https://doi.org/10.1016/j.jalgebra.2022.08.002; Journal of Algebra
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Two compiled claims in `Revised.tex` (`arXiv:2201.07504`) are false under all standing hypotheses and are formally disproved under standard Lean axioms (see `## Formalization Notes` for full mathematical analysis):

- **Theorem II converse / biconditional** (`Revised.tex:186-196`, proof `Revised.tex:503-521`, `arXiv:2201.07504`): refuted by `Papers.arxiv_2201_07504.theorem_II_converse_disproof` and `Papers.arxiv_2201_07504.theorem_II_iff_disproof` (with standing-hypothesis witness `Papers.arxiv_2201_07504.theorem_II_counterexample_standing_hypotheses`; see `## Formalization Notes`). Specifically, the finite `2`-group `G = D_8 × C_4` of order `32` (`Papers.arxiv_2201_07504.CounterexampleGroup`) and the subgroup-closed class `X` of finite groups embedding into `C_4 × C_2` (`Papers.arxiv_2201_07504.embedC4C2Class`) satisfy both `(1)` (`CondB1`) and `(2)` (`CondB2`), yet fail `(A)` (`CondA`) because the non-normal `X`-subgroup `⟨(sr 0, 1), (1, ofAdd 2)⟩ ≅ C_2 × C_2` has `aCount X 2 H = 2 ≡ 0 [MOD 2]`. The sound forward implication `(A)/(B)/(C) → (1) ∧ (2)` is proved as `Papers.arxiv_2201_07504.theorem_II_forward` (and `_of_condB`, `_of_condC`), and all downstream applications in Section 3 use only this forward implication.
- **Application of Theorem II (2) to elementary abelian `2`-groups** (`Revised.tex:791`, `arXiv:2201.07504`): refuted by `Papers.arxiv_2201_07504.elemAbelian_two_fails_theorem_II_cond2` and `Papers.arxiv_2201_07504.elemAbelian_two_fails_theorem_I_condA` (see `## Formalization Notes`). On `DihedralGroup 4` (`D_8`, order `8`, `p = 2`) with `elemAbelianClass 2`, `nsupX (elemAbelianClass 2) ⊥ = 4` (`Papers.arxiv_2201_07504.dihedralGroup_four_elemAbelian_nsup_bot`), whereas `cCount (elemAbelianClass 2) 2 2 ⊥ = 2 ≡ 0 [MOD 2]` (`Papers.arxiv_2201_07504.dihedralGroup_four_elemAbelian_cCount_two`). Downstream results not formalized (depend on refuted `Revised.tex:791`): the `p = 2, k ≥ 2` congruence-modulo-`2` clause of Corollary III (`Revised.tex:793-806`). The full Corollary III for all odd primes `p > 2` (`Papers.arxiv_2201_07504.corollary_III_odd`), the normal elementary abelian subgroup existence conclusion of Corollary III for all primes `p` including `p = 2` (`Papers.arxiv_2201_07504.corollary_III_exists_normal`), the `p = 2, k = 1` congruence clause (`Papers.arxiv_2201_07504.corollary_III_two_k_one`), and the unnumbered odd-prime corollary at `Revised.tex:808-818` (`Papers.arxiv_2201_07504.odd_order_elemAbelian_normal_of_exponent_le`) are all formally proved.

## Module Structure

All paper declarations reside strictly inside `namespace Papers.arxiv_2201_07504` and are re-exported by `Papers/arxiv_2201_07504.lean`:

- `Papers/arxiv_2201_07504/Defs.lean`: Subgroup-closed classes (`SubgroupClosedClass`), subgroup counting and minimal-maximal-order functions (`aCount`, `bCount`, `cCount`, `supX`, `nsupX`), conditions `CondA`, `CondB`, `CondC`, `CondB1`, `CondB2`, Remarks 1–4 (`Revised.tex:268-285`), and canonical classes (`abelianClass`, `abelianExpDvdClass`, `elemAbelianClass`).
- `Papers/arxiv_2201_07504/MainTheorems.lean`: Theorem I (`theorem_I`: equivalence `(A) ↔ (B) ↔ (C)` via Möbius inversion and double counting) and the sound forward direction of Theorem II (`theorem_II_forward`: `(A)/(B)/(C) → (1) ∧ (2)`).
- `Papers/arxiv_2201_07504/TheoremIIDisproof.lean`: Counterexamples of the Theorem II converse/biconditional on `D_8 × C_4` and of the `Revised.tex:791` claim on `DihedralGroup 4`.
- `Papers/arxiv_2201_07504/AbelianCorollaries.lean`: Corollary I (`corollary_I_isaacs_yanovski`, Isaacs–Yanovski Theorem C), Yanovski's maximal abelian subgroup congruence (`yanovski_maximal_abelian_modEq_one`), and Corollary II (`corollary_II_miller`, Miller's theorem).
- `Papers/arxiv_2201_07504/BurnsideExponent.lean`: Lemma I (`lemma_I_laffey`), Theorem III (`theorem_III_nat`, `theorem_III`: Burnside-type exponent bound for maximal normal abelian subgroups of exponent `p ^ s`, `s ≥ 2`), and a sharpness/non-vacuity witness on `DihedralGroup 4` (`dihedralGroup_four_witness`).
- `Papers/arxiv_2201_07504/ElemAbelianCorollaries.lean`: Laffey (1980) Theorem 1 lower bound on `nsupX` for elementary abelian subgroups (`laffey_elemAbelian_rank_lower_bound`, `laffey_nsupX_elemAbelian_ge`), Corollary III for all odd primes (`corollary_III_odd`), normal elementary abelian subgroup existence for all primes including `p = 2` (`corollary_III_exists_normal`), the `p = 2, k = 1` parity case (`corollary_III_two_k_one`), and the unnumbered odd-prime corollary (`odd_order_elemAbelian_normal_of_exponent_le`, `Revised.tex:808-818`).

### Supporting `PaperLib` Modules

Paper-independent finite `p`-group theory prerequisites developed in `PaperLib/GroupTheory/PGroup/` (all proved under standard Lean axioms):

- `PaperLib.GroupTheory.PGroup.SubgroupCongruence`: Conjugation-orbit subgroup congruences, level-`p ^ k` subgroup congruences (`[bj1, Thm. 5.14]`), and Hall–Kratzer–Thévenaz Möbius function formulas on finite `p`-group subgroup lattices.
- `PaperLib.GroupTheory.PGroup.NormalAbelianExponent`: Alperin's theorem on `Ω_s(C_G(A)) = A`, Berkovich's (1998) Theorem 1 on index-`p` abelian overgroups of bounded exponent, finite abelian `p`-group rank bounds, and `p`-part bounds for `|Aut(A)|`.
- `PaperLib.GroupTheory.PGroup.CentralOmega`: Laffey (1974) Lemma 1, Corollary 1 (`Ω_i(G) = {x | x ^ (p ^ i) = 1}`), Corollary 2 (`d(G) ≤ d(Ω_1(G))`), Laffey (1980) Lemma 1, and Laffey (1980) Theorem 1 for both `p > 2` and `p = 2`.

## Scope

- **Scope**: Every verified definition, remark, lemma, theorem, and corollary in `Revised.tex` is proved faithfully; the two items listed under **Refuted Key Results** are accompanied by formal counterexamples, and the `p = 2, k ≥ 2` congruence clause of Corollary III (which relies on the `Revised.tex:791` step) is omitted without conditional wrappers.
