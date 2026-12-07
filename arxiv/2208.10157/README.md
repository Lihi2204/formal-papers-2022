# Characterizing Nilpotent Lie Algebras Satisfying a Converse of Schur's Theorem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2208.10157v1` under standard Lean axioms.

## Formalization Notes

### Statement Discrepancies and Formalization Notes (`arXiv:2208.10157v1`)

This document records minor statement discrepancies, omitted ambient hypotheses, and formalization
notes encountered while formalizing A. Shamsaki and P. Niroomand, *"Characterizing nilpotent Lie
algebras that satisfy on converse of the Schur's theorem"* (`arXiv:2208.10157v1`; DOI:
`https://doi.org/10.1007/s13398-023-01448-0`) in Lean 4 under standard Lean axioms.

---

### 1. Omitted Nilpotency Hypothesis in Lemma 1.1 (`main.tex`, lines 148--153)

- **Source statement**: Lemma 1.1 states that if $L$ is an $n$-dimensional Lie algebra with
  $\dim L^2 = 1$, then $L \cong H(m) \oplus A(n - 2m - 1)$ for some $m \ge 1$, citing
  P. Niroomand, *"On dimension of the Schur multiplier of nilpotent Lie algebras"*
  ([N1, Lemma 3.3]).
- **Discrepancy**: In [N1, Lemma 3.3], $L$ is explicitly assumed to be **nilpotent**. Without
  nilpotency, the 2-dimensional non-abelian affine Lie algebra
  $\mathfrak{aff}(1) = \langle e_1, e_2 \mid [e_1, e_2] = e_2 \rangle$ (and more generally
  $\mathfrak{aff}(1) \oplus A(k)$ of dimension $n = k + 2$) satisfies $\dim L^2 = 1$ yet is not
  nilpotent, whereas every $H(m) \oplus A(r)$ is 2-step nilpotent.
- **Formalization**:
  - **Counterexample witness**: `Papers.arxiv_2208_10157.lemma_1_1_counterexample_nonnilpotent`
    (in `Papers/arxiv_2208_10157/Classification.lean`) proves over any field `K` and for every
    `k : ℕ` that `Aff1 K × AbelianLieAlg K k` has dimension `k + 2`, derived dimension `1`, is
    non-nilpotent, and admits no Lie algebra isomorphism to
    `HeisenbergLieAlg K m × AbelianLieAlg K (k + 2 - 2 * m - 1)` for any `m : ℕ` with `1 ≤ m`.
  - **Repaired theorem**: `Papers.arxiv_2208_10157.lemma_1_1` adds `[LieRing.IsNilpotent L]`
    (which holds at every call site in Section 2 of the paper) and proves the isomorphism over an
    arbitrary field `K` of any characteristic.

---

### 2. Abelian Case in Lemma 2.1 (`main.tex`, lines 222--224)

- **Source statement**: Lemma 2.1 states that every finite-dimensional Lie algebra $L$ decomposes as
  $L = T \oplus A$ with $Z(T) = L^2 \cap Z(L)$, where $A$ is abelian and $T$ is a *non-abelian*
  Lie algebra.
- **Discrepancy**: When $L$ is itself abelian ($L^2 = 0$), any direct factor $T$ of $L$ is abelian
  (and $Z(T) = L^2 \cap Z(L) = 0$ forces $T = 0$), so $T$ cannot be non-abelian. Note that
  immediately afterward in Lemma 2.2 (`main.tex`, line 226), the authors drop
  "non-abelian" and describe $T$ simply as a *stem* Lie algebra ($Z(T) \subseteq T^2$).
- **Formalization**:
  - **Counterexample witness**: `Papers.arxiv_2208_10157.lemma_2_1_counterexample_abelian` (in
    `Papers/arxiv_2208_10157/Classification.lean`) proves that for `AbelianLieAlg K n`, there do not
    exist Lie ideals `T, A : LieIdeal K L` with `IsLieAbelian A`, `¬ IsLieAbelian T`, and
    `Nonempty (L ≃ₗ⁅K⁆ T × A)` (and hence no internal direct-sum decomposition into such ideals).
  - **Repaired theorems**: `Papers.arxiv_2208_10157.lemma_2_1_stem` proves unconditionally for
    every Lie algebra $L$ over `K` the existence of complementary Lie ideals `T, A : LieIdeal K L`
    (`IsCompl T A`, i.e., `T ⊔ A = ⊤` and `T ⊓ A = ⊥`, yielding `Nonempty (L ≃ₗ⁅K⁆ T × A)`) with
    `IsStem K T`, `IsLieAbelian A`, and
    `(center K T).toSubmodule.map T.toSubmodule.subtype = (derivedSeries K L 1 ⊓ center K L).toSubmodule`,
    while `Papers.arxiv_2208_10157.lemma_2_1_nonabelian` adds `¬ IsLieAbelian L` to conclude
    `¬ IsLieAbelian T` as well (upstream
    `PaperLib.Algebra.Lie.StemDecomposition.exists_isStem_prod_abelian` additionally records
    $\dim_K Z(T) = \dim_K(L^2 \cap Z(L))$ and $\dim_K T^2 = \dim_K L^2$).

---

### 3. Omitted Brackets in the Characteristic-2 Presentation $L^{(2)}_{6,3}(\varepsilon)$ (`main.tex`, lines 135--136)

- **Source presentation**: Lines 135--136 list the nonzero brackets of $L^{(2)}_{6,3}(\varepsilon)$
  on basis $x_1, \dots, x_6$ over a field of characteristic $2$ as
  $$[x_1, x_2] = x_3,\; [x_1, x_3] = x_4,\; [x_1, x_4] = x_5,\; [x_2, x_3] = x_5 + \varepsilon x_6,\;
  [x_2, x_4] = x_6,\; [x_2, x_5] = x_6,$$
  transcribed from Cicalò, de Graaf, and Schneider ([G], `arXiv:1011.0361`).
- **Discrepancy**: Compared with [G], the printed line omits the two central brackets
  $[x_1, x_5] = x_6$ and $[x_3, x_4] = x_6$. Without $[x_1, x_5] = x_6$, the Jacobiator on
  $(x_1, x_2, x_3)$ evaluates in characteristic $2$ to
  $$[x_1, [x_2, x_3]] - [[x_1, x_2], x_3] - [x_2, [x_1, x_3]]
    = [x_1, x_5 + \varepsilon x_6] - [x_3, x_3] - [x_2, x_4] = 0 - 0 - x_6 = x_6 \neq 0,$$
  and similarly $(x_1, x_2, x_4)$ requires $[x_3, x_4] = x_6$ to cancel $[x_2, [x_1, x_4]] = x_6$.
- **Formalization**:
  - **Discrepancy witnesses**: `Papers.arxiv_2208_10157.l6_3Char2Literal_not_isJacobi` and
    `Papers.arxiv_2208_10157.l6_3Char2Literal_jacobi_x1_x2_x3_ne_zero` (in
    `Papers/arxiv_2208_10157/LowDimTable.lean`) prove that the literal bracket table
    `l6_3Char2LiteralSpec` fails the Jacobi identity on $(x_1, x_2, x_3)$ over every field
    (including every field of characteristic $2$).
  - **Repaired model**: `Papers.arxiv_2208_10157.L6_3_char2` (`l6_3Char2Spec`) restores
    $[x_1, x_5] = x_6$ and $[x_3, x_4] = x_6$ from [G], forming a genuine 6-dimensional
    nilpotent Lie algebra in characteristic $2$ whose central-quotient and derived invariants match
    Row 10 of Table 1 (`(5, 2, 4)` in `Papers.arxiv_2208_10157.table1_row10_char2`).

---

### 4. Intermediate Inequality (2.12) in the Proof of Proposition 2.3 (`main.tex`, line 292)

- **Source note**: In Case 2 of the proof of Proposition 2.3, equation (2.12) (`main.tex`, line
  292; the 5th numbered display block in Section 2, compiled as `(2.12)` because earlier multi-line
  `align` blocks advance the section equation counter) writes the intermediate upper bound
  $$\dim(L / Z(L)) \le d \cdot \dim L^2 - d \cdot \bigl(\dim(L^2 \cap Z(L)) - 1\bigr) - \dim(L / Z_2(L)),$$
  where $d = d(L / Z(L))$. In deriving the preceding inequality (2.10)--(2.11) (`main.tex`, line
  280), the step replaces
  $-\dim\bigl((L^2 + Z_2(L)) / (L^2 + Z(L))\bigr) \cdot \dim(L / Z(L))^2$ by
  $-\dim(L / Z(L))^2$, dropping the factor $\dim\bigl((L^2 + Z_2(L)) / (L^2 + Z(L))\bigr)$
  which vanishes when $Z_2(L) \subseteq L^2 + Z(L)$. For the 4-dimensional filiform Lie algebra
  $L = L_{4,3}$, one has $\dim(L / Z(L)) = 3$, $d = d(L / Z(L)) = 2$, $\dim L^2 = 2$,
  $\dim(L^2 \cap Z(L)) = \dim Z(L) = 1$, and $Z_2(L) = L^2 = \langle x_3, x_4 \rangle \subseteq
  L^2 + Z(L)$, so $\dim(L / Z_2(L)) = 2$; the left-hand side of equation (2.12) is $3$
  whereas the right-hand side evaluates to $2 \cdot 2 - 2 \cdot (1 - 1) - 2 = 2 < 3$.
- **Formalization**:
  - `Papers.arxiv_2208_10157.L43.violates_eq_2_4` (in `Papers/arxiv_2208_10157/Models.lean`)
    records this concrete evaluation on `L43 K` over any field `K`.
  - Proposition 2.3 itself (`Papers.arxiv_2208_10157.prop_2_3`) holds unconditionally over every
    field `K` without relying on equation (2.12), as an immediate consequence of the exact nilpotent
    deficiency identity
    $$t(L) = (d(L / Z(L)) - 1)(\dim_K L^2 - 1) + (\dim_K(L^2 \cap Z(L)) - 1) \ge \dim_K L^2 - 1$$
    established in `Papers.arxiv_2208_10157.schurDeficiency_eq_of_not_isLieAbelian` and
    `Papers.arxiv_2208_10157.finrank_derived_sub_one_le_schurDeficiency`.

## Source & Attribution

- **Title**: *Characterizing nilpotent Lie algebras that satisfy on converse of the Schur's theorem*
- **Author(s)**: A. Shamsaki, P. Niroomand
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/2208.10157 (`arXiv:2208.10157v1`); DOI:
  https://doi.org/10.1007/s13398-023-01448-0; Springer Mathematics Journals
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`)
  are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Given a finite-dimensional Lie algebra $L$ over a field $K$ whose central quotient $L / Z(L)$ has
minimal generator count $d = d(L / Z(L))$, Arabyani and Saeedi's converse of Schur's theorem gives
the inequality $\dim_K(L / Z(L)) \le d(L / Z(L)) \cdot \dim_K L^2$, motivating the non-negative
**Schur converse deficiency**
$$t(L) = d(L / Z(L)) \cdot \dim_K L^2 - \dim_K(L / Z(L)).$$
Shamsaki and Niroomand (`arXiv:2208.10157v1`) classify all $n$-dimensional nilpotent Lie algebras
with $t(L) \in \{0, 1, 2\}$ up to isomorphism and construct nilpotent Lie algebras realizing every
non-negative integer $t(L) = t \ge 0$.

Every definition, low-dimensional model ($\dim \le 6$), Table 1 entry (all 15 rows / 33 algebras,
including the characteristic-$2$ families), lemma, proposition, theorem, and corollary in
`arXiv:2208.10157v1` is formalized over an **arbitrary field `K` of any characteristic** (with
`[CharP K 2]` where specified in Table 1) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero megatheorem axioms. By proving the exact nilpotent
deficiency formula
$$t(L) = \bigl(d(L / Z(L)) - 1\bigr)(\dim_K L^2 - 1) + \bigl(\dim_K(L^2 \cap Z(L)) - 1\bigr)$$
(`schurDeficiency_eq_of_not_isLieAbelian`) directly from Burnside's minimal-generation theorem,
Schur/Moneyhun central-quotient bounds, and stem--abelian decomposition, the classifications for
$t(L) = 0, 1, 2$ require no external classification tables of 5- or 6-dimensional nilpotent Lie
algebras. Minor statement discrepancies in Lemmas 1.1 and 2.1, the printed bracket list of
$L^{(2)}_{6,3}(\varepsilon)$, and intermediate equation (2.12) are documented with formal
counterexample witnesses and repaired statements in `README.md` (`## Formalization Notes`).

## Module Structure

### Reusable Lie-Algebra Infrastructure (`PaperLib/Algebra/Lie/`)

| Module | Contents |
| :--- | :--- |
| `PaperLib.Algebra.Lie.CentralQuotient` | Minimal generator count `LieAlgebra.minGen`, Burnside's formula $d(L) = \dim_K(L / L^2)$ for nilpotent Lie algebras, Schur's central-quotient bound $2\dim_K L^2 \le m(m - 1)$, Arabyani--Saeedi converse bound $\dim_K(L / Z(L)) \le d(L / Z(L)) \dim_K L^2$, capability `LieAlgebra.IsCapable`, and the Heisenberg capability criterion $H(m) \times M \text{ capable} \iff m = 1$. |
| `PaperLib.Algebra.Lie.StemDecomposition` | Stem predicate `LieAlgebra.IsStem` ($Z(L) \subseteq L^2$), stem--abelian direct-sum decomposition `exists_isStem_prod_abelian`, and the characteristic-free classification `exists_heisenberg_prod_abelian_of_finrank_derived_eq_one` of nilpotent Lie algebras with $\dim_K L^2 = 1$. |

### Paper Formalization (`Papers/arxiv_2208_10157/` and `Papers/arxiv_2208_10157.lean`)

All declarations in `Papers/arxiv_2208_10157/` reside in `namespace Papers.arxiv_2208_10157`.

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2208_10157.Defs` | Canonical models `AbelianLieAlg R n` ($A(n)$) and `HeisenbergLieAlg R m` ($H(m)$), structural predicate `IsHeisenbergLie K L`, Schur deficiency `schurDeficiency K L` ($t(L)$), invariance under isomorphism and abelian direct factors, and the universal nilpotent deficiency formula (`schurDeficiency_eq_of_not_isLieAbelian`, `finrank_derived_sub_one_le_schurDeficiency`). |
| `Papers.arxiv_2208_10157.Models` | Stem models `L43`, `L55`, `L56`, `L57` ($L_{4,3}, L_{5,5}, L_{5,6}, L_{5,7}$), equivalence `L43.equivEngel`, counterexample `L43.violates_eq_2_4` to equation (2.12), exact dimension/center/derived/deficiency invariants, and pairwise non-isomorphism `isEmpty_lieEquiv_l55_l56_prod`, `isEmpty_lieEquiv_l55_l57_prod`, `isEmpty_lieEquiv_l56_l57_prod`. |
| `Papers.arxiv_2208_10157.FiliformTower` | Arbitrary-dimension filiform tower `FiliformModel R t` of dimension $t + 3$, inductive central-quotient equivalence `FiliformModel.quotientCenterEquiv`, `FiliformModel.schurDeficiency_eq`, and Theorem 2.10 (`thm_2_10`). |
| `Papers.arxiv_2208_10157.Classification` | Lemma 1.1 (`lemma_1_1`), Proposition 1.2 (`prop_1_2`), Lemma 2.1 (`lemma_2_1_stem`, `lemma_2_1_nonabelian`), Lemma 2.2 (`lemma_2_2`), Propositions 2.3/2.5/2.7 (`prop_2_3`, `prop_2_5`, `prop_2_7`), Theorems 2.4/2.6/2.8 (`thm_2_4`, `thm_2_6`, `thm_2_8`), the Main Theorem (`main_theorem`), Corollary 2.9 (`cor_2_9`), and counterexample witnesses (`lemma_1_1_counterexample_nonnilpotent`, `lemma_2_1_counterexample_abelian`). |
| `Papers.arxiv_2208_10157.SixDimModels` | Low-dimensional models `L53`, `L58`, `L59`, decomposable `L6_3..L6_9`, and the 6-dimensional strictly upper-triangular Lie algebra framework (`UpperSixSpec`, `UpperSixSpec.IsJacobi`, `UpperSixAlg`). |
| `Papers.arxiv_2208_10157.LowDimTable` | Indecomposable 6-dimensional models `L6_10..L6_28` and characteristic-$2$ families `L6_1_char2..L6_8_char2`, $L^{(2)}_{6,3}(\varepsilon)$ Jacobi discrepancy theorems, and exact verification of all 15 rows of Table 1 (`table1_row1` through `table1_row15`). |
| `Papers.arxiv_2208_10157` | Top-level umbrella module re-exporting all six submodules. |

## Theorem-by-Theorem Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) (in `Papers.arxiv_2208_10157`) | Notes |
| :--- | :--- | :--- |
| Notation $A(n), H(m)$ (lines 62--63, 86--94) | `AbelianLieAlg`, `HeisenbergLieAlg`, `IsHeisenbergLie`, `isHeisenbergLie_iff_exists_equiv`, `odd_finrank_of_isHeisenbergLie` | Over any field $K$ |
| Deficiency $t(L)$ (lines 80--85) | `schurDeficiency`, `finrank_quotient_center_add_schurDeficiency`, `schurDeficiency_eq_iff` | $\dim(L/Z(L)) + t(L) = d(L/Z(L)) \dim L^2$ |
| Models $\dim L \le 6$ (lines 96--146) | `L43`, `L53`, `L55`, `L56`, `L57`, `L58`, `L59`, `L6_3..L6_28`, `L6_1_char2..L6_8_char2` | Repaired $L^{(2)}_{6,3}(\varepsilon)$ (`README.md` (`## Formalization Notes`) §3) |
| Lemma 1.1 (lines 148--153) | `lemma_1_1`, `lemma_1_1_counterexample_nonnilpotent` | Repaired with `[LieRing.IsNilpotent L]` (`README.md` (`## Formalization Notes`) §1) |
| Proposition 1.2 (lines 154--159) | `prop_1_2` | $d(L) = \dim_K(L / L^2) = n - m$ |
| Table 1 (lines 161--201) | `Table1Row`, `table1_row1` .. `table1_row15` (`table1_row8_char2`, `table1_row10_char2`, `table1_row11_char2`, `table1_row13_char2`) | All 15 rows (33 algebras/families) |
| Lemma 2.1 (lines 222--224) | `lemma_2_1_stem`, `lemma_2_1_nonabelian`, `lemma_2_1_counterexample_abelian` | Stem unconditionally; non-abelian when `¬ IsLieAbelian L` (`README.md` (`## Formalization Notes`) §2) |
| Lemma 2.2 (lines 225--232) | `lemma_2_2` | Stem reduction preserving $t(L) = t(T)$ |
| Proposition 2.3 (lines 233--305) | `prop_2_3`, `L43.violates_eq_2_4` | $\dim L^2 \ge 2 \implies t(L) > 0$ (`README.md` (`## Formalization Notes`) §4) |
| Theorem 2.4 (lines 306--311) | `thm_2_4` | $t(L) = 0 \iff L \cong A(n)$ or $H(m) \oplus A(n - 2m - 1)$ |
| Proposition 2.5 (lines 312--330) | `prop_2_5` | $\dim L^2 \ge 3 \implies t(L) \ge 2$ |
| Theorem 2.6 (lines 331--338) | `thm_2_6`, `isStem_equiv_l43_of_schurDeficiency_eq_one` | $t(L) = 1 \iff 4 \le n \land L \cong L_{4,3} \oplus A(n - 4)$ |
| Proposition 2.7 (lines 339--386) | `prop_2_7` | $\dim L^2 \ge 4 \implies t(L) \ge 3$ |
| Theorem 2.8 (lines 387--399) | `thm_2_8`, `isStem_equiv_of_schurDeficiency_eq_two` | $t(L) = 2 \iff 5 \le n \land L \cong L_{5,k} \oplus A(n - 5)$ ($k \in \{5, 6, 7\}$) |
| Main Theorem (lines 400--412) | `main_theorem` | Combined characterization of $t(L) \in \{0, 1, 2\}$ |
| Corollary 2.9 (lines 414--416) | `cor_2_9` | $t(L) \le 2 \implies \dim L^2 \le 3$ |
| Theorem 2.10 (lines 450--480) | `thm_2_10`, `FiliformModel`, `FiliformModel.schurDeficiency_eq` | Realization of arbitrary $t(L) = t \ge 0$ |
