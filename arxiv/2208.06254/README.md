# New Structures for Uninorms on Bounded Lattices

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhen-Yu Xiu and Yu-Xiu Jiang, *"New structures for uninorms on bounded lattices"* (`arXiv:2208.06254v2`, submitted 2022-08-07), verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

## Formalization Notes

This document records the five compiled mathematical statement discrepancies identified in `main.tex` (`arXiv:2208.06254v2`, Zhen-Yu Xiu and Yu-Xiu Jiang, *"New structures for uninorms on bounded lattices"*, 2022-08-07), together with the machine-checked counterexamples in [`Papers/arxiv_2208_06254/Examples.lean`](Papers/arxiv_2208_06254/Examples.lean) and the sharp amended statements proved in the formalization.

### 1. Theorem `th2.0` (`main.tex:243`): $S_e$ stated as a $t$-norm rather than a $t$-conorm

- **Source statement**: Theorem `th2.0` (recalling Dan and Hu, 2020) reads: *"Let $e \in L \setminus \{0, 1\}$, $T_e$ is a t-norm on $[0, e]$ and $S_e$ is a t-norm on $[e, 1]$. Then the function $U_{(T, e)} : L^2 \to L$ and $U_{(S, e)} : L^2 \to L$ defined as follows [are uninorms with neutral element $e$]."*
- **Note**: On $[e, 1]$, a $t$-norm has neutral element $1_L$ rather than $e$ (whereas $e$ is its bottom absorbing element), so $U_{(S, e)}(e, y) = S_e(e, y)$ fails to equal $y$ in general.
- **Counterexample (`Examples.lean`)**: `erratum_th20_tnorm_se` takes the 3-element chain $L = \{0, 1, 2\}$ (`Fin 3`) with $e = 1$ and $S_e(x, y) = \min(x, y)$ on $[1, 2]$; $S_e$ is a lattice $t$-norm on $[1, 2]$, yet $U_{(S, e)}(1, 2) = 1 \neq 2$, violating neutrality.
- **Formalized repair (`PrelimTheorems.lean`)**: `isUninorm_uSe` assumes `IsLatticeTConorm S` on `Set.Ici e` (matching the intended statement of Dan and Hu, 2020, and Corollary `co3.01(ii)`).

### 2. Theorem `th2.5` (`main.tex:376, 383, 392`): Global domains for $T, S$ and unbound parameter $a$

- **Source statement**: Theorem `th2.5` (recalling Dan and Hu, 2020) assumes *"that $T : L^2 \to L$ and $S : L^2 \to L$ are a t-norm and a t-conorm, respectively"* (`main.tex:376`), and defines the `otherwise` branches of $U_d$ (`main.tex:383`) and $U_c$ (`main.tex:392`) as $S(x \vee a, y \vee a)$ and $T(x \wedge a, y \wedge a)$ with an unspecified parameter $a \in L$.
- **Discrepancies**:
  1. When $T : L^2 \to L$ is a global $t$-norm on $L$, its neutral element is $1_L$ rather than $e$, so $U_d(e, e) = T(e, e)$ need not equal $e$.
  2. When the parameter $a \in L$ in $S(x \vee a, y \vee a)$ differs from $e$, monotonicity of $U_d$ fails.
- **Counterexamples (`Examples.lean`)**:
  1. `erratum_th25_global_tnorm`: On `Fin 3` with $e = 1$ and $T = T_D$ (the drastic $t$-norm on `Fin 3`), $T$ is a global lattice $t$-norm and $S = \max$ is a global lattice $t$-conorm, yet $U_d(1, 1) = T_D(1, 1) = 0 \neq 1$.
  2. `erratum_th25_param_a_ne_e` (via `uDisjParam`): On the 7-element bounded lattice $L_1$ (`ex3.1`) with $T = \wedge$, $S = \vee$, and $a = \top \neq e$, we have $c \le g$ while $U_d(c, c) = c \vee \top = \top > g = U_d(g, g)$, violating monotonicity.
- **Formalized repair (`Defs.lean`, `PrelimTheorems.lean`)**: `uDisj` and `uConj` take $T$ on $[0, e]^2$ and $S$ on $[e, 1]^2$ with $a = e$, and `isUninorm_uDisj` / `isUninorm_uConj` prove `IsUninorm e` (consistent with `iterUninormS_two_eq_uDisj` and `iterUninormT_two_eq_uConj` in Section 5).

### 3. Theorem `th3.2(i)–(ii)` (`main.tex:1442, 1454`): Unsharpened necessity direction when $I_e \cup ]0, e[$ or $I_e \cup ]e, 1[$ is empty

- **Source statement**: Theorem `th3.2(i)` states that for any $e \in L \setminus \{0, 1\}$ with $x \parallel y$ for all $x \in I_e$ and $y \in [e, 1[$, $U_1^e$ is a uninorm with neutral element $e$ iff $T_e(x, y) > 0$ for all $x, y > 0$ and $S_e(x, y) < 1$ for all $x, y < 1$ (and dually in `th3.2(ii)` for $U_2^e$).
- **Note**: In the proof of necessity (`main.tex:1466`), showing $S_e(x, y) < 1$ for $x, y \in ]e, 1[$ requires an element $z \in I_e$ (or $z \in ]0, e[$) so that $U_1^e(x, U_1^e(y, z)) = z \neq 1 = U_1^e(U_1^e(x, y), z)$. When $I_e \cup ]0, e[ = \emptyset$ (i.e., $e$ is an atom of $L$ and $I_e = \emptyset$), $U_1^e$ is a uninorm for *every* $t$-conorm $S_e$ on $[e, 1]$, even when $S_e(x, y) = 1$ for some $x, y < 1$. Dually, when $I_e \cup ]e, 1[ = \emptyset$, $U_2^e$ is a uninorm even when $T_e(x, y) = 0$ for some $x, y > 0$.
- **Counterexamples (`Examples.lean`)**:
  - `erratum_th32_empty_incomp`: On the 4-element chain `Fin 4` with $e = 1$, $T_e = \min$ on $[0, 1]$, and the drastic $t$-conorm $S_D$ on $[1, 3]$, `u1e 1 inf S_D` is a uninorm with neutral element $1$, yet $2, 2 < 3$ and $S_D(2, 2) = 3 = 1_L$.
  - `erratum_th32_dual_empty_incomp`: Dually on `Fin 4` with $e = 2$, drastic $t$-norm $T_D$ on $[0, 2]$, and $S_e = \max$ on $[2, 3]$, `u2e 2 T_D sup` is a uninorm even though $T_D(1, 1) = 0 = 0_L$.
- **Formalized repair (`ModifiedUninorms.lean`)**:
  - `isUninorm_u1e_iff_sharp` establishes the exact equivalence for arbitrary $e \in L \setminus \{0, 1\}$: `IsUninorm e (u1e e T S)` holds iff $(\forall x, y \in ]0, e],\, \bot < T x y) \wedge ((I_e \cup ]0, e[).Nonempty \to \forall x, y \in [e, \top),\, S x y < \top)$ (and dually in `isUninorm_u2e_iff_sharp`).
  - `isUninorm_u1e_iff` and `isUninorm_u2e_iff` recover the paper's exact equivalence under the standing non-degeneracy hypothesis `(incompSet e).Nonempty` (or `(incompSet e ∪ Set.Ioo ⊥ e).Nonempty`).

### 4. Theorem `th3.3(i)–(ii)` (`main.tex:848, 860`): Necessity condition on $R(x, y) < 1$ (resp. $F(x, y) > 0$)

- **Source statement**: Theorem `th3.3(i)` states that $U_3$ is a uninorm with neutral element $e$ iff $T_e(x, y) > 0$ for all $x, y > 0$ and $R(x, y) < 1$ for all $x, y < 1$ (and dually in `th3.3(ii)` for $U_4$ with $F(x, y) > 0$ for all $x, y > 0$).
- **Note**: In the necessity proof (`main.tex:874`), the authors only test pairs $x, y \in ]e, 1[$ against $z \in I_e$. Requiring $R(x, y) < 1$ for *all* $x, y < 1$ fails to be necessary in two ways:
  1. On $I_e^2$ (and on pairs in $(I_e \times ]e, 1[) \cup (]e, 1[ \times I_e)$), $R(x, y) = 1$ can occur without violating associativity; in particular, if $x, y \in I_e$ have $x \vee y = 1$, then $R(x, y) \ge x \vee y = 1$ forces $R(x, y) = 1$, yet $U_3$ can still be a uninorm.
  2. Even for $x, y \in ]e, 1[$, $R(x, y) < 1$ is necessary only when $I_e \cup ]0, e[ \neq \emptyset$.
- **Counterexamples (`Examples.lean`)**:
  - `erratum_th33_join_counterexample`: On the 5-element bounded lattice $L_5 = \{0, e, b, c, 1\}$ with $0 < e < b < 1$, $0 < c < 1$, and $c \parallel e, b$, taking $T_e = \wedge$ on $[0, e]$ and $R(x, y) = x \vee y$ on $L_5$ yields a valid uninorm `u3 L5.e inf (· ⊔ ·)`, even though $c < 1$, $b < 1$, and $R(c, b) = c \vee b = 1$.
  - `erratum_th33_dual`: Dually on $L_5^{\mathrm{op}}$ with $S_e = \vee$ and $F(x, y) = x \wedge y$, `u4 e₀ sup (· ⊓ ·)` is a valid uninorm even though $c^{\mathrm{op}} > 0$, $b^{\mathrm{op}} > 0$, and $F(c^{\mathrm{op}}, b^{\mathrm{op}}) = 0$.
- **Formalized repair (`NewUninorms.lean`)**:
  - `isUninorm_u3_iff_sharp` establishes the exact equivalence: `IsUninorm e (u3 e T R)` holds iff $(\forall x, y \in ]0, e],\, \bot < T x y) \wedge ((I_e \cup ]0, e[).Nonempty \to \forall x, y \in ]e, \top),\, R x y < \top)$ (and dually in `isUninorm_u4_iff_sharp`).
  - `isUninorm_u3_of` and `isUninorm_u4_of` establish the paper's sufficiency direction under the global hypothesis $R(x, y) < 1$ for all $x, y < 1$ (resp. $F(x, y) > 0$ for all $x, y > 0$).

### 5. Theorem `th3.4(i)–(ii)` (`main.tex:1552, 1564`): Necessity condition on $R(x, y) < 1$ (resp. $F(x, y) > 0$)

- **Source statement**: Theorem `th3.4(i)` states that $U_R^e$ is a uninorm with neutral element $e$ iff $R(x, y) < 1$ for all $x, y < 1$ (and dually in `th3.4(ii)` for $U_F^e$ with $F(x, y) > 0$ for all $x, y > 0$).
- **Note**: As in Theorem `th3.3`, $R(x, y) < 1$ is necessary only on $]e, 1[^2$, not for all $x, y < 1$ (in particular, $R(x, y) = 1$ on $I_e^2$ or mixed pairs with $x, y < 1$ does not obstruct $U_R^e$ being a uninorm).
- **Counterexamples (`Examples.lean`)**:
  - `erratum_th34_join_counterexample`: On $L_5$ with $T_e = \wedge$ on $[0, e]$ and $R(x, y) = x \vee y$ on $L_5$, `uRe L5.e inf (· ⊔ ·)` is a valid uninorm with neutral element $e$, even though $c < 1$, $b < 1$, and $R(c, b) = c \vee b = 1$.
  - `erratum_th34_dual`: Dually on $L_5^{\mathrm{op}}$ with $S_e = \vee$ and $F(x, y) = x \wedge y$, `uFe e₀ sup (· ⊓ ·)` is a valid uninorm even though $c^{\mathrm{op}} > 0$, $b^{\mathrm{op}} > 0$, and $F(c^{\mathrm{op}}, b^{\mathrm{op}}) = 0$.
- **Formalized repair (`ModifiedUninorms.lean`)**:
  - `isUninorm_uRe_iff_sharp` establishes the exact equivalence for all $e \in L \setminus \{0, 1\}$: `IsUninorm e (uRe e T R)` holds iff $\forall x, y \in ]e, \top),\, R x y < \top$ (and dually in `isUninorm_uFe_iff_sharp`).
  - `isUninorm_uRe_of` and `isUninorm_uFe_of` establish the paper's sufficiency direction under $R(x, y) < 1$ for all $x, y < 1$ (resp. $F(x, y) > 0$ for all $x, y > 0$).

## Source & Attribution

- **Title**: *New structures for uninorms on bounded lattices*
- **Author(s)**: Zhen-Yu Xiu, Yu-Xiu Jiang (`Z. -Y. Xiu, Y. -X. Jiang`)
- **Copyright**: Copyright © 2022 Zhen-Yu Xiu and Yu-Xiu Jiang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.06254 (`arXiv:2208.06254v2`); arXiv `math.RA` (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled coverage**: All compiled definitions, lemmas, propositions, theorems, corollaries, remarks, and finite-lattice examples in `main.tex` (`arXiv:2208.06254v2`) are formalized inside `namespace Papers.arxiv_2208_06254`.
- **Statement discrepancies & repairs**: Five compiled statements in `arXiv:2208.06254v2` (`th2.0`, `th2.5`, `th3.2`, `th3.3`, and `th3.4`) require domain/parameter corrections or sharp necessity conditions when $I_e \cup ]0, e[$ (resp. $I_e \cup ]e, 1[$) is empty or when $R(x, y) = 1$ (resp. $F(x, y) = 0$) occurs on $I_e^2$. For each of these five items, `Examples.lean` provides a machine-checked counterexample to the literal formulation and the corresponding theorem module establishes both the sharp equivalence and the sufficient condition; see [Formalization Notes](#formalization-notes).

## Module Overview

- [`Papers/arxiv_2208_06254.lean`](Papers/arxiv_2208_06254/): Root module re-exporting all submodules below.
- [`PaperLib/Order/Lattice/BoundedAggregation.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Order/Lattice/BoundedAggregation.lean): Reusable bounded-lattice aggregation definitions (`Order.incompSet`, `Order.IsTSubnorm`, `Order.IsTSubconorm`, `Order.IsLatticeTNorm`, `Order.IsLatticeTConorm`, `Order.IsUninorm`, `Order.dualOp`), interval restrictions (`restrictIic`, `restrictIci`), incomparability closure (`le2.1`), and Ji's partition associativity criterion (`pro2.2`).
- [`Papers/arxiv_2208_06254/Defs.lean`](Papers/arxiv_2208_06254/Defs.lean): Boundary pair sets (`dSet`, `dPrimeSet`, `eSet`, `ePrimeSet`), restricted $t$-subnorm/$t$-subconorm predicates (`IsSubnormOn`, `IsSubconormOn`), order-dual interval adapters, all piecewise uninorm operators (`uTe`, `uSe`, `uR`, `uF`, `uInf`, `uSup`, `uDisj`, `uConj`, `u1e`, `u2e`, `uRe`, `uFe`, `u1`–`u6`), and exact `Order.dualOp` duality identities.
- [`Papers/arxiv_2208_06254/PrelimTheorems.lean`](Papers/arxiv_2208_06254/PrelimTheorems.lean): Section 2 preliminary uninorm theorems (`th2.0`, `th2.3`, `th2.4`, `th2.5`).
- [`Papers/arxiv_2208_06254/ModifiedUninorms.lean`](Papers/arxiv_2208_06254/ModifiedUninorms.lean): Sharp characterizations, sufficiency theorems, and boundary value comparisons for $U_1^e, U_2^e, U_R^e, U_F^e$ (`th2.1`, `th2.2`, `th3.2`, `th3.4`, and Remarks `411`, `412`, `re3.3`, `re3.4`).
- [`Papers/arxiv_2208_06254/NewUninorms.lean`](Papers/arxiv_2208_06254/NewUninorms.lean): Necessary and sufficient characterizations of $U_1, U_2$ (`th3.1`) and sharp/sufficient characterizations of $U_3, U_4$ (`th3.3`).
- [`Papers/arxiv_2208_06254/BoundedComplUninorms.lean`](Papers/arxiv_2208_06254/BoundedComplUninorms.lean): Characterizations of $U_5, U_6$ (`th3.5`) and pointwise order comparisons $U_5 \ge U_R, U_\wedge$ (`co3.1`) and $U_6 \le U_F, U_\vee$ (`co3.2`).
- [`Papers/arxiv_2208_06254/IteratedUninorms.lean`](Papers/arxiv_2208_06254/IteratedUninorms.lean): Section 5 single-step extensions (`extendUninormStep`, `extendUninormStepDual`), iterated uninorms $U_i^S$ and $U_i^T$ along finite chains (`th3.0`), and $i = 2$ specializations to $U_d$ and $U_c$.
- [`Papers/arxiv_2208_06254/IteratedCorollaries.lean`](Papers/arxiv_2208_06254/IteratedCorollaries.lean): Join and meet iterated specializations $U_i^\vee$ and $U_i^\wedge$ (`co3.01`), $i = 2$ specializations to $U_{(T, e)}$ and $U_{(S, e)}$, and an 8-element lattice witness `LIter` where all six partition regions are simultaneously nonempty.
- [`Papers/arxiv_2208_06254/Examples.lean`](Papers/arxiv_2208_06254/Examples.lean): Worked examples `L1` and `L2` (`ex3.1`, `ex3.2`, `ex3.6`), counterexamples for `## Formalization Notes`, and joint intended-domain witnesses on `LPos`.

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Definitions `de2.1`–`de2.4` | `Order.IsLatticeTNorm`, `Order.IsLatticeTConorm`, `Order.IsUninorm`, `Order.IsTSubnorm`, `Order.IsTSubconorm`, `Order.incompSet` | `BoundedAggregation.lean` |
| Definition `de2.2` ($D(e), D(e)', E(e), E(e)'$) | `dSet`, `dPrimeSet`, `eSet`, `ePrimeSet` | `Defs.lean` |
| Proposition `pro2.1` | `Order.IsUninorm.isLatticeTNorm_restrictIic`, `Order.IsUninorm.isLatticeTConorm_restrictIci` | `BoundedAggregation.lean` |
| Proposition `pro2.2` | `Order.IsAltAssoc`, `Order.associative_of_isAltAssoc`, `Order.associative_of_isAltAssoc_blocks` | `BoundedAggregation.lean` |
| Lemma `le2.1` & Remark `Re2.8` | `Order.sup_mem_incompSet_or_eq_top`, `Order.inf_mem_incompSet_or_eq_bot`, `Order.IsTSubconorm.mem_incompSet_or_eq_top`, `Order.IsTSubnorm.mem_incompSet_or_eq_bot`, `remark28_1`–`remark28_4` | `BoundedAggregation.lean`, `Defs.lean` |
| Theorem `th2.0` ($U_{(T, e)}, U_{(S, e)}$) | `uTe`, `uSe`, `isUninorm_uTe`, `isUninorm_uSe` | `Defs.lean`, `PrelimTheorems.lean` |
| Theorem `th2.1` ($U_1^e, U_2^e$ sufficiency) | `u1e`, `u2e`, `isUninorm_u1e`, `isUninorm_u2e` | `Defs.lean`, `ModifiedUninorms.lean` |
| Theorem `th2.2` ($U_R^e, U_F^e$ sufficiency) | `uRe`, `uFe`, `isUninorm_uRe_of`, `isUninorm_uFe_of` | `Defs.lean`, `ModifiedUninorms.lean` |
| Theorem `th2.3` ($U_R, U_F$ iff) | `uR`, `uF`, `isUninorm_uR_iff`, `isUninorm_uF_iff` | `Defs.lean`, `PrelimTheorems.lean` |
| Theorem `th2.4` ($U_\wedge, U_\vee$ iff) | `uInf`, `uSup`, `isUninorm_uInf_iff`, `isUninorm_uSup_iff` | `Defs.lean`, `PrelimTheorems.lean` |
| Theorem `th2.5` ($U_d, U_c$) | `uDisj`, `uConj`, `isUninorm_uDisj`, `isUninorm_uConj` | `Defs.lean`, `PrelimTheorems.lean` |
| Theorem `th3.1` ($U_1, U_2$ iff) | `u1`, `u2`, `isUninorm_u1_iff`, `isUninorm_u2_iff` | `Defs.lean`, `NewUninorms.lean` |
| Example `ex3.1` (`Fig. 1`, `Tab:01`–`Tab:02`) | `L1`, `tab01`, `tab02`, `u1_L1_eq_tab01`, `u1_L1_not_isUninorm`, `u2_L1_eq_tab02`, `u2_L1_not_isUninorm` | `Examples.lean` |
| Theorem `th3.3` ($U_3, U_4$ sharp iff & sufficiency) | `u3`, `u4`, `isUninorm_u3_iff_sharp`, `isUninorm_u3_of`, `isUninorm_u4_iff_sharp`, `isUninorm_u4_of` | `Defs.lean`, `NewUninorms.lean` |
| Example `ex3.2` (`Tab:03`–`Tab:04`) | `tab03`, `tab04`, `u3_L1_eq_tab03`, `u3_L1_not_isUninorm`, `u4_L1_eq_tab04`, `u4_L1_not_isUninorm` | `Examples.lean` |
| Theorem `th3.5` ($U_5, U_6$ iff) | `u5`, `u6`, `isUninorm_u5_iff`, `isUninorm_u6_iff` | `Defs.lean`, `BoundedComplUninorms.lean` |
| Example `ex3.6` (`Fig. 2`, `Tab:05`–`Tab:06`) | `L2`, `tab05`, `tab06`, `u5_L2_eq_tab05`, `u5_L2_not_isUninorm`, `u6_L2_eq_tab06`, `u6_L2_not_isUninorm` | `Examples.lean` |
| Corollary `co3.1` ($U_5 \ge U_R, U_\wedge$) | `u5_ge_uR`, `u5_ge_uR_restrict`, `u5_ge_uInf` | `BoundedComplUninorms.lean` |
| Corollary `co3.2` ($U_6 \le U_F, U_\vee$) | `u6_le_uF`, `u6_le_uF_restrict`, `u6_le_uSup` | `BoundedComplUninorms.lean` |
| Theorem `th3.2` & Remark `411` ($U_1^e, U_2^e$ iff) | `isUninorm_u1e_iff_sharp`, `isUninorm_u1e_iff`, `isUninorm_u2e_iff_sharp`, `isUninorm_u2e_iff` | `ModifiedUninorms.lean` |
| Remark `412` ($U_1$ vs $U_1^e$, $U_2$ vs $U_2^e$) | `u1_ne_u1e_*`, `u2_ne_u2e_*` | `ModifiedUninorms.lean` |
| Theorem `th3.4` & Remark `re3.3` ($U_R^e, U_F^e$ iff) | `isUninorm_uRe_iff_sharp`, `isUninorm_uFe_iff_sharp` | `ModifiedUninorms.lean` |
| Remark `re3.4` ($U_3$ vs $U_R^e$, $U_4$ vs $U_F^e$) | `u3_ne_uRe_*`, `u4_ne_uFe_*` | `ModifiedUninorms.lean` |
| Theorem `th3.0` ($U_i^S, U_i^T$ & $i=2$ specialization) | `extendUninormStep`, `extendUninormStepDual`, `iterUninormS`, `isUninorm_iterUninormS`, `iterUninormS_two_eq_uDisj`, `iterUninormT`, `isUninorm_iterUninormT`, `iterUninormT_two_eq_uConj` | `IteratedUninorms.lean` |
| Corollary `co3.01` ($U_i^\vee, U_i^\wedge$) | `extendUninormSupStep`, `iterUninormSup`, `isUninorm_iterUninormSup`, `extendUninormInfStep`, `iterUninormInf`, `isUninorm_iterUninormInf` | `IteratedCorollaries.lean` |
| Unlabelled Corollary (`main.tex:2109-2113`) | `iterUninormSup_two_eq_uTe`, `iterUninormInf_two_eq_uSe` | `IteratedCorollaries.lean` |
