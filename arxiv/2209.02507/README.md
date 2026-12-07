# Formalization of `arXiv:2209.02507v1`: Nilpotent Lie Superalgebras of Small Superbreadth

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every compiled definition, lemma, proposition, and theorem in A. Shamsaki,
P. Niroomand, and M. Ladra, *"On the nilpotent Lie superalgebras of small superbreadth"*
(`main.tex`, `arXiv:2209.02507v1`, `arXiv math.RA`, 2022), built on
the canonical graded Lie superalgebra carrier `PaperLib.Algebra.LieSuperalgebra.Basic` and
proved completely (`sorry`-free) under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *On the nilpotent Lie superalgebras of small superbreadth*
- **Author(s)**: A. Shamsaki, P. Niroomand, M. Ladra
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2209.02507 (`arXiv:2209.02507v1`); arXiv math.RA (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Base Field Conventions

All definitions and theorems are formalized inside `namespace Papers.arxiv_2209_02507` across the
modules listed below.

- **Characteristic hypothesis (`[NeZero (2 : K)]`)**: Results relying on skew-symmetry
  $2[x, x] = 0$ for even elements or polarization of $[y, y]$ on odd elements assume a base field
  $K$ of characteristic $\neq 2$ (`[NeZero (2 : K)]`). Over $\mathrm{char}\,K \neq 2$, Proposition
  3.7 (`main.tex:344–377`, label `pr3.6`) holds vacuously
  (`Papers.arxiv_2209_02507.pr3_6`) because `b(L) = (1, 1)` and `b_A(L) = (0, 0)` are mutually
  inconsistent by Lemma 3.3 (`Papers.arxiv_2209_02507.not_hasSuperbreadth_one_one_of_subSuperbreadth_zero`).
- **Parity-typed superbreadth (`HasSuperbreadth ℒ r s`)**: Following `main.tex:92–106`,
  `HasSuperbreadth ℒ r s` encodes `totalBreadth ℒ = r + s` together with
  `r = 0 ↔ [L, L] ⊓ L₀ = ⊥` and `s = 0 ↔ [L, L] ⊓ L₁ = ⊥` (and analogously for
  `HasSubSuperbreadth` and `HasElemSuperbreadth`). Because $\mathrm{im}(\mathrm{ad}_x)$ is not a
  graded subspace for general non-homogeneous $x \in L$ (and `main.tex` itself writes
  $b(L) = (1, 1)$ when $b(L) = 2$ and $\dim [L, L] = (1, 2)$ in Theorem 4.3), this uniquely
  determines `(r, s)` for all pure-parity pairs `(n, 0)` and `(0, m)` and all pairs with
  `r + s ≤ 2`—covering every theorem in `main.tex`—while leaving distinct mixed pairs with
  `r, s ≥ 1` and `r + s ≥ 3` unseparated (no theorem in `main.tex` invokes a specific mixed pair
  with `r + s ≥ 3`).

## Formalization Notes

Four compiled statements in `main.tex` (`arXiv:2209.02507v1`)
required additional hypotheses or sharp repairs; each is accompanied by a compiling Lean 4
counterexample or disproof and a proved sharp statement with all downstream proofs completed:

1. **Theorem 2.4** (`main.tex:135–147`, `arXiv:2209.02507v1`,
   unlabelled):
   - *Source statement*: Claims that a finite-dimensional nilpotent Lie superalgebra $L$ has
     $b(L) = (r, s)$ with $r + s = 1$ if and only if $L$ is isomorphic to $H_e$ or $H_o$, without
     restricting the base field. Even in characteristic $0 \neq 2$, diagonalizing the symmetric
     odd pairing $[y_i, y_j] = \beta(y_i, y_j) z$ into $[y_j, y_j] = z$ requires square roots in
     the ground field; conversely, in characteristic $2$, an alternating odd form $[y_1, y_2] = z$
     with $[y_1, y_1] = [y_2, y_2] = 0$ cannot be diagonalized even when every field element has a
     square root.
   - *Counterexamples and sharp repair*: `Papers.arxiv_2209_02507.not_thm2_3_over_real`
     (`SmallBreadth.lean`) constructs the 3-dimensional nilpotent real Lie superalgebra
     `ℝ × (Fin 2 → ℝ)` with $[y_1, y_1] = z$ and $[y_2, y_2] = -z$ having $b(L) = (1, 0)$ while
     not being isomorphic to any `heisenbergEvenGrading ℝ m n k₀ k₁` or
     `heisenbergOddGrading ℝ m k₀ k₁`; `Papers.arxiv_2209_02507.not_thm2_3_char_two`
     (`Realizations.lean`) constructs the 3-dimensional alternating odd-form algebra over `ZMod 2`
     (where `∀ a, ∃ b, b ^ 2 = a` holds) with $b(L) = (1, 0)$ not isomorphic to any `H_e` or
     `H_o`. Assuming `[NeZero (2 : K)]` and `hsq : ∀ a : K, ∃ b : K, b ^ 2 = a`,
     `Papers.arxiv_2209_02507.exists_add_eq_one_hasSuperbreadth_iff_iso_heisenberg` proves the
     exact equivalence.

2. **Lemma 3.2** (`main.tex:266–277`, label `lem3.2`,
   `arXiv:2209.02507v1`):
   - *Source statement*: States that if $b(L) = (r, 0)$ ($r \ge 2$), $A$ is a maximal abelian
     ideal of $L$, and $[L_{\overline{0}}, L_{\overline{0}}] = 0$, then $[x, x] \neq 0$ for all
     $x \in L_{\overline{1}} \setminus A_{\overline{1}}$. In `main.tex:275`, deducing
     $H = \langle x, L_{\overline{0}} \rangle \subseteq A$ from maximality of $A$ requires
     $x \in C_L(A)$.
   - *Counterexample and sharp repair*: `Papers.arxiv_2209_02507.not_lem3_2_unrestricted`
     (`CentralizerReduction.lean`) constructs, over every field $K$, a 6-dimensional nilpotent Lie
     superalgebra `(Fin 2 → K) × (Fin 4 → K)` with $[L_{\overline{0}}, L_{\overline{0}}] = 0$,
     $b(L) = (2, 0)$, and maximal abelian graded ideal $A = L_{\overline{0}} \oplus \langle e_1, e_3 \rangle$,
     where $e_2 \in L_{\overline{1}} \setminus A_{\overline{1}}$ satisfies $[e_2, e_2] = 0$.
     Adding `x ∈ centralizerSubmodule ℒ (A : Set L)` yields the sharp repair
     `Papers.arxiv_2209_02507.bracket_self_ne_zero_of_mem_odd_sdiff_of_mem_centralizer`.
     Since Proposition 3.4 (`main.tex:301`) has $b_A(L) = (0, 0)$ (hence $C_L(A) = L$),
     `Papers.arxiv_2209_02507.pr3_4` holds over every field of characteristic $\neq 2$.

3. **Proposition 3.11** (`main.tex:565–612`, label `prr3.10`,
   `arXiv:2209.02507v1`):
   - *Source statement*: Claims that if $L$ is finite-dimensional nilpotent with $b(L) = 2$, $A$
     is a maximal abelian ideal with $b_A(L) = 1$, and $\dim(L / C_L(A)) \ge 2$, then
     $\dim [L, L] = 2$. In Case 1 (`main.tex:594–595`, equation `e3.10`), the inclusion–exclusion
     sign on $\dim(C_L(A) \cap \ker \mathrm{ad}_x)$ in $\dim(C_L(A) + \ker \mathrm{ad}_x)$ is
     reversed (and Case 2 at `main.tex:607` invokes Case 1), overlooking the case
     $\dim [L, L] = 3$ with $\dim(A / Z(L)) = 1$ and $\dim(L / Z(L)) = 3$.
   - *Counterexample and sharp repair*: `Papers.arxiv_2209_02507.not_prr3_10`
     (`CodimTwoCounterexamples.lean`) constructs the 6-dimensional free 2-step nilpotent Lie
     algebra on 3 generators over every field $K$ with $b(L) = 2$, $b_A(L) = 1$, and
     $\dim(L / C_L(A)) = 2$, yet $\dim [L, L] = 3 \neq 2$. `Papers.arxiv_2209_02507.prr3_10`
     (`CodimTwoSubBreadth.lean`) proves the sharp disjunction
     $\dim [L, L] = 2 \lor (\dim(A / Z(L)) = 1 \land \dim(L / Z(L)) = 3)$, and all downstream
     propositions (`pro3_10`, `pro_131`, `pr3_14`) and main theorems (`hasSuperbreadth_two_zero_iff`,
     `hasSuperbreadth_zero_two_iff`, `hasSuperbreadth_one_one_iff`) hold in full.

4. **Theorem 4.3** (`main.tex:834–880`, label `M3`,
   `arXiv:2209.02507v1`):
   - *Source statement*: States in branch (ii) (`main.tex:838`) that $b(L) = (1, 1)$ holds when
     $\dim [L, L] = (1, 2)$, $\dim(L / Z(L)) = (1, 2)$, and $[w, w] = 0$ for all $w \in L$. Over
     every field $K$ of characteristic $\neq 2$, $\dim(L / Z(L)) = (1, 2)$ and $\forall w, [w, w] = 0$
     force $[L_{\overline{0}}, L_{\overline{0}}] = [L_{\overline{1}}, L_{\overline{1}}] = 0$ by
     polarization and hence $(\dim [L, L])_{\overline{0}} = 0 \neq 1$; conversely, `main.tex:863`
     dismisses $\dim(L / Z(L)) = (2, 1)$ with $\dim [L, L] = (1, 2)$, which is realized.
   - *Disproof, counterexample, and sharp repair*:
     `Papers.arxiv_2209_02507.not_thm4_3_literal_branch_ii` (`MixedBreadthClassification.lean`)
     proves that $\dim [L, L] = (1, 2)$, $\dim(L / Z(L)) = (1, 2)$, and $\forall w, [w, w] = 0$
     cannot hold simultaneously over any field of characteristic $\neq 2$, and
     `Papers.arxiv_2209_02507.not_thm4_3_literal` (`Realizations.lean`) constructs an explicit
     6-dimensional nilpotent Lie superalgebra over every field $K$ of characteristic $\neq 2$ with
     $b(L) = (1, 1)$, $\dim [L, L] = (1, 2)$, $\dim(L / Z(L)) = (2, 1)$, and $\forall w, [w, w] = 0$,
     refuting the literal `(1, 2)` disjunction. `Papers.arxiv_2209_02507.hasSuperbreadth_one_one_iff`
     establishes the sharp classification with $\dim(L / Z(L)) = (2, 1)$ in branch (ii), and
     `Papers.arxiv_2209_02507.exists_thm4_3_branch_i` and
     `Papers.arxiv_2209_02507.exists_thm4_3_branch_ii` (`Realizations.lean`) witness both
     branches.

## Module Architecture

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2209_02507/Defs.lean) | Graded ideals, lower central series, `IsNilpotent`, `IsMaximalAbelianIdeal`, `superdim`, `quotSuperdim`, `quotientLieSuperalgebra`, `elemBreadth`, `subBreadthElem`, `totalBreadth`, `subTotalBreadth`, `HasSuperbreadth`, `HasSubSuperbreadth`, `HasElemSuperbreadth`, `centralizerKerSum` ($M_x$), `unitSubBreadthSet` ($T_A$), `LieSuperalgebra.Equiv` invariance (`equiv_superdim_map`, `equiv_hasSuperbreadth_iff`) |
| [`SmallBreadth.lean`](Papers/arxiv_2209_02507/SmallBreadth.lean) | Section 2: Lemma 2.2, Proposition 2.3, canonical Heisenberg superalgebras $H_e$ and $H_o$, Theorem 2.4, 3D real counterexample `not_thm2_3_over_real`, Theorem 2.5 |
| [`CentralizerReduction.lean`](Papers/arxiv_2209_02507/CentralizerReduction.lean) | Section 3 (first half): Lemma 3.1, Lemma 3.2 + 6D counterexample `not_lem3_2_unrestricted`, Lemma 3.3, Proposition 3.4, Proposition 3.5, Lemma 3.6, Proposition 3.7, Proposition 3.8 |
| [`UnitSubBreadth.lean`](Papers/arxiv_2209_02507/UnitSubBreadth.lean) | Section 3 (unit/full relative breadth): Propositions 3.9–3.10, Lemma 3.15, Proposition 3.16 |
| [`CodimTwoSubBreadth.lean`](Papers/arxiv_2209_02507/CodimTwoSubBreadth.lean) | Section 3 (codimension $\ge 2$ centralizers): Proposition 3.11 (sharp repair), Propositions 3.12–3.14 |
| [`CodimTwoCounterexamples.lean`](Papers/arxiv_2209_02507/CodimTwoCounterexamples.lean) | 6-dimensional free 2-step nilpotent Lie algebra counterexample `not_prr3_10` to literal Proposition 3.11 |
| [`GradedCosets.lean`](Papers/arxiv_2209_02507/GradedCosets.lean) | `LinIndep2`, `LinIndep3`, homogeneous coset basis and bracket decomposition helpers for Section 4 |
| [`PureBreadthClassification.lean`](Papers/arxiv_2209_02507/PureBreadthClassification.lean) | Theorem 4.1 (`b(L) = (2, 0)`) and Theorem 4.2 (`b(L) = (0, 2)`) |
| [`MixedBreadthClassification.lean`](Papers/arxiv_2209_02507/MixedBreadthClassification.lean) | Sharp Theorem 4.3 (`b(L) = (1, 1)`) and impossibility `not_thm4_3_literal_branch_ii` |
| [`Realizations.lean`](Papers/arxiv_2209_02507/Realizations.lean) | Non-vacuity realizations for all branches of Theorems 4.1–4.3, counterexample `not_thm4_3_literal`, and characteristic-2 counterexample `not_thm2_3_char_two` |

## Correspondence with Source Statements (`main.tex`)

| Source item (`main.tex` lines) | Lean declaration(s) in `Papers.arxiv_2209_02507` | Status |
| :--- | :--- | :--- |
| Def. superbreadth (L92–99) | `elemBreadth`, `subBreadthElem`, `totalBreadth`, `subTotalBreadth`, `HasSuperbreadth`, `HasSubSuperbreadth`, `HasElemSuperbreadth` | Faithful |
| Lemma 2.2 (label `l0`, L108–113) | `isAbelianSubalgebra_top_iff_hasSuperbreadth_zero` | Faithful |
| Prop. 2.3 (label `pr1.1`, L114–126) | `hasSuperbreadth_one_zero_iff`, `hasSuperbreadth_zero_one_iff`, `exists_hasSuperbreadth_add_eq_one_iff_superdim_derived_add_eq_one` | Faithful |
| Theorem 2.4 (L135–147) | `heisenbergEvenGrading`, `heisenbergOddGrading`, `exists_add_eq_one_hasSuperbreadth_iff_iso_heisenberg`, `not_thm2_3_over_real`, `not_thm2_3_char_two` | Sharp (`char ≠ 2` + square roots; counterexamples over `ℝ` and `ZMod 2`) |
| Theorem 2.5 (label `th2.6`, L155–175) | `exists_elemBreadth_eq_finrank_quot_center_ge` | Faithful |
| Lemma 3.1 (label `lem3.1`, L259–265) | `centralizerSubmodule_eq_of_hasSuperbreadth_zero_left` | Faithful |
| Lemma 3.2 (label `lem3.2`, L266–277) | `bracket_self_ne_zero_of_mem_odd_sdiff_of_mem_centralizer`, `not_lem3_2_unrestricted` | Sharp repair (`x ∈ C_L(A)` added; 6D counterexample) |
| Lemma 3.3 (label `lem3.3`, L278–289) | `even_eq_center_and_bracket_even_even_eq_zero` | Faithful (`char ≠ 2`) |
| Prop. 3.4 (label `Pr3.4`, L291–326) | `pr3_4` | Faithful (`char ≠ 2`) |
| Prop. 3.5 (label `pr3.3`, L327–333) | `not_hasSuperbreadth_zero_two_of_subSuperbreadth_zero` | Faithful |
| Lemma 3.6 (label `ll`, L334–343) | `exists_hasElemSuperbreadth_one_one` | Faithful |
| Prop. 3.7 (label `pr3.6`, L344–377) | `not_hasSuperbreadth_one_one_of_subSuperbreadth_zero`, `pr3_6` | Vacuous over `char ≠ 2` (inconsistent hypotheses) |
| Prop. 3.8 (label `pro3.8`, L425–488) | `pro3_8_i`, `pro3_8_ii`, `pro3_8_iii` | Faithful |
| Prop. 3.9 (label `pro3.9`, L489–547) | `pro3_9_i`, `pro3_9_ii` | Faithful |
| Prop. 3.10 (label `pro3.99`, L548–558) | `pro3_99_i`, `pro3_99_ii` | Faithful |
| Prop. 3.11 (label `prr3.10`, L565–612) | `prr3_10`, `not_prr3_10` | Sharp repair (6D counterexample) |
| Prop. 3.12 (label `pro3.10`, L613–644) | `pro3_10` | Faithful (`char ≠ 2`) |
| Prop. 3.13 (label `pro.131`, L645–655) | `pro_131` | Faithful (`char ≠ 2`) |
| Prop. 3.14 (label `pr3.14`, L673–684) | `pr3_14` | Faithful (`char ≠ 2`) |
| Lemma 3.15 (label `lem3.15`, L691–700) | `lem3_15` | Faithful |
| Prop. 3.16 (label `pr3.16`, L701–755) | `pr3_16` | Faithful (`char ≠ 2`) |
| Theorem 4.1 (label `M1`, L764–821) | `hasSuperbreadth_two_zero_iff`, `exists_thm4_1_branch_i`–`iii` | Faithful (`char ≠ 2`; all 3 branches realized) |
| Theorem 4.2 (label `M2`, L822–833) | `hasSuperbreadth_zero_two_iff`, `exists_thm4_2` | Faithful (`char ≠ 2`; realized) |
| Theorem 4.3 (label `M3`, L834–880) | `hasSuperbreadth_one_one_iff`, `not_thm4_3_literal_branch_ii`, `not_thm4_3_literal`, `exists_thm4_3_branch_i`–`ii` | Sharp repair (`(2, 1)` replaces `(1, 2)`; both branches realized) |
