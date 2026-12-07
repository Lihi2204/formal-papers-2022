# Integer Representations of Classical Weyl Groups (`arXiv:2211.00427`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hasan Arslan, Alnour Altoum, and Mariam Zaarour, *Integer
Representations of Classical Weyl Groups* (`arXiv:2211.00427`).

## Formalization Notes

The notes below record the mathematical discrepancies identified while formalizing
`main.tex` (`arXiv:2211.00427`, *Integer Representations of
Classical Weyl Groups* by Hasan Arslan, Alnour Altoum, and Mariam Zaarour), together with
compiling Lean counterexamples on genuine `SignedPerm.typeDSubgroup` carriers and the sharp
amended statements proved in the formalization.

---

### 1. Domain of the Bijection Between Integers and $D_n$

- **Source location**: `main.tex` (`arXiv:2211.00427`),
  Section 2, Definition 2.1 (lines 81–87) and Section 3, Theorem 3.3 (lines 247–249: *"There is
  one-to-one correspondence between positive integers and elements of the group of even-signed
  permutations."*).
- **Note**:
  1. For a fixed rank $n \ge 1$, a $D_n$-type expression $(d_{n-1} : \cdots : d_1)_{D_n}$
     with $d_i \in \{0, 1, \dots, 2i + 1\}$ represents all $2^{n-1} n!$ non-negative integers
     in $\{0, 1, \dots, 2^{n-1} n! - 1\}$ (as established in Lemma 2.3 and the subsequent
     remark at lines 101–120), rather than all positive integers or only the positive integers
     in $\{1, \dots, 2^{n-1} n! - 1\}$. In particular, $x = 0 = (0 : \cdots : 0)_{D_n}$ cannot
     be omitted: $\{1, \dots, 2^{n-1} n! - 1\}$ has cardinality $2^{n-1} n! - 1$ whereas
     $|D_n| = 2^{n-1} n!$, and under the Section 3 map $x = 0$ corresponds to the even-signed
     permutation $\alpha_0 = \phi(1; 1; \dots; 1) \in D_n$ (for $n = 2$, $\alpha_0 = [2, 1] \in D_2$).
  2. If one instead varies $n \ge 2$ and represents every positive integer $x \ge 1$ uniquely
     with a nonzero leading digit $d_{n-1} \neq 0$ (Theorem 2.2, lines 95–97), the induced map
     $x \mapsto \alpha_x$ into $\bigsqcup_{n \ge 2} D_n$ is injective but not surjective: for
     each $n \ge 2$, the positive integers in $[D_{n-1}, D_n - 1]$ have cardinality
     $D_n - D_{n-1} = (2n - 1) D_{n-1} < 2n D_{n-1} = |D_n|$, and any $\pi \in D_n$ whose
     inverse digits satisfy $d_{n-1} = 0$ (such as $[2, 1] \in D_2$) lies outside the image.
- **Lean counterexamples** (`Papers/arxiv_2211_00427/Examples.lean`):
  - `Papers.arxiv_2211_00427.no_bijection_pos_lt_typeD`: proves
    `IsEmpty ({x : ℕ // 1 ≤ x ∧ x < 2 ^ (n - 1) * n.factorial} ≃ SignedPerm.typeDSubgroup n)`
    for every $n \ge 1$.
  - `Papers.arxiv_2211_00427.no_bijection_pos_typeD`: proves
    `IsEmpty ({x : ℕ // 1 ≤ x} ≃ SignedPerm.typeDSubgroup n)` for every $n \in \mathbb{N}$.
  - `Papers.arxiv_2211_00427.natToTypeD_zero_finTwo_signedVal`: verifies that
    `0 : Fin (2 ^ (2 - 1) * Nat.factorial 2)` maps to $[2, 1] \in \mathrm{typeDSubgroup}\, 2$.
  - `Papers.arxiv_2211_00427.variableTypeDMap_not_surjective`: proves
    `¬ Function.Surjective variableTypeDMap` using the explicit witness
    `⟨0, ⟨⟨Equiv.swap 0 1, fun _ ↦ false⟩, ...⟩⟩` ($[2, 1] \in D_2$).
- **Sharp amended statement** (`Papers/arxiv_2211_00427/EvenSignedPerm.lean`):
  - `Papers.arxiv_2211_00427.typeDIntEquiv` and
    `Papers.arxiv_2211_00427.natLtEquivTypeD`: for every $n \ge 1$, Section 3's forward and
    inverse constructions define mutually inverse bijections
    `Fin (2 ^ (n - 1) * n.factorial) ≃ SignedPerm.typeDSubgroup n` and
    `{x : ℕ // x < 2 ^ (n - 1) * n.factorial} ≃ SignedPerm.typeDSubgroup n` (with
    `Papers.arxiv_2211_00427.typeDIntEquivZero` covering `Fin 1 ≃ SignedPerm.typeDSubgroup 0`).

---

### 2. Coordinate Sign Assignment in the $D_{12}$ Forward Example

- **Source location**: `main.tex` (`arXiv:2211.00427`),
  Section 3, Example 3.4 (lines 251–253).
- **Note**:
  For $x = 151100130419 = (3 : 15 : 6 : 9 : 8 : 5 : 4 : 5 : 7 : 2 : 3)_{D_{12}}$, the digits are
  $(d_{11}, d_{10}, d_9, d_8, d_7, d_6, d_5, d_4, d_3, d_2, d_1) = (3, 15, 6, 9, 8, 5, 4, 5, 7, 2, 3)$,
  giving subexceedant function $f = 1; 2; 2; 4; 3; 3; 3; 5; 5; 4; 8; 2$, underlying permutation
  $\beta_f = [1, 11, 12, 10, 6, 7, 3, 9, 5, 4, 8, 2]$, and odd-digit count $\tau(x) = 7$.
  Applying the paper's sign formula $s_i = (-1)^{d_{i-1}}$ ($2 \le i \le 12$) and
  $s_1 = (-1)^{\tau(x)}$ yields
  \[
    (s_1, s_2, \dots, s_{12}) = (-1, -1, +1, -1, -1, +1, -1, +1, -1, +1, -1, -1)
  \]
  and therefore
  \[
    \alpha_x = [-1, -11, 12, -10, -6, 7, -3, 9, -5, 4, -8, -2] \in D_{12}.
  \]
  The example text instead prints $[-1, -11, -12, 10, -6, 7, -3, 9, -5, -4, 8, -2]$, which
  interchanges the signs at coordinates $(3, 4)$ and $(10, 11)$ (matching the parities of
  the digits read left-to-right $d_{11}, \dots, d_1$ rather than right-to-left
  $d_1, \dots, d_{11}$) and corresponds under the inverse algorithm to
  $149335082079 = (3 : 14 : 7 : 9 : 8 : 5 : 4 : 5 : 6 : 3 : 3)_{D_{12}}$.
- **Lean verification and counterexample** (`Papers/arxiv_2211_00427/Examples.lean`):
  - `Papers.arxiv_2211_00427.example32_natToTypeD` and
    `Papers.arxiv_2211_00427.example32_truePerm_signedVal`: prove that `natToTypeD` sends
    `151100130419` to $[-1, -11, 12, -10, -6, 7, -3, 9, -5, 4, -8, -2] \in D_{12}$.
  - `Papers.arxiv_2211_00427.example32_ne_paperPerm` and
    `Papers.arxiv_2211_00427.example32_paperPerm_typeDToNat`: prove that the printed
    permutation `example32PaperPerm` differs from `natToTypeD` at `151100130419` and maps
    under `typeDToNat` to `149335082079`.

## Source & Attribution

- **Title**: *Integer Representations of Classical Weyl Groups*
- **Author(s)**: Hasan Arslan, Alnour Altoum, Mariam Zaarour
- **Copyright**: Copyright © 2022 Hasan Arslan, Alnour Altoum, Mariam Zaarour (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.00427 (`arXiv:2211.00427v2`); arXiv math.RT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, algorithms, bijections, worked examples, and formalization notes counterexamples from
`main.tex` (`arXiv:2211.00427`) are proved unconditionally in
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

Two mathematical discrepancies between the literal preprint text and the constructions
established by its algorithms are documented with compiling counterexamples and sharp
amended theorems in `## Formalization Notes`:

1. For each fixed rank $n \ge 1$, the Section 3 construction establishes a bijection between
   the $2^{n-1} n!$ non-negative integers $\{0, 1, \dots, 2^{n-1} n! - 1\}$ and the
   even-signed Weyl group $D_n$ (including $x = 0$, which corresponds to
   $\phi(1; 1; \dots; 1) \in D_n$, and bounded above by $2^{n-1} n! - 1$), rather than a
   bijection with positive integers; moreover, under the variable-length leading-nonzero
   encoding of all positive integers, the induced map into $\bigsqcup_{n \ge 2} D_n$ is
   injective but not surjective.
2. In the $D_{12}$ forward example for $x = 151100130419$, the paper's sign formula
   $s_i = (-1)^{d_{i-1}}$ ($2 \le i \le 12$) yields
   $[-1, -11, 12, -10, -6, 7, -3, 9, -5, 4, -8, -2] \in D_{12}$ rather than
   $[-1, -11, -12, 10, -6, 7, -3, 9, -5, -4, 8, -2]$ (which instead corresponds to
   $149335082079$).

## Module Map

- [`Papers/arxiv_2211_00427.lean`](Papers/arxiv_2211_00427/): top-level umbrella re-exporting all
  modules of the formalization.
- [`NumberSystem.lean`](Papers/arxiv_2211_00427/NumberSystem.lean): Section 2 — $D_n$-type mixed-radix weights
  $D_i = 2^{i-1} i!$, digit bounds $0 \le d_i \le 2i + 1$, interval bounds
  $0 \le x \le D_n - 1$ and $d_{n-1} D_{n-1} \le x < (d_{n-1} + 1) D_{n-1}$, cardinality
  $2^{n-1} n!$, fixed-width and variable-length unique representations, and the iterative
  division algorithm.
- [`EvenSignedPerm.lean`](Papers/arxiv_2211_00427/EvenSignedPerm.lean): Sections 1 & 3 — group isomorphism between
  signed permutations and sign-equivariant bijections on $I_n = \{-n, \dots, -1, 1, \dots, n\}$,
  subexceedant functions associated to $D_n$-type numerals, odd-digit parity signs, inverse
  extraction algorithm, and the explicit bijection
  `Fin (2 ^ (n - 1) * n!) ≃ SignedPerm.typeDSubgroup n` for $n \ge 1$ (plus the $n = 0$ case).
- [`Examples.lean`](Papers/arxiv_2211_00427/Examples.lean): verification of the three worked $D_{12}$ numerical
  examples and compiling counterexamples for the two formalization notes.
- `## Formalization Notes`: detailed account of the two source discrepancies, Lean
  counterexamples, and sharp amended statements.
