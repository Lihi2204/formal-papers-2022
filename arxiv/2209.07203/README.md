# Biunit Pairs in Semiheaps and Associated Semigroups (`arXiv:2209.07203v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of B. Rybołowicz and C. Zapata-Carratalá, *Biunit pairs in semiheaps and
associated semigroups*, `arXiv:2209.07203v1` (2022-09-15). Every theorem, proposition, lemma,
corollary, definition, and concrete example from the compiled preprint is formalized without `sorry`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with reusable
foundations in `PaperLib.CategoryTheory.Dagger` and `PaperLib.Algebra.Semiheap` and explicit
counterexamples/repairs documented in [Formalization Notes](#formalization-notes).

## Formalization Notes

All citations below refer to the compiled source in
`Biunitpairs_arxiv.tex` (`arXiv:2209.07203v1`, 2022-09-15).
Commented-out draft text in the TeX source (such as the commented remark after Lemma 3.5) is
excluded, though the preservation of biunit pairs under surjective morphisms is proved later inside
the final proposition (`Biunitpairs_arxiv.tex`, lines 1157–1160) and formalized as
`Papers.arxiv_2209_07203.IsBiunitPair.map_of_surjective`.

### 1. Constant-Semigroup Switches (Example 2.16, lines 742–744)

- **Compiled source claim**: For a semigroup $(S, \cdot)$ with constant binary operation
  $a \cdot b = c$, the paper states that every function $f : S \to S$ is a switch and that
  $(S, [-,-,-]^f)$ is a semiheap.
- **Note**: For any map $f : S \to S$, the derived ternary bracket $[a,b,d]^f = a \cdot f(b)
  \cdot d$ constantly evaluates to $c$ and therefore always forms a semiheap. However, the switch
  identity $f(a \cdot f(b) \cdot d) = f(d) \cdot b \cdot f(a)$ simplifies to $f(c) = c$, which
  fails whenever $f(c) \ne c$.
- **Lean witness**: `Papers.arxiv_2209_07203.erratum_exm_strong_counterexample`
  (`Papers/arxiv-2209.07203/Switches.lean`) exhibits `constSemigroup (Fin 2) 0` and
  `f := fun _ ↦ (1 : Fin 2)`: neither left nor right multiplication is injective for any element,
  `(Fin 2, [-,-,-]^f)` extends to a `Semiheap` (`Papers.arxiv_2209_07203.constSwitchSemiheap`),
  and `f` is not a switch (`f 0 = 1 ≠ 0`).
- **Sharp amended statement**: `Papers.arxiv_2209_07203.constSemigroup_isSwitch_iff` (`f` is a
  switch for `constSemigroup S c` if and only if `f c = c`) and
  `Papers.arxiv_2209_07203.const_switchTernar_semiheap` (`[-,-,-]^f` extends to a `Semiheap` for
  every `f : S → S`).

### 2. Cubic-Matrix Fish Bracket Over Noncommutative Semirings (Example 3.3, lines 881–886)

- **Compiled source claim**: Over a general semiring $R$, the $3$-index cubic-matrix ternary
  bracket $[a,b,c]_{ijk} := \sum_{p,q,r=1}^N a_{ijp} b_{qrp} c_{qrk}$ on $N \times N \times N$
  arrays is claimed to define a semiheap.
- **Note**: Left skew-associativity $[[a,b,c], d, e] = [a, [d,c,b], e]$ reverses the order
  of the scalar factors $b_{qrp}$, $c_{qrp_2}$, and $d_{q_2 r_2 p_2}$ in the middle term relative to
  $d_{q_2 r_2 p_2} c_{qrp_2} b_{qrp}$. When $R$ is noncommutative, left skew-associativity fails
  even for $N = 1$.
- **Lean witness**: `Papers.arxiv_2209_07203.CubicMatrix.erratum_fishTernar_not_semiheap`
  (`Papers/arxiv-2209.07203/BiunitPairs.lean`) constructs an explicit counterexample at `N = 1` over
  the noncommutative ring `Matrix (Fin 2) (Fin 2) ℤ`.
- **Sharp amended statement**: `Papers.arxiv_2209_07203.CubicMatrix.fishSemiheap`
  (`Papers/arxiv-2209.07203/BiunitPairs.lean`) establishes the `Semiheap` structure over any
  commutative semiring `[CommSemiring R]`, together with
  `Papers.arxiv_2209_07203.CubicMatrix.isRightBiunitPair_eyeI_iota`,
  `Papers.arxiv_2209_07203.CubicMatrix.isRightBiunitPair_iota_eyeI`, and
  `Papers.arxiv_2209_07203.CubicMatrix.not_isLeftBiunitPair_eyeI_iota` (confirming for `2 ≤ N`
  and `[Nontrivial R]` that `(eyeI, iota)` is strictly a right biunit pair).

### 3. Shift-Composition Order in Corollary 3.9 (line 983)

- **Compiled source step**: In proving that the left shifts $\lambda_{aa}$ and $\lambda_{bb}$ lie
  in the middle-shift subgroup $U$, line 983 displays
  $\mu_{aa} \circ \mu_{ab} = \mu_{ba} \circ \mu_{aa} = \lambda_{aa}$ and
  $\mu_{bb} \circ \mu_{ba} = \mu_{ab} \circ \mu_{bb} = \lambda_{bb}$, repeating the factor order
  from the $\rho$ equations on line 982.
- **Note**: The left-shift identities reverse the composition order:
  $\lambda_{aa} = \mu_{ab} \circ \mu_{aa} = \mu_{aa} \circ \mu_{ba}$ and
  $\lambda_{bb} = \mu_{ba} \circ \mu_{bb} = \mu_{bb} \circ \mu_{ab}$, whereas
  $\mu_{aa} \circ \mu_{ab} \ne \lambda_{aa}$ in general.
- **Lean witness**: `Papers.arxiv_2209_07203.exists_middleShift_comp_ne_leftShift`
  (`Papers/arxiv-2209.07203/BiunitPairShifts.lean`) uses `Equiv.Perm (Fin 3)` equipped with the
  bijective switch `x ↦ Equiv.swap 0 1 * x⁻¹` and biunit pair `(Equiv.swap 0 1, 1)` to show
  `Ternar.middleShift a a ∘ Ternar.middleShift a b ≠ Ternar.leftShift a a`.
- **Amended equations**:
  `Papers.arxiv_2209_07203.IsBiunitPair.leftShiftEquivSelfLeft_eq_mul_left`,
  `Papers.arxiv_2209_07203.IsBiunitPair.leftShiftEquivSelfLeft_eq_mul_right`,
  `Papers.arxiv_2209_07203.IsBiunitPair.leftShiftEquivSelfRight_eq_mul_left`, and
  `Papers.arxiv_2209_07203.IsBiunitPair.leftShiftEquivSelfRight_eq_mul_right`
  (`Papers/arxiv-2209.07203/BiunitPairShifts.lean`) verify the corrected factorizations, and the
  warp-equivalence statements of Corollary 3.9 hold unchanged.

### 4. Subsemiheap Closure of One-Sided Biunit Pairs (Lemma 3.11, lines 1018–1029)

- **Compiled source claim**: The set of all left biunit pairs (and, by symmetry, the set of all right
  biunit pairs) is claimed to form a subsemiheap of $S \times S$ under the coordinatewise bracket.
- **Note**: Line 1025 reassociates $[[a,c,e],[b,d,g],x]$ via $[a,[d,c,b],x]$ rather than
  $[a,[b,d,c],x]$; reducing $[b,d,c] = b$ requires $(c, d)$ to be a right biunit pair (or a
  two-sided biunit pair), not merely a left biunit pair. Neither left biunit pairs alone nor right
  biunit pairs alone need be closed under the coordinatewise ternary bracket.
- **Lean witnesses**: `Papers.arxiv_2209_07203.erratum_leftBiunitPairs_not_closed` and
  `Papers.arxiv_2209_07203.erratum_rightBiunitPairs_not_closed`
  (`Papers/arxiv-2209.07203/BiunitPairShifts.lean`) exhibit explicit triples of left (resp. right)
  biunit pairs in `SetRel.semiheap ℕ ℕ` (built from the successor relation `natSuccRel` and its
  self-composition) whose coordinatewise ternary bracket fails to remain a left (resp. right)
  biunit pair.
- **Sharp amended statements**:
  - `Papers.arxiv_2209_07203.IsLeftBiunitPair.br`: left biunit pairs `(a, b)` and `(e, g)` compose
    to a left biunit pair `([a, c, e], [b, d, g])` whenever `(c, d)` is a right biunit pair.
  - `Papers.arxiv_2209_07203.IsRightBiunitPair.br`: right biunit pairs `(a, b)` and `(e, g)`
    compose to a right biunit pair `([a, c, e], [b, d, g])` whenever `(c, d)` is a left biunit pair.
  - `Papers.arxiv_2209_07203.IsBiunitPair.br`,
    `Papers.arxiv_2209_07203.biunitPairSubsemiheap`, and
    `Papers.arxiv_2209_07203.biunitPairElementsSubsemiheap`: two-sided biunit pairs form a
    subsemiheap of `S × S`, and elements appearing in biunit pairs form a subsemiheap of `S`.

### 5. Basepoint-Change Proof Notes (Lemma 3.7 and Proposition 3.15, lines 950–955 and lines 1058–1072)

- **Compiled source locations**:
  - Lemma 3.7 (lines 950–955) is an unproved duplicate of Proposition 3.15 (lines 1050–1075),
    reading "monoid" in place of "semiheap" (`Let $S$ be a monoid with two different biunit pairs...`).
  - Line 1061 in the proof of Proposition 3.15 (lines 1050–1075) writes
    $\lambda_{da}(x) \mathbin{\cdot_c} \lambda_{da}(y) = [[d,a,x],c,[d,a,y]] = [d,a,[x,c,y]] =
    \lambda_{da}(x \mathbin{\cdot_c} y)$ in place of $[d,a,[x,a,y]] = \lambda_{da}(x \mathbin{\cdot_a} y)$.
  - Line 1070 in the same proof writes $[d,x,b] = [d,x,[d,c,b]] = \mu_{dd} \circ \lambda_{cb}$,
    whereas $\mu_{dd}(\lambda_{cb}(x)) = [d,[c,b,x],d] = [d,x,[b,c,d]]$.
- **Lean witness**: `Papers.arxiv_2209_07203.erratum_retract_middle_swap_ne`
  (`Papers/arxiv-2209.07203/Correspondence.lean`) exhibits `a, b, c, d, x, y : ℤ` in
  `Int.addSemiheap` with `IsBiunitPair a b` and `IsBiunitPair c d` for which
  `Ternar.leftShift d a (Ternar.br x c y) ≠ Ternar.leftShift d a (Ternar.br x a y)`.
- **Amended proofs**: `Papers.arxiv_2209_07203.IsBiunitPair.retractMonoidEquiv` and
  `Papers.arxiv_2209_07203.IsBiunitPair.leftShift_comp_middleShiftSelfRight`
  (`Papers/arxiv-2209.07203/Correspondence.lean`) establish the full Proposition statement cleanly
  (holding for any two biunit pairs `(a, b)` and `(c, d)`, without requiring `(a, b) ≠ (c, d)`).

## Source & Attribution

- **Title**: *Biunit pairs in semiheaps and associated semigroups*
- **Authors**: Bernard Rybołowicz, Carlos Zapata-Carratalá
- **Retained Copyright**: Copyright © 2022 Bernard Rybołowicz and Carlos Zapata-Carratalá
  (retained by the authors under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2209.07203](https://arxiv.org/abs/2209.07203)
  (`arXiv:2209.07203v1`, 2022-09-15; no DOI assigned)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal text:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is provided under `CC BY 4.0` without warranties of
  any kind (see Section 5 of
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode));
  the Lean 4 formalization is likewise provided as-is without warranty under the repository's
  `Apache-2.0` license.
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv-2209.07203.lean`,
  `Papers/arxiv-2209.07203/*.lean`, `README.md`, and the companion library modules in
  `PaperLib/CategoryTheory/Dagger` and `PaperLib/Algebra/Semiheap`) is an AI-generated
  adapted work translating the mathematical definitions, examples, statements, and proofs of
  `arXiv:2209.07203v1` into Lean 4, with repaired statements and counterexamples recorded in
  [Formalization Notes](#formalization-notes).
- **Non-Endorsement Notice**: No endorsement by, or affiliation with, the original authors or
  copyright holders is implied.

## Scope

Complete formalization of all compiled sections of `arXiv:2209.07203v1`
(`Biunitpairs_arxiv.tex`), with every paper declaration isolated
strictly inside `namespace Papers.arxiv_2209_07203`:

- Introduction & Section 1: ternars, curried operations and shifts,
  semiheaps, reversal, abelian semiheaps, binary relations and dagger-category hom-sets,
  non-isomorphic retract semigroups, Hickey's variant semigroup, biunits, Wagner's bijection
  between pointed-biunit semiheaps and involuted monoids, Wagner's embedding theorem into
  involuted monoids, and heaps/groups specialization.
- Section 2: twists, warps, shift warps, injective middle-shift
  equivalence, abelian middle-shift warps, commuting composition and matrix counterexample,
  inverses of bijective warps, warp equivalence, switches, switch semigroups and monoids,
  cancellative characterization, constant-semigroup repair, monoid unit/bijectivity properties
  of switches with $1$ in their image, and concrete switch witnesses.
- Section 3: left, right, and two-sided biunit pairs; odd-integer and
  cubic-matrix examples; uniqueness, symmetry, and biunit interaction; warp invariance and
  non-equivalence of `H(ℤ)` and `H(ℤ₀)`; the middle-shift permutation subgroup `U` and shift
  warp equivalences; anti-automorphisms/anti-isomorphisms on retract semigroups; subsemiheaps of
  two-sided biunit pairs and one-sided counterexamples; the switch monoid `(S, ⬝_a, b, μ_{bb})`;
  basepoint-change isomorphisms across distinct biunit pairs; the main theorem (Theorem 3.16,
  `Papers.arxiv_2209_07203.main_theorem`) and bijection
  `Papers.arxiv_2209_07203.biunitPairEquivSwitchMonoid` (Corollary 3.17); and diheaps
  with their involutive mate automorphism, warp equivalence to heaps (Proposition 3.20), and
  non-isomorphism with heaps.

## Module Architecture

| Module | Content & Source Correspondence |
|:--- |:--- |
| `PaperLib.CategoryTheory.Dagger` (`Basic`) | Dagger categories, calculus, isometries/unitaries, `RelCat`, groupoids, products |
| `PaperLib.Algebra.Semiheap` (`Defs`, `Basic`, `Embedding`) | Ternars, semiheaps, subsemiheaps, biunits, heaps, retract semigroups, `ofStarMul`, `ofGroup`, `ofAddCommGroupSum`, `SetRel.semiheap`, `DaggerCategory.homSemiheap`, Wagner's bijection and embedding theorem |
| `Papers.arxiv_2209_07203.Preliminaries` | Section 1 recalls of Wagner's theorems, Hickey's `semigroupVariant`, `relCatHomSemiheapEquivSetRel`, non-isomorphic retracts in `SetRel (Fin 2) (Fin 2)`, heap-group specialization of Wagner's correspondence (Section 1) |
| `Papers.arxiv_2209_07203.TwistsWarps` | Twists, warps, shift warps, injective middle-shift equivalence, abelian middle-shift warps, warp composition and `Matrix (Fin 2) (Fin 2) ℤ` counterexample, warp equivalence and `H(ℤ) ~ Add(ℤ)` (Section 2) |
| `Papers.arxiv_2209_07203.Switches` | Switches, induced semiheaps, cancellative characterization, constant-semigroup repair, abelian switch/warp equivalence, monoid switch unit/power/bijectivity properties, concrete switches (Section 2) |
| `Papers.arxiv_2209_07203.BiunitPairs` | Biunit pairs, odd integers, cubic matrices over commutative semirings (and noncommutative failure), symmetry/uniqueness, warp invariance and `H(ℤ) ≁ H(ℤ₀)` (Section 3) |
| `Papers.arxiv_2209_07203.BiunitPairShifts` | Shift subgroup `U`, shift warp equivalences and `Equiv.Perm (Fin 3)` witness, anti-morphisms on retract semigroups, subsemiheaps of biunit pairs and `SetRel` one-sided counterexamples (Section 3) |
| `Papers.arxiv_2209_07203.Correspondence` | Switch monoid `IsBiunitPair.retractMonoid` and unit `IsBiunitPair.unitLeft`, basepoint-change `IsBiunitPair.retractMonoidEquiv` and switch intertwining, Main Theorem `main_theorem` (Theorem 3.16), bijection `biunitPairEquivSwitchMonoid` (Corollary 3.17), compatibility with Wagner's bijection, `ℤ` and `Equiv.Perm (Fin 3)` evaluations (Section 3) |
| `Papers.arxiv_2209_07203.Diheaps` | `Diheap` class (with scoped instances), abelian group diheaps, odd-integer and non-abelian `ℤ × (ℤ × Bool)` diheaps, involutive `Diheap.mate` automorphism and warp equivalence to `Diheap.twistedHeap`, non-isomorphism of non-heap diheaps with heaps (Section 3) |
| `Papers.arxiv_2209_07203` | Top-level paper umbrella re-exporting all seven paper modules |

## Building

From the repository root:

```bash
lake build
lake exe runLinter --no-build
```
