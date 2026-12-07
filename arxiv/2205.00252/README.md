# Invariant Subspaces of Powers of Some Unicellular Operators (`arXiv:2205.00252v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex`
of Sneh Lata, Sushant Pokhriyal, and Dinesh Singh, *Invariant subspaces of powers of some
unicellular operators* (`arXiv:2205.00252v1`), where $\mathbb{N} = \{0, 1, 2, \dots\}$ (line 116).

---

### 1. Section 2 Cyclicity Index Bounds (lines 215–216 and 339–340): Minimal Index $k$ in `(ii)`

#### Statement in source
For an $n$-dimensional subspace $\mathcal{M} \subseteq \mathcal{H}$ invariant under $T^{*2}$
(lines 215–216) or $T^{*3}$ (lines 339–340):
- `(i)` $\mathcal{M}$ is non-cyclic if and only if $\mathcal{M} \subseteq M_k$ for some
  $n - 1 \le k \le 2n - 3$ (respectively $n - 1 \le k \le 3n - 4$);
- `(ii)` $\mathcal{M}$ is cyclic if and only if $\mathcal{M} \subseteq M_k$ for some
  $2n - 2 \le k \le 2n - 1$ (respectively $3n - 3 \le k \le 3n - 1$).

#### Discrepancy and counterexample
Item `(i)` holds verbatim under the existential quantifier "for some $k$" (as well as for the
minimal $k$), formalized in `not_isCyclicSubspace_adjoint_sq_iff_exists_le_initialSubspace` and
`not_isCyclicSubspace_adjoint_cube_iff_exists_le_initialSubspace`.

In item `(ii)`, however, because $M_1 \subseteq M_2 \subseteq M_3$, the reverse implication fails
unless $k$ is required to be the **minimal** index with $\mathcal{M} \subseteq M_k$ (i.e.
$\exists x \in \mathcal{M},\, \langle e_k, x \rangle \neq 0$). On Donoghue's shift ($w_m = 2^{-m}$)
with $n = 2$, $\mathcal{M} = M_1 = \mathrm{span}\{e_0, e_1\}$ is 2-dimensional, invariant under
both $(T^\dagger)^2$ and $(T^\dagger)^3$, and satisfies $\mathcal{M} \subseteq M_2$ ($2n - 2 = 2$)
and $\mathcal{M} \subseteq M_3$ ($3n - 3 = 3$), yet is non-cyclic because $(T^\dagger)^2$ and
$(T^\dagger)^3$ vanish identically on $M_1$.

- **Formalized counterexamples**: `counterexample_unguarded_isCyclicSubspace_adjoint_sq` in
  [`FiniteDimSquareJoint.lean`](Papers/arxiv_2205_00252/FiniteDimSquareJoint.lean) and
  `counterexample_unguarded_isCyclicSubspace_adjoint_cube` in
  [`FiniteDimCube.lean`](Papers/arxiv_2205_00252/FiniteDimCube.lean).
- **Amended statements**: `isCyclicSubspace_adjoint_sq_iff_min_index` in
  [`FiniteDimSquareJoint.lean`](Papers/arxiv_2205_00252/FiniteDimSquareJoint.lean), and
  `isCyclicSubspace_adjoint_cube_iff_of_minimal` / `isCyclicSubspace_adjoint_cube_iff` in
  [`FiniteDimCube.lean`](Papers/arxiv_2205_00252/FiniteDimCube.lean).

---

### 2. Theorem 2.7 (lines 343–365): Standalone Conditional Clauses vs. Unconditional Classification

#### Statement in source
Theorem 2.7 (lines 343–365) states three numbered cases for an $n$-dimensional
non-cyclic $(T^*)^3$-invariant subspace $\mathcal{M}$ with least integer $p$ such that
$\mathcal{M} \subseteq M_{n+p}$ and $x \in \mathcal{M}$ with $\langle x, e_{n+p}\rangle \neq 0$:
in Case (1), *"If there exists $y \in \mathcal{M}$ such that $\{T^{*3((n+p-t)/3)} x,
T^{*3((2n-p-6+t)/3)} y\}$ is linearly independent, then $\mathcal{M} = \mathrm{span}\{x, \dots,
T^{*3((n+p-t)/3)} x, y, \dots, T^{*3((2n-p-6+t)/3)} y\}$"* (and analogously in Cases (2)–(3)).

#### Discrepancy and counterexample
Read as an exhaustive disjunction over the three spanning forms (`AdjointCubeThreeFormClassification`),
Theorem 2.7 and Remark 2.8 hold unconditionally: every non-cyclic $n$-dimensional
$(T^\dagger)^3$-invariant subspace indeed admits one of the three listed forms
(`nonCyclic_invt_adjoint_cube_classification_of_isLeast` and
`exists_nonCyclic_invt_adjoint_cube_classification` in
[`FiniteDimCubeClassification.lean`](Papers/arxiv_2205_00252/FiniteDimCubeClassification.lean)).

When read literally as standalone implications for an arbitrary $y \in \mathcal{M}$, however,
Clauses (1), (2) (for $n+p \equiv 0, 2 \pmod{3}$), and (3) omit the nilpotency-order bound
satisfied by $y$ inside the $(T^\dagger)^3$-invariant complement $\mathcal{W}$ constructed in the
proof (line 376). Specifically, in Clause (1) with $n + p = 3j + t$, the vector $y$ must satisfy
$((T^\dagger)^3)^{n-j-1} y = 0$ (and in Clauses (2)–(3), $y$ must realize the maximal nilpotency
order on an invariant complement $\mathcal{W}$). Without $((T^\dagger)^3)^{n-j-1} y = 0$, Clause (1)
fails on Donoghue's shift ($w_n = 2^{-n}$): taking $n = 5$, $p = 1$, $j = 2$, $t = 0$,
$$
\mathcal{M} = \mathrm{span}\{e_0, e_3, e_6, e_1, e_2\}, \quad x = e_6, \quad y = e_6 + e_1,
$$
gives a 5-dimensional non-cyclic $(T^\dagger)^3$-invariant subspace with minimal containing space
$M_6$ where $\{(T^\dagger)^6 x, (T^\dagger)^3 y\}$ is linearly independent (being nonzero multiples
of $e_0$ and $e_3$), yet the Clause (1) spanning set
$\{x, (T^\dagger)^3 x, (T^\dagger)^6 x, y, (T^\dagger)^3 y\}$ has dimension at most $4$ and omits
$e_2 \in \mathcal{M}$.

- **Formalized counterexample**: `counterexample_unguarded_adjoint_cube_clause_one` in
  [`FiniteDimCubeClassification.lean`](Papers/arxiv_2205_00252/FiniteDimCubeClassification.lean).
- **Amended conditional clauses**: `nonCyclic_invt_adjoint_cube_clause_one` in
  [`FiniteDimCube.lean`](Papers/arxiv_2205_00252/FiniteDimCube.lean), and `nonCyclic_invt_adjoint_cube_clause_two`,
  `nonCyclic_invt_adjoint_cube_clause_two_mod_one`, `nonCyclic_invt_adjoint_cube_clause_three` in
  [`FiniteDimCubeClassification.lean`](Papers/arxiv_2205_00252/FiniteDimCubeClassification.lean).
- **Minor typographical notes**: line 357 contains a stray trailing `+` in `$e_{n-2p-3+}$` (meaning
  $e_{n-2p-3}$, matching $r = 0$ in line 353), and line 386 in the proof prints
  $(2n-p-6-t)/3$ instead of $(2n-p-6+t)/3 = n - j - 2$ (as stated correctly on line 346).

---

### 3. Proposition 2.10 (lines 620–622): Missing Nilpotency and Distinctness Hypotheses

#### Statement in source
Proposition 2.10 (lines 620–622) states that for $x, y \in \mathcal{H}$ and
$l, r, s \in \mathbb{N}$, the set union
$\{x, T^{*l} x, \dots, T^{*lr} x\} \cup \{y, T^{*l} y, \dots, T^{*ls} y\}$ is linearly independent
if and only if $\{T^{*lr} x, T^{*ls} y\}$ is linearly independent.

#### Discrepancy and counterexample
The proof (line 624) immediately assumes $T^{*l(r+1)} x = 0$ and $T^{*l(s+1)} y = 0$, which are
omitted from the theorem statement. Without these nilpotency hypotheses, the reverse implication
fails on Donoghue's shift ($w_n = 2^{-n}$) with $l = 2$, $r = 0$, $s = 1$, $y = e_2 + e_1$, and
$x = 2(e_2 + e_1)$: the endpoints $\{x, (T^\dagger)^2 y\} = \{2(e_2 + e_1), w_0 w_1 e_0\}$ are
linearly independent and the two truncated orbits $\{x\}$ and $\{y, (T^\dagger)^2 y\}$ are disjoint,
yet $\{x, y, (T^\dagger)^2 y\}$ is linearly dependent because $x = 2y$. For set unions (as opposed
to indexed families), linear independence of the union also requires distinctness of the $(r+1) +
(s+1)$ orbit elements (e.g., if $l = 0$ or $x = y$, the set union collapses duplicate elements even
when $\{T^{*lr} x, T^{*ls} y\}$ fails to have two linearly independent vectors).

- **Formalized counterexample**: `counterexample_unguarded_two_orbit_donoghue` in
  [`FiniteDimSquareJoint.lean`](Papers/arxiv_2205_00252/FiniteDimSquareJoint.lean).
- **Amended statements**: `linearIndependent_sumElim_pow_iff`,
  `linearIndependent_sumElim_adjoint_pow_iff`, and `linearIndependent_union_adjoint_pow_iff` in
  [`FiniteDimSquareJoint.lean`](Papers/arxiv_2205_00252/FiniteDimSquareJoint.lean).

---

### 4. Theorem 2.11 (lines 667–669): Boundary Case $n = 0$

#### Statement in source
Theorem 2.11 (lines 667–669) states that for a closed subspace
$\mathcal{M} \subseteq \mathcal{H}$ with $\dim \mathcal{M} = n$ jointly invariant under $T^{*2}$
and $T^{*3}$, $\mathcal{M} = \mathrm{span}\{e_0, e_1, \dots, e_{n-2}, \alpha e_{n-1} + \beta e_n\}$
for a nonzero pair $(\alpha, \beta) \in \mathbb{C}^2$.

#### Discrepancy and counterexample
Under $\mathbb{N} = \{0, 1, 2, \dots\}$ (line 116), for $n = 0$ the unique $0$-dimensional
subspace $\mathcal{M} = \{0\}$ is closed and jointly invariant under $(T^\dagger)^2$ and
$(T^\dagger)^3$, whereas $e_{-1}$ is undefined in the $\mathbb{N}$-indexed basis and any nonzero
pair $(\alpha, \beta) \in \mathbb{C}^2$ (whether interpreted on two distinct basis elements or with
the out-of-range $e_{-1}$ term omitted, leaving $\beta e_0$) spans a nonzero subspace when
$\beta \neq 0$. Requiring $1 \le n$ resolves the boundary case and yields a sharp `iff`
characterization.

- **Formalized counterexample**: `counterexample_joint_invt_adjoint_sq_cube_zero_dim` in
  [`FiniteDimSquareJoint.lean`](Papers/arxiv_2205_00252/FiniteDimSquareJoint.lean).
- **Amended statements**: `eq_span_of_joint_invt_adjoint_sq_cube` and
  `joint_invt_adjoint_sq_cube_iff_eq_span` (with explicit hypothesis `hn : 1 ≤ n`) in
  [`FiniteDimSquareJoint.lean`](Papers/arxiv_2205_00252/FiniteDimSquareJoint.lean).

---

### 5. Remark 3.2 (lines 692–694) and Example 3.8 (line 796): Nonzero Orbit Condition and Arithmetic Note

#### Statement in source
Remark 3.2 (lines 692–694) states that for a forward weighted shift $T$ with
positive bounded weights, *"the set $\{x, Tx, T^2 x, \dots\}$ is $\omega$-independent for any
$x \in \mathcal{H}$."*

#### Discrepancy and counterexample
When $x = 0$, the orbit sequence is identically $0$, which is not $\omega$-independent (taking
$\alpha_0 = 1$ and $\alpha_k = 0$ for $k \ge 1$ gives $\sum_{k=0}^\infty \alpha_k T^k 0 = 0$ with
$\alpha_0 \neq 0$; `not_isOmegaIndependent_zero`). Requiring $x \neq 0$ yields an exact necessary
and sufficient condition (`isOmegaIndependent_forwardWeightedShift_orbit_iff` and
`omegaIndependent_forwardWeightedShift_orbit` in [`InfiniteDimLattice.lean`](Papers/arxiv_2205_00252/InfiniteDimLattice.lean)).

Separately, in Example 3.8 (line 796), the concluding inequality prints
$17 + \frac{15}{16} = \frac{272}{16}$ (whereas $17 = \frac{272}{16}$ and
$17 + \frac{15}{16} = \frac{287}{16}$); this affects only the numerical constant while leaving
$\delta < \infty$ valid (`alternatingDyadicWeight_yadavChatterjee_not_nikolskii` and
`isBoundedVariationSeq_alternatingDyadicWeight` in
[`InfiniteDimLattice.lean`](Papers/arxiv_2205_00252/InfiniteDimLattice.lean)).

---

### 6. Theorems 3.9, 3.10, and 3.11 (lines 805–1022): Missing Modular Residue-Projection Invariance

#### Statement in source
Theorems 3.9 (lines 805–811) and 3.10 (lines 941–947) assert
that for weights satisfying the Yadav–Chatterjee condition (3.1) or Nikolskii's condition (3.4),
every proper infinite-dimensional closed $(T^*)^2$-invariant subspace $\mathcal{M}$ is either an
even/odd basis span $\bigvee_{i=0}^\infty \{e_{2i+t}\}$ or
$M_{2n+1+t} \oplus \bigvee_{i=n+1+t}^\infty \{e_{2i+1-t}\}$ ($n \ge 0$, $t \in \{0, 1\}$).
Theorem 3.11 (lines 1012–1019) states the analogous three coordinate-aligned
forms for $(T^*)^3$-invariant subspaces.

#### Discrepancy and counterexample
In Case 5 of the proof of Theorem 3.9 (line 914), the text chooses $K \ge J$ such that
$x_{2K} = \sup_{i \ge 2J+1} |x_i|$; however, the supremum over all $i \ge 2J+1$ may be attained at
an odd index, so $|x_{i+2K+1}/x_{2K}| \le 1$ need not hold when odd coordinates dominate even ones.
In fact, the unguarded statements of Theorems 3.9, 3.10, and 3.11 are false even for Donoghue's
shift ($w_n = 2^{-n}$), which satisfies both (3.1) and (3.4).

For any period $l \ge 2$, let
$$
\mathcal{M}_l := \overline{\mathrm{span}}\{w_{li} e_{li} + e_{li+1} : i \in \mathbb{N}\}.
$$
Since $(T^\dagger)^l e_{li} = (w_{li-1} w_{li-2} \cdots w_{li-l}) e_{l(i-1)}$ and
$(T^\dagger)^l e_{li+1} = (w_{li} w_{li-1} \cdots w_{li-l+1}) e_{l(i-1)+1}$ for $i \ge 1$, and
$l(i-1) = li - l$ implies the telescoping product identity
$$
w_{li}(w_{li-1} w_{li-2} \cdots w_{li-l}) = (w_{li} w_{li-1} \cdots w_{li-l+1})\, w_{l(i-1)}
$$
(where the scalar prefactor $w_{li} w_{li-1} \cdots w_{li-l+1}$ equals $2^{-l^2 i + l(l-1)/2}$ for
$w_n = 2^{-n}$), we have
$$
(T^\dagger)^l (w_{li} e_{li} + e_{li+1}) = (w_{li} w_{li-1} \cdots w_{li-l+1})
  \bigl(w_{l(i-1)} e_{l(i-1)} + e_{l(i-1)+1}\bigr) \in \mathcal{M}_l
$$
for all $i \ge 1$ and $(T^\dagger)^l (w_0 e_0 + e_1) = 0$ (and $\sum_i w_{li}^2 < \infty$ ensures
each generator is normalized/orthogonal across $i$). Thus $\mathcal{M}_2$ and $\mathcal{M}_3$ are
proper, infinite-dimensional, closed subspaces invariant under $(T^\dagger)^2$ and $(T^\dagger)^3$
respectively, yet satisfy $e_k \notin \mathcal{M}_l$ for every $k \in \mathbb{N}$ (as each element
$v \in \mathcal{M}_l$ obeys $\langle e_{li}, v \rangle = w_{li} \langle e_{li+1}, v \rangle$ and
vanishes on all residues $r \ge 2$). Consequently $\mathcal{M}_2$ and $\mathcal{M}_3$ cannot equal
any of the basis-aligned forms listed in Theorems 3.9–3.11.

#### Formalization
Adding invariance of $\mathcal{M}$ under the orthogonal modular coordinate projections
`residueProj e 2 0` (for $(T^\dagger)^2$) and `residueProj e 3 r` ($r < 3$, for $(T^\dagger)^3$)
splits $\mathcal{M}$ into its residue-class components and yields sharp `iff` characterizations.
By contrast, Theorem 3.12 (lines 1026–1028) for subspaces jointly invariant
under $(T^\dagger)^2$ and $(T^\dagger)^3$ holds **unconditionally** without any projection
hypothesis.

- **Formalized counterexamples**: `donoghue_adjoint_sq_counterexample` in
  [`InfiniteDimPowers.lean`](Papers/arxiv_2205_00252/InfiniteDimPowers.lean) and `donoghue_adjoint_cube_counterexample` in
  [`InfiniteDimCubeJoint.lean`](Papers/arxiv_2205_00252/InfiniteDimCubeJoint.lean).
- **Amended statements**: `infDim_invt_adjoint_sq_iff_of_yadavChatterjee` and
  `infDim_invt_adjoint_sq_iff_of_nikolskii` in [`InfiniteDimPowers.lean`](Papers/arxiv_2205_00252/InfiniteDimPowers.lean),
  and `infDim_invt_adjoint_cube_iff` in [`InfiniteDimCubeJoint.lean`](Papers/arxiv_2205_00252/InfiniteDimCubeJoint.lean).
- **Unconditional Theorem 3.12**: `eq_top_of_infDim_joint_invt_adjoint_sq_cube` in
  [`InfiniteDimCubeJoint.lean`](Papers/arxiv_2205_00252/InfiniteDimCubeJoint.lean).

---

### 7. Section 4 (line 1061): Boundary Cases $n = 0$ and $m = 0$ under $\mathbb{N} = \{0, 1, 2, \dots\}$

#### Statement in source
At line 116, the paper fixes $\mathbb{N} = \{0, 1, 2, \dots\}$. At line 1061, it states that for
$m, n \in \mathbb{N}$, the functions $f(z) = z(1+z)^{m-1}$, $g(z) = \sum_{i=1}^n z^i$, and
$h(z) = \sum_{i=1}^n i^m z^i$ all satisfy the hypotheses of Corollary 4.4.

#### Discrepancy and repair
Under $0 \in \mathbb{N}$:
- For $n = 0$, the empty sums $g(z) = \sum_{i=1}^0 z^i = 0$ and $h(z) = \sum_{i=1}^0 i^m z^i = 0$
  have derivative $0$ at $0$ and evaluate to the zero operator $0$, which is not unicellular
  whenever $\dim H \ge 2$ (`not_isUnicellular_zero` and
  `not_isUnicellular_aeval_zero_sum_counterexample`). Requiring $1 \le n$ repairs both polynomial
  families (`isUnicellular_aeval_special_polys`).
- For $m = 0$, $f(z) = z(1+z)^{-1}$ is rational rather than a polynomial, though it remains
  holomorphic on the open unit disk with $f'(0) = 1 \neq 0$, so $f(A)$ is still unicellular via the
  holomorphic functional calculus (`isUnicellular_holomorphicEval_div_one_add`), while requiring
  $1 \le m$ makes $z(1+z)^{m-1}$ a polynomial (`isUnicellular_aeval_special_polys`).

All counterexamples and amended statements for line 1061 are formalized in
[`AnalyticUnicellular.lean`](Papers/arxiv_2205_00252/AnalyticUnicellular.lean).

## Source & Attribution

- **Title**: *Invariant subspaces of powers of some unicellular operators*
- **Author(s)**: Sneh Lata, Sushant Pokhriyal, Dinesh Singh
- **Copyright**: Copyright © 2022 Sneh Lata, Sushant Pokhriyal, Dinesh Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.00252 (`arXiv:2205.00252v1`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes `arXiv:2205.00252v1` (`main.tex`) in Lean 4
with `0` `sorry`s, proved entirely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) and zero additional axioms or megatheorems. All declarations live inside
`namespace Papers.arxiv_2205_00252` across the eight modules in
[`Papers/arxiv_2205_00252/`](Papers/arxiv_2205_00252/).

The formalization covers every numbered definition, lemma, proposition, theorem, corollary, example,
and remark of `arXiv:2205.00252v1`, proving all invoked external pillars—the Cyclic Nilpotent
Theorem (Theorem 2.2), Fang's finite-dimensional nilpotency reduction on unicellular shifts, Bari's
Theorem on quadratically close $\omega$-independent sequences, Yadav–Chatterjee's Theorem (Theorem
3.5) and Nikolskii's unicellularity theorem, and Radjavi–Rosenthal Theorem 2.14 (Theorem
4.3)—directly under standard Lean axioms. For the unnumbered closing commentary citing
Gohberg–Krein on the Volterra operator $V$ (`main.tex` lines 1063–1068), we formalize
quasinilpotency of `MeasureTheory.volterraL2CLM ℂ`, $\sigma(V) = \{0\}$, and $(z^n)'(0) = 0$ for
$n \ge 2$ (`isQuasinilpotent_volterra_and_deriv_pow_zero`), while Gohberg–Krein's external
unicellularity theorem for $V$ and $V^n$ is outside the proved scope.

Complex separable Hilbert spaces are modeled via `HilbertBasis ℕ ℂ H`, bounded operators via
`H →L[ℂ] H` and `ContinuousLinearMap.adjoint` (`†`), invariant subspace lattices via
`SubspaceLattice.latOp` and `SubspaceLattice.IsNest`, Riesz bases via
`InnerProductSpace.IsRieszBasis`, quasinilpotent operators via `IsQuasinilpotent`, the classical
Volterra operator via `MeasureTheory.volterraL2CLM`, and the holomorphic functional calculus via
`TauCeti.holomorphicCalculusOn` and `TauCeti.filledHull`. Where the preprint omits hypotheses or
has boundary-case slips (Section 2 cyclicity `(ii)`, Theorem 2.7 standalone clauses, Proposition
2.10, Theorem 2.11 at $n = 0$, Remark 3.2 at $x = 0$, Theorems 3.9–3.11, and Section 4 line 1061 at
$n = 0$ / $m = 0$), we prove both the sharp amended statements and explicit compiling
counterexamples; see `## Formalization Notes`.

## Module Map

| Module | Paper Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`WeightedShift.lean`](Papers/arxiv_2205_00252/WeightedShift.lean) | Sec. 1–2: standing defs, nilpotence reduction, diagonal scaling $X$, Lem. 2.1, Thm. 2.2, Cor. 2.3 | `IsUnicellular`, `forwardWeightedShift`, `initialSubspace`, `tailSubspace`, `weightScalingCLE`, `linearIndependent_pow_of_pow_pred_ne_zero`, `exists_directSum_cyclic_of_isNilpotent`, `exists_directSum_cyclic_invt_adjoint_pow` |
| [`FiniteDimSquareJoint.lean`](Papers/arxiv_2205_00252/FiniteDimSquareJoint.lean) | Sec. 2: $(T^\dagger)^2$ cyclicity bounds + `(ii)` counterexample, Lem. 2.4, Thm. 2.5, Rem. 2.6, cyclic non-basis remark, Prop. 2.10 + counterexample, Thm. 2.11 + $n = 0$ counterexample | `not_isCyclicSubspace_adjoint_sq_iff_exists_le_initialSubspace`, `isCyclicSubspace_adjoint_sq_iff_min_index`, `counterexample_unguarded_isCyclicSubspace_adjoint_sq`, `basis_zero_one_mem_of_not_isCyclicSubspace_adjoint_sq`, `not_isCyclicSubspace_adjoint_sq_iff_eq_span`, `linearIndependent_union_adjoint_pow_iff`, `counterexample_unguarded_two_orbit_donoghue`, `joint_invt_adjoint_sq_cube_iff_eq_span`, `counterexample_joint_invt_adjoint_sq_cube_zero_dim` |
| [`FiniteDimCube.lean`](Papers/arxiv_2205_00252/FiniteDimCube.lean) | Sec. 2: $(T^\dagger)^3$ cyclicity bounds + `(ii)` counterexample, equivariant nilpotent complement, modular basis extraction, Thm. 2.7 Clause 1 | `not_isCyclicSubspace_adjoint_cube_iff_exists_le_initialSubspace`, `isCyclicSubspace_adjoint_cube_iff`, `counterexample_unguarded_isCyclicSubspace_adjoint_cube`, `exists_invt_compl_of_pow_succ_eq_zero`, `exists_cyclic_third_summand`, `nonCyclic_invt_adjoint_cube_clause_one` |
| [`FiniteDimCubeClassification.lean`](Papers/arxiv_2205_00252/FiniteDimCubeClassification.lean) | Sec. 2: Thm. 2.7 Clauses 2–3, unconditional three-form classification (Thm. 2.7 & Rem. 2.8), Donoghue counterexample | `nonCyclic_invt_adjoint_cube_clause_two`, `nonCyclic_invt_adjoint_cube_clause_two_mod_one`, `nonCyclic_invt_adjoint_cube_clause_three`, `AdjointCubeThreeFormClassification`, `exists_nonCyclic_invt_adjoint_cube_classification`, `counterexample_unguarded_adjoint_cube_clause_one` |
| [`InfiniteDimLattice.lean`](Papers/arxiv_2205_00252/InfiniteDimLattice.lean) | Sec. 3: $\omega$-independence, Rem. 3.2 (`↔ x ≠ 0`), quadratic closeness, bounded variation, Bari's Thm, Thms. 3.5–3.6, Nikolskii's Thm, Exs. 3.7–3.8 | `IsOmegaIndependent`, `isOmegaIndependent_forwardWeightedShift_orbit_iff`, `isRieszBasis_of_areQuadraticallyClose_of_isOmegaIndependent`, `IsYadavChatterjeeWeight`, `IsNikolskiiWeight`, `latOp_forwardWeightedShift_of_yadavChatterjee`, `latOp_forwardWeightedShift_of_nikolskii`, `isUnicellular_donoghueWeight`, `harmonicShiftWeight_nikolskii_not_yadavChatterjee`, `isBoundedVariationSeq_alternatingDyadicWeight`, `alternatingDyadicWeight_yadavChatterjee_not_nikolskii` |
| [`InfiniteDimPowers.lean`](Papers/arxiv_2205_00252/InfiniteDimPowers.lean) | Sec. 3: `closedBasisSpan`, `residueProj`, Baire category support extraction, repaired Thms. 3.9–3.10 + Donoghue counterexample | `closedBasisSpan`, `residueProj`, `closedBasisSpan_residue_le_of_invt_adjoint_pow`, `exists_infinite_support_of_not_finiteDimensional`, `infDim_invt_adjoint_sq_iff_of_yadavChatterjee`, `infDim_invt_adjoint_sq_iff_of_nikolskii`, `donoghue_adjoint_sq_counterexample` |
| [`InfiniteDimCubeJoint.lean`](Papers/arxiv_2205_00252/InfiniteDimCubeJoint.lean) | Sec. 3: repaired Thm. 3.11 + Donoghue counterexample, unconditional Thm. 3.12 | `infDim_invt_adjoint_cube_iff`, `donoghue_adjoint_cube_counterexample`, `eq_top_of_infDim_joint_invt_adjoint_sq_cube` |
| [`AnalyticUnicellular.lean`](Papers/arxiv_2205_00252/AnalyticUnicellular.lean) | Sec. 4: full spectrum, holomorphic calculus, Thm. 4.3, Cor. 4.4, polynomial/rational families, shift-power & Volterra properties, joint shift witnesses | `fullSpectrum`, `holomorphicEval`, `latOp_holomorphicEval_eq`, `isUnicellular_holomorphicEval_of_isQuasinilpotent`, `isUnicellular_aeval_special_polys`, `isUnicellular_holomorphicEval_div_one_add`, `isQuasinilpotent_volterra_and_deriv_pow_zero`, `not_isUnicellular_forwardWeightedShift_pow`, `isUnicellular_special_polys_geomWeight`, `isUnicellular_holomorphicEval_donoghueWeight` |

## Verification

Build and check all modules under standard Lean axioms:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2205_00252
lake exe axioms --root Papers
```
