# The Infinite Dihedral Group (`arXiv:2206.08665v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *The infinite dihedral group* by Jānis Buls (`arXiv:2206.08665v1`).

## Formalization Notes

All mathematical results in Jānis Buls, *The infinite dihedral group* (`arXiv:2206.08665v1`,
`Diedrala_21.tex`) hold and are formalized in Lean 4 with standard
axioms, subject to two localized clarifications documented below along with machine-checked
counterexamples to the literal unadjusted expressions.

### 1. Quantifier Scope in Lemma 2.4 (, `Diedrala_21.tex`, line 183, `arXiv:2206.08665v1`)

- **Source text**: For $s \in \mathfrak{S}(\mathbb{Z})$ and
  $D_\infty = \{s \in \mathfrak{S}(\mathbb{Z}) \mid |s(i) - s(j)| = |i - j|\}$, Lemma 2.4 states:
  $$s \in D_\infty \Leftrightarrow \exists n\,\forall i\;[s(i) = i + n \vee s(i) = -i + n].$$
- **Note**: Placing $\forall i$ outside the disjunction allows different integers $i$ to
  choose different branches ($i + n$ versus $-i + n$) for the same $n$, whereas both the $(\Leftarrow)$
  and $(\Rightarrow)$ arguments in the proof on lines 186–188 and 206–207 treat the sign uniformly
  across all $i \in \mathbb{Z}$ (`"In the first case, there exists n such that ∀ i s(i) = i + n. In
  the second case, there exists n such that ∀ i s(i) = -i + n. Note n = s(0)."`). Under the literal
  pointwise scope, the transposition $s = (1\;\;-1) \in \mathfrak{S}(\mathbb{Z})$ satisfies
  $\forall i \in \mathbb{Z},\; s(i) = i + 0 \vee s(i) = -i + 0$ (witnessed by $n = 0$), yet
  $|s(2) - s(1)| = |2 - (-1)| = 3 \ne 1 = |2 - 1|$, so $s \notin D_\infty$.
- **Lean counterexample**:
  `Papers.arxiv_2206_08665.swap_one_neg_one_forall_eq_add_or_neg_add_and_not_mem` and
  `Papers.arxiv_2206_08665.exists_perm_forall_eq_add_or_neg_add_not_mem_infiniteDihedralSubgroup`
  in `Papers/arxiv_2206_08665/InfiniteDihedral.lean` verify on `Equiv.Perm ℤ` that
  `Equiv.swap (1 : ℤ) (-1 : ℤ)` satisfies `∃ n : ℤ, ∀ i : ℤ, s i = i + n ∨ s i = -i + n` while not
  belonging to `infiniteDihedralSubgroup`.
- **Formalized statement**: Distributing $\forall i$ into each disjunct yields the exact equivalence
  $$s \in D_\infty \iff \exists n \in \mathbb{Z},\; (\forall i \in \mathbb{Z},\; s(i) = i + n) \vee
    (\forall i \in \mathbb{Z},\; s(i) = -i + n),$$
  proved in `Papers.arxiv_2206_08665.mem_infiniteDihedralSubgroup_iff`.

### 2. Appended Letter in Case b) of the Proof of Lemma 3.2 (`Diedrala_21.tex`, line 534, `arXiv:2206.08665v1`)

- **Source text**: In case b) of the inductive step of Lemma 3.2 (`Diedrala_21.tex`, lines 520–536),
  where $|v'| = 2k$ is even and $v' 0 y' \overline{pq} = v 1 y$, line 534 deduces $pq \circ v' = pq$
  and then writes:
  $$\text{This demonstrates that } pq \circ v'1 = qp\text{.''}$$
- **Note**: In the reduced machine of $V'_{26}$, state $pq$ transitions on input `1` to the
  absorbing identity state $\mathbb{I}$ rather than $qp$ ($pq \circ 1 = \mathbb{I}$), whereas on
  input `0` — which is the letter following $v'$ in $v' 0 y'$ on lines 529–532 — state $pq$
  transitions to $qp$ ($pq \circ 0 = qp$). Thus `v'1` on line 534 is a copy-paste typo from case a)
  (line 517) for `v'0`; the statement of Lemma 3.2 itself is unaffected.
- **Lean counterexample**: `Papers.arxiv_2206_08665.even_nil_and_stepWord_pq_one_ne_qp` in
  `Papers/arxiv_2206_08665/MachineDihedral.lean` verifies at $v' = []$ ($|v'| = 0$,
  $pq \circ v' = pq$) that `v26ReducedMachine.stepWord .pq ([] ++ [1]) ≠ .qp` (in fact it equals
  `.idState`).
- **Amended step & theorem**: `Papers.arxiv_2206_08665.stepWord_pq_concat_zero_eq_qp_of_eq_pq`
  establishes $pq \circ (v' 0) = qp$ whenever $pq \circ v' = pq$, and Lemma 3.2 is proved in full in
  `Papers.arxiv_2206_08665.exists_iterPQ_apply_eq_flipBit` and
  `Papers.arxiv_2206_08665.exists_pow_v26GenPQ_apply_eq_flipBit`.

## Source & Attribution

- **Title**: *The infinite dihedral group*
- **Author(s)**: Jānis Buls (Department of Mathematics, University of Latvia)
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (`SOURCE_LICENSE.txt`).
- **Source**: https://arxiv.org/abs/2206.08665 (formalized version: `arXiv:2206.08665v1`, submitted 2022-06-17); arXiv math.GR (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint `arXiv:2206.08665v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All three sections of `arXiv:2206.08665v1` (`Diedrala_21.tex`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no unproved hypotheses:

1. **Mealy machines, infinite words, and machine groups (Section 1)**:
   Finite nonempty Mealy machines $\mathcal{M} = \langle Q, A, \circ, * \rangle$, transition arrows $q_1 \xrightarrow{a/b} q_2$, invertibility and arrow-switched inverse machines $\mathcal{M}^{-1}$, word-level extensions on $A^*$, the space $A^\infty = A^* \cup A^\omega$ (`WordInf A`) equipped with its prefix ultrametric (`MetricSpace` and `IsUltrametricDist`), convergence $q * x = \lim_{n \to \infty} q * x[0, n]$ (`MealyMachine.tendsto_finite_evalWord_omegaPrefixInc`), postfix machine semigroups $\langle \mathcal{M} \rangle_+$ and machine groups $\Gamma(\mathcal{M})$, and group isomorphisms with rooted-tree automaton groups (`TreeAut.MealyAutomaton.automatonGroup`).
2. **Algebraic structure and recognition of $D_\infty$ (Section 2)**:
   Definition of $D_\infty = \{s \in \mathfrak{S}(\mathbb{Z}) \mid |s(i) - s(j)| = |i - j|\}$ as a subgroup of `Equiv.Perm ℤ` (`InfiniteDihedral`), classification into integer translations $i \mapsto i + n$ and reflections $i \mapsto -i + n$, non-commutativity, twisting action $\varphi : \mathbb{Z}_2 \to \mathrm{Aut}(\mathbb{Z})$, internal and external semidirect products, group isomorphisms $\mathbb{Z} \rtimes \mathbb{Z}_2 \cong D_\infty \cong \mathrm{DihedralGroup}\,0$, generation of $\mathbb{Z} \rtimes \mathbb{Z}_2$ by $x = (-1, 1)$ and $a = (1, 0)$, and recognition of infinite groups $\langle x, a \rangle$ ($x^2 = e$, $xax = a^{-1}$) and $\langle \alpha, \beta \rangle$ ($\alpha^2 = \beta^2 = e$).
3. **Realization of $D_\infty$ as the machine group $\Gamma(V_{26})$ (Section 3)**:
   The three PiCTeX figure files (`aut94.pic`, `aut95.pic`, `aut96.pic`) referenced by `\input` in Section 3 are omitted from the `arXiv:2206.08665v1` source bundle; however, the explicit transition and prefix identities in Section 3 uniquely determine the $3$-state reduced machine (`v26ReducedMachine`) and restrict $2$-state binary realizations on $\{p, q\}$ with $\bar{p}^2 = \bar{q}^2 = \mathbb{I}$ to an isomorphic pair (`v26Machine` and `v26MachineDual`, classified in `isV26Realization_iff`). We prove the prefix-flip property of $(\overline{pq})^s$ (Lemma 3.2), the tail-absorption law $u00 \circ pq = \mathbb{I}$, orbit infiniteness of $(\overline{pq})^j$ on $0^\omega$, and the main isomorphism $\Gamma(V_{26}) \cong D_\infty$ (Example 3.1) for both realizations.

Two localized source notes (a quantifier-scope placement in Lemma 2.4 and a transition-letter typo in case b) of the proof of Lemma 3.2) are recorded with machine-checked counterexamples in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper section (`Diedrala_21.tex`) | Lean module | Key declarations (`namespace Papers.arxiv_2206_08665`) |
|:--- |:--- |:--- |
| Section 1 (`Preliminaries`, lines 68–148) | `Papers/arxiv_2206_08665/Preliminaries.lean` | `WordInf`, `MealyMachine`, `MealyMachine.IsInvertible`, `MealyMachine.invMachine`, `MealyMachine.tendsto_finite_evalWord_omegaPrefixInc`, `MealyMachine.machineSemigroup`, `MealyMachine.machineGroup`, `MealyMachine.machineGroupMulEquivTreeAutAutomatonGroup` |
| Section 2 (`The infinite dihedral group`, lines 149–434) | `Papers/arxiv_2206_08665/InfiniteDihedral.lean` | `InfiniteDihedral`, `mem_infiniteDihedralSubgroup_iff`, `not_commutative_infiniteDihedral`, `DihedralSemidirect`, `IsInternalSemidirectProduct`, `semidirectMulEquivInfiniteDihedral`, `closure_semidirectGenX_semidirectGenA`, `semidirectMulEquivClosureXA`, `semidirectMulEquivClosureInvolutions` |
| Section 3 (`The infinite dihedral group as machine group`, lines 435–561) | `Papers/arxiv_2206_08665/MachineDihedral.lean` | `v26Machine`, `v26MachineDual`, `v26SquareMachine`, `v26ReducedMachine`, `isV26Realization_iff`, `exists_pow_v26GenPQ_apply_eq_flipBit`, `stepWord_pq_append_zero_zero`, `instInfiniteV26MachineGroup`, `v26MachineGroupMulEquivInfiniteDihedral` |
| Paper umbrella | `Papers/arxiv_2206_08665.lean` | Re-exports `Preliminaries`, `InfiniteDihedral`, and `MachineDihedral` |
