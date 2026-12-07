# Notes on Finite Totally $2$-Closed Permutation Groups

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gang Chen and Qing Ren, *Notes on finite totally $2$-closed permutation
groups* (`arXiv:2202.09765v2`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) and zero external megatheorems, with two upfront Section 3 statement/proof-step
scope notes: Theorem 3.2 / Theorem A is disproved as stated (`counterexample_theoremA_unguarded`)
and proved under the inner-conjugation repair $G = N C_G(N)$, and the $C_G(N)$ and $F(G)$
assertions of Corollary 3.1 (whose compiled proof invokes Theorem 3.2) are proved conditionally
under $G = K C_G(K)$ for general finite groups and without extra hypotheses for all finite
nilpotent and solvable totally $2$-closed groups.

## Formalization Notes

Source: Gang Chen, Qing Ren, *Notes on finite totally $2$-closed permutation groups*,
`arXiv:2202.09765v2` (`main.tex`).
(Note: in `main.tex` lines 22–25, `theorem`, `lemma`, and `corollary` use independent `[section]`
counters within Section 3.)

---

### 1. Section 3, Theorem 3.2 / Theorem A (`main.tex` lines 404–431; also Section 1, line 246)

#### Source statement and proof step (`arXiv:2202.09765v2`)

Let $G$ be a finite nontrivial group, $N \trianglelefteq G$ a normal subgroup, $K = G/N$ with
coset transversal $\{t_u \mid u \in K\}$, and $\Delta$ a finite faithful $N$-set, with induced
faithful Krasner–Kaloujnine $G$-set $\Omega = \Delta \times K$ (Theorem 3.1).
Theorem 3.2 / Theorem A asserts without restriction on the conjugation action of $G$ on $N$ that
$$N^{(2),\Omega} = N \implies N^{(2),\Delta} = N.$$

In the proof (`main.tex` lines 404–429, following a passage on page 9 of `[A21-1]`), each
$x \in N^{(2),\Delta}$ is lifted diagonally to $\tilde{x} \in \mathrm{Sym}(\Omega)$ by setting
$(\delta, g)^{\tilde{x}} = (\delta^x, g)$ (equation (3.1), line 406). Given two points
$(\delta_1, g_1), (\delta_2, g_2) \in \Omega$ and $n \in N$ satisfying
$(\delta_1, \delta_2)^x = (\delta_1, \delta_2)^n$ in $\Delta^2$, lines 425–426 write
$$((\delta_1^n, g_1), (\delta_2^n, g_2)) = ((\delta_1, g_1), (\delta_2, g_2))^{\tilde{n}}.$$

#### Note

Under the induced wreath action of Theorem 3.1 (`main.tex` lines 392–396), an element $m \in N$
acts on the fiber $\Delta_g = \Delta \times \{g\}$ via the coset-conjugated automorphism
$\theta_g(m)$ (in right-action conventions $m \mapsto t_g m t_g^{-1}$; in left-action conventions
$m \mapsto t_g^{-1} m t_g$). Consequently, for distinct cosets $g_1 \neq g_2$, the action of
$\tilde{m}$ sends $((\delta_1, g_1), (\delta_2, g_2))$ to
$((\delta_1^{\theta_{g_1}(m)}, g_1), (\delta_2^{\theta_{g_2}(m)}, g_2))$, rather than
$((\delta_1^m, g_1), (\delta_2^m, g_2))$. Finding a single $m \in N$ matching $x$ simultaneously
on fibers $g_1$ and $g_2$ requires solving $\theta_{g_1}(m) = n_1$ and $\theta_{g_2}(m) = n_2$
simultaneously; when coset representatives induce outer automorphisms of $N$ that do not normalize
the permutation image of $N$ in $\mathrm{Sym}(\Delta)$, the diagonal lift $\tilde{x}$ need not lie
in $N^{(2),\Omega}$, and $N^{(2),\Omega} = N$ does not imply $N^{(2),\Delta} = N$.

#### Compiling counterexample in Lean

In `Papers/arxiv_2202_09765/UniversalEmbedding.lean` (`namespace Papers.arxiv_2202_09765`):

- `CounterexampleBase`: $N = C_2 \times C_2 \times C_2$ (order $8$),
- `CounterexampleGroup`: $G = N \rtimes C_2$ (order $16$, finite and nontrivial), where the
  non-identity element of $C_2$ swaps the second and third coordinates of $N$,
- `counterexampleNormal`: the normal subgroup $N \trianglelefteq G$ (order $8$, nontrivial),
- `CounterexampleDelta`: an $8$-element nonempty finite faithful $N$-set
  $(\mathrm{ZMod}\,2 \times \mathrm{ZMod}\,2) \sqcup \mathrm{ZMod}\,2 \sqcup \mathrm{ZMod}\,2$ on
  which $(a, b, c) \in N$ translates the three orbits by $(a, b)$, $c$, and $a + c$, respectively.

On $\Delta$, the involution fixing the first and third orbits and translating the second orbit lies
in $N^{(2),\Delta} \setminus N$. Yet on the $16$-element induced $G$-set
$\Omega = \mathrm{QuotientWreathSet}\;N\;\Delta$, combining the two coset fibers forces coordinate
determination across $(a, b)$ and $(a, c)$, so **both** $G^{(2),\Omega} = G$ and
$N^{(2),\Omega} = N$ hold while $N^{(2),\Delta} \neq N$:

- `counterexample_theoremA_unguarded`
- `exists_counterexample_theoremA_unguarded`

Every standing and local hypothesis of Theorem 3.1 and Theorem 3.2 is satisfied ($G$ and $N$ are
finite nontrivial groups, $N \trianglelefteq G$, $\Delta$ is a finite nonempty faithful $N$-set,
and $\Omega$ is the faithful Krasner–Kaloujnine $G$-set of Theorem 3.1).

#### Amended statement

When $G = N C_G(N)$ (`N ⊔ Subgroup.centralizer (N : Set G) = ⊤`, equivalently every element of $G$
conjugates $N$ by an inner automorphism of $N$, characterized in `sup_centralizer_eq_top_iff`),
twisting $x \in N^{(2),\Delta}$ on each fiber $u \in K$ by the inner conjugation factor $\nu(u) \in N$
yields $\tilde{x}(\delta, u) = (\nu(u)^{-1} \cdot x(\nu(u) \cdot \delta), u) \in N^{(2),\Omega}$,
recovering $N^{(2),\Delta} = N$:

- `twoClosure_eq_range_of_wreathProductSet`
- `twoClosure_eq_range_of_wreathProductSet_of_inner`
- `twoClosure_eq_range_of_quotientWreathSet`

---

### 2. Section 3, Corollary 3.1 (`main.tex` lines 433–437) — Proof-Step Reliance on Theorem 3.2

#### Source statement and proof step (`arXiv:2202.09765v2`)

Corollary 3.1 states that if $G$ is a finite totally $2$-closed group and $N \trianglelefteq G$,
then $C_G(N)$, $Z(G)$, and $F(G)$ are totally $2$-closed, with the 1-line compiled proof
(`main.tex` line 435):

> *"The corollary is a consequence of Lemma 2.3, Theorem 3.2, and `[A21-1, Lemma 3.5]`."*

Specifically, for $K \in \{C_G(N), Z(G), F(G)\}$ and an arbitrary finite faithful $K$-set $\Delta$,
the proof forms the Krasner–Kaloujnine $G$-set $\Omega = \Delta \times (G/K)$, uses
$G^{(2),\Omega} = G$ to obtain $K^{(2),\Omega} = K$ via Lemma 2.3 or `[A21-1, Lemma 3.5]`, and
invokes the unguarded Theorem 3.2 — which is also the argument in
`[A21-1, Theorem B, Propositions 3.6–3.7]` (`main.tex` line 386) — to conclude $K^{(2),\Delta} = K$.

#### Compiling counterexample to the centralizer descent step & scope analysis

In `CounterexampleGroup` ($G = C_2^3 \rtimes C_2$) with normal subgroup
$N = \mathrm{counterexampleNormal} \cong C_2^3$, `centralizer_counterexampleNormal_eq` proves that
$C_G(N) = N$. Consequently, `counterexample_corollary3_1_centralizer_descent` in
`Papers/arxiv_2202_09765/NilpotentClassification.lean` establishes directly for $C = C_G(N)$ that on
$\Omega = \mathrm{QuotientWreathSet}\;C\;\Delta$:

- $G^{(2),\Omega} = G$ and $C_G(N)^{(2),\Omega} = C_G(N)$ both hold,
- yet $C_G(N)^{(2),\Delta} \neq C_G(N)$, so $\neg\,\mathrm{IsTotallyTwoClosed}\;(C_G(N))$.

Because every finite solvable totally $2$-closed group is nilpotent (`[A21-1, Theorem 2.2]`, proved
in `isNilpotent_of_isSolvable_of_isTotallyTwoClosed`), `CounterexampleGroup` itself is not totally
$2$-closed across all faithful actions, and no solvable counterexample to the statement of
Corollary 3.1 exists; meanwhile, for insolvable finite totally $2$-closed groups with $F(G) \neq 1$,
once Theorem 3.2 (`[A21-1, Proposition 3.6]`) is refuted, neither `arXiv:2202.09765v2` nor `[A21-1]`
supplies a valid proof of total $2$-closure of $C_G(N)$ or $F(G)$ without an inner-conjugation
condition.

#### Repaired and solvable/nilpotent statements in `NilpotentClassification.lean`

1. **Ambient $2$-closure equalities (no extra hypotheses)**: for every finite faithful $G$-set
   $\Omega$, both $C_G(N)^{(2),\Omega} = C_G(N)$ (`twoClosure_centralizer_eq_range` in `Defs.lean`)
   and $F(G)^{(2),\Omega} = F(G)$ (`twoClosure_fittingSubgroup_eq_range` in
   `NilpotentClassification.lean`) hold without extra hypotheses.
2. **Center $Z(G)$ and Lemma 3.1 (no extra hypotheses)**: for $K = Z(G)$,
   $C_G(Z(G)) = G$ gives $Z(G) C_G(Z(G)) = G$ automatically, so amended Theorem 3.2 applies
   directly. Both `isTotallyTwoClosed_center` and Lemma 3.1 (`isCyclic_center_of_isTotallyTwoClosed`)
   hold without additional hypotheses.
3. **Centralizers $C_G(N)$ and Fitting subgroup $F(G)$**:
   - **Inner-conjugation repair (general finite groups)**:
     `isTotallyTwoClosed_centralizer_of_sup_centralizer_eq_top` (under $G = C_G(N) C_G(C_G(N))$)
     and `isTotallyTwoClosed_fittingSubgroup_of_sup_centralizer_eq_top` (under $G = F(G) C_G(F(G))$).
   - **Nilpotent and solvable finite groups (no inner-conjugation hypotheses)**:
     `isNilpotent_of_isSolvable_of_isTotallyTwoClosed`,
     `isTotallyTwoClosed_centralizer_of_isNilpotent`,
     `isTotallyTwoClosed_fittingSubgroup_of_isNilpotent`,
     `isTotallyTwoClosed_centralizer_of_isSolvable`, and
     `isTotallyTwoClosed_fittingSubgroup_of_isSolvable`.
4. **Theorem 3.3 / Theorem B (no extra hypotheses)**: although the paper's proof
   of Theorem 3.3 (`main.tex` lines 452–453) invokes Corollary 3.1 on $C_G(N)$, Theorem 3.3 itself
   holds without extra hypotheses. In `UniversalEmbedding.lean`,
   `isCyclic_of_normal_abelian_of_isTotallyTwoClosed` proves directly that every normal abelian
   subgroup of a finite totally $2$-closed group is cyclic by constructing a faithful $G$-action on
   the cosets of index-$p$ subgroups of the normal $p$-torsion subgroup. All downstream Section 3
   results (Theorem 3.4, Corollary 3.2, Theorem 3.5 / Theorem C, Corollary 3.3, and Corollary 3.4)
   therefore hold without additional hypotheses.

## Source & Attribution

- **Title**: *Notes on finite totally $2$-closed permutation groups*
- **Author(s)**: Gang Chen, Qing Ren
- **Copyright**: Copyright © 2022 Gang Chen, Qing Ren (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.09765 (`arXiv:2202.09765v2`); arXiv math.GR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All declarations reside in `namespace Papers.arxiv_2202_09765` and depend only on the standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Sections 1, 2, and 4, together with
Theorem 3.1, the $Z(G)$ assertion of Corollary 3.1, Lemma 3.1, Theorem 3.3 (Theorem B),
Theorem 3.4, Corollary 3.2, Theorem 3.5 (Theorem C), Corollary 3.3, and Corollary 3.4 in Section 3,
are proved without extra hypotheses; Theorem 3.2 (Theorem A) and the $C_G(N)$ and $F(G)$ assertions
of Corollary 3.1 carry the repaired/conditional scope detailed below and in `## Formalization Notes`:

- **Wielandt $k$-closures, $2$-closures, and preliminaries (Sections 1–2)**: `kClosure`,
  `IsTotallyKClosed`, `twoClosure`, `IsTotallyTwoClosed`, permutation isomorphisms `PermIso` and
  their canonical extension to $2$-closures, ambient $2$-closedness of centralizers, failure of
  total $2$-closure for $C_n \times C_m$ ($2 \le n$, $n \mid m$), normal-core direct-product
  decompositions, cyclicity of finite abelian totally $2$-closed groups, Huppert's dichotomy for
  finite $p$-groups whose normal abelian subgroups are cyclic, total $2$-closure of cyclic
  $p$-groups and generalized quaternion groups, and equivalence of nilpotency between $G$ and
  $G^{(2),\Omega}$ on finite sets.
- **Universal wreath embedding, statement notes on Theorem A / Corollary 3.1, and Theorem B
  (Section 3)**:
  - **Theorem 3.1**: Krasner–Kaloujnine universal wreath embedding `universalWreathEmbedding` and
    induced faithful $G$-set `WreathProductSet` / `QuotientWreathSet`.
  - **Statement discrepancy in Theorem 3.2 / Theorem A and Corollary 3.1**: without restricting the
    conjugation action of $G$ on $N$, the implication
    $N^{(2),\Omega} = N \implies N^{(2),\Delta} = N$ does not hold for general finite nontrivial
    groups. `UniversalEmbedding.lean` provides a finite counterexample of order $16$
    (`counterexample_theoremA_unguarded`: $G = C_2^3 \rtimes C_2$, $N = C_2^3$, $|\Delta| = 8$,
    $|\Omega| = 16$) with $G^{(2),\Omega} = G$ and $N^{(2),\Omega} = N$ while
    $N^{(2),\Delta} \neq N$, and proves the repaired descent under the inner-conjugation condition
    $G = N C_G(N)$ (`twoClosure_eq_range_of_wreathProductSet`). In Corollary 3.1, whose compiled
    proof (`main.tex`, line 435) invokes Theorem 3.2 (`counterexample_corollary3_1_centralizer_descent`),
    total $2$-closure of $Z(G)$ (`isTotallyTwoClosed_center`) and Lemma 3.1
    (`isCyclic_center_of_isTotallyTwoClosed`) hold without extra hypotheses, ambient $2$-closure
    equalities (`twoClosure_centralizer_eq_range`, `twoClosure_fittingSubgroup_eq_range`) hold
    without extra hypotheses, descent for $C_G(N)$ and $F(G)$ via amended Theorem 3.2 is proved
    under $G = C_G(N) C_G(C_G(N))$ and $G = F(G) C_G(F(G))$
    (`isTotallyTwoClosed_centralizer_of_sup_centralizer_eq_top`,
    `isTotallyTwoClosed_fittingSubgroup_of_sup_centralizer_eq_top`), and total $2$-closure of both
    $C_G(N)$ and $F(G)$ is proved without extra hypotheses for all finite nilpotent and solvable
    totally $2$-closed groups (`isNilpotent_of_isSolvable_of_isTotallyTwoClosed`,
    `isTotallyTwoClosed_centralizer_of_isNilpotent`,
    `isTotallyTwoClosed_fittingSubgroup_of_isNilpotent`,
    `isTotallyTwoClosed_centralizer_of_isSolvable`,
    `isTotallyTwoClosed_fittingSubgroup_of_isSolvable`). See `## Formalization Notes` for full details.
  - **Theorem 3.3 / Theorem B**: proved directly without extra hypotheses
    (`isCyclic_of_normal_abelian_of_isTotallyTwoClosed`) by constructing a faithful $G$-action on
    cosets of index-$p$ subgroups of the normal $p$-torsion subgroup, avoiding Corollary 3.1.
- **Classification of finite nilpotent totally $2$-closed groups (Section 3)**: Theorem 3.4
  (`isCyclic_or_isGeneralizedQuaternionGroup_of_isPGroup`), Corollary 3.2
  (`isCyclic_or_prod_quaternion_odd_of_isNilpotent`), Theorem 3.5 / Theorem C
  (`isTotallyTwoClosed_prod_of_coprime`, `isTotallyTwoClosed_of_internal_prod_coprime`),
  Corollary 3.3 (`isTotallyTwoClosed_of_isCyclic`,
  `isTotallyTwoClosed_of_isCyclic_or_prod_quaternion_odd`), and Corollary 3.4
  (`isNilpotent_isTotallyTwoClosed_iff`), all proved without extra hypotheses, together with
  concrete non-vacuity and sharpness witnesses on $Q_2 \times C_3$, $D_4$, and $Q_2 \times C_2$.
- **Coherent configurations and disjoint-union direct products (Section 4)**: orbital coherent
  configuration `isCoherentConfig_orbitalAdjMatrix`, automorphism group equality
  $G^{(2),\Omega} = \mathrm{Aut}(\mathrm{Inv}(G))$
  (`twoClosure_eq_coherentConfigAut_orbitalAdjMatrix`), and disjoint-union product identity
  $(\prod_i G_i)^{(2),\bigsqcup_i \Omega_i} = \prod_i G_i^{(2),\Omega_i}$
  (`twoClosure_sigmaProdSubgroup_eq`, `twoClosureSigmaProdMulEquiv`).

## Module Structure

| Module | Source Coverage | Key Declarations (`Papers.arxiv_2202_09765`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2202_09765/Defs.lean` | §1, §2 Lemmas 2.1–2.4 | `kClosure`, `IsTotallyKClosed`, `twoClosure`, `IsTotallyTwoClosed`, `mem_twoClosure_iff`, `PermIso`, `PermIso.twoClosure`, `twoClosure_centralizer_eq_range`, `not_isTotallyTwoClosed_zmod_prod` |
| `Papers/arxiv_2202_09765/NilpotentTwoClosure.lean` | §2 Lemma 2.9 | `isNilpotent_iff_isNilpotent_twoClosure`, `isNilpotent_twoClosure_iff_of_faithful` |
| `Papers/arxiv_2202_09765/Preliminaries.lean` | §2 Lemmas 2.5–2.8 | `normalCore_prod_of_mul_eq_univ`, `prod_of_mul_eq_univ_of_inf_eq_bot`, `isCyclic_of_isTotallyTwoClosed_commGroup`, `isPGroup_forall_normal_abelian_isCyclic_dichotomy`, `IsGeneralizedQuaternionGroup`, `isTotallyTwoClosed_of_isPGroup_isCyclic`, `IsGeneralizedQuaternionGroup.isTotallyTwoClosed` |
| `Papers/arxiv_2202_09765/UniversalEmbedding.lean` | §3 Theorem 3.1, Theorem 3.2 (Theorem A), Theorem 3.3 (Theorem B) | `universalWreathEmbedding`, `WreathProductSet`, `QuotientWreathSet`, `fiberPermIso`, `counterexample_theoremA_unguarded`, `centralizer_counterexampleNormal_eq`, `twoClosure_eq_range_of_wreathProductSet`, `isCyclic_of_normal_abelian_of_isTotallyTwoClosed` |
| `Papers/arxiv_2202_09765/NilpotentClassification.lean` | §1 (`[A21-1, Thm 2.2]`), §3 Corollary 3.1, Lemma 3.1, Theorems 3.4 & 3.5 (Theorem C), Corollaries 3.2–3.4 | `twoClosure_fittingSubgroup_eq_range`, `isTotallyTwoClosed_center`, `counterexample_corollary3_1_centralizer_descent`, `isCyclic_center_of_isTotallyTwoClosed`, `isCyclic_or_isGeneralizedQuaternionGroup_of_isPGroup`, `isCyclic_or_prod_quaternion_odd_of_isNilpotent`, `isTotallyTwoClosed_prod_of_coprime`, `isNilpotent_isTotallyTwoClosed_iff`, `isNilpotent_of_isSolvable_of_isTotallyTwoClosed`, `witness_quaternionTwo_prod_zmodThree` |
| `Papers/arxiv_2202_09765/CoherentRemarks.lean` | §4 Concluding Remarks | `isCoherentConfig_orbitalAdjMatrix`, `coherentConfigAut`, `twoClosure_eq_coherentConfigAut_orbitalAdjMatrix`, `sigmaProdSubgroup`, `twoClosure_sigmaProdSubgroup_eq`, `twoClosureSigmaProdMulEquiv` |
| `Papers/arxiv_2202_09765.lean` | Umbrella export | Re-exports all modules above |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2202_09765
lake exe axioms --module Papers.arxiv_2202_09765
```
