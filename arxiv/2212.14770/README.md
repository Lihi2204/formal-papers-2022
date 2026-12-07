# Primitive Hyperideals and Hyperstructure Spaces of Hyperrings

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2212.14770v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below document five mathematical statement discrepancies encountered while formalizing
`arXiv:2212.14770v1` (`main.tex`). Each item cites the exact
compiled source location in `arXiv:2212.14770v1`, explains the mathematical boundary condition, and
links both the compiling counterexample and the sharp amended statement in Lean 4 (all inside
`namespace Papers.arxiv_2212_14770`).

### 1. Converse of Lemma 3.9 over Non-Unital Hyperrings (`main.tex`, lines 273–280, )

- **Source statement (`arXiv:2212.14770v1`, Lemma 3.9)**: For an arbitrary Krasner hyperring $R$,
  an $R$-hypermodule $M$ is simple if and only if $M \cong R/\mathfrak{m}$ for some maximal right
  hyperideal $\mathfrak{m}$ of $R$.
- **Note**: By definition (`main.tex`, line 182), simplicity of an $R$-hypermodule $M$
  requires both $MR \neq \{0\}$ and absence of proper nonzero subhypermodules. When $R$ is unital,
  $1 \notin \mathfrak{m}$ ensures $(\mathfrak{m} + 1) \cdot 1 \neq 0$, so $(R/\mathfrak{m})R \neq
  \{0\}$ holds automatically. When $R$ is non-unital, however, $(R/\mathfrak{m})R \neq \{0\}$ holds
  if and only if $R^2 \not\subseteq \mathfrak{m}$ (the condition explicitly included by the authors
  five lines later in Proposition 3.10, `main.tex`, line 287). On the commutative non-unital
  even-integer hyperring $R = 2\mathbb{Z}$ (`DiscreteHyper evenIntSubring`), $\mathfrak{m} =
  4\mathbb{Z}$ is a maximal right hyperideal, yet $(2\mathbb{Z})^2 = 4\mathbb{Z} \subseteq
  \mathfrak{m}$, so $(R/\mathfrak{m})R = \{0\}$ and $R/\mathfrak{m}$ is not simple.
- **Counterexample**: `not_isSimple_quotient_maximal_evenInt` and
  `exists_maximal_rightHyperideal_not_isSimple_quotient`
  (`Papers/arxiv_2212_14770/Primitivity.lean`).
- **Amended statements**: `isSimple_iff_exists_isMaximal_quotient` (exact statement for unital
  `KrasnerHyperring R`) and `isSimple_iff_exists_isMaximal_quotient_nonUnital` (with the sharp
  condition $R^2 \not\subseteq \mathfrak{m}$ for arbitrary `NonUnitalKrasnerHyperring R`).

### 2. Sobriety of $\mathrm{Prim}(R)$, Generic Points, Irreducible Components, and Minimal Primitive Hyperideals (`main.tex`, Lemma 4.4  lines 351–359, Proposition 4.5 lines 361–367, Proposition 4.6  lines 371–377, and Corollary 4.8 lines 392–400)

- **Source statements (`arXiv:2212.14770v1`, Lemma 4.4, Proposition 4.5, Proposition 4.6,
  Corollary 4.8)**: Every irreducible closed subset of $\mathrm{Prim}(R)$ equals
  $\mathrm{Cl}(\mathfrak{p})$ for some $\mathfrak{p} \in \mathrm{Prim}(R)$ (Lemma 4.4) and
  therefore has a unique generic point (Proposition 4.5); the irreducible components of
  $\mathrm{Prim}(R)$ are precisely $\{\mathrm{Cl}(\mathfrak{p}) \mid \mathfrak{p} \text{ minimal
  primitive}\}$ (Proposition 4.6); and in any Noetherian hyperring, the set of minimal primitive
  hyperideals is finite (Corollary 4.8).
- **Note**: In the proof of Lemma 4.4 (`main.tex`, line 356), assuming $\mathfrak{a} =
  \mathcal{K}_C \notin \mathrm{Prim}(R)$ does not yield hyperideals $\mathfrak{b}, \mathfrak{c}
  \not\subseteq \mathfrak{a}$ with $\mathfrak{b}\mathfrak{c} \subseteq \mathfrak{a}$: irreducibility
  of $C \subseteq \mathrm{Prim}(R)$ guarantees that $\mathcal{K}_C$ is **prime**, not that
  $\mathcal{K}_C$ is **primitive**. On the commutative unital Noetherian hyperring
  $R = \mathrm{DiscreteHyper}\,\mathbb{Z}$, $\mathrm{Prim}(\mathbb{Z}) = \mathrm{Max}(\mathbb{Z}) =
  \{p\mathbb{Z} \mid p \text{ prime}\}$ carries the cofinite topology:
  1. The whole space $C = \mathrm{Prim}(\mathbb{Z})$ is closed and irreducible with prime kernel
     $\mathcal{K}_C = \{0\} \notin \mathrm{Prim}(\mathbb{Z})$, so $C \neq \mathrm{Cl}(\mathfrak{p})
     = \{\mathfrak{p}\}$ for every $\mathfrak{p} \in \mathrm{Prim}(\mathbb{Z})$ and $C$ has no
     generic point in $\mathrm{Prim}(\mathbb{Z})$ (`¬ QuasiSober (PrimSpectrum (DiscreteHyper ℤ))`).
  2. $C = \mathrm{Prim}(\mathbb{Z})$ is the unique irreducible component of $\mathrm{Prim}(\mathbb{Z})$
     (not of the form $\mathrm{Cl}(\mathfrak{p})$), whereas every $p\mathbb{Z}$ is minimal in
     $\mathrm{Prim}(\mathbb{Z})$ with $\mathrm{Cl}(p\mathbb{Z}) = \{p\mathbb{Z}\}$ not maximal
     irreducible.
  3. Although $\mathrm{DiscreteHyper}\,\mathbb{Z}$ is Noetherian (`Hyperideal.IsNoetherian`) and
     $\mathrm{Prim}(\mathbb{Z})$ has finitely many irreducible components, its set of minimal
     primitive hyperideals $\{p\mathbb{Z} \mid p \text{ prime}\}$ is infinite.
- **Counterexamples**: `not_exists_closure_singleton_eq_univ_discreteHyper_int`,
  `not_exists_isGenericPoint_univ_discreteHyper_int`,
  `not_quasiSober_primSpectrum_discreteHyper_int`,
  `univ_mem_irreducibleComponents_discreteHyper_int`,
  `closure_intPrimePrimSpectrum_notMem_irreducibleComponents`, and
  `infinite_minimal_primSpectrum_discreteHyper_int`
  (`Papers/arxiv_2212_14770/Counterexamples.lean`).
- **Amended statements**: Unconditional irreducibility of $\mathrm{Cl}(\mathfrak{p})$
  (`PrimSpectrum.isIrreducible_closure_singleton`), primality of $\mathcal{K}_C$
  (`PrimSpectrum.isPrime_kernel_of_isIrreducible`), uniqueness of generic points
  (`isGenericPoint_unique`), and finiteness of `irreducibleComponents (PrimSpectrum R)` over
  Noetherian hyperrings (`PrimSpectrum.finite_irreducibleComponents_of_isNoetherian`),
  together with the exact algebraic characterizations under `∀ P: Hyperideal R, P.IsPrime →
  IsPrimitive P` (`PrimSpectrum.isClosed_and_isIrreducible_iff_exists_closure_singleton`,
  `PrimSpectrum.existsUnique_isGenericPoint_of_isIrreducible_isClosed`) and topological sobriety
  `[QuasiSober (PrimSpectrum R)]` (`PrimSpectrum.mem_irreducibleComponents_iff`,
  `PrimSpectrum.finite_minimal_primSpectrum`, instantiated on hyperfields and finite commutative
  hyperrings in `Papers/arxiv_2212_14770/HyperstructureSpace.lean` and `Counterexamples.lean`).

### 3. Unitality Hypothesis in Theorem 4.9 (`main.tex`, lines 404–411)

- **Source statement (`arXiv:2212.14770v1`, Theorem 4.9)**: A hyperstructure space
  $\mathrm{Prim}(R)$ is $T_1$ if and only if $\mathrm{Prim}(R) = \mathrm{Max}(R)$.
- **Note**: The proof (`main.tex`, line 409) invokes Proposition 3.7
  ($\mathrm{Max}(R) \subseteq \mathrm{Prim}(R)$) and Zorn's lemma to enclose any primitive
  hyperideal in a maximal hyperideal, both of which require $R$ to be unital. Over the commutative
  non-unital hyperring $R = 2\mathbb{Z}$ (`DiscreteHyper evenIntSubring`), $\mathrm{Prim}(2\mathbb{Z})
  = \{2p\mathbb{Z} \mid p \text{ odd prime}\}$ is $T_1$ (every primitive hyperideal is maximal), yet
  $4\mathbb{Z} \in \mathrm{Max}(2\mathbb{Z}) \setminus \mathrm{Prim}(2\mathbb{Z})$.
- **Counterexample**: `t1Space_and_isPrimitive_ne_isMaximal_evenInt`
  (`Papers/arxiv_2212_14770/Counterexamples.lean`).
- **Amended statements**: `PrimSpectrum.t1Space_iff_isPrimitive_eq_isMaximal` (for unital
  `KrasnerHyperring R`) and `PrimSpectrum.t1Space_iff_forall_le_eq` (characterizing $T_1$ over
  arbitrary `NonUnitalKrasnerHyperring R` by pairwise incomparability of primitive hyperideals).

### 4. Primitive Preimage Condition in Proposition 4.10 (`main.tex`, lines 415–425, )

- **Source statement (`arXiv:2212.14770v1`, Proposition 4.10)**: Every strong hyperring
  homomorphism $\phi : R \to R'$ induces a continuous map $\phi_*: \mathrm{Prim}(R') \to
  \mathrm{Prim}(R)$ via $\phi_*(\mathfrak{p}) = \phi^{-1}(\mathfrak{p})$.
- **Note**: Restricting scalars of a simple $R'$-hypermodule $M$ along a non-surjective
  strong homomorphism $\phi : R \to R'$ need not preserve simplicity of $M$ as an $R$-hypermodule.
  For the canonical inclusion $\phi: \mathrm{DiscreteHyper}\,\mathbb{Z} \to
  \mathrm{DiscreteHyper}\,\mathbb{Q}$, $\{0\} \in \mathrm{Prim}(\mathbb{Q})$ has preimage
  $\phi^{-1}(\{0\}) = \{0\} \notin \mathrm{Prim}(\mathbb{Z})$.
- **Counterexample**: `not_isPrimitive_comap_intToRat` and
  `exists_krasnerHom_isPrimitive_not_comap` (`Papers/arxiv_2212_14770/Counterexamples.lean`).
- **Amended statements**: `PrimSpectrum.continuous_comap` (continuity of $\phi_*$ whenever
  $\phi^{-1}$ maps $\mathrm{Prim}(R')$ into $\mathrm{Prim}(R)$) and
  `PrimSpectrum.continuous_comapOfSurjective` (unconditional well-definedness and continuity for
  every surjective strong homomorphism $\phi : R \to R'$).

### 5. Jacobson Radical vs. Nilradical in Proposition 4.13 (`main.tex`, lines 445–451)

- **Source statement (`arXiv:2212.14770v1`, Proposition 4.13)**: For $\phi^*$ as in
  Proposition 4.10, $\phi^*(\mathrm{Prim}(R'))$ is dense in $\mathrm{Prim}(R)$ if and only if
  $\ker(\phi) \subseteq \sqrt{\mathfrak{o}}$, where $\sqrt{\mathfrak{o}}$ is the nilradical of $R$.
- **Note**: Two distinct issues arise in the proof (`main.tex`, line 450):
  1. Even when $\phi : R \to R'$ is surjective, $\mathrm{hull}(\ker(\phi)) = \mathrm{Prim}(R)$ is
     equivalent to $\ker(\phi) \subseteq \bigcap_{\mathfrak{p} \in \mathrm{Prim}(R)} \mathfrak{p} =
     \mathcal{J}(R)$ (`jacobsonRadical R`, the Jacobson radical of $R$), rather than $\ker(\phi)
     \subseteq \sqrt{\mathfrak{o}}$ (`primeRadical R`). On the local domain $R = \mathbb{Z}_{(2)}$
     (`DiscreteHyper IntLocTwo`), the quotient map $\phi : R \to R / 2\mathbb{Z}_{(2)}$ is
     surjective and $\phi_*(\mathrm{Prim}(R / 2\mathbb{Z}_{(2)})) = \mathrm{Prim}(R)$ is dense, yet
     $\ker(\phi) = 2\mathbb{Z}_{(2)} \not\subseteq \{0\} = \sqrt{\mathfrak{o}}$.
  2. When $\phi$ is not surjective (even when $\phi_*$ is well-defined), the kernel of
     $\phi_*(\mathrm{Prim}(R'))$ is $\bigcap_{\mathfrak{q} \in \mathrm{Prim}(R')}
     \phi^{-1}(\mathfrak{q}) = \phi^{-1}(\mathcal{J}(R'))$ rather than $\phi^{-1}(\{0\}) =
     \ker(\phi)$. For the localization inclusion $\psi: \mathrm{DiscreteHyper}\,\mathbb{Z} \to
     \mathrm{DiscreteHyper}\,\mathbb{Z}_{(2)}$, $\psi_*$ is well-defined and $\ker(\psi) = \{0\}
     \subseteq \sqrt{\mathfrak{o}}$, yet $\psi_*(\mathrm{Prim}(\mathbb{Z}_{(2)})) = \{2\mathbb{Z}\}$
     is closed and not dense in $\mathrm{Prim}(\mathbb{Z})$.
- **Counterexamples**: `dense_range_surjective_not_ker_le_primeRadical` and
  `ker_le_primeRadical_and_not_dense_intToLocTwo` (`Papers/arxiv_2212_14770/Counterexamples.lean`).
- **Amended statements**: `PrimSpectrum.dense_range_comap_iff` ($\phi_*(\mathrm{Prim}(R'))$ is
  dense in $\mathrm{Prim}(R)$ iff $\phi^{-1}(\mathcal{J}(R')) \subseteq \mathcal{J}(R)$) and
  `PrimSpectrum.dense_range_comapOfSurjective_iff` (for surjective $\phi$, dense iff
  $\ker(\phi) \subseteq \mathcal{J}(R)$), together with the one-direction corollaries
  `PrimSpectrum.dense_range_comap_of_comap_jacobsonRadical_le_primeRadical` and
  `PrimSpectrum.dense_range_comapOfSurjective_of_ker_le_primeRadical`.

## Source & Attribution

- **Title**: *Primitive hyperideals and hyperstructure spaces of hyperrings*
- **Authors**: Bijan Davvaz, Amartya Goswami, and Karin-Therese Howell
- **Copyright**: Copyright © 2022 Bijan Davvaz, Amartya Goswami, and Karin-Therese Howell (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2212.14770 (`arXiv:2212.14770v1`, `math.RA`, submitted 2022-12-25)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed under CC BY 4.0 "as-is" without warranties of any kind (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 files (`Papers/arxiv_2212_14770.lean` and `Papers/arxiv_2212_14770/*.lean`) and companion documentation (`README.md`) constitute an AI-generated formalization adapted from `arXiv:2212.14770v1`. Mathematical definitions, statements, and proofs have been translated into Lean 4, and five statement discrepancies in `arXiv:2212.14770v1` are accompanied by repaired formulations and counterexamples in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers Sections 2–4 of `arXiv:2212.14770v1` strictly inside `namespace Papers.arxiv_2212_14770` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture hypotheses:

1. **Krasner hyperideals and hypermodules (Sections 2 & 3.1)**: arbitrary intersections, sums, products, and spans of hyperideals; Zorn's lemma for maximal right and two-sided hyperideals in unital Krasner hyperrings; right Krasner $R$-hypermodules, sign identities $(-m)r = -(mr) = m(-r)$, quotient hypermodules, the first isomorphism theorem $M / \ker(\mu) \cong \mathrm{im}(\mu)$, cyclic characterization of simple hypermodules ($M = mR$ for every $m \neq 0$), product subhypermodules $M\mathfrak{a}$, and annihilator hyperideals $\mathrm{Ann}_R(M)$.
2. **Primitive hyperideals (Section 3.2)**: primitive hyperideals and primitive hyperrings, primality of every primitive hyperideal, primitivity of every maximal hyperideal in a unital hyperring, quotient characterization ($\mathfrak{p}$ is primitive iff $R/\mathfrak{p}$ is a primitive hyperring), quotient-by-maximal-right-hyperideal characterization of simple hypermodules, colon characterization $\mathfrak{p} = \{r \in R \mid Rr \subseteq \mathfrak{m}\}$, and containment of primitive hyperideals in maximal right hyperideals over unital hyperrings.
3. **Hyperstructure spaces (Section 4)**: hull-kernel closure $\mathrm{Cl}(S) = \{\mathfrak{p} \in \mathrm{Prim}(R) \mid \mathcal{K}_S \subseteq \mathfrak{p}\}$, Kuratowski closure axioms, the Jacobson topology on $\mathrm{Prim}(R)$, $T_0$ separation, compactness for unital hyperrings, irreducibility, generic points, irreducible components, Noetherianity, $T_1$ characterization, functoriality under strong hyperring homomorphisms, homeomorphisms $\mathrm{Cl}(\mathfrak{a}) \cong \mathrm{Prim}(R/\mathfrak{a})$ and $\mathrm{Prim}(R) \cong \mathrm{Prim}(R/\sqrt{\mathfrak{o}})$, and density of pullback images.

Where `arXiv:2212.14770v1` omits hypotheses needed for full generality in Lemma 3.9 (non-unital $R^2 \not\subseteq \mathfrak{m}$), Lemma 4.4 / Proposition 4.5 / Proposition 4.6 / Corollary 4.8 (sobriety of $\mathrm{Prim}(R)$, since prime kernels of irreducible closed subsets in $\mathrm{Prim}(R)$ need not be primitive), Theorem 4.9 (unitality of $R$), Proposition 4.10 (primitive preimages / surjectivity of $\phi$), and Proposition 4.13 (Jacobson radical $\mathcal{J}(R)$ vs. nilradical $\sqrt{\mathfrak{o}}$ and $\phi^{-1}(\mathcal{J}(R'))$ vs. $\ker(\phi)$), both the unconditional results, the sharp repaired equivalences, and explicit counterexamples on standing-assumption-compliant Krasner hyperrings are proved (see `## Formalization Notes`).

## Section-to-Module Mapping

| Paper Section (`arXiv:2212.14770v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Reused hyperring & hypermodule foundations | `PaperLib.Algebra.Hyperstructure` (`Hyperideal`, `Hypermodule`, `Localization`, `KrasnerQuotient`) | `AddSubhypergroup`, `LeftHyperideal`, `RightHyperideal`, `Hyperideal`, `Hyperideal.IsNoetherian`, `Hyperideal.nilradical`, `KrasnerHypermodule`, `Subhypermodule`, `HypermoduleHom`, `HypermoduleEquiv` |
| §2–3 Core Definitions | `Papers.arxiv_2212_14770.Defs` | `rightHyperidealOrderIsoSubhypermodule`, `mulHyperideal`, `annihilator`, `elemAnnihilator`, `IsFaithful`, `IsPrimitive`, `IsPrimitiveHyperring`, `PrimSpectrum`, `rightHyperidealColon` |
| §2 Preliminaries & §3.1 Simple hypermodules | `Papers.arxiv_2212_14770.Preliminaries` | `hyperideal_coe_biInf`, `hyperideal_coe_iSup_nonempty`, `exists_le_isMaximal_rightHyperideal`, `neg_rsmul_and_rsmul_neg`, `quotientKerEquivRange`, `isSimple_iff_cyclic_eq_top` |
| §3.2 Primitivity | `Papers.arxiv_2212_14770.Primitivity` | `isPrime_of_isPrimitive`, `isPrimitive_of_isMaximal`, `isPrimitive_iff_isPrimitiveHyperring_quotient`, `isSimple_iff_exists_isMaximal_quotient`, `isSimple_iff_exists_isMaximal_quotient_nonUnital`, `isPrimitive_iff_exists_isMaximal_colon`, `exists_isPrimitive_le_of_isMaximal_rightHyperideal` |
| §4.1–4.9 Hyperstructure spaces | `Papers.arxiv_2212_14770.HyperstructureSpace` | `PrimSpectrum.kernel`, `PrimSpectrum.hull`, `PrimSpectrum.cl`, `PrimSpectrum.kuratowski_closure_axioms`, `PrimSpectrum.instTopologicalSpace`, `PrimSpectrum.instT0Space`, `PrimSpectrum.instCompactSpace`, `QuasiSober (PrimSpectrum R)`, `PrimSpectrum.noetherianSpace_of_isNoetherian`, `PrimSpectrum.t1Space_iff_isPrimitive_eq_isMaximal` |
| §4.10–4.13 Functoriality & radical quotients | `Papers.arxiv_2212_14770.Functoriality` | `primeRadical`, `jacobsonRadical`, `PrimSpectrum.continuous_comap`, `PrimSpectrum.continuous_comapOfSurjective`, `PrimSpectrum.hullHomeomorphQuotient`, `PrimSpectrum.homeomorphQuotientPrimeRadical`, `PrimSpectrum.homeomorphQuotientNilradical`, `PrimSpectrum.dense_range_comap_iff`, `PrimSpectrum.dense_range_comapOfSurjective_iff` |
| Counterexamples & multivalued realizations | `Papers.arxiv_2212_14770.Counterexamples` | `not_exists_isGenericPoint_univ_discreteHyper_int`, `not_quasiSober_primSpectrum_discreteHyper_int`, `infinite_minimal_primSpectrum_discreteHyper_int`, `t1Space_and_isPrimitive_ne_isMaximal_evenInt`, `not_isPrimitive_comap_intToRat`, `dense_range_surjective_not_ker_le_primeRadical`, `ker_le_primeRadical_and_not_dense_intToLocTwo`, `joint_hyperstructureSpace_krasnerQuotientZModEightTop` |
