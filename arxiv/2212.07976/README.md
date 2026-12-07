# Bi-invariance for Uniform Strategies on Event Structures (`arXiv:2212.07976v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the definitions, constructions, lemmas, propositions, examples, and proofs
of `arXiv:2212.07976v4`, verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

The notes below record two statement discrepancies encountered when formalizing Hugo Paquet,
*"Bi-invariance for Uniform Strategies on Event Structures"*, `arXiv:2212.07976v4`
(`fscd.tex`), together with their counterexamples and repairs in
`namespace Papers.arxiv_2212_07976`.

### 1. Wreath-Product Group Law on $\neg_{\oc A}$ (`fscd.tex`, §2.2, lines 653–672)

- **Source statement (`arXiv:2212.07976v4`, §2.2, Lemma on $\oc A$, lines 653–672)**: For a
  negative game $A$, the paper defines
  $$\neg_{\oc A} = \{ (\pi, (\alpha_i)_{i \in \omega}) \mid \pi \text{ is a permutation of } \omega,\ \alpha_i \in \neg_A \}$$
  "under componentwise multiplication", with action on $\oc A = \bigparallel_{i \in \omega} A$
  given by
  $$\mathrm{act}^-((\pi, (\alpha_i)_{i \in \omega}), (i, a)) = (\pi(i), \alpha_i(a)).$$
- **Note**: Under componentwise multiplication
  $(\pi_1, (\alpha_{1,i})) \cdot (\pi_2, (\alpha_{2,i})) = (\pi_1 \circ \pi_2, (\alpha_{1,i} \cdot \alpha_{2,i}))$,
  applying $(\pi_1, \alpha_1)$ after $(\pi_2, \alpha_2)$ to $(i, a)$ yields
  $(\pi_1(\pi_2(i)), \alpha_{1, \pi_2(i)}(\alpha_{2, i}(a)))$, whereas the product $(\pi_1 \circ \pi_2, (\alpha_{1,i} \cdot \alpha_{2,i}))$
  yields $(\pi_1(\pi_2(i)), \alpha_{1, i}(\alpha_{2, i}(a)))$. Whenever $\neg_A$ acts nontrivially
  on $A$ (for instance on the discrete two-move negative game `twoNegGame`), the left-action law
  $(g_1 \cdot g_2) \cdot p = g_1 \cdot (g_2 \cdot p)$ fails. Notice also that the distributive law
  formula in `fscd.tex` lines 668–670 already shifts the positive fiber index by $\pi^{-1}$, which
  matches the semidirect/wreath-product structure.
- **Counterexample in Lean**: `Papers.arxiv_2212_07976.erratum_bang_componentwise_not_mulAction`
  and `Papers.arxiv_2212_07976.erratum_bang_componentwise_no_mulAction`
  (`Papers/arxiv-2212.07976/Games.lean`) exhibit a concrete negative game `twoNegGame` satisfying
  all standing assumptions (`isNegativeES_twoNegGame`) on which componentwise multiplication fails
  the left-action multiplication law.
- **Formalization**: `Papers.arxiv_2212_07976.Game.BangNeg` (`Papers/arxiv-2212.07976/Games.lean`) equips
  pairs $(\pi, (\alpha_i)_{i \in \mathbb{N}})$ with the wreath-product group law
  $$(\pi_1, \alpha_1) \cdot (\pi_2, \alpha_2) = (\pi_1 \circ \pi_2,\ i \mapsto \alpha_1(\pi_2(i)) \cdot \alpha_2(i)),$$
  under which `Papers.arxiv_2212_07976.Game.bang` satisfies all axioms of a game, including the
  distributive law formula of `fscd.tex` line 668.

### 2. Hereditary Conflict Closure in the Copycat Event Structure $\mathrm{cc}_A$ (`fscd.tex`, §5, lines 963–970)

- **Source statement (`arXiv:2212.07976v4`, §5, Definition of $\mathrm{cc}_A$, lines 963–970)**:
  The paper states that $\mathrm{cc}_A$ "has the same events as $A^\perp \parallel A$, and the same
  polarity and conflict relation", while defining $\leq_{\mathrm{cc}_A}$ as the transitive closure
  of $\leq_{A^\perp \parallel A}$ together with $\{((0, a), (1, a)) \mid \mathrm{pol}_A(a) = +\}$
  and $\{((1, a), (0, a)) \mid \mathrm{pol}_A(a) = -\}$.
- **Note**: In an event structure (`fscd.tex` line 244), conflict must be hereditary with
  respect to the causal order: if $x \leq y$ and $x \mathbin{\#} z$, then $y \mathbin{\#} z$. In
  $A^\perp \parallel A$, conflict holds only between events in the same component. Whenever $A$ has
  two conflicting positive events $a \mathbin{\#_A} b$ (or two conflicting negative events),
  $(0, a) \mathbin{\#_{A^\perp \parallel A}} (0, b)$ and $(0, a) \leq_{\mathrm{cc}_A} (1, a)$, yet
  $(1, a)$ and $(0, b)$ lie in opposite components and are not in conflict in $A^\perp \parallel A$.
  Note that finite configurations of $\mathrm{cc}_A$ are unaffected because any down-closed subset
  for $\leq_{\mathrm{cc}_A}$ containing $(1, a)$ already contains $(0, a)$ (cf. Rideau and Winskel,
  *Concurrent Strategies*, LICS 2011).
- **Counterexample in Lean**:
  `Papers.arxiv_2212_07976.erratum_copycat_raw_conflict_not_hereditary` and
  `Papers.arxiv_2212_07976.erratum_copycat_raw_conflict_no_eventStructure`
  (`Papers/arxiv-2212.07976/Copycat.lean`) show on the two-event positive conflict event structure
  `twoPosConflictES` that the raw conflict relation of $A^\perp \parallel A$ is not hereditary
  with respect to `copycatLE`.
- **Formalization**: `Papers.arxiv_2212_07976.copycatConflict` (`Papers/arxiv-2212.07976/Copycat.lean`)
  defines conflict on $\mathrm{cc}_E$ as the hereditary closure of $(E^\perp \parallel E).\mathrm{conflict}$
  along `copycatLE E`:
  $$x \mathbin{\#_{\mathrm{cc}_E}} y \iff \exists x' y',\ x' \leq_{\mathrm{cc}_E} x \land y' \leq_{\mathrm{cc}_E} y \land x' \mathbin{\#_{E^\perp \parallel E}} y'.$$
  This makes `copycatES E` a genuine `EventStructure`, induces the exact finite configurations
  characterized in Rideau--Winskel (`isConfig_copycatES_iff`), and makes `copycatStrategy A` and
  `uniformCopycat A` satisfy all strategy and uniformity axioms.

## Source & Attribution

- **Title**: *Bi-invariance for Uniform Strategies on Event Structures*
- **Author(s)**: Hugo Paquet
- **Copyright**: Copyright © 2022 Hugo Paquet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.07976 (`arXiv:2212.07976v4`); DOI: https://doi.org/10.46298/entics.10498; Electronic Notes in Theoretical Informatics and Computer Science, Volume 1 - Proceedings of MFPS XXXVIII (February 22, 2023) entics:10498
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_2212_07976` and depend only on standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, external megatheorems,
or conditional conjecture hypotheses.

The formalization covers all sections of `arXiv:2212.07976v4`:

1. **Motivating token game and uniform vs. non-uniform strategies (§1.1, `TokenExamples.lean`)**:
   the discrete token game `tokenGame` on `Polarity × ℕ` with `Neg = Pos = Equiv.Perm ℕ`, the three
   uniform strategies (`tokenStrat1Uniform`, `tokenStrat2Uniform`, `tokenStrat3Uniform`), and the
   two non-uniform strategies together with proofs that neither admits a uniformity structure
   (`tokenStrat4_not_uniform`, `tokenStrat5_not_uniform`).
2. **Event structures with polarity and positive/negative automorphisms (§1.2, §2.1–§2.2,
   `EventStructure.lean`)**: `EventStructure`, finite configurations `Config`, `PosExt` (`⊆⁺`) and
   `NegExt` (`⊆⁻`), morphisms `EventStructure.Hom` and local configuration bijections `localEquiv`,
   automorphisms `EventStructure.Aut`, negative and positive automorphisms/actions (`IsNegAut`,
   `IsPosAut`, `IsNegAction`, `IsPosAction`), dual, empty, parallel (`par`, `parConfigEquiv`), and
   exponential (`bang`) event structures, and the two-copy swap game (`swapES`, `swapAut`,
   `isNegAut_swapAut`, `not_isPosAut_swapAut`).
3. **Group monad algebras, group distributive laws, and bi-invariance algebras (§2, §2.2, §4.2,
   `DistributiveMonad.lean`)**: equivalence `writerAlgebraEquivTypeAction` between Eilenberg–Moore
   algebras of `writerTypeMonad G` and `G`-sets `TypeAction G`, `GroupDistLaw N P` combinators and
   their equivalences with Beck distributive laws (`GroupDistLaw.equivDistributiveLaw`) and
   Zappa–Szép matched pairs (`GroupDistLaw.equivMatchedPair`), dual/product/permuting-subgroup
   combinators, and equivalence `kleisliMonadAlgebraEquivBiInvariantAlgebra` between algebras over
   the lifted Kleisli monad `kleisliMonad` on `Kleisli (writerTypeMonad P)` and concrete
   bi-invariance algebras `BiInvariantAlgebra`.
4. **Games with bi-invariant group actions (§2.2–§2.3, `Games.lean`)**: `Game`, the Zappa–Szép
   action homomorphism `Game.zappaHom`, permuting subgroup factorization `Game.ofPermutingSubgroups`
   and uniqueness of `distLaw` for faithful actions (`Game.distLaw_eq_of_faithful`), dual games
   (`Game.dual`, `Game.dual_dual`), parallel composition (`Game.par`), and the exponential resource
   modality `\oc A` (`Game.BangNeg`, `Game.bang`).
5. **Strategies, strict and weak maps, and the Kleisli functor (§3, `Strategies.lean`)**:
   receptivity and courtesy (`IsStrategyMap`), `Strategy A`, `StrictStrategyMap`, `WeakStrategyMap`,
   global positive reindexing (`WeakStrategyMap.ofGlobal`, `WeakStrategyMap.ofGlobal_iff`), the
   category `Strategy A`, and the faithful (non-injective on objects) functor `stratToKleisliFunctor`
   into `Kleisli (writerTypeMonad A.Pos)`.
6. **Uniform strategies and the category $\mathrm{UStrat}(A)$ (§4.1–§4.3,
   `UniformStrategies.lean`)**: Opponent action `negActStrategy`, `Uniformity`, `UniformStrategy`,
   unfolded coherence laws (`Uniformity.diagram_comm`, `Uniformity.assoc_posIndex`,
   `Uniformity.assoc_mapConfig`), `UniformWeakMap`, the category `UniformStrategy A`, and the
   strictly commuting square of forgetful and algebra functors
   (`uniformToBiInvariantFunctor_comp_forget`, `uniformToKleisliAlgebraFunctor_comp_forget`).
7. **Copycat, lifting, co-lifting, and the exponential counit (§5, §5.1–§5.2, `Copycat.lean`)**:
   `copycatES`, `copycatStrategy`, functoriality `copycatHom`, `uniformCopycat`, strategy lifting
   `liftStrategy` and `uniformLiftStrategy`, the dual co-lifting remark (`coliftStrategy`,
   `uniformColiftStrategy`), and its concrete instantiation to the uniform exponential counit
   `\oc A ⇸ A` (`uniformBangCounit`, `twoNegBangCounit`).
8. **Connection to thin concurrent games (§6.1–§6.3, `ThinConcurrentGames.lean`,
   `LocalUniformity.lean`)**:
   `ConfigIso`, `IsoFamily`, `SymEventStructure`, `ThinConcurrentGame`, `symGroupIsoFamily`,
   `Game.toThinConcurrentGame`, composition closure `toThinConcurrentGame_mem_sym_iff_compClosure`,
   `SimStrategy`, induced strategy symmetries (`uniformIsoFamily`, `uniformSymHom`), the non-thin /
   non-`~`-receptive example (`twoMoveBiUniformStrat`, `nonlocal_not_thin`,
   `nonlocal_not_simReceptive`), a uniform strategy admitting no local uniformity structure
   (`exists_uniformStrategy_no_localUniformity`), local uniformity (`IsLocalUniform`,
   `UniformStrategy.toSimStrategy`, `isLocalUniform_uniformCopycat`), and weak maps of
   `~`-strategies (`SimWeakMap`, `UniformWeakMap.toSymHom`, `UniformWeakMap.exists_posSym`,
   `UniformWeakMap.toSimWeakMap`).

Informal background motivation in §1.2–§1.3 and §5.2 mentioning horizontal interaction/hiding
composition of general strategies and pseudo-comonad associativity 2-cells (explicitly left outside
the formal development of the source paper; see Remark in §1.2 and §6) is not formalized as
separate definitions.

## Module Map

| File | Paper Sections | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv-2212.07976.lean` | All | Top-level umbrella re-exporting all modules |
| `Papers/arxiv-2212.07976/DistributiveMonad.lean` | §2, §2.2, §4.2 | Writer monad algebras, `GroupDistLaw`, Beck distributive laws, Zappa–Szép matched pairs, `BiInvariantAlgebra` |
| `Papers/arxiv-2212.07976/EventStructure.lean` | §1.2, §2.1, §2.2 | `EventStructure`, `Config`, `PosExt`/`NegExt`, morphisms, automorphisms, `IsNegAut`/`IsPosAut`, `dual`/`par`/`bang`, swap example |
| `Papers/arxiv-2212.07976/Games.lean` | §2.2, §2.3 | `Game`, `zappaHom`, permuting subgroups, `dual`, `par`, `BangNeg`, `bang`, local reindexing |
| `Papers/arxiv-2212.07976/Strategies.lean` | §3 | `IsStrategyMap`, `Strategy`, `StrictStrategyMap`, `WeakStrategyMap`, `stratToKleisliFunctor` |
| `Papers/arxiv-2212.07976/UniformStrategies.lean` | §4.1–§4.3 | `negActStrategy`, `Uniformity`, `UniformStrategy`, `UniformWeakMap`, algebra functors |
| `Papers/arxiv-2212.07976/Copycat.lean` | §5, §5.1, §5.2 | `copycatES`, `copycatStrategy`, `uniformCopycat`, `uniformLiftStrategy`, `uniformColiftStrategy`, `uniformBangCounit` |
| `Papers/arxiv-2212.07976/ThinConcurrentGames.lean` | §6.1–§6.2 | `ConfigIso`, `IsoFamily`, `ThinConcurrentGame`, `Game.toThinConcurrentGame`, `SimStrategy`, `uniformIsoFamily` |
| `Papers/arxiv-2212.07976/LocalUniformity.lean` | §6.2–§6.3 | `nonlocal_not_thin`, `nonlocal_not_simReceptive`, `IsLocalUniform`, `UniformStrategy.toSimStrategy`, `exists_uniformStrategy_no_localUniformity`, `SimWeakMap`, `UniformWeakMap.toSimWeakMap` |
| `Papers/arxiv-2212.07976/TokenExamples.lean` | §1.1 | `tokenGame`, uniform strategies `tokenStrat1`–`tokenStrat3`, non-uniform strategies `tokenStrat4`–`tokenStrat5` |
| `## Formalization Notes` | §2.2, §5 | Statement discrepancies, counterexamples, and repairs |
