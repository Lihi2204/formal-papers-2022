# A Proof of the Borel Completeness of Torsion Free Abelian Groups (`arXiv:2202.07452v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of **Michael C. Laskowski and Douglas S. Ulrich**,
*A proof of the Borel completeness of torsion free abelian groups*, `arXiv:2202.07452v1` (2022).
All definitions, intermediate claims, propositions, lemmas, and headline theorems of the paper are
formalized inside `namespace Papers.arxiv_2202_07452` and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Title**: *A proof of the Borel completeness of torsion free abelian groups*
- **Authors**: Michael C. Laskowski, Douglas S. Ulrich
- **Source**: `arXiv:2202.07452v1` (`https://arxiv.org/abs/2202.07452`)

None.

## Source & Attribution

- **Title**: *A proof of the Borel completeness of torsion free abelian groups*
- **Author(s)**: Michael C. Laskowski, Douglas S. Ulrich
- **Copyright**: Copyright © 2022 Michael C. Laskowski, Douglas S. Ulrich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.07452 (`arXiv:2202.07452`, `arXiv:2202.07452v1`); arXiv math.LO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

The paper establishes that the isomorphism relation on countable torsion-free abelian groups
($\mathrm{TFAB}$) is Borel complete (and hence Borel bireducible with the isomorphism relations on
countable abelian groups and on countable tagged abelian groups), proceeding in two parts:

1. **Section 3 — Borel Completeness of Tagged Abelian Groups (, `main.tex:315-707`)**:
   - **Proposition 3.3 (, `main.tex:348-462`)**: Constructs a tagged abelian group
     $M$ on universe $\bigoplus_\omega \mathbb{F}_2$ (`ℕ →₀ ZMod 2`) whose complement
     $X = M \setminus \bigcup_{n \in \omega} U_n^M$ is an $\mathbb{F}_2$-basis of $M$, together with
     an equivalence relation $E$ on $X$ with infinitely many classes such that every permutation
     $h \in \mathrm{Sym}(X / E)$ lifts to an automorphism $\sigma \in \mathrm{Aut}(M)$. The proof builds
     the finite classes $K_0$ (`FinTaggedF2Structure`) and $K$ (`FinTaggedF2EqStructure`), proves
     disjoint amalgamation for $K_0$ and strong disjoint amalgamation for $K$, and constructs $M$ as
     a countable $K$-limit (`herringGroup`) where Claim 1 (`herring_claim1_quotient_infinite`) and
     Claim 2 (`herring_claim2_liftsToAut`) hold by back-and-forth step extensions.
   - **Proposition 3.4 (, `main.tex:546-665`)**: Doubles $M$ into a tagged abelian
     group $N = M \oplus M$ on universe $\bigoplus_\omega \mathbb{F}_2 \oplus \bigoplus_\omega \mathbb{F}_2$
     with distinguished subgroups $V_0^N, V_1^N, W_0^N = \langle T \rangle, W_1^N = \langle Q \rangle,
     V_{0,n}^N, V_{1,n}^N$. Proves Claim 1 (`lift_claim1_unique_proj`), the permutation-lifting
     property (`lift_liftsToAut`), and Claim 2(i)–(iv) (`lift_claim2_i_kStar_map`,
     `lift_claim2_i_kStar_iff`, `lift_claim2_ii_isAutInvariantSetoid_E1`,
     `lift_claim2_iii_W1_inter_X1_eq_Q`, `lift_claim2_iv_isAutInvariantSetoid_E0`).
   - **Theorem 3.1 (, `main.tex:318-320, 676-707`)**: Encodes any countable simple
     graph $G \in \mathrm{SimpleGraph.CountableGraphSpace}$ into the expanded tagged abelian group
     $N(G) = (N, U_+(G))$ where $U_+(G) = \langle Z_G \rangle$, proves that
     $G \simeq_g H \iff N(G) \simeq N(H)$ (`graphIso_to_codedTaggedGroupIso`,
     `codedTaggedGroupIso_to_graphIso`) and that $G \mapsto N(G)$ is continuous
     (`continuous_graphToStructureCode`), and concludes via Friedman–Stanley graph Borel
     completeness (`SimpleGraph.isBorelCompleteForStructures_countableGraphIsoSetoid`) that both
     `countableF2TaggedAbelianGroupSet` and `countableTaggedAbelianGroupSet` are Borel complete.

2. **Section 2 — The Shelah–Ulrich Reduction to $\mathrm{TFAB}$ (, `main.tex:253-280`)**:
   - **Theorem 22 of `[ShU]` (`main.tex:275`)**: Free resolution cover
     $\Omega_{\omega,\emptyset}^- \le_B \Omega_{\omega,\emptyset}$ replacing the ambient abelian
     group by $\bigoplus_\omega \mathbb{Z}$ (`freeCoverTaggedGroup`,
     `nonempty_iso_freeCoverTaggedGroup_iff`, `borelReducible_omegaMinusSet_omegaSet`).
   - **Lemma 17 of `[ShU]` (`main.tex:276`)**: Pure subgroup cover
     $\Omega_{\omega,\emptyset} \le_B \Omega_{\omega,\emptyset}^p$ replacing distinguished subgroups
     by pure subgroups (`pureCoverTaggedGroup`, `isPureSubgroup_pureCoverTaggedGroup`,
     `nonempty_iso_pureCoverTaggedGroup_iff`, `borelReducible_omegaSet_omegaPureSet`).
   - **Lemma 19 of `[ShU]` (`main.tex:277-278`)**: Prime-localization reduction
     $\Omega_{\omega,\emptyset}^p \le_B \mathrm{TFAB}$ using distinct primes
     $p_0, p_1, p_2, q_n, r_n$ inside $\bigoplus_\omega \bigoplus_\omega \mathbb{Q}$ and recovering
     the base lattice and pure distinguished subgroups via $p^\infty$-divisibility
     (`tfabSubgroup`, `isPInfDivisible_lattice_iff`, `isPInfDivisible_subgroup_iff`,
     `nonempty_addEquiv_tfabSubgroup_iff`, `borelReducible_omegaPureSet_countableTFABSet`).
   - **Theorem 2.1 [Shelah–Ulrich] (`main.tex:257-259`)**: Combines the composed Borel reduction
     $\Omega_{\omega,\emptyset}^- \le_B \mathrm{TFAB}$ with Theorem 3.1 to prove that
     `countableTFABSet` and `countableAbelianGroupSet` are Borel complete and that the isomorphism
     relations on countable Tagged Abelian Groups, Abelian Groups, and Torsion-Free Abelian Groups
     are mutually Borel bireducible (`theorem_2_1_shelah_ulrich`).

## Module Map

| File | Description |
|:--- |:--- |
| `Papers/arxiv_2202_07452/Defs.lean` | Language definitions (`addGroupLanguage`, `taggedLanguage`), `TaggedAbelianGroup`, Remark 1.2, `IsAutInvariantSet`, `IsAutInvariantSetoid`, Definition 3.2 (`LiftsToAut`), and `StructureCode` encoding |
| `Papers/arxiv_2202_07452/CodingSpaces.lean` | Borel classes `countableAbelianGroupSet`, `countableTFABSet`, `countableTaggedAbelianGroupSet` (`omegaMinusSet`), `countableF2TaggedAbelianGroupSet`, `omegaSet`, and `omegaPureSet`, with measurability and isomorphism-invariance proofs |
| `Papers/arxiv_2202_07452/Herring.lean` | Classes $K_0$ (`FinTaggedF2Structure`) and $K$ (`FinTaggedF2EqStructure`), disjoint amalgamation (`K0_disjoint_amalgamation`, `K_strong_disjoint_amalgamation`), $K$-limit `herringGroup`, Claims 1 & 2, and Proposition 3.3 |
| `Papers/arxiv_2202_07452/LiftEngine.lean` | Doubling engine $N = M \oplus M$ (`HerringDatum.liftEngineGroup`), Claim 1 (`lift_claim1_unique_proj`), lifting (`lift_liftsToAut`), Claim 2(i)–(iv), linear independence of $X_0 \cup X_1$, and Proposition 3.4 |
| `Papers/arxiv_2202_07452/BorelCompleteness.lean` | Graph-coding subgroups $Z_G$ and $U_+(G)$, expanded group $N(G)$, forward/backward isomorphism equivalence, continuity of $G \mapsto N(G)$, and Theorem 3.1 |
| `Papers/arxiv_2202_07452/ShelahUlrichHelpers.lean` | Algebraic constructions and isomorphism equivalences for Theorem 22 (`freeCoverTaggedGroup`) and Lemma 17 (`pureCoverTaggedGroup`) of `[ShU]`, plus prime-localization helpers in $\bigoplus_\omega \mathbb{Q}$ |
| `Papers/arxiv_2202_07452/ShelahUlrich.lean` | Construction of $G(M) \le \bigoplus_\omega \bigoplus_\omega \mathbb{Q}$ (`tfabSubgroup`), $p^\infty$-divisibility characterizations (`isPInfDivisible_lattice_iff`, `isPInfDivisible_subgroup_iff`), and Lemma 19 of `[ShU]` (`nonempty_addEquiv_tfabSubgroup_iff`) |
| `Papers/arxiv_2202_07452/ShelahUlrichBorel.lean` | Borel measurable `StructureCode` reductions for Theorem 22, Lemma 17, and Lemma 19 of `[ShU]`, and unconditional Theorem 2.1 (`theorem_2_1_shelah_ulrich`) |
| `Papers/arxiv_2202_07452.lean` | Root umbrella module re-exporting all submodules |

## Source-to-Lean Fidelity Table

| Paper Item | Source Location (`main.tex`) | Lean Declaration (`namespace Papers.arxiv_2202_07452`) | Module | Carrier / Codomain | Hypotheses | Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Definition 1.1 (Tagged abelian group) | `main.tex:230-233` | `TaggedAbelianGroup`, `countableTaggedAbelianGroupSet` | `Defs.lean`, `CodingSpaces.lean` | `TaggedAbelianGroup M`, `Set (StructureCode taggedLanguage ℕ)` | `[AddCommGroup M]` | Countably many distinguished subgroups $(U_n)_{n \in \omega}$ |
| Remark 1.2 | `main.tex:237-243` | `TaggedAbelianGroup.reindex`, `TaggedAbelianGroup.expandOne`, `TaggedAbelianGroup.expandOne_iso_iff`, `TaggedAbelianGroup.expandCountable` | `Defs.lean` | `TaggedAbelianGroup M` | `[AddCommGroup M]` | Reindexing and expanding distinguished subgroups preserves Borel coding |
| Theorem 22 of `[ShU]` | `main.tex:275` | `freeCoverTaggedGroup`, `nonempty_iso_freeCoverTaggedGroup_iff`, `borelReducible_omegaMinusSet_omegaSet` | `ShelahUlrichHelpers.lean`, `ShelahUlrichBorel.lean` | `(classIsoSetoid omegaMinusSet).BorelReducible (classIsoSetoid omegaSet)` | None | Free resolution cover onto $\bigoplus_\omega \mathbb{Z}$ (`ℕ →₀ ℤ`) |
| Lemma 17 of `[ShU]` | `main.tex:276` | `pureCoverTaggedGroup`, `isPureSubgroup_pureCoverTaggedGroup`, `nonempty_iso_pureCoverTaggedGroup_iff`, `borelReducible_omegaSet_omegaPureSet` | `ShelahUlrichHelpers.lean`, `ShelahUlrichBorel.lean` | `(classIsoSetoid omegaSet).BorelReducible (classIsoSetoid omegaPureSet)` | None | Pure subgroup cover on $\bigoplus_\omega \mathbb{Z}$ |
| Lemma 19 of `[ShU]` | `main.tex:277-278` | `tfabSubgroup`, `nonempty_addEquiv_tfabSubgroup_iff`, `borelReducible_omegaPureSet_countableTFABSet` | `ShelahUlrich.lean`, `ShelahUlrichBorel.lean` | `(classIsoSetoid omegaPureSet).BorelReducible (classIsoSetoid countableTFABSet)` | Pure subgroups (`IsPureSubgroup`) | Prime-localization subgroup of $\bigoplus_\omega \bigoplus_\omega \mathbb{Q}$ |
| Theorem 2.1 [Shelah–Ulrich] | `main.tex:257-259` | `theorem_2_1_shelah_ulrich`, `isBorelCompleteClass_countableTFABSet`, `isBorelCompleteClass_countableAbelianGroupSet` | `ShelahUlrichBorel.lean` | `IsBorelCompleteClass countableTFABSet`, `Setoid.BorelBireducible` | None | Unconditional Borel completeness of $\mathrm{TFAB}$ and Abelian Groups and mutual Borel bireducibility |
| Theorem 3.1 | `main.tex:318-320, 676-707` | `theorem_3_1_taggedAbelianGroups_borelComplete`, `isBorelCompleteClass_countableTaggedAbelianGroupSet`, `isBorelCompleteClass_countableF2TaggedAbelianGroupSet` | `BorelCompleteness.lean` | `IsBorelCompleteClass countableTaggedAbelianGroupSet` | None | Continuous reduction from `SimpleGraph.CountableGraphSpace` via $G \mapsto N(G)$ |
| Aut-invariance of $U_n^M$ and $X^M$ | `main.tex:331-333` | `TaggedAbelianGroup.isAutInvariantSet_subgroup`, `TaggedAbelianGroup.isAutInvariantSet_complementUnion` | `Defs.lean` | `TaggedAbelianGroup.IsAutInvariantSet` | `[AddCommGroup M]` | Distinguished subgroups and $X^M = M \setminus \bigcup_n U_n^M$ are $\mathrm{Aut}(M)$-invariant |
| Definition 3.2 (Lifting to $\mathrm{Aut}(M)$) | `main.tex:340-346` | `TaggedAbelianGroup.LiftsToAut` | `Defs.lean` | `Prop` | `[AddCommGroup M]`, `E : Setoid X`, `h : Equiv.Perm (Quotient E)` | Existence of $\sigma \in \mathrm{Aut}(M)$ fixing $X$ setwise and inducing $h$ on $X / E$ |
| Proposition 3.3, $K_0$ disjoint amalgamation | `main.tex:368-389` | `FinTaggedF2Structure`, `K0_disjoint_amalgamation` | `Herring.lean` | `FinTaggedF2Structure` | `A.IsSubstructure B`, `A.IsSubstructure C`, `B.coords ∩ C.coords = A.coords` | Free amalgamation $U_n^D = \langle U_n^B \cup U_n^C \rangle$ |
| Proposition 3.3, $K$ strong disjoint amalgamation | `main.tex:403-416` | `FinTaggedF2EqStructure`, `K_strong_disjoint_amalgamation` | `Herring.lean` | `FinTaggedF2EqStructure` | Compatible equivalence extension $E^*$ on $X^B \cup X^C$ | Strong disjoint amalgamation for $K$ |
| Proposition 3.3, Claim 1 | `main.tex:423-429` | `herring_claim1_quotient_infinite` | `Herring.lean` | `Infinite (Quotient herringSetoid)` | None | Infinitely many $E$-classes via one-point extension into fresh class |
| Proposition 3.3, Claim 2 | `main.tex:432-461` | `herring_claim2_liftsToAut` | `Herring.lean` | `herringGroup.LiftsToAut herringSetoid h` | `h : Equiv.Perm (Quotient herringSetoid)` | Back-and-forth lifting of any permutation of $X / E$ |
| Proposition 3.3 | `main.tex:348-353` | `proposition_3_3_herring`, `canonicalHerringDatum` | `Herring.lean`, `BorelCompleteness.lean` | `HerringDatum` on `ℕ →₀ ZMod 2` | None | Tagged abelian group $M$ on $\bigoplus_\omega \mathbb{F}_2$ with basis $X$ and lifting relation $E$ |
| Proposition 3.4, Claim 1 | `main.tex:584-601` | `HerringDatum.lift_claim1_unique_proj` | `LiftEngine.lean` | `∃! w, w ∈ H.W0Subgroup ∧ w.2 = z.1.2` | `H : HerringDatum`, `z : H.X1Set` | Unique element of $W_0^N = \langle T \rangle$ projecting to $z \in X_1$ lies in $T$ |
| Proposition 3.4(3) (Lifting to $\mathrm{Aut}(N)$) | `main.tex:618-635` | `HerringDatum.lift_liftsToAut` | `LiftEngine.lean` | `H.liftEngineGroup.LiftsToAut H.E0Setoid h` | `H : HerringDatum`, `h : Equiv.Perm (Quotient H.E0Setoid)` | Lifting $h \in \mathrm{Sym}(X_0 / E_0)$ via $\sigma = (\sigma_0, \sigma_1) \in \mathrm{Aut}(N)$ |
| Proposition 3.4, Claim 2(i)–(iv) | `main.tex:640-662` | `HerringDatum.lift_claim2_i_kStar_map`, `HerringDatum.lift_claim2_i_kStar_iff`, `HerringDatum.lift_claim2_ii_isAutInvariantSetoid_E1`, `HerringDatum.lift_claim2_iii_W1_inter_X1_eq_Q`, `HerringDatum.lift_claim2_iv_isAutInvariantSetoid_E0` | `LiftEngine.lean` | `IsAutInvariantSetoid`, `IsAutInvariantSet` | `H : HerringDatum` | Equivariance of $k^*$, invariance of $E_1$, $W_1^N \cap X_1 = Q$, and invariance of $E_0$ |
| Proposition 3.4 | `main.tex:546-557` | `HerringDatum.proposition_3_4_of_herringDatum`, `proposition_3_4_lift` | `LiftEngine.lean`, `BorelCompleteness.lean` | `TaggedAbelianGroup EngineCarrier` | None | Doubling tagged abelian group $N$ on $\bigoplus_\omega \mathbb{F}_2 \oplus \bigoplus_\omega \mathbb{F}_2$ |
