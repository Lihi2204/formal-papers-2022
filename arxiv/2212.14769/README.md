# Iséki spaces of semirings (`arXiv:2212.14769v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Amartya Goswami's *Iséki spaces of semirings* (`arXiv:2212.14769v3`; *Bollettino dell'Unione Matematica Italiana* 16 (2023), 677–686).

## Source & Attribution

- **Title**: *Is\'{e}ki spaces of semirings*
- **Author(s)**: Amartya Goswami
- **Copyright**: Copyright © 2022 Amartya Goswami (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.14769 (`arXiv:2212.14769v3`); Bollettino dell'Unione Matematica Italiana 16(2023) 677-686
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, lemmas, theorems, and corollaries of Sections 2 and 3 of `iss.tex` (`arXiv:2212.14769v3`). Every declaration is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using canonical `Mathlib` and `PaperLib` carriers (`Ideal S`, `CommSemiring S`, `CommRing R`, `RingHom.ker`, `TopologicalSpace`, `Topology.WithLower`, `PrimeSpectrum`, `MaximalSpectrum`, `BoolSemifield`, and `Polynomial (ZMod 2) ⧸ Ideal.span {Polynomial.X}`), and all paper-specific definitions, theorems, and instances live inside `namespace Papers.arxiv_2212_14769`.

Five Section 3 statements whose literal compiled formulations admit counterexamples on commutative semirings or rings are paired with compiling counterexamples in `Counterexamples.lean` and sharp repaired theorems in `CompactnessAndSobriety.lean`, `ConnectednessAndMaps.lean`, and `RangeDensity.lean`; see `## Formalization Notes` below.

## Formalization Notes

All references below are to the compiled LaTeX source `iss.tex` (`arXiv:2212.14769v3`). Each item records the literal compiled formulation, a compiling Lean 4 counterexample in [`Counterexamples.lean`](Papers/arxiv_2212_14769/Counterexamples.lean), and the corresponding sharp repaired statement proved in the main modules.

1. **Sobriety characterization (, eq. `(\ref{soc})`, `iss.tex:216–231`)**:
   - Literal compiled claim:  states that an Iséki space $\sigma_{\mathfrak{S}}$ is sober iff $\mathfrak{a}^{\uparrow} \supseteq \bigcap_{\mathfrak{a} \subseteq \mathfrak{x},\,\mathfrak{x} \in \sigma_{\mathfrak{S}}} \mathfrak{x}^{\uparrow}$ for every nonempty irreducible subbasic closed set $\mathfrak{a}^{\uparrow}$.
   - Divergence: whenever $\mathfrak{a}^{\uparrow} \neq \emptyset$, picking any $\mathfrak{x}_0 \in \mathfrak{a}^{\uparrow}$ gives $\bigcap_{\mathfrak{a} \subseteq \mathfrak{x} \in \sigma_{\mathfrak{S}}} \mathfrak{x}^{\uparrow} \subseteq \mathfrak{x}_0^{\uparrow} \subseteq \mathfrak{a}^{\uparrow}$ unconditionally (`sInter_upCone_subset_upCone`). The proof at `iss.tex:229` instead uses $\bigcap\{\mathfrak{s} \in \sigma_{\mathfrak{S}} \mid \mathfrak{a} \subseteq \mathfrak{s}\} \in \sigma_{\mathfrak{S}}$.
   - Counterexample & repair: `Papers.arxiv_2212_14769.not_quasiSober_maximalSpectrum_int` shows `IsekiSpace ℤ (maximalSpectrumSet ℤ)` is not quasi-sober while `literal_sobriety_condition_maximalSpectrum_int` verifies `(\ref{soc})` on it. `quasiSober_iff_sInf_mem_of_isIrreducible_upCone` and `existsUnique_isGenericPoint_iff_sInf_mem_of_isIrreducible_upCone` prove the sharp characterization via `sInf {x : Ideal S | x ∈ σ ∧ a ≤ x} ∈ σ`.

2. **$T_1$ characterization (`iss.tex:303–310`)**:
   - Literal compiled claim: the theorem at `iss.tex:303–305` states that $\sigma_{\mathfrak{S}}$ is $T_1$ iff $\sigma_{\mathfrak{S}}$ is the set of all maximal ideals of $\mathfrak{S}$.
   - Divergence: the proof only shows $\sigma_{\mathfrak{S}} \subseteq \mathrm{Max}(\mathfrak{S})$ when $\sigma_{\mathfrak{S}}$ is $T_1$; any inclusion antichain $\sigma$ yields a $T_1$ Iséki space even when $\mathrm{Max}(\mathfrak{S}) \not\subseteq \sigma$.
   - Counterexamples & repair: `t1Space_singleton_bot_int`, `singleton_bot_ne_maximalSpectrumSet_int`, `t1Space_singleton_two_int`, and `singleton_two_ne_maximalSpectrumSet_int` exhibit singleton $T_1$ spectra over `ℤ` distinct from `maximalSpectrumSet ℤ`. `t1Space_iff_antichain` characterizes $T_1$ Iséki spaces unconditionally as inclusion antichains, and `t1Space_iff_eq_maximalSpectrumSet_of_subset` proves `T1Space (IsekiSpace S σ) ↔ σ = maximalSpectrumSet S` under `maximalSpectrumSet S ⊆ σ` and `(⊤ : Ideal S) ∉ σ`.

3. **Discrete Noetherian implies Artinian corollary (`iss.tex:312–314`)**:
   - Literal compiled claim: if $\mathfrak{S}$ is a Noetherian ring and $\sigma_{\mathfrak{S}}$ is discrete, then $\mathfrak{S}$ is Artinian.
   - Divergence: a discrete spectrum omitting non-maximal prime ideals need not force Krull dimension $0$.
   - Counterexample & repair: for `LocTwo := Localization.AtPrime (Ideal.span {(2 : ℤ)})`, `isNoetherianRing_localizationAtPrimeTwo` and `discreteTopology_maximalSpectrum_localizationAtPrimeTwo` hold while `not_isArtinianRing_localizationAtPrimeTwo` disproves Artinianness. `isArtinianRing_of_t1Space_of_primeSpectrumSet_subset` and `isArtinianRing_of_discreteTopology_of_primeSpectrumSet_subset` prove the repaired corollary under `primeSpectrumSet S ⊆ σ`.

4. **Surjective homomorphism pullback homeomorphism ((2) and quotient corollary, `iss.tex:330, 342–353, 360–363`)**:
   - Literal compiled claim: for any spectrum $\sigma_{\mathfrak{S}}$ satisfying contraction and any surjective semiring homomorphism $\phi \colon \mathfrak{S} \to \mathfrak{S}'$, $\sigma_{\mathfrak{S}'}$ is homeomorphic to $\mathrm{Ker}(\phi)^{\uparrow}$ (and similarly for $\mathfrak{S} \to \mathfrak{S}/\mathfrak{x}$).
   - Divergence: contraction and surjectivity guarantee that `comap φ hφ` is a topological embedding (`isEmbedding_comap_of_surjective`), not necessarily surjective onto `upCone σ (RingHom.ker φ)`: over non-ring semirings ideals containing `RingHom.ker φ` need not descend to the quotient, and even over commutative rings pushforwards along `φ` need not remain in `σ'`.
   - Counterexamples & repair: `not_homeomorph_proper_natCastZModTwo` (for `Nat.castRingHom (ZMod 2) : ℕ →+* ZMod 2` and `properSpectrumSet`) and `not_homeomorph_prime_ofZeroSumFreeDomain_nat` (for `BoolSemifield.ofZeroSumFreeDomain (R := ℕ) : ℕ →+* BoolSemifield` with `RingHom.ker = ⊥` and `primeSpectrumSet`) refute the unqualified claim. Over commutative rings, under pushforward preservation above `RingHom.ker φ`, `homeomorphUpConeKerOfSurjective` and `quotientHomeomorphUpCone` establish the homeomorphisms, verified unconditionally for `properSpectrumSet`, `primeSpectrumSet`, `maximalSpectrumSet`, `primarySpectrumSet`, and `radicalSpectrumSet`.

5. **Backward range density ((3) / , `iss.tex:332, 354–358`)**:
   - Literal compiled claim: for any contracting spectrum, $\phi_*(\sigma_{\mathfrak{S}'})$ is dense in $\sigma_{\mathfrak{S}}$ iff $\mathrm{Ker}(\phi) \subseteq \bigcap_{\mathfrak{s} \in \sigma_{\mathfrak{S}}} \mathfrak{s}$, and `iss.tex:358` remarks that for prime ideals this inclusion becomes equality.
   - Divergence: `ker_le_sInf_of_denseRange` holds for every contracting spectrum, and the full equivalence holds for `primeSpectrumSet`, `radicalSpectrumSet`, and `properSpectrumSet`, but the converse fails for general contracting spectra such as `primarySpectrumSet`. Moreover, for `primeSpectrumSet` the condition remains `RingHom.ker φ ≤ sInf (primeSpectrumSet S)` rather than equality.
   - Counterexamples & repair: `not_denseRange_comap_primary_injRingHom` refutes the converse for `primarySpectrumSet` via `injRingHom`, and `denseRange_and_ker_ne_sInf_prime_zmod4` refutes the `iss.tex:358` equality remark on `RingHom.id (ZMod 4)`. `denseRange_comap_primeSpectrum_iff`, `denseRange_comap_radicalSpectrum_iff`, and `denseRange_comap_properSpectrum_iff` (with nilradical and zero-kernel corollaries) prove the full equivalences.

6. **Minor notation conventions**:
   - In (1) (`iss.tex:141`), $\mathfrak{o}^{\uparrow} = \mathfrak{S}$ denotes the full Iséki space $\sigma_{\mathfrak{S}}$ (`upCone_bot : upCone σ ⊥ = Set.univ`).
   - In (5) (`iss.tex:149`), "a spectrum $\sigma_{\mathfrak{S}}$ is a radical ideal" means every ideal in $\sigma_{\mathfrak{S}}$ is radical (`forall_isRadical_iff_upCone_radical_eq`).

## Module Overview

| Module | Source sections | Main contents |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2212_14769/Defs.lean) | Section 2, Section 3 | `IsIrreducibleIdeal`, `semiringJacobson`, nine distinguished proper spectra, `IsekiSpace`, `upCone`, `closedSubbasis`, `StronglyDisconnects`, `IsContractingHom`, and `comap` |
| [Preliminaries.lean](Papers/arxiv_2212_14769/Preliminaries.lean) | Section 2, Section 3 | Ideal-theoretic preliminaries, upper-cone calculus, $T_0$ separation, contraction lemmas, and canonical topological bridges (`toWithLower`, `homeomorphSubtypeWithLower`, `homeomorphPrimeSpectrum`, `homeomorphMaximalSpectrum`) |
| [CompactnessAndSobriety.lean](Papers/arxiv_2212_14769/CompactnessAndSobriety.lean) | Section 3 (, , $T_1$ & Artinian results) | Alexander-subbase quasi-compactness, finitely generated proper spectrum converse, Noetherianity, repaired sobriety characterization and consequences, $T_1$ characterization, and repaired Artinian ring corollary |
| [ConnectednessAndMaps.lean](Papers/arxiv_2212_14769/ConnectednessAndMaps.lean) | Section 3 (, , (1)–(2), , quotient corollary) | Strong disconnectivity and nontrivial idempotents, irreducibility and connectedness criteria, continuous `comap`, surjective embeddings, and closed ring quotient homeomorphisms |
| [RangeDensity.lean](Papers/arxiv_2212_14769/RangeDensity.lean) | Section 3 ((3), ) | General closure bound `ker_le_sInf_of_denseRange` and full range-density equivalences for prime, radical, and proper spectra |
| [Counterexamples.lean](Papers/arxiv_2212_14769/Counterexamples.lean) | Section 3 discrepancies & intended-domain witnesses | Compiling disproofs of the literal Section 3 discrepancies (using `BoolSemifield` and canonical quotients) plus concrete witnesses on `ℕ`, `ZMod 6`, and `ℤ` |
| [../arxiv-2212.14769.lean](Papers/arxiv_2212_14769/) | Umbrella | Re-exports all six paper modules |
