# Cohomology in Constraint Satisfaction and Structure Isomorphism

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.MFCS.2022.75`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Adam Ó Conghaile, *Cohomology in Constraint Satisfaction and Structure
Isomorphism* (LIPIcs MFCS 2022, Article 75). All formalized results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and
zero external axioms.

## Source & Attribution

- **Title**: *Cohomology in Constraint Satisfaction and Structure Isomorphism*
- **Author(s)**: Adam Ó Conghaile
- **Copyright**: Copyright © Adam Ó Conghaile (retained under CC BY 4.0).
- **Source**: `lipics-mfcs-2022-75`; DOI: https://doi.org/10.4230/LIPIcs.MFCS.2022.75; LIPIcs MFCS 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.lipics_mfcs_2022_75` across the following modules:

- `Papers/lipics_mfcs_2022_75/Defs.lean`: Poset `SubsetsLE A k`, partial homomorphisms
  `PartialHom`, partial isomorphisms `PartialIso`, presheaves `homPresheaf`, `isoPresheaf`,
  `localHomPresheaf`, `localIsoPresheaf`, the `Subpresheaf` complete lattice, `k`-consistency
  (`KConsistent`), `k`-Weisfeiler–Leman (`KWLEquiv`), `ℤ`-global sections (`ZGlobalSection`),
  and the cohomological algorithms `CohomKConsistent` (Definition 4) and `CohomKWLEquiv`
  (Definition 6).
- `Papers/lipics_mfcs_2022_75/PresheafGames.lean`: Observation 1, Lemma 2 (plus sharpness
  counterexamples for `k = 0` and `k = 1`), Proposition 3, fixpoint characterizations of
  `KConsistent` and `KWLEquiv`, and bridges to `Cslib` / `CslibFrontier` bijective pebble games
  and `C^k` counting logic (`KWLEquiv.bijPebbleWinsForever`, `KWLEquiv.realize_countingFormula_iff`).
- `Papers/lipics_mfcs_2022_75/CohomologyAlgorithms.lean`: Gluing identities for `ℤ`-global
  sections, fixpoint equivalence for `CohomKConsistent` and `CohomKWLEquiv`, Proposition 5
  (transitivity of `→_k^ℤ`), and Observation 7 (implication `≡_k^ℤ → →_k^ℤ` and symmetry).
- `Papers/lipics_mfcs_2022_75/AffineCSP.lean`: Ring representations (`RingRepresentation`,
  `HasRingRepresentation`), Theorem 8 (`cohomKConsistent_iff_hom_of_ringRepresentation`), strict
  separation between `→_k` and `→_3^ℤ` on finite 3-XOR instances, and non-vacuity witnesses.
- `Papers/lipics_mfcs_2022_75/CFI.lean`: Generalized Cai–Fürer–Immerman structures `CFIStruct`,
  Fact 9 (`nonempty_equiv_cfiStruct_iff_sum_eq` + disconnected counterexample), Theorem 12
  (`cohomKWLEquiv_cfiStruct_iff_iso`, `exists_k_cohomKWLEquiv_cfiStruct_iff_iso`), and closure
  of the CFI property under `≡_2^ℤ` (`hasCFIProperty_of_cohomKWLEquiv`).
- `Papers/lipics_mfcs_2022_75/CFISeparation.lean`: Proof that non-isomorphic CFI structures on
  `K_{2k+4}` are `k`-WL equivalent (`cfiStruct_kWLEquiv_complete`) and indistinguishable by all
  `C^k` counting sentences (`exists_cfiStruct_kWLEquiv_not_cohomKWLEquiv`), Theorem 10 on
  Fixed-Point Logic with Counting (`cfiStruct_fpc_equiv_two`,
  `exists_cfiStruct_fpc_equiv_not_cohomKWLEquiv`, `cfiProperty_not_fpc_definable`), and
  `theorem12_nonvacuous`.
- `Papers/lipics_mfcs_2022_75/CFIRankLogicSeparation.lean`: Theorem 11 (Lichter's Rank Logic
  indistinguishability over `ℤ_{2^i}`) via reduction to `PaperLib.FiniteModelTheory`
  (`cfiStruct_fpRk_equiv`, `exists_cfiStruct_fpRk_equiv_not_cohomKWLEquiv`,
  `cfiProperty_not_fpRk_definable`).

## Main Results

| Source Item | Lean Declaration(s) (in `Papers.lipics_mfcs_2022_75`) | Notes |
| :--- | :--- | :--- |
| Observation 1 (`paper.md:L105`) | `homEquivGlobalSection`, `nonempty_hom_iff_globalSection`, `nonempty_equiv_iff_globalSection` | Bijection between global homomorphisms/isomorphisms and global sections of `H(A, B)` / `I(A, B)` |
| Lemma 2 (`paper.md:L110`) | `nonempty_hom_iff_localGlobalSection`, `nonempty_equiv_iff_localGlobalSection`, `lemma2_csp_counterexample_zero`, `lemma2_si_counterexample_one` | Global sections of `H_k(A, B)` (for `1 ≤ k`, `HasArityLE L k`) and `I_k(A, B)` (for `2 ≤ k`, `HasArityLE L k`); sharpness at `k = 0, 1` |
| Proposition 3 (`paper.md:L125`) | `positionalStrategyEquivFlasqueSubpresheaf`, `coflasquification_isFlasque`, `kConsistent_iff_coflasquification_nonempty` | Bijection between positional pebble strategies and flasque subpresheaves of `H_k(A, B)` |
| Section 3.3.2 (`paper.md:L131`) | `kWLEquiv_iff_wlFixpoint_nonempty`, `KWLEquiv.bijPebbleWinsForever`, `KWLEquiv.realize_countingFormula_iff` | Connects `KWLEquiv` directly to `Cslib.Logic.FO.BijPebbleWinsForever` and `Cslib.Logic.FO.FiniteVariable.CountingFormula` |
| Definition 4 (`paper.md:L175`) | `CohomKConsistent`, `cohomConsistencyFixpoint`, `cohomKConsistent_iff_exists_subpresheaf`, `cohomKConsistent_of_hom`, `CohomKConsistent.to_kConsistent` | Cohomological `k`-consistency (`A →_k^ℤ B`) |
| Proposition 5 (`paper.md:L179`) | `CohomKConsistent.trans` | Transitivity of `→_k^ℤ` via composite `ℤ`-global sections on `compLocalHomSubpresheaf` |
| Definition 6 (`paper.md:L191`) | `CohomKWLEquiv`, `cohomWLFixpoint`, `cohomKWLEquiv_iff_exists_subpresheaf`, `cohomKWLEquiv_of_equiv`, `CohomKWLEquiv.to_kWLEquiv` | Cohomological `k`-Weisfeiler–Leman (`A ≡_k^ℤ B`) |
| Observation 7 (`paper.md:L195`) | `CohomKWLEquiv.to_cohomKConsistent`, `CohomKWLEquiv.symm` | `A ≡_k^ℤ B → A →_k^ℤ B` and `A ≡_k^ℤ B → B ≡_k^ℤ A` |
| Theorem 8 (`paper.md:L223`) | `RingRepresentation`, `HasRingRepresentation`, `cohomKConsistent_iff_hom_of_ringRepresentation_at`, `cohomKConsistent_iff_hom_of_ringRepresentation` | Cohomological `k`-consistency decides `CSP(B)` for any finite-signature structure `B` with a ring representation |
| Section 5.1 Separation & Witness | `xor3Target_hasRingRepresentation`, `exists_ringRepresentation_kConsistent_not_cohomKConsistent`, `theorem8_nonvacuous` | Finite 3-XOR instances on `K_{2k+5}` accepted by `k`-consistency yet rejected by `→_3^ℤ` |
| Fact 9 (`paper.md:L239`) | `sum_eq_of_equiv_cfiStruct`, `nonempty_equiv_cfiStruct_iff_sum_eq`, `fact9_disconnected_counterexample` | `CFI_q(G, g) ≅ CFI_q(G, h) ↔ ∑ g = ∑ h` for finite connected ordered `G` and any `q ≥ 1` |
| Theorem 10 (`paper.md:L249`) | `cfiStruct_fpc_equiv_two`, `exists_cfiStruct_fpc_equiv_not_cohomKWLEquiv`, `cfiProperty_not_fpc_definable` | Inexpressibility and `≡_2^ℤ`-separation halves: `IFP + C` (over `cfiTypedSig`) cannot distinguish non-isomorphic `CFI_2(K_{2k+4})` instances separated by `≡_2^ℤ` (see Note 3) |
| Theorem 11 (`paper.md:L258`) | `cfiStruct_fpRk_equiv`, `exists_cfiStruct_fpRk_equiv_not_cohomKWLEquiv`, `cfiProperty_not_fpRk_definable` | Inexpressibility and `≡_2^ℤ`-separation halves: Uniform Rank Logic (`FP + rk`) cannot distinguish non-isomorphic `CFI_{2^i}(K_m)` instances separated by `≡_2^ℤ` (see Note 3) |
| Theorem 12 & Corollary (`paper.md:L268–275`) | `cohomKWLEquiv_cfiStruct_iff_iso`, `exists_k_cohomKWLEquiv_cfiStruct_iff_iso`, `hasCFIProperty_of_cohomKWLEquiv` | Cohomological `k`-WL (for every `k ≥ 2`, in particular `k = 2`) decides isomorphism and the CFI property on `CFI_q(G, g)` for every `q ≥ 1` |
| Section 5.2 Separation & Witness | `cfiStruct_kWLEquiv_complete`, `exists_cfiStruct_kWLEquiv_not_cohomKWLEquiv`, `theorem12_nonvacuous` | For every `k` and `q ≥ 2`, non-isomorphic CFI structures on `K_{2k+4}` are `k`-WL equivalent (and `C^k`-equivalent) yet separated by `≡_2^ℤ` |

## Upstream Reuse

This formalization builds directly on `Mathlib` (`Mathlib.ModelTheory.Basic`,
`Mathlib.CategoryTheory.*`, `Mathlib.Order.FixedPoints`, `Mathlib.Data.Finsupp.Basic`,
`Mathlib.Data.ZMod.Basic`, `Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected`),
`PaperLib` (`PaperLib.FiniteModelTheory.*` for finite-model-theory logics `IFP + C` and
`FP + rk`, and Lichter's CFI rank-logic indistinguishability theorem
`cfiFinStruct_fpRk_equiv`), and `Cslib` / `CslibFrontier`:

- `Cslib.Logic.FO.BijPebbleWinsForever` (`CslibFrontier.Logics.FirstOrder.FiniteVariable.BijectiveGame`)
- `Cslib.Logic.FO.FiniteVariable.CountingFormula` and `WeisfeilerLeman` (`CslibFrontier.Logics.FirstOrder.FiniteVariable.WeisfeilerLeman`)

## Formalization Notes

1. **Lemma 2 arity threshold at `k = 0` and `k = 1` (`paper.md:L110`)**: The paper states Lemma 2
   for `$k$ at least the arity of $\sigma$`. When $\sigma$ is empty (maximum arity $0$), taking
   $k = 0$ leaves `SubsetsLE A 0` with only the empty subset, so `localHomPresheaf L A B 0` admits
   a trivial global section even when `A` is nonempty and `B` is empty
   (`Papers.lipics_mfcs_2022_75.lemma2_csp_counterexample_zero`). Likewise, for a purely unary
   signature (maximum arity $1$), taking $k = 1$ does not enforce injectivity across pairs of
   distinct elements, so `localIsoPresheaf L A B 1` admits a global section between two
   non-isomorphic finite structures of equal cardinality (`|A| = |B| = 2`, on `Fin 2` and `Bool`,
   `Papers.lipics_mfcs_2022_75.lemma2_si_counterexample_one`). Adding the sharp thresholds `1 ≤ k`
   for CSP (`nonempty_hom_iff_localGlobalSection`) and `2 ≤ k` for SI
   (`nonempty_equiv_iff_localGlobalSection`) restores both biconditionals completely.

2. **Connectedness hypothesis in Fact 9 (`paper.md:L239`)**: Fact 9 characterizes isomorphism of
   `CFI_q(G, g)` and `CFI_q(G, h)` by equality of the total weight sums `∑ e, g e = ∑ e, h e`.
   The forward implication holds for arbitrary finite ordered graphs (`sum_eq_of_equiv_cfiStruct`),
   whereas the converse requires `G` to be connected because local twists preserve the sum on each
   connected component individually. We prove the full equivalence for every connected finite
   linearly ordered graph `G` and every modulus `q` with `[NeZero q]`
   (`nonempty_equiv_cfiStruct_iff_sum_eq`), together with a two-disjoint-edges counterexample over
   `ZMod 2` (`fact9_disconnected_counterexample`).

3. **Scope of Theorems 10 and 11 (`paper.md:L249`, `paper.md:L258`, `paper.md:L275`)**: For
   Theorems 10 (Cai–Fürer–Immerman [13], Fixed-Point Logic with Counting `IFP + C`) and 11
   (Lichter [30], Rank Logic `FP + rk`), the logical inexpressibility and `≡_2^ℤ`-separation
   halves are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
   `Quot.sound`) over the two-sorted structure representation `CFIStruct.toTwoSorted`
   (`cfiTypedSig`) using complete base graphs `K_m`. Theorem 10 is proved directly on `K_{2K+4}`
   by transferring `k`-WL equivalence to `IFP + C` game invariance (`cfiStruct_fpc_equiv_two`,
   `exists_cfiStruct_fpc_equiv_not_cohomKWLEquiv`, `cfiProperty_not_fpc_definable`). Theorem 11
   reduces `cfiTypedSig` Rank Logic sentences on `K_m` over `ℤ_{2^i}` via a formula and structure
   translation to `PaperLib.FiniteModelTheory.cfiFinStruct_fpRk_equiv` (`cfiStruct_fpRk_equiv`,
   `exists_cfiStruct_fpRk_equiv_not_cohomKWLEquiv`, `cfiProperty_not_fpRk_definable`). The
   formalization does not cover the Turing-machine polynomial-time decidability (Theorems 10 and
   11) or choiceless polynomial-time (CPT) expressibility (Theorem 11) claims for the CFI
   property, Theorem 10's parenthetical `(3-regular)` graph restriction (using complete graphs
   `K_{2K+4}` instead), or the linear algebraic logic remark citing Dawar–Grädel–Lichter [16]
   (`paper.md:L275`).
