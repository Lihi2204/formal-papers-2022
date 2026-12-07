# Wijesekera-Style Constructive Modal Logics (`arXiv:2210.09937`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tiziano Dalmonte, *Wijesekera-style constructive modal logics*
(`arXiv:2210.09937`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

Source: Tiziano Dalmonte, *Wijesekera-style constructive modal logics*, `arXiv:2210.09937`
(`Dal_aiml2022_comolo_arxive.tex`, initial arXiv submission
2022-10-18, post-acceptance e-print revision).

All formal counterexamples and amended statements referenced below are verified under standard
Lean axioms in `Papers/arxiv_2210_09937/Errata.lean` (inside `namespace Papers.arxiv_2210_09937`).

---

### 1. Diamond Monotonicity Rule `M◇` in the Classical Base System `EM`

- **Source location**: Section 2, p. 3 (`Dal_aiml2022_comolo_arxive.tex`, lines 2399, 2569,
  2581–2585, and the Section 2 equivalence/completeness theorems at lines 3486–3490 and
  3573–3577).
- **Observation**: Because the language $\mathcal{L}$ takes both $\Box$ and $\Diamond$ as
  independent primitive connectives (`L2399`) rather than defining $\Diamond A := \neg\Box\neg A$,
  defining $\mathsf{EM} := \mathsf{Dual} + \mathsf{M_\Box}$ over $\mathsf{CPL}$ (`L2569`, where
  $\mathsf{Dual}$ is $\Box A \leftrightarrow \neg\Diamond\neg A$) without $\mathsf{M_\Diamond}$
  does not close $\Diamond$ under classical equivalence of its argument. From $\mathsf{Dual}$ one
  obtains $\neg\Box\neg A \leftrightarrow \neg\neg\Diamond\neg\neg A$, hence
  $\neg\Box\neg A \leftrightarrow \Diamond\neg\neg A$ in $\mathsf{CPL}$, but passing from
  $\Diamond\neg\neg A$ to $\Diamond A$ requires rewriting $A \leftrightarrow \neg\neg A$ under
  $\Diamond$. Without $\mathsf{M_\Diamond}$, neither $\Diamond p \to \Diamond\neg\neg p$ nor
  $\Diamond p \leftrightarrow \neg\Box\neg p$ is derivable in any of the 14 unamended Hilbert
  systems (`EM` through `KT`), whereas both are valid in all neighbourhood models (`L3573`) and
  derivable in $\mathbf{G_{EM}}$ (`L3486`).
- **Counterexample in Lean**: `RawClassicalProvable` (`Errata.lean`) encodes the literal rule set
  without `monDia`. The non-extensional Boolean valuation `evalRawWeird : Form Unit → Bool` maps
  `◇(var ())` to `true` and `◇X` to `evalRawWeird X` for `X ≠ var ()`, validating every axiom and
  rule of `RawClassicalProvable L` (`rawClassicalProvable_sound_evalRawWeird`) while refuting
  `◇p → ◇¬¬p` (`not_rawClassicalProvable_dia_double_neg`) and `◇p ↔ ¬□¬p`
  (`not_rawClassicalProvable_dualDia`) for all 14 systems `L : ModalSystem`.
- **Formalized statement**: `ClassicalProvable` (`ClassicalHilbert.lean`) includes `monDia`
  ($A \to B \;/\; \Diamond A \to \Diamond B$, listed in Fig. 1 at `L2497` and retained in `WM` at
  `L4781`), restoring `classicalProvable_dia_double_neg`, `classicalProvable_dualDia`, the
  $\Diamond$-primitive equivalence `classicalDiaProvable_iff` (`L2581–2585`), sequent equivalence
  `cSeqProvable_iff_classicalProvable` (`L3486`), and neighbourhood completeness
  `classicalProvable_iff_valid` (`L3573`).

---

### 2. Side Context `Γ` in Premisses of `M□^i` and `M◇^i` (Figure 4)

- **Source location**: Section 3, Figure 4 (`Dal_aiml2022_comolo_arxive.tex`, lines 3861–3870).
- **Observation**: In Figure 4, the single-succedent non-normal monotonicity rules are displayed as
  $\Gamma, A \Rightarrow B \;/\; \Gamma, \Box A \Rightarrow \Box B$ ($\mathsf{M_\Box^i}$) and
  $\Gamma, A \Rightarrow B \;/\; \Gamma, \Diamond A \Rightarrow \Diamond B$
  ($\mathsf{M_\Diamond^i}$), carrying the side context $\Gamma$ into the premiss, whereas their
  classical counterparts in Figure 3 (`L3113–3121`) have context-free premisses $A \Rightarrow B$
  and introduce $\Gamma$ solely as weakening context in the conclusion (as confirmed by the prose
  at `L4019–4045`: "All other rules remain unchanged"). Keeping $\Gamma$ in the premiss makes
  $p, \Box\top \Rightarrow \Box p$ and $p, \Diamond\top \Rightarrow \Diamond p$ derivable from
  $p, \top \Rightarrow p$, which is unsound with respect to both `WLProvable` (`th:eq seq ax`,
  `L5026`) and constructive neighbourhood semantics (`th:soundness`, `L5601`).
- **Counterexample in Lean**: `RawFig4Deriv` (`Errata.lean`) encodes Figure 4 with context-carrying
  `mBox`/`mDia` and derives `{p, □⊤} ⇒ □p` (`rawFig4_box_em`, `rawFig4_box_emn`) and
  `{p, ◇⊤} ⇒ ◇p` (`rawFig4_dia_em`, `rawFig4_dia_emp`). On the two-world discrete constructive
  neighbourhood model `errataCNM` over `ErrataWorld = {w0, w1}` with `N(_) = {{w1}}` and
  `V(p) = {w0}`, all non-`T` frame conditions `(N)`, `(C)`, `(P)`, `(D)` hold (`errataCNM_isFor`),
  yet `w0` refutes both sequents (`not_constructiveValid_box_emn`,
  `not_constructiveValid_dia_emp`, `not_constructiveValid_rawFig4_em`).
- **Formalized statement**: `WSeqDeriv.mBox` and `WSeqDeriv.mDia` (`ConstructiveSequent.lean`)
  take the context-free premiss `{A} ⇒ some B` with side context `Γ'` introduced in the conclusion,
  matching Figure 3 (`L3113–3121`) and restoring cut admissibility (`WSeqDeriv.cut`) and Hilbert
  equivalence (`wSeqProvable_iff_wlProvable`).

---

### 3. Empty-Partition Boundary Cases in the Sequent Craig Lemma (`lemma:craig`)

- **Source location**: Section 3.3, Lemma `lemma:craig` (`Dal_aiml2022_comolo_arxive.tex`, lines
  5310–5311 and 5337–5343).
- **Observation**: At `L5310–5311`, $\mathrm{var}(A):= \{\bot\} \cup \{p \in \mathrm{Atm} \mid p
  \text{ occurs in } A\}$ and $\mathrm{var}(B_1, \dots, B_n):= \mathrm{var}(B_1) \cup \dots \cup
  \mathrm{var}(B_n)$. For the empty multiset ($n = 0$), the 0-ary union is $\emptyset$, whereas
  every formula $C \in \mathcal{L}$ satisfies $\bot \in \mathrm{var}(C)$. Consequently, in Lemma
  `lemma:craig` (`G_{WL} ⊢ Γ₁, Γ₂ ⇒ Δ`), when $\Gamma_1 = \emptyset$ (e.g. $\emptyset, \emptyset
  \Rightarrow \top$) or when both $\Gamma_2 = \emptyset$ and $\Delta = \emptyset$ (e.g.
  $\bot, \emptyset \Rightarrow \emptyset$), the intersection $\mathrm{var}(\Gamma_1) \cap
  \mathrm{var}(\Gamma_2, \Delta)$ is empty, so no formula $C \in \mathcal{L}$ can satisfy
  $\mathrm{var}(C) \subseteq \mathrm{var}(\Gamma_1) \cap \mathrm{var}(\Gamma_2, \Delta)$.
- **Counterexample in Lean**: `craig_empty_left_counterexample` and
  `craig_empty_right_counterexample` (`Errata.lean`) prove that `0 + 0 ⇒ some ⊤` and
  `{⊥} + 0 ⇒ none` are derivable in `WSeqProvable L` for every `L : ModalSystem`, while no formula
  `C` has `C.varSet` contained in the empty intersection.
- **Formalized statement**: Adding the side conditions `Γ₁ ≠ 0` and `Γ₂ ≠ 0 ∨ Δ ≠ none` ensures
  `none` ($\bot$) lies in `var(Γ₁) ∩ var(Γ₂, Δ)` (`none_mem_craig_alphabet_of_nonempty`), under
  which `wSeqProvable_craig_split` (`CraigInterpolation.lean`) holds across all 28 sequent rules.
  In the main theorem `wlProvable_craig_interpolation` (`L5405–5407`), `Γ₁ = {A} ≠ 0` and
  `Δ = some B ≠ none`, so the Hilbert-level Craig interpolation theorem holds without additional
  hypotheses.

---

### 4. Witness Alignment in the Canonical Truth Lemma (`lemma:truth lemma`)

- **Source location**: Section 4.1, Proof of Lemma `lemma:truth lemma`, case $A = \Diamond B$,
  subcase (i) (`Dal_aiml2022_comolo_arxive.tex`, lines 6038–6062; cf. also `L5809–5815` and
  `L5974–5981`).
- **Observation**: When $\Diamond B \notin \Sigma$, $\Diamond C_0 \in \Sigma$, and $\mathsf{WL}$
  lacks $C_\Box, K_\Diamond$, the proof selects two independent families of $\mathsf{WL}$-prime
  witnesses via Lindenbaum's lemma:
  1. for each $\Diamond C \in \Sigma$, a prime set $\Sigma'_C$ with $C \in \Sigma'_C$ and
     $B \notin \Sigma'_C$ (`L6041`), setting $\mathcal{U}' = \{\Sigma'_C \mid \Diamond C \in \Sigma\}$
     (plus $\Sigma$ if $T_\Box$ is present); and
  2. for each $\Diamond C, \Box D \in \Sigma$, a prime set $\Sigma'_{C,D}$ with $C, D \in
     \Sigma'_{C,D}$ (`L6044`), setting $\mathcal{U}_D = \{\Sigma'_{C,D} \mid \Diamond C \in \Sigma\}$
     (plus $\Sigma$ if $T_\Box$ is present).
  For $\mathsf{WD^*}$ ($\mathsf{WMD}$, $\mathsf{WMND}$), `L6059–6061` argues that $\mathcal{U}_D
  \cap \mathcal{U}' \neq \emptyset$ because $\Diamond\top \in \Sigma$ implies $\Sigma'_{\top,D} \in
  \mathcal{U}_D \cap \mathcal{U}'$. However, $\mathcal{U}'$ contains $\Sigma'_\top$ (chosen from
  $\top \not\vdash B$ without requiring $D \in \Sigma'_\top$) whereas $\mathcal{U}_D$ contains
  $\Sigma'_{\top,D}$ (chosen from $\top, D \not\vdash \bot$ without requiring $B \notin
  \Sigma'_{\top,D}$). Similarly, checking $\mathcal{U}_D \cap \mathcal{U}_E \neq \emptyset$ at
  `L5811–5815` / `L6056` uses $\Sigma'_{D,E} \in \mathcal{U}_D \cap \mathcal{U}_E$, which requires
  symmetric pair selection $\Sigma'_{D,E} = \Sigma'_{E,D}$.
- **Counterexample in Lean**: For `L = .EMD` over `Fin 2` (`D = var 0`, `B = var 1`), `Errata.lean`
  exhibits a genuine prime set `S : WLPrime .EMD (Fin 2)` with `□(var 0) ∈ S`, `◇⊤ ∈ S`, and
  `◇(var 1) ∉ S` (`exists_truthLemma_counter_prime`), a valid `L6044` witness `P` for `(⊤, var 0)`
  containing `var 1` so `P ∉ U'` (`exists_l6044_witness_mem_target`), a valid `L6041` witness `Q`
  for `⊤` omitting `var 0` so `Q ∉ U_D` (`exists_l6041_witness_not_mem_box`), and distinct prime
  witnesses `P₁ ≠ P₂` for `{var 0, var 1}` (`exists_distinct_pair_witnesses`).
- **Amended proof**: When `L.hasD = true`, $\Box D \in \Sigma$ implies $\Diamond D \in \Sigma$ via
  axiom $D$, so $D \not\vdash_{\mathsf{WL}} B$ (`not_wlDeduces_singleton_of_hasD`); thus the
  `L6041` witness $\Sigma'_D \in \mathcal{U}'$ already satisfies $D \in \Sigma'_D$ and
  $B \notin \Sigma'_D$, so adjoining $\Sigma'_D$ to $\mathcal{U}_D$ makes $\Sigma'_D \in
  \mathcal{U}_D \cap \mathcal{U}'$, while choosing pair witnesses on unordered sets $\{C, D\}$
  ensures $\Sigma'_{\{D,E\}} \in \mathcal{U}_D \cap \mathcal{U}_E$. Both Lemma `lemma:truth lemma`
  (`canonicalCNM_forces_iff`) and the Completeness Theorem (`wlProvable_iff_constructiveValid`)
  hold unchanged in statement (`ConstructiveCompleteness.lean`).

## Source & Attribution

- **Title**: *Wijesekera-style constructive modal logics*
- **Author(s)**: Tiziano Dalmonte
- **Copyright**: Copyright © 2022 Tiziano Dalmonte (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.09937 (`arXiv:2210.09937v1`, staged revised e-print
  `Dal_aiml2022_comolo_arxive.tex`, initial submission 2022-10-18); arXiv math.LO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, sequent calculi, Hilbert axiomatizations, semantic
constructions, lemmas, propositions, and theorems of `arXiv:2210.09937` inside
`namespace Papers.arxiv_2210_09937`, parameterized universe-polymorphically over atomic
propositions `Atm : Type u` and possible-world carriers `W : Type v`, under standard Lean axioms
with no external axiomatic assumptions or open-conjecture hypotheses:

1. **Classical modal preliminaries (Section 2)**:
   - Bimodal syntax `Form Atm` with primitive connectives ($\bot, \land, \lor, \to, \Box, \Diamond$)
     and enumeration `ModalSystem` of the fourteen modal logics (`EM`, `EMN`, `EMC`, `K`, `EMP`,
     `EMNP`, `EMD`, `EMND`, `EMCD`, `KD`, `EMT`, `EMNT`, `EMCT`, `KT`) ordered by system inclusion.
   - Classical Hilbert systems `ClassicalProvable`, equivalence of $\mathsf{K}$ with standard
     $\mathsf{N} + \mathsf{K}_\Box$ (`kStdProvable_iff_classicalProvable_K`), equivalence with
     $\Diamond$-primitive axiomatizations (`classicalDiaProvable_iff`), and coincidence of
     $\mathsf{EMC} + P_\Box$ with $\mathsf{EMCD}$ and $\mathsf{K} + P_\Box$ with $\mathsf{KD}$.
   - Multi-succedent G3-style modal sequent calculi `CSeqDeriv` ($\mathbf{G_L}$), height-preserving
     weakening, propositional invertibility, height-preserving left/right contraction, cut
     admissibility (`CSeqDeriv.cut`, `CSeqProvable.cut`), and equivalence with `ClassicalProvable`
     (`cSeqProvable_iff_classicalProvable`).
   - Classical neighbourhood models `NeighModel` ($\langle W, N, V \rangle$), frame conditions
     $(C), (N), (D), (P), (T)$, soundness, canonical neighbourhood models via Zorn's lemma, and
     completeness (`classicalProvable_iff_valid`).
2. **Single-succedent sequent calculi and constructive W-logics (Section 3)**:
   - Single-succedent sequent calculi `WSeqDeriv` ($\mathbf{G_{WL}}$), height-preserving left/right
     weakening (`hp_Lwk`, `hp_Rwk`), propositional invertibility, height-preserving left
     contraction (`hp_Lctr`), cut-free modal axiom derivations (Figure 5), and cut admissibility
     (`WSeqDeriv.cut`, `WSeqProvable.cut`) by lexicographic induction on cut-formula complexity and
     cut height across all 28 rules.
   - Constructive Hilbert systems `WLProvable` ($\mathsf{WL}$), basic derived rules and axioms
     ($\mathsf{R_{dual\land}}$, $\mathsf{nec}$, $N_\Diamond$, $K_\Box$, $P_\Box$, $P_\Diamond$),
     equivalence of $\mathsf{WK}$ with Wijesekera's 1990 axiomatization
     (`wkOrigProvable_iff_wlProvable_K`), and equivalence between $\mathbf{G_{WL}}$ and
     $\mathsf{WL}$ (`wSeqProvable_iff_wlProvable`).
   - Equivalence of each classical modal logic $\mathsf{L}$ with
     $\mathsf{WL} + (A \lor \neg A) + (\Box A \lor \Diamond\neg A)$
     (`classicalProvable_iff_wlPlusEMDual`), unprovability of $p \lor \neg p$,
     $\Box p \lor \Diamond\neg p$, and $C_\Diamond$ across all fourteen W-logics, the constructive
     disjunction property (`wlProvable_or_iff`), conservativity over $\mathsf{IPL}$
     (`wlProvable_iff_iplProves_of_isModalFree`), and strict separation of
     $\mathsf{WL} + (A \lor \neg A)$ from classical $\mathsf{L}$ (`not_wlPlusEMProvable_dualOr`,
     Discussion Section 5).
   - Computable loop-checked backward proof search `decideWSeq` and `decideWL` over finite reduced
     subformula sequents, yielding computable `Decidable (WSeqProvable L Γ Δ)` and
     `Decidable (WLProvable L A)` instances (`instDecidableWSeqProvable`,
     `instDecidableWLProvable`).
   - Constructive Craig interpolation (`wlProvable_craig_interpolation`) via height induction on
     the repaired sequent-splitting interpolation lemma (`wSeqProvable_craig_split`).
3. **Constructive neighbourhood semantics and completeness (Section 4)**:
   - Constructive neighbourhood models `CNM` ($\langle W, \preceq, N, V \rangle$), hereditary
     persistence (`CNM.forces_mono`), and soundness (`WLProvable.sound`).
   - $\mathsf{WL}$-prime sets, Lindenbaum's lemma (`exists_wlPrime_superset_not_mem`),
     $\mathsf{WL}$-segments and segment existence (`exists_wlSegment`), the canonical constructive
     neighbourhood model `canonicalCNM`, the model lemma (`canonicalCNM_isFor`), the truth lemma
     (`canonicalCNM_forces_iff`), and strong/weak soundness and completeness
     (`wlDeduces_iff_constructiveEntails`, `wlProvable_iff_constructiveValid`).

Four minor statement/proof discrepancies in the staged source (omission of `monDia` in classical
`EM`, side context $\Gamma$ in Figure 4 rules $\mathsf{M_\Box^i}$/$\mathsf{M_\Diamond^i}$, empty
partition edge cases in Lemma `lemma:craig`, and witness alignment in Lemma `lemma:truth lemma`)
are documented in `## Formalization Notes` with compiling counterexamples in `Errata.lean`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2210_09937.lean` | Top-level umbrella re-exporting all modules |
| `Papers/arxiv_2210_09937/Syntax.lean` | `ModalSystem` taxonomy, bimodal `Form Atm`, complexity, `varSet`, `subformulas`, sequent formulas |
| `Papers/arxiv_2210_09937/Propositional.lean` | `IPLProves`, `CPLProves`, deduction theorem, multiset conjunction/disjunction equivalences |
| `Papers/arxiv_2210_09937/ClassicalHilbert.lean` | `ClassicalProvable`, duality rules, `KStdProvable`, `ClassicalDiaProvable`, `EMC + P□` / `K + P□` |
| `Papers/arxiv_2210_09937/ClassicalSemantics.lean` | `NeighModel`, frame conditions, soundness, canonical neighbourhood model, `classicalProvable_iff_valid` |
| `Papers/arxiv_2210_09937/ClassicalSequent.lean` | Multi-succedent `CSeqDeriv`, height, weakening, `not_cSeqDeriv_empty`, `init_general` |
| `Papers/arxiv_2210_09937/ClassicalSequentInvertibility.lean` | Height-preserving propositional invertibility lemmas for `CSeqDeriv` |
| `Papers/arxiv_2210_09937/ClassicalSequentContraction.lean` | Height-preserving left and right contraction (`hp_Lctr`, `hp_Rctr`) for `CSeqDeriv` |
| `Papers/arxiv_2210_09937/ClassicalSequentCut.lean` | Classical cut elimination (`CSeqDeriv.cut`, `CSeqProvable.cut`) |
| `Papers/arxiv_2210_09937/ClassicalSequentEquiv.lean` | Classical sequent-Hilbert equivalence (`cSeqProvable_iff_classicalProvable`) |
| `Papers/arxiv_2210_09937/ConstructiveHilbert.lean` | `WLProvable`, derived rules, `WKOrigProvable`, `WLDeduces`, `WLPlusEMDualProvable` |
| `Papers/arxiv_2210_09937/ConstructiveSequent.lean` | Single-succedent `WSeqDeriv`, height, height-preserving weakening (`hp_Lwk`, `hp_Rwk`) |
| `Papers/arxiv_2210_09937/ConstructiveSequentContraction.lean` | Constructive invertibility, `hp_Lctr`, `init_general`, Figure 5 modal axiom derivations |
| `Papers/arxiv_2210_09937/ConstructiveSequentCut.lean` | Constructive cut admissibility (`WSeqDeriv.cut`, `WSeqProvable.cut`) |
| `Papers/arxiv_2210_09937/ConstructiveSequentEquiv.lean` | Constructive sequent-Hilbert equivalence (`wSeqProvable_iff_wlProvable`) |
| `Papers/arxiv_2210_09937/WLogicProperties.lean` | Classical bridge, unprovability of EM/duality/$C_\Diamond$, disjunction property, IPL conservativity, `WL + EM` separation |
| `Papers/arxiv_2210_09937/Decidability.lean` | Computable loop-checked backward search (`decideWSeq`, `decideWL`, `Decidable` instances) |
| `Papers/arxiv_2210_09937/CraigInterpolation.lean` | `HasCraigInterpolation`, `wSeqProvable_craig_split`, `wlProvable_craig_interpolation` |
| `Papers/arxiv_2210_09937/ConstructiveSemantics.lean` | `CNM`, forcing, hereditariness (`CNM.forces_mono`), soundness (`WLProvable.sound`), separating models |
| `Papers/arxiv_2210_09937/ConstructiveCompleteness.lean` | `WLPrime`, Lindenbaum lemma, `WLSegment`, `canonicalCNM`, truth lemma, `wlProvable_iff_constructiveValid` |
| `Papers/arxiv_2210_09937/Errata.lean` | Compiling counterexamples and repairs for the four items in `## Formalization Notes` |
