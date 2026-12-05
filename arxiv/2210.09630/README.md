# Formalization of `arXiv:2210.09630v4`

**Source**: Yuki Nishimura, *Completeness of Tableau Calculi for Two-Dimensional Hybrid Logics*,
`main.tex` (`arXiv:2210.09630v4`).

**Umbrella module**: `Papers.arxiv_2210_09630` (`Papers/arxiv_2210_09630.lean`).

This formalization covers all sound definitions, examples, lemmas, propositions, theorems, and
corollaries in `main.tex` (Sections 1–7) with `0` `sorry`s under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and `0` megatheorems. Six
formalization notes (Notes 1–5 with compiling counterexamples and sharp repaired theorems, plus
Note 6 on the irreparably incomplete unbridged $\mathbf{TAB}+Dec$ claims `Lemma 6.17` and
`Theorem 6.18`, which are refuted by compiling disproofs, omitted as literal unbridged claims, and
repaired in $\mathbf{TAB}+Dec+[\mathrm{Bridge}_1]$) are documented in the sections below.

## Source & Attribution

- **Title**: *Completeness of Tableau Calculi for Two-Dimensional Hybrid Logics*
- **Author(s)**: Yuki Nishimura
- **Copyright**: Copyright © 2023 Yuki Nishimura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.09630 (`arXiv:2210.09630v4`); DOI: https://doi.org/10.1093/logcom/exae018; Journal of Logic and Computation, 35(3), exae018, 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Open conjectures:** None assumed.

## Refuted Key Results

- **`Lemma 6.17` (`main.tex:1051-1061`, `arXiv:2210.09630v4`)**: irreparably false on the paper's definitions; refuted by compiling `0`-`sorry` standard-Lean-axioms disproof `Papers.arxiv_2210_09630.HplFormula.exists_open_saturated_tabDec_not_isDecreasing` in `Papers/arxiv_2210_09630/TabDecIncompleteness.lean`.
  Downstream results not formalized (depend on the refuted `Lemma 6.17` canonical decreasingness claim above): `IsDecreasing (canonR1 S) (canonDepR2 S)` for `.tabDec` (repaired in $\mathbf{TAB}+Dec+[\mathrm{Bridge}_1]$ by `Papers.arxiv_2210_09630.HplFormula.isDecreasing_canonDepR2_tabDecBridge`).
- **`Theorem 6.18` (`main.tex:1065-1070`, `arXiv:2210.09630v4`)**: irreparably false on the paper's definitions; refuted by compiling `0`-`sorry` standard-Lean-axioms disproofs `Papers.arxiv_2210_09630.HplFormula.decValid_psiDec`, `Papers.arxiv_2210_09630.HplFormula.not_provable_tabDec_psiDec_of_ne`, `Papers.arxiv_2210_09630.HplFormula.not_provable_tabDec_psiDec`, and `Papers.arxiv_2210_09630.HplFormula.not_forall_decValid_imp_provable_tabDec` in `Papers/arxiv_2210_09630/TabDecIncompleteness.lean`.
  Downstream results not formalized (depend on the refuted `Lemma 6.17` and unbridged decreasing completeness claims above): `DecValid φ → Provable .tabDec φ` and its sequent counterpart (repaired in $\mathbf{TAB}+Dec+[\mathrm{Bridge}_1]$ by `Papers.arxiv_2210_09630.HplFormula.provable_tabDecBridge_complete`, `Papers.arxiv_2210_09630.HplFormula.sequentProvable_tabDecBridge_complete`, `Papers.arxiv_2210_09630.HplFormula.provable_tabDecBridge_iff_decValid`, and `Papers.arxiv_2210_09630.HplFormula.sequentProvable_tabDecBridge_iff_decValid`).

## Architecture & Module Layout

| Module | LOC | Scope |
| :--- | ---: | :--- |
| `Papers/arxiv_2210_09630.lean` | 145 | Public umbrella re-exporting all 16 package modules |
| `Papers/arxiv_2210_09630/Syntax.lean` | 952 | `HplFormula`, derived connectives, complexity, nominal occurrences, literals |
| `Papers/arxiv_2210_09630/Subformulas.lean` | 553 | Subformulas, quasi-subformulas (`IsQuasiSubformula`), and doubly prefixed quasi-subformulas |
| `Papers/arxiv_2210_09630/Semantics.lean` | 1,175 | Product & dependent product Kripke frames (`SetRel`), satisfaction, validity, universe shrinking |
| `Papers/arxiv_2210_09630/FrameConditions.lean` | 409 | Constant-fiber equivalence, swap separation, `IsDecreasing`, `AxDec`, `IsTWFrame` |
| `Papers/arxiv_2210_09630/Tableau.lean` | 1,354 | `HybridCalculus`, `TabEntry` (with `isAcc`), `TableauNode`, `Step` rules for `.hpl`/`.hdpl`/`.tabDec`/`.tabDecBridge`, branches, closure, `Provable`, `SequentProvable`, `AxDec` tableau proof |
| `Papers/arxiv_2210_09630/DerivedRules.lean` | 311 | Derived box and Boolean rules (`Remark 3.4`) and saturation admissibility lemmas |
| `Papers/arxiv_2210_09630/Soundness.lean` | 1,263 | Faithful models, single-step & finite-branch faithfulness, soundness for `.hpl`, `.hdpl`, `.tabDec`, and `.tabDecBridge` |
| `Papers/arxiv_2210_09630/Saturation.lean` | 1,098 | Branch entry sets, quasi-subformula / accessibility dichotomy, nominal containment, `IsSaturated` across all four calculi |
| `Papers/arxiv_2210_09630/FairTableau.lean` | 897 | Deterministic minimal-key fair scheduler `fairTableau`, leaf and infinite-branch saturation, open saturated branch existence |
| `Papers/arxiv_2210_09630/Urfathers.lean` | 522 | Right-nominal containment (`Lemma 5.5`), equivalence relations `branchSim1Right`/`branchSim2Right`, `urfather1`/`urfather2`, urfather properties |
| `Papers/arxiv_2210_09630/Completeness.lean` | 999 | Canonical product & dependent product models, Model Existence for HPL and HdPL, canonical decreasingness in `.tabDecBridge`, completeness & equivalences |
| `Papers/arxiv_2210_09630/NonTermination.lean` | 743 | HPL non-termination on `infRootFormula` (`Proposition 7.1`, `Figure 5`) |
| `Papers/arxiv_2210_09630/HdplTermination.lean` | 799 | HdPL finite termination on `infRootFormula` and open maximal finite witness (`main.tex` line 1117) |
| `Papers/arxiv_2210_09630/Counterexamples.lean` | 1,185 | Compiling disproofs for Notes 1–5 (`Lemma 4.2`, `Lemma 5.7`, `Def 5.12`/`Lem 5.13`, `Lem 6.9`, `Prop 6.13`) |
| `Papers/arxiv_2210_09630/TabDecIncompleteness.lean` | 534 | Compiling disproofs for Note 6 (`psiDec`, unprovability in `.tabDec`, canonical non-decreasingness, provability in `.tabDecBridge`) |
| `Papers/arxiv_2210_09630/NonVacuity.lean` | 1,006 | `Remark 6.4` `isAcc` operational distinction and joint non-vacuity witnesses on `fairTableau` for `.hpl`, `.hdpl`, and `.tabDecBridge` |

## Source-to-Lean Correspondence

All Lean declarations below live in `namespace Papers.arxiv_2210_09630`.

| Source item (`main.tex`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Section 1 examples (meeting, Facebook, irreflexivity) | `HplFormula.valid_meetingExample`, `HplFormula.dValid_facebookExample`, `HplFormula.isIrrefl_iff_dFrameValid_at1_neg_dia1_nom1`, `HplFormula.isIrrefl_iff_frameValid_at2_neg_dia2_nom2` | Faithful |
| Def 2.1–2.2 (vocabulary, $\mathcal{L}_{\mathbf{HPL}}$, abbreviations) | `HplFormula`, `HplFormula.or`, `HplFormula.imp`, `HplFormula.box1`, `HplFormula.box2`, `HplFormula.conjFinset`, `HplFormula.disjFinset` | Faithful |
| Def 2.3–2.5 (product models and satisfaction) | `HplFormula.horizRel`, `HplFormula.vertRel`, `HplFormula.IsHybridValuation`, `HplFormula.Satisfies`, `HplFormula.ModelValid`, `HplFormula.FrameValid`, `HplFormula.Valid`, `HplFormula.SemanticEntails` | Faithful |
| Def 3.1–3.3, 3.5 (tableaux, closure, HPL rules, provability) | `HplFormula.HybridCalculus`, `HplFormula.TabEntry`, `HplFormula.TableauNode`, `HplFormula.Step`, `HplFormula.IsDerivationTableau`, `HplFormula.IsMaximalTableau`, `HplFormula.IsClosedBranch`, `HplFormula.IsClosedTableau`, `HplFormula.Provable`, `HplFormula.SequentProvable` | Faithful (see Formalization Notes on infinite open branches) |
| Rem 3.4 (derived box and Boolean rules) | `HplFormula.step_box1`, `HplFormula.step_box2`, `HplFormula.step_box2d`, `HplFormula.step_or`, `HplFormula.step_imp`, `HplFormula.admissible_*_of_saturated`, `HplFormula.hasFormula_*_of_not_step` | Faithful |
| Def 4.1 (faithful model) | `HplFormula.IsFaithfulEntries`, `HplFormula.IsDFaithfulEntries`, `HplFormula.IsFaithfulBranch`, `HplFormula.IsDFaithfulBranch` | Faithful |
| Lem 4.2 (step faithfulness) | `HplFormula.exists_faithful_step`, `HplFormula.exists_dFaithful_step` (disproof: `HplFormula.exists_step_negAnd_unfaithful_child`) | Repaired (Note 1) |
| Lem 4.3 (finite-branch faithfulness) | `HplFormula.exists_maxBranch_faithful`, `HplFormula.exists_maxBranch_dFaithful` | Faithful |
| Lem 4.4 (finiteness of closed tableaux) | `HplFormula.closedTableau_branches_finite` | Faithful |
| Thm 4.5, Cor 4.6 (HPL soundness) | `HplFormula.provable_hpl_sound`, `HplFormula.sequentProvable_hpl_sound` | Faithful |
| Def 5.1, Lem 5.2 (quasi-subformula property) | `HplFormula.IsQuasiSubformula`, `HplFormula.IsAtQuasiSubformula`, `HplFormula.isQuasiSubformula_of_mem_branchFormulas_hpl` | Faithful |
| Def 5.3, Lem 5.4 (saturation and fair construction) | `HplFormula.IsSaturated`, `HplFormula.fairTableau`, `HplFormula.isSaturated_branchSet_fairTableau`, `HplFormula.exists_saturated_tableau` | Faithful |
| Lem 5.5 (right nominals in root) | `HplFormula.isRightNom1_mem_root_noms1`, `HplFormula.isRightNom2_mem_root_noms2`, `HplFormula.mem_noms1_of_entrySetHasFormula_at1_nom1`, `HplFormula.mem_noms2_of_entrySetHasFormula_at2_nom2` (+ negative cases) | Faithful |
| Def 5.6, Lem 5.7 (branch similarity) | `HplFormula.branchSim1Right`, `HplFormula.branchSim2Right`, `HplFormula.equivalence_branchSim1Right`, `HplFormula.equivalence_branchSim2Right` (disproofs: `HplFormula.exists_open_saturated_hpl_branchSim{1,2}_not_equivalence`) | Repaired (Note 2) |
| Def 5.8–5.9, Prop 5.10, Lem 5.11 (urfather construction and properties) | `HplFormula.urfather1`, `HplFormula.urfather2`, `HplFormula.urSet1_eq_equivClass_of_mem`, `HplFormula.urSet2_eq_equivClass_of_mem`, `HplFormula.entrySetHasFormula_at1_urfather1_self`, `HplFormula.urfather1_eq_of_mem`, `HplFormula.mem_urfather_at1_at2` | Faithful |
| Def 5.12 (canonical HPL model) | `HplFormula.canonW1`, `HplFormula.canonW2`, `HplFormula.canonR1`, `HplFormula.canonR2Hpl`, `HplFormula.canonValP`, `HplFormula.canonValN1`, `HplFormula.canonValN2` (disproofs: `HplFormula.exists_open_saturated_hpl_urfather_out_of_canonW`, `HplFormula.exists_open_saturated_hpl_canonR1_witness_gap`, `HplFormula.exists_open_saturated_hpl_canonR2Hpl_witness_gap`) | Repaired (Note 3) |
| Lem 5.13 (HPL Model Existence) | `HplFormula.model_existence_hpl`, `HplFormula.model_existence_hpl_of_entrySetHasFormula` | Repaired (Note 3) |
| Thm 5.14, Cor 5.15 (HPL completeness) | `HplFormula.provable_hpl_complete`, `HplFormula.sequentProvable_hpl_complete`, `HplFormula.provable_hpl_iff_valid`, `HplFormula.sequentProvable_hpl_iff_semanticEntails` | Faithful |
| Def 6.1, Prop 6.2, Rem 6.3 (d-product frames and swap non-validity) | `HplFormula.depVertRel`, `HplFormula.dSatisfies`, `HplFormula.DValid`, `HplFormula.valid_swapFormula`, `HplFormula.not_dValid_swapFormula`, `HplFormula.dFrameValid_const_iff_frameValid`, `HplFormula.dValid_imp_valid` | Faithful |
| Subsec 6.2, Rem 6.4 (HdPL rules and accessibility formulas) | `HplFormula.Step.dia2d`, `HplFormula.Step.negDia2d`, `HplFormula.exists_step_dia2d_isAcc_distinction` | Faithful |
| Thm 6.5 (HdPL soundness) | `HplFormula.provable_hdpl_sound`, `HplFormula.sequentProvable_hdpl_sound` | Faithful (typo fixed) |
| Lem 6.6, Def 6.7 (HdPL quasi-subformula and saturation) | `HplFormula.isQuasiSubformula_or_acc_dia2_of_mem_branchSet`, `HplFormula.IsSaturated` | Faithful |
| Def 6.8 (canonical HdPL model) | `HplFormula.canonDepR2` | Repaired (Note 3) |
| Lem 6.9 (HdPL Model Existence) | `HplFormula.model_existence_hdpl`, `HplFormula.model_existence_hdpl_of_isQuasiSubformula` (disproof: `HplFormula.exists_open_nonsaturated_hdpl_model_existence_counterexample`) | Repaired (Note 4) |
| Thm 6.10 (HdPL completeness) | `HplFormula.provable_hdpl_complete`, `HplFormula.sequentProvable_hdpl_complete`, `HplFormula.provable_hdpl_iff_dValid` | Faithful |
| Def 6.11 ($T \times W$ frame), Def 6.12 (decreasing d-product frame) | `HplFormula.IsTWFrame`, `HplFormula.IsTWFrame.isDecreasing_lt`, `HplFormula.IsDecreasing`, `HplFormula.DecValid` | Faithful |
| Prop 6.13 (`AxDec` definability) | `HplFormula.axDec`, `HplFormula.isDecreasing_iff_dFrameValid_axDec` (disproofs: `HplFormula.exists_not_isDecreasing_dFrameValid_axDec_self`, `HplFormula.not_forall_isDecreasing_iff_dFrameValid_axDec`) | Repaired (Note 5) |
| Def 6.14, Ex 6.15 (`Figure 4`), Thm 6.16 ($\mathbf{TAB}+Dec$ soundness) | `HplFormula.Step.dec`, `HplFormula.provable_tabDec_axDec`, `HplFormula.provable_tabDec_sound`, `HplFormula.sequentProvable_tabDec_sound` | Faithful |
| Lem 6.17, Thm 6.18 ($\mathbf{TAB}+Dec$ canonical decreasingness & completeness) | Disproofs in `.tabDec`: `HplFormula.decValid_psiDec`, `HplFormula.not_provable_tabDec_psiDec`, `HplFormula.not_forall_decValid_imp_provable_tabDec`, `HplFormula.exists_open_saturated_tabDec_not_isDecreasing`. Repaired in `.tabDecBridge`: `HplFormula.isDecreasing_canonDepR2_tabDecBridge`, `HplFormula.provable_tabDecBridge_sound`, `HplFormula.provable_tabDecBridge_complete`, `HplFormula.provable_tabDecBridge_iff_decValid`, `HplFormula.provable_tabDecBridge_psiDec` | Refuted in `.tabDec`; repaired in `.tabDecBridge` (Note 6) |
| Prop 7.1 (`Figure 5`), HdPL remark (line 1117) | `HplFormula.infRootFormula`, `HplFormula.exists_infinite_hpl_tableau_infRoot`, `HplFormula.exists_root_hpl_infinite_branch`, `HplFormula.isDerivationTableau_hdpl_infRoot_branches_finite`, `HplFormula.exists_isMaximalTableau_hdpl_finite_open_infRoot` | Faithful |

## Formalization Notes

For each divergence between the compiled claims in `main.tex`
(`arXiv:2210.09630v4`) and the formalized statements, we record the exact source location, a
counterexample under all standing and local hypotheses, a compiling `0`-`sorry` Lean 4 disproof
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and the corresponding
sharp repair (or, for unbridged $\mathbf{TAB}+Dec$ in Subsection 6.4, the repaired calculus
$\mathbf{TAB}+Dec+[\mathrm{Bridge}_1]$):

1. **Note 1 — Universal child faithfulness in `Lemma 4.2` (`main.tex:429-432`, `arXiv:2210.09630v4`)**:
   `Lemma 4.2` states that if a product model $\mathfrak{M} = (\mathfrak{F}, V)$ is faithful to a
   branch fragment $\Theta^m$ and $\Theta^{m+1}$ is *any* child branch obtained by applying one rule
   ("possibly not the only one"), then some $\mathfrak{M}' = (\mathfrak{F}, V')$ is faithful to
   $\Theta^{m+1}$. For $[\neg\land]$ (`Step.negAnd`) applied to $@_0 @_0 \neg(0 \land \neg 0)$ on
   `Unit × Unit` (where $0$ holds and $\neg 0$ fails), the left child adds $@_0 @_0 \neg 0$, which
   is false under every nominal valuation `(valN₁', valN₂')` on that frame.
   - Compiling disproof: `Papers.arxiv_2210_09630.HplFormula.exists_step_negAnd_unfaithful_child` (`Counterexamples.lean`, holding for all `c : HybridCalculus` and both `IsFaithfulEntries` and `IsDFaithfulEntries`).
   - Sharp repair: `Papers.arxiv_2210_09630.HplFormula.exists_dFaithful_step` and `Papers.arxiv_2210_09630.HplFormula.exists_faithful_step` (`Soundness.lean`), quantifying existentially over `nd' ∈ children`.

2. **Note 2 — Domain of branch similarity in `Lemma 5.7` (`main.tex:608-611`, `arXiv:2210.09630v4`)**:
   `Definition 5.6` (`main.tex:599-606`) introduces $\sim_\Theta^1$ and
   $\sim_\Theta^2$ on *right nominals* occurring in $\Theta$, whereas `Lemma 5.7` states them as
   equivalence relations on all of $\mathbf{Nom}_1$ and $\mathbf{Nom}_2$. On the open, saturated,
   maximal HPL branch rooted at $@_0 @_0 1$ (with $0, 1 \in \mathbf{Nom}_1$, and symmetrically in
   $\mathbf{Nom}_2$), the branch contains $@_0 1$ and $@_1 1$ but neither $@_0 0$ nor $@_1 0$, so
   $0 \sim_\Theta^k 1$ holds while reflexivity ($0 \not\sim_\Theta^k 0$) and symmetry
   ($1 \not\sim_\Theta^k 0$) fail because the root nominal $0$ is not a right nominal.
   - Compiling disproofs: `Papers.arxiv_2210_09630.HplFormula.exists_open_saturated_hpl_branchSim1_not_equivalence` and `Papers.arxiv_2210_09630.HplFormula.exists_open_saturated_hpl_branchSim2_not_equivalence` (`Counterexamples.lean`).
   - Sharp repair: `Papers.arxiv_2210_09630.HplFormula.equivalence_branchSim1Right` and `Papers.arxiv_2210_09630.HplFormula.equivalence_branchSim2Right` (with `branchSim{1,2}_refl_of_isRightNom{1,2}`, `branchSim{1,2}_symm_of_isRightNom{1,2}`, `branchSim{1,2}_trans_of_isRightNom{1,2}` in `Urfathers.lean`) on `{ i : N₁ // IsRightNom1 S i }` and `{ a : N₂ // IsRightNom2 S a }`.

3. **Note 3 — Canonical valuation domain (`Definition 5.12`, `Definition 6.8`) and direct-urfather accessibility (`Definition 5.12`, `Lemma 5.13`, `main.tex:680-725,909-921`, `arXiv:2210.09630v4`)**:
   - **(a) Non-branch nominals (`Definition 5.12`, `Definition 6.8`)**: `Definition 5.12` sets $V^\Theta(i) = \{u_\Theta(i)\} \times W_2^\Theta$ for every $i \in \mathbf{Nom}_1$ (and similarly $V^\Theta(a) = W_1^\Theta \times \{u_\Theta(a)\}$). On the open saturated HPL branch rooted at $@_0 @_0 p_0$, any $j \neq 0$ (resp. $b' \neq 0$) does not occur in $\Theta$, so $u_\Theta(j) = j \notin W_1^\Theta$ (resp. $b' \notin W_2^\Theta$), leaving the slice $\{w \in W^\Theta \mid w_1 = u_\Theta(j)\} = \emptyset$ and violating `Definition 2.4`.
   - **(b) Direct-urfather accessibility witness (`Definition 5.12`, `Lemma 5.13`)**: Line 719 in the proof of `Lemma 5.13` assumes $(u_\Theta(i), u_\Theta(a)) R_h^\Theta (u_\Theta(j), u_\Theta(a))$ yields $@_{u_\Theta(i)} \diamondsuit_1 u_\Theta(j) \in \Theta$ (and similarly for $R_2^\Theta$). On the open saturated HPL branch rooted at $@_0 @_0 \diamondsuit_1 1$ (containing $@_0 \diamondsuit_1 2$ and $@_2 1$), $u_\Theta(0) = 0$ and $u_\Theta(2) = u_\Theta(1) = 1$, yet $@_0 \diamondsuit_1 1 \notin \Theta$ (and symmetrically for $R_2^\Theta$).
   - Compiling disproofs: `Papers.arxiv_2210_09630.HplFormula.exists_open_saturated_hpl_urfather_out_of_canonW`, `Papers.arxiv_2210_09630.HplFormula.exists_open_saturated_hpl_canonR1_witness_gap`, and `Papers.arxiv_2210_09630.HplFormula.exists_open_saturated_hpl_canonR2Hpl_witness_gap` (`Counterexamples.lean`).
   - Sharp repair: `canonValN1`/`canonValN2` map non-branch nominals to the root urfather inside `canonW1`/`canonW2`; `canonR1`, `canonR2Hpl`, and `canonDepR2` existentially quantify over witness nominals `j`/`b` with `y.1 = urfather1 S j` / `y₂.1 = urfather2 S b`, giving `Papers.arxiv_2210_09630.HplFormula.model_existence_hpl`, `Papers.arxiv_2210_09630.HplFormula.model_existence_hpl_of_entrySetHasFormula`, `Papers.arxiv_2210_09630.HplFormula.model_existence_hdpl`, and `Papers.arxiv_2210_09630.HplFormula.model_existence_hdpl_of_isQuasiSubformula` (`Completeness.lean`).

4. **Note 4 — Saturation hypothesis in HdPL Model Existence `Lemma 6.9` (`main.tex:923-937`, `arXiv:2210.09630v4`)**:
   `Lemma 6.9` assumes only that $\Theta$ is an *open* HdPL branch and $@_i @_a \varphi$ is a quasi-subformula of the root, omitting saturation (used at lines 933 and 935). The single-node open `.hdpl` tableau rooted at $@_0 @_0 (p_0 \land p_1)$ falsifies $p_0 \land p_1$ in $\mathfrak{M}^\Theta$.
   - Compiling disproof: `Papers.arxiv_2210_09630.HplFormula.exists_open_nonsaturated_hdpl_model_existence_counterexample` (`Counterexamples.lean`).
   - Sharp repair: `Papers.arxiv_2210_09630.HplFormula.model_existence_hdpl` and `Papers.arxiv_2210_09630.HplFormula.model_existence_hdpl_of_isQuasiSubformula` (`Completeness.lean`) assume `IsSaturated c (BranchSet T b)`.

5. **Note 5 — Distinct-nominal assumption $a \neq b$ in `Proposition 6.13` (`main.tex:975-991`, `arXiv:2210.09630v4`)**:
   `Proposition 6.13` asserts that a dependent product frame $\mathfrak{F}$ is decreasing iff `axDec a b` is valid on $\mathfrak{F}$, without requiring $a \neq b$ (line 989 assigns $a^V = y$ and $b^V = y'$ for arbitrary $y, y' \in W_2$). When $a = b$, `axDec a a` constrains only reflexive pairs $(y, y) \in R_2(x')$, so it is valid on the non-decreasing frame $W_1 = W_2 = \mathrm{Fin}\, 2$, $R_1 = \{(0, 1)\}$, $R_2(0) = \{(0, 0), (1, 1)\}$, $R_2(1) = W_2 \times W_2$.
   - Compiling disproofs: `Papers.arxiv_2210_09630.HplFormula.exists_not_isDecreasing_dFrameValid_axDec_self` (`FrameConditions.lean`) and `Papers.arxiv_2210_09630.HplFormula.not_forall_isDecreasing_iff_dFrameValid_axDec` (`Counterexamples.lean`).
   - Sharp repair: `Papers.arxiv_2210_09630.HplFormula.isDecreasing_iff_dFrameValid_axDec` (`FrameConditions.lean`), adding `hab : a ≠ b`.

6. **Note 6 — Irreparable incompleteness of unbridged $\mathbf{TAB}+Dec$ in `Lemma 6.17` (`main.tex:1051-1061`, `arXiv:2210.09630v4`) and `Theorem 6.18` (`main.tex:1065-1070`, `arXiv:2210.09630v4`)**:
   Unbridged $\mathbf{TAB}+Dec$ lacks a rule combining accessibility $@_{i_0} \diamondsuit_1 i_1$ with $@_{i_1} j$ (since $[Id_1]$ cannot take accessibility premises and only alters the left nominal) to derive $@_{i_0} \diamondsuit_1 j$. By an inductive branch-entry invariant (`PsiDecAllowed` in `TabDecIncompleteness.lean`), no `.tabDec` derivation from $@_{i_0} @_a \neg \Psi_{Dec}(j, a, b)$ (`a ≠ b`) ever produces $@_{i_0} \diamondsuit_1 j$ or a closed node. Thus $\Psi_{Dec}(j, a, b) := (\diamondsuit_1 j \land @_j @_a \diamondsuit_2 b) \to @_a \diamondsuit_2 b$ (`a ≠ b`) is valid on all decreasing d-product frames (`Papers.arxiv_2210_09630.HplFormula.decValid_psiDec`), yet unprovable in `.tabDec` (`Papers.arxiv_2210_09630.HplFormula.not_provable_tabDec_psiDec_of_ne`, `Papers.arxiv_2210_09630.HplFormula.not_provable_tabDec_psiDec`, `Papers.arxiv_2210_09630.HplFormula.not_forall_decValid_imp_provable_tabDec`), and an open saturated `.tabDec` branch yields a non-decreasing canonical frame (`Papers.arxiv_2210_09630.HplFormula.exists_open_saturated_tabDec_not_isDecreasing`). Adding $[\mathrm{Bridge}_1]$ (`Step.bridge1`: from accessibility $@_i \diamondsuit_1 j$ and $@_j k$, derive accessibility $@_i \diamondsuit_1 k$) in `.tabDecBridge` restores soundness (`provable_tabDecBridge_sound`, `sequentProvable_tabDecBridge_sound`), canonical decreasingness (`isDecreasing_canonDepR2_tabDecBridge`), completeness (`provable_tabDecBridge_complete`, `sequentProvable_tabDecBridge_complete`, `provable_tabDecBridge_iff_decValid`, `sequentProvable_tabDecBridge_iff_decValid`), and provability of $\Psi_{Dec}$ (`provable_tabDecBridge_psiDec`).

7. **Minor typographical and formulation clarifications (`main.tex`, `arXiv:2210.09630v4`)**:
   - **Definition 3.1 (`main.tex`, line 258)**: prose calls a tableau a "well-founded tree", while Subsection 7.1 (`Proposition 7.1` / `Figure 5`, lines 1080–1110) constructs an infinite open HPL branch (`exists_infinite_hpl_tableau_infRoot`). Tableaux are modeled as prefix trees `List Bool → Option (TableauNode P N₁ N₂)`, with `closedTableau_branches_finite` proving all branches of a closed tableau finite.
   - **Theorem 6.5 (`main.tex`, line 859)**: misprints "HPL" and "product frames" for HdPL and dependent product frames (`provable_hdpl_sound`).
   - **Definition 6.11 (`main.tex`, lines 953–967)**: formalized with future-directed $R_1 = \{(t', t) \mid t' < t\}$ in `IsTWFrame.isDecreasing_lt` (`FrameConditions.lean`).
   - **Proof of Proposition 6.13 (`main.tex`, line 989)**: misprints consequent $(x, y) \models \diamondsuit_1 @_a \diamondsuit_2 b$ for $(x, y) \models @_a \diamondsuit_2 b$.
   - **Lemma 5.4 (`main.tex`, lines 561–576) and Definition 5.9 (`main.tex`, lines 628–639)**: formalized deterministically via `fairTableau` (`FairTableau.lean`) and `WellOrderingRel` minimization `urfather1`/`urfather2` (`Urfathers.lean`), matching `Proposition 5.10` (`urSet1_eq_equivClass_of_mem`, `urSet2_eq_equivClass_of_mem`).
   - **Subsection 7.1 Remark (`main.tex`, line 1117)**: verifies termination of HdPL on `infRootFormula` (`isDerivationTableau_hdpl_infRoot_branches_finite` and `exists_isMaximalTableau_hdpl_finite_open_infRoot` in `HdplTermination.lean`).
