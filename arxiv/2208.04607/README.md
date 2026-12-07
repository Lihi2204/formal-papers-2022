# Uniform Lyndon Interpolation for Intuitionistic Monotone Modal Logic (`arXiv:2208.04607`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *Uniform Lyndon interpolation for intuitionistic monotone modal logic* (`aiml22.tex`), covering every compiled definition, sequent calculus, equivalence, explicit interpolant construction, and interpolation theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.

## Formalization Notes

The notes below record the mathematical statement and proof discrepancies identified when formalizing the compiled text of `aiml22.tex` (`arXiv:2208.04607`, source snapshot dated 2022-08-09). Each entry cites the exact compiled location, summarizes the discrepancy, references a compiling Lean witness or counterexample in `namespace Papers.arxiv_2208_04607`, and describes the repair used in the formalization.

1. **Weight of $\top$ vs. $\top \coloneqq \bot \to \bot$ (`aiml22.tex:140, 142`, Section 2)**
   - **Note**: Line 140 defines $\top$ as an abbreviation for $\bot \to \bot$, whereas line 142 writes $w(p) = w(\bot) = w(\top) = 1$ alongside $w(\varphi \to \psi) = w(\varphi) + w(\psi) + 1$. Under $\top \coloneqq \bot \to \bot$, the recursive definition gives $w(\top) = w(\bot) + w(\bot) + 1 = 3 \ne 1$. Setting $w(\top) = 1$ would also prevent the backward $(R\!\to)$ premise $(\bot \Rightarrow \bot)$ of $(\varnothing \Rightarrow \top)$ from strictly descending in the Dershowitz–Manna ordering.
   - **Compiling witness**: `Papers.arxiv_2208_04607.top_weight_ne_one_and_impR_descent` (`UniformLyndon.lean`) proves `IntModalFormula.top.weight = 3`, `IntModalFormula.top.weight ≠ 1`, `¬ IntModalFormula.bot.weight < 1`, and `ModalSequent.WeightLT ⟨{.bot}, {.bot}⟩ ⟨0, {.top}⟩`.
   - **Formalization**: `IntModalFormula.top` (`Defs.lean`) is defined as `.imp .bot .bot` with `IntModalFormula.weight_top : top.weight = 3`, preserving strict `WeightLT` descent for every `G4w` and `G4iM` inference (`weightLT_premises` in `Calculi.lean`).

2. **Non-invertibility of $M^{\mathrm{seq}}_\Box$ in $\mathbf{G3iM^w}$ (`aiml22.tex:430-439`, Section 3.1)**
   - **Note**: Lemma `lemimpconv` states that all rules in $\mathbf{G3iM^w}$ except $R\vee$ and $L\!\to$ are invertible. However, the modal rule $M^{\mathrm{seq}}_\Box$ ($\Gamma, \Box \varphi \Rightarrow \Box \psi$ from $\varphi \Rightarrow \psi$) is not invertible: when the antecedent contains multiple boxed formulas, a derivation of $\Gamma, \Box \varphi \Rightarrow \Box \psi$ may apply $M^{\mathrm{seq}}_\Box$ to a different boxed formula in $\Gamma$. For distinct atoms $p \ne q$, $\Box p, \Box q \Rightarrow \Box q$ is derivable via $M^{\mathrm{seq}}_\Box$ from $q \Rightarrow q$, while $p \Rightarrow q$ is not derivable in $\mathbf{G3iM^w}$.
   - **Compiling counterexample**: `Papers.arxiv_2208_04607.G3iMwProves.modalSeq_not_invertible` and `G3iMwProves.modalSeq_not_invertible_bool` (`G3iMwMeta.lean`).
   - **Formalization**: `G3iMwMeta.lean` proves height-preserving invertibility for `L∧` (`andL_inv_height`), `R∧` (`andR_inv_height`), `L∨` (`orL_inv_height`), `R→` (`impR_inv_height`), and implication inversion (`impInv_height`). Invertibility of $M^{\mathrm{seq}}_\Box$ is omitted and is never needed in the proofs of contraction, cut elimination, `lemstrict`, or equivalence with $\mathbf{G4iM}$.

3. **Principal-formula decomposition in the proof of Lemma `lemstrict` (`aiml22.tex:460`, Section 3.1)**
   - **Note**: In the proof of Lemma `lemstrict`, the left premise $(\Gamma, \varphi \to \psi \Rightarrow \varphi)$ of $L\!\to$ has a shorter sensible strict derivation $\mathcal{D}_1$ ending in $L\!\to$ with principal implication $\varphi' \to \psi'$. Line 460 writes $\Pi, \varphi' \to \psi' = \Gamma$, which implicitly assumes that $\varphi' \to \psi'$ is a distinct occurrence from $\varphi \to \psi$. Even on an irreducible sequent, $\mathcal{D}_1$ can end in $L\!\to$ with the *same* principal implication $\varphi' \to \psi' = \varphi \to \psi \notin \Gamma$.
   - **Compiling witness**: `Papers.arxiv_2208_04607.lemstrict_same_principal_witness` (`UniformLyndon.lean`) exhibits the irreducible sequent $(\Box\mathrm{true}, \Box\mathrm{true} \to \bot \Rightarrow \mathrm{false})$ over `Bool`, whose left premise $(\Box\mathrm{true}, \Box\mathrm{true} \to \bot \Rightarrow \Box\mathrm{true})$ has a sensible strict derivation $\mathcal{D}_1$ ending in $L\!\to$ with principal formula $\Box\mathrm{true} \to \bot \notin \{\Box\mathrm{true}\} = \Gamma$.
   - **Formalization**: `exists_sensible_strict_aux` (`G3iMwMeta.lean`) splits on `eq_or_ne (φ'.imp ψ') (φ.imp ψ)`. In the equality case, sensibility of $\mathcal{D}_1$ rules out atomic $\varphi' = \varphi$, forcing $\varphi = \Box \alpha$; hence the left premise $\mathcal{D}'$ of $\mathcal{D}_1$ already ends in `Ax` or $M^{\mathrm{seq}}_\Box$ by strictness of $\mathcal{D}_1$, so applying $L\!\to$ to $\mathcal{D}'$ and $\mathcal{D}_2$ yields a sensible strict derivation of the original sequent.

4. **Outer connective in $\forall^\circ_{\mathrm{at}} p S$ (`aiml22.tex:680`, Section 4)**
   - **Note**: Line 680 defines $\forall^\circ_{\mathrm{at}} p S = \bigwedge_{(q, \psi) \in I^\circ_{\mathrm{at}}(S^a)} q \wedge (\exists^\diamond p S^a_{q, \psi} \to \forall^\circ p S_{q, \psi})$ using an outer conjunction $\bigwedge$ rather than an outer disjunction $\bigvee$. When $I^\circ_{\mathrm{at}}(S^a) = \varnothing$ and $S$ is unprovable (such as $\varnothing \Rightarrow \mathrm{false}$), the empty conjunction evaluates to $\top$, violating condition $(forall1)$ since $(\forall^+_{\mathrm{at}}\,\mathrm{true}\,(\varnothing \Rightarrow \mathrm{false}) \Rightarrow \mathrm{false})$ is not derivable in $\mathbf{G4iM}$. Moreover, when $|I^\circ_{\mathrm{at}}(S^a)| \ge 2$, the proof of $(forall2)$ at `aiml22.tex:926` derives a single pair's formula $q \wedge (\exists^\diamond p S^a_{q,\psi} \to \forall^\circ p S_{q,\psi})$ and states that it is a *disjunct* in $\forall^\circ p S$ (consistent with the outer $\bigvee$ in line 673).
   - **Compiling counterexample**: `Papers.arxiv_2208_04607.forallAtConj` and `Papers.arxiv_2208_04607.forallAtConj_not_forall1` (`AxiomULIP.lean`).
   - **Formalization**: `forallAtPart` (`InterpolantDef.lean`) defines $\forall^\circ_{\mathrm{at}} p S$ with `IntModalFormula.disjList` ($\bigvee$), under which `forallInterp_forall1` and `forallInterp_forall2` (`UniformLyndon.lean`) hold for all sequents and multisets.

## Source & Attribution

- **Title**: *Uniform Lyndon interpolation for intuitionistic monotone modal logic*
- **Author(s)**: Amirhossein Akbar Tabatabai, Rosalie Iemhoff, Raheleh Jalali
- **Copyright**: Copyright © 2022 Amirhossein Akbar Tabatabai, Rosalie Iemhoff, Raheleh Jalali (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.04607 (`arXiv:2208.04607v1`, source snapshot dated 2022-08-09); arXiv math.LO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All results are formalized in Lean 4 over an arbitrary universe-polymorphic propositional variable type `P : Type u` inside `namespace Papers.arxiv_2208_04607`, building directly on `PaperLib.Logic.Intuitionistic.Lindenbaum` (`IntFormula`, `IntProvable`) and `Mathlib.Data.Multiset.DershowitzManna`. All theorems depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Four small statement/proof discrepancies identified in `aiml22.tex` during formalization (together with compiling counterexamples and verified repairs) are documented in `## Formalization Notes`.

## Main Results

- **Abstract interpolation hierarchy** (`Interpolation.lean`): `IsLogic`, `HasLIP`, `HasCIP`, `HasULIP`, `HasUIP`, and Theorem `ThmULIPresultsUIP` (`IsLogic.hasLIP_and_hasUIP_of_hasULIP`).
- **Sequent calculi and Hilbert equivalence** (`Calculi.lean`, `G3iMwMeta.lean`, `Equivalence.lean`): definitions of $\mathbf{G3iM^w}$, $\mathbf{G4ip}$, $\mathbf{G4w}$, $\mathbf{G4iM^w}$, $\mathbf{G4iM}$, and Hilbert $\mathsf{iM}$; height-preserving structural rules, invertibility (`lemimpconv` with the corrected rule list), cut elimination, Hilbert equivalence (`imHilbertProvable_iff_mem_imLogic`), strictness (`exists_sensible_strict_of_irreducible`), equivalence `g3iMwProves_iff_g4iMwProves` (`thmequivalence`), and `g3iMwProves_iff_g4iMProves`.
- **Uniform Lyndon interpolation** (`G4wRules.lean`, `InterpolantDef.lean`, `AxiomULIP.lean`, `ExistsInterpProof.lean`, `ForallInterpProof.lean`, `UniformLyndon.lean`): backward rule enumeration schemas, well-founded recursive definitions of `existsInterp` ($\exists^\circ p \Sigma$) and `forallInterp` ($\forall^\circ p S$), axiom interpolation (`LemAxiom`), Theorem `g4iM_hasULIP` (`ThmULIPG4iM`), Corollary `imLogic_hasULIP` / `imLogic_hasUIP` / `imLogic_hasLIP` / `imLogic_hasCIP` (`corULIP`), consistency (`bot_not_mem_imLogic`), and concrete modal witnesses (`imLogic_box_and_mem`, `imLogic_ulip_witness_bool`).

## Module Map

| File | Contents |
|:--- |:--- |
| [../arxiv-2208.04607.lean](Papers/arxiv_2208_04607/) | Root umbrella module re-exporting all submodules |
| [Defs.lean](Papers/arxiv_2208_04607/Defs.lean) | Modal syntax $\mathcal{L}$, polarities, weights, Dershowitz–Manna ordering, signed variables, sequents |
| [Interpolation.lean](Papers/arxiv_2208_04607/Interpolation.lean) | Abstract logics, `HasLIP`, `HasCIP`, `HasULIP`, `HasUIP`, and Theorem 2.5 |
| [Calculi.lean](Papers/arxiv_2208_04607/Calculi.lean) | Calculi $\mathbf{G3iM^w}$, $\mathbf{G4ip}$, $\mathbf{G4w}$, $\mathbf{G4iM^w}$, $\mathbf{G4iM}$, Hilbert $\mathsf{iM}$, termination |
| [G3iMwMeta.lean](Papers/arxiv_2208_04607/G3iMwMeta.lean) | $\mathbf{G3iM^w}$ weakening, contraction, invertibility, cut elimination, Hilbert equivalence, `lemstrict` |
| [Equivalence.lean](Papers/arxiv_2208_04607/Equivalence.lean) | $\mathbf{G4iM^w}$ weakening, $\mathbf{G3iM^w} \leftrightarrow \mathbf{G4iM^w} \leftrightarrow \mathbf{G4iM}$, `G4iMProves` API |
| [G4wRules.lean](Papers/arxiv_2208_04607/G4wRules.lean) | Replacement maps, $(R_1)$–$(R_3)$, index lists, backward rule enumerations |
| [InterpolantDef.lean](Papers/arxiv_2208_04607/InterpolantDef.lean) | Axiom interpolants, simultaneous well-founded `existsInterp`/`forallInterp`, and $(var)$ |
| [AxiomULIP.lean](Papers/arxiv_2208_04607/AxiomULIP.lean) | Lemma `LemAxiom`, `G4iM` combinators, and line-680 counterexample |
| [ExistsInterpProof.lean](Papers/arxiv_2208_04607/ExistsInterpProof.lean) | Inductive proofs of $(exists1)$ and $(exists2)$ |
| [ForallInterpProof.lean](Papers/arxiv_2208_04607/ForallInterpProof.lean) | Inductive proofs of $(forall1)$ and $(forall2)$ |
| [UniformLyndon.lean](Papers/arxiv_2208_04607/UniformLyndon.lean) | Theorems `g4iM_hasULIP`, `imLogic_hasULIP`, consistency, and concrete witnesses |
