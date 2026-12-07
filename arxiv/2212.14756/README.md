# On Heyting algebras with negative tense operators (`arXiv:2212.14756v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of:

- **Paper**: F. Almiñana, G. Pelaitay, W. Zuluaga, *On Heyting algebras with negative tense operators*
- **Version formalized**: `arXiv:2212.14756v1`

## Formalization Notes

The notes below record mathematical statement discrepancies in F. Almiñana, G. Pelaitay, and W. Zuluaga, *On Heyting algebras with negative tense operators*, `arXiv:2212.14756v1` (`25_10_19.tex`). Each entry gives the exact compiled location, the counterexample proved in Lean under the paper's standing assumptions, and the sharp condition used in the formalization.

1. **Missing filter hypothesis in Lemma 3.1 (`25_10_19.tex:376-389`)**
   - *Printed statement*: Let $(\mathcal{A}, N)$ be a tense H-algebra and let $F \subseteq A$. Then (1) $F$ is a negative tense filter, (2) $x \leftrightarrow y \in F \implies u(x) \leftrightarrow u(y) \in F$, and (3) the four Galois implications hold.
   - *Discrepancy*: Allowing an arbitrary subset $F \subseteq A$ makes (2) and (3) hold vacuously for $F = \emptyset$, whereas (1) requires $F$ to be a filter (assumed implicitly in the proof on `25_10_19.tex:391-397`).
   - *Counterexample*: `Papers.arxiv_2212_14756.exists_set_not_isPFilter_satisfying_tnfilter_conds` in `CongruencesAndFilters.lean` exhibits $S = \emptyset \subseteq \mathrm{Bool}$ (with `extremeTenseHeytingAlgebra Bool`) satisfying (2) and (3)(a)–(d) while failing `Order.IsPFilter`.
   - *Sharp statement*: `tfae_negativeTenseFilter` quantifies `F : Order.PFilter A`.

2. **Existence of Hasimoto's `[u](a)` for general antitone operators in Lemma 3.4 and Lemma 3.6 (`25_10_19.tex:432` and `459-461`)**
   - *Printed statement*: "Nevertheless, if $u$ is antitone, then $[u]$ exists and it has a particular form" (`25_10_19.tex:432`), and `[N](a) := [f](a) ∧ [g](a) ∧ [h](a) ∧ [p](a)` (`25_10_19.tex:460`).
   - *Discrepancy*: Although the lower-bound sets $\{u(b) \leftrightarrow u(c) : a \leq b \leftrightarrow c\}$ and $\{u(a \wedge b) \to u(b) : b \in A\}$ coincide whenever $u$ is antitone (`isGLB_hasimotoSet_iff`), their greatest lower bound need not exist in an arbitrary (non-complete) Heyting algebra. Likewise `[f](a)` and `[p](a)` need not exist individually in general tense H-algebras, whereas `[N](a) = ¬g(a) ∧ ¬h(a)` always exists as the greatest lower bound of `hasimotoNSet a` (`isGLB_hasimotoNSet`, `inf_hasimoto_glb_eq_hasimotoN`).
   - *Counterexample*: `Papers.arxiv_2212_14756.not_exists_hasimoto_glb_finCofin` in `CongruencesAndFilters.lean` constructs an antitone operator $u$ and an element $a$ on `BooleanAlgebra.FiniteCofiniteNat` for which `hasimotoSet u a` has no greatest lower bound.

3. **Quantifier order, `b ≠ 1`, and non-triviality in Corollary 3.5 (`25_10_19.tex:503-509`)**
   - *Printed statement*:
     - (1) $(\mathcal{A}, N)$ is subdirectly irreducible iff $\forall a \in A - \{1\},\,\exists b \in A,\,\exists k \in \mathbb{N},\,[N]^{(k)}(a) \leq b$.
     - (2) $(\mathcal{A}, N)$ is simple iff $\forall a \in A - \{1\},\,\exists k \in \mathbb{N},\,[N]^{(k)}(a) = 0$.
   - *Discrepancy*: Item (1) swaps the quantifiers ($\exists b \in A - \{1\}\,\forall a \in A - \{1\}$ rather than $\forall a\,\exists b$) and omits $b \neq 1$; both (1) and (2) also require $\mathcal{A}$ to be non-trivial ($|A| > 1$, so `⊥ ≠ ⊤`).
   - *Counterexamples*: `Papers.arxiv_2212_14756.not_isSubdirectlyIrreducible_bool_prod` in `CongruencesAndFilters.lean` shows that `Bool × Bool` with coordinatewise `boolTenseHeytingAlgebra` is not subdirectly irreducible while satisfying both the printed condition (via $b = a, k = 0$) and $\exists b\,\forall a \neq 1,\,\exists k,\,[N]^{(k)}(a) \leq b$ without $b \neq 1$ (via $b = \top, k = 0$). Furthermore, `not_isSimpleStructure_punit` and `not_isSubdirectlyIrreducible_punit` show that `PUnit` vacuously satisfies $\forall a \neq 1,\,\exists k,\,[N]^{(k)}(a) = 0$ while being neither simple nor subdirectly irreducible.
   - *Sharp statements*: `isSubdirectlyIrreducible_iff_exists_ne_top` and `isSimpleStructure_iff_forall_iterNMeet_eq_bot`.

4. **Unidirectional Hilbert rules `(RN1)` and `(RN2)` (`25_10_19.tex:532-533`)**
   - *Printed statement*: `(RN1)` $\varphi \to f\psi \rhd \psi \to p\varphi$ and `(RN2)` $g\varphi \to \psi \rhd h\psi \to \varphi$ are written as one-way rules, omitting the converse directions $\psi \to p\varphi \rhd \varphi \to f\psi$ and $h\psi \to \varphi \rhd g\varphi \to \psi$ present in `[ML2022]` and needed for Lemma 3.8 and Theorem 3.6.
   - *Counterexample*: `Papers.arxiv_2212_14756.not_provable_unidirectional_le_f_p` in `AlgebraizationAndLDDT.lean` proves via the 2-element matrix `unidirBoolMatrix` that `x₀ → f(p(x₀))` is derivable in `ignCalculus` (and valid in every tense H-algebra) yet unprovable in `ignUnidirectionalCalculus`.
   - *Sharp formulation*: `ignCalculus` includes both directions (`ruleRN1`, `ruleRN1Conv`, `ruleRN2`, `ruleRN2Conv`).

5. **Uncumulated iterate `[N]^l` instead of cumulative meet `[N]^{(l)}` in Corollary 3.8 (`25_10_19.tex:592`)**
   - *Printed statement*: "...if we take $\Delta = \{\varphi\}$ and we consider $d_l(p, q) = [N]^l(p) \to q$ for $l \in \mathbb{N}$, then from Theorem 3.7, we can conclude..."
   - *Discrepancy*: Using a single uncumulated iterate $[N]^l(p) \to q$ instead of $[N]^{(l)}(p) \to q$ fails for `IGN` even for $\Gamma = \emptyset$.
   - *Counterexample*: `Papers.arxiv_2212_14756.not_iff_uncumulated_iterN_deduction` in `LocalDeduction.lean` proves `{x₀} ⊢_{IGN} x₀ ∧ [N](x₀)` while `∅ ⊢_{IGN} [N]^l(x₀) → (x₀ ∧ [N](x₀))` fails in the complex tense H-algebra `(Set (Fin 2), relTenseHeytingAlgebra (· ≠ ·))` for every $l \in \mathbb{N}$.
   - *Sharp statement*: `hasLDDT_of_algebraizable_subvariety` and `ign_has_lddt` use `[N]^{(k)}(p) → q`.

6. **Missing tense H-homomorphism assumption in Lemma 4.11 (`25_10_19.tex:834`)**
   - *Printed statement*: Let $(A_1, N_1)$ and $(A_2, N_2)$ be two tense H-algebras and $k : A_1 \to A_2$. Then $\Phi(k) : \mathfrak{X}(A_2) \to \mathfrak{X}(A_1)$ defined by $\Phi(k)(S) = k^{-1}(S)$ is a tense H-function.
   - *Discrepancy*: The hypothesis omits requiring $k$ to be a homomorphism of tense H-algebras, which is explicitly used in the proof (`25_10_19.tex:837-843`). Even a Heyting algebra homomorphism need not induce a tense H-function on prime filter spectra.
   - *Counterexample*: `Papers.arxiv_2212_14756.exists_map_not_tenseHHom_comap` in `Duality.lean` exhibits two tense H-algebra structures on `Bool` (`trivialTenseHeytingAlgebra Bool` and `negBoolTenseHeytingAlgebra`) for which `HeytingHom.id Bool` fails to induce any `TenseHHom` between their spectra.
   - *Sharp statement*: `spectrumComapTenseHHom` takes `k : TenseHeytingHom A₁ A₂`.

## Source & Attribution

- **Title**: *On Heyting algebras with negative tense operators*
- **Author(s)**: F. Almiñana, G. Pelaitay, W. Zuluaga
- **Copyright**: Copyright © 2022 F. Almiñana, G. Pelaitay, W. Zuluaga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.14756 (`arXiv:2212.14756`); arXiv math.LO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

All definitions, examples, lemmas, propositions, theorems, corollaries, and categorical duality equivalences in `arXiv:2212.14756v1` are formalized inside `namespace Papers.arxiv_2212_14756` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms, built directly on canonical `Mathlib` and `PaperLib` carriers (`HeytingAlgebra`, `Order.PFilter`, `Order.Ideal`, `FirstOrder.Language.{Term,Congruence,FreeAlgebra}`, `MatrixLogic`, `EsakiaSpace`, and `EsakiaCat`).

Six compiled statement discrepancies in `arXiv:2212.14756v1` are documented in `## Formalization Notes`, each paired with a compiling genuine-carrier counterexample and formalization repair.

## Module Map

| File | Paper section (`25_10_19.tex`) | Key contents |
|:--- |:--- |:--- |
| [`Papers/arxiv-2212.14756.lean`](Papers/arxiv_2212_14756/Umbrella.lean) | All sections | Re-exports all modules; `arxiv_2212_14756_joint_nonvacuity` |
| [`Defs.lean`](Papers/arxiv_2212_14756/Defs.lean) | Section 2 | `TenseHeytingAlgebra`, GN-algebra equivalence, (T9)–(T14), `TenseHeytingCat`, `extremeTenseHeytingAlgebra`, `relTenseHeytingAlgebra`, `Fig1`, ideal/filter preimage lemmas |
| [`CongruencesAndFilters.lean`](Papers/arxiv_2212_14756/CongruencesAndFilters.lean) | Section 3.0 & 3.1 | `tenseHeytingLang`, Heyting & tense congruences, `NegativeTenseFilter`, congruence lattice isomorphism, Hasimoto `[u]` / `[N]` operators, `ntFilterGen`, subdirectly irreducible & simple tense H-algebras |
| [`AlgebraizationAndLDDT.lean`](Papers/arxiv_2212_14756/AlgebraizationAndLDDT.lean) | Section 3.2 (lines 511–556) | `tenseHeytingVariety`, Hilbert calculus `ignCalculus`, Lindenbaum–Tarski algebra, `ign_algebraizable` |
| [`LocalDeduction.lean`](Papers/arxiv_2212_14756/LocalDeduction.lean) | Section 3.2 (lines 558–596) | Free-algebra congruence lemma, `parametrized_lddt`, `HasLDDT`, `ign_has_lddt`, `ignAxiomaticExtension_has_lddt` |
| [`TenseSpaces.lean`](Papers/arxiv_2212_14756/TenseSpaces.lean) | Section 4.1 | `IsTenseHSpace`, `TenseHHom`, `TenseHCat`, clopen-upset separation, `(M1)`–`(M5)` equivalence, functor `tenseSpaceToAlg` ($\Psi$) |
| [`Duality.lean`](Papers/arxiv_2212_14756/Duality.lean) | Section 4.2 | `specRel`, composition & Kripke-style spectral lemmas, functor `tenseAlgToSpace` ($\Phi$), `evalTenseHCatIso`, `tenseHeytingDuality : TenseHeytingCat.{u}ᵒᵖ ≌ TenseHCat.{u}` |

## Formalization & Notation Notes

- In Theorem 3.7 (`25_10_19.tex:578`), the printed statement quantifies `n ≥ 0` alongside `ψ₁, …, ψ_m ∈ Δ`; `parametrized_lddt` states the finite conjunction via `l : List Fmla` with empty conjunction `fmlaFinInf [] = fmlaTop`.
- Several formulas and proofs in `25_10_19.tex` write $X \setminus \dots$ or $\mathfrak{X}(D(X)) \setminus \dots$ for algebra complements (Lemma 2.2(b), the definition of $R_A$ in Section 4.2, Lemma 4.6, Lemma 4.8, Lemma 4.10, Lemma 4.11, and Lemma 4.12(S4)), swap $U$/$V$ in the first case of the proof of Lemma 4.1 (`25_10_19.tex:639`), cite `(M4)` instead of `(M2)` for `(m2)` in Lemma 4.3 (`25_10_19.tex:679`), cite `(R_A ∘ ⊇)` instead of `(⊆ ∘ R_A)` in Lemma 4.9(iii) (`25_10_19.tex:794`, valid via `specRel_comp_ge_iff_f`), and write $a \in T$, $f(a) \in S$ for $a \notin T$, $g(a) \in S$ in the first bullet of Lemma 4.10 (`25_10_19.tex:814`).
