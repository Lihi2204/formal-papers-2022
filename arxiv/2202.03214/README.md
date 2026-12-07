# Abelian Subalgebras and Ideals of Maximal Dimension in Zinbiel Algebras

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Manuel Ceballos and David A. Towers, *Abelian subalgebras and ideals of
maximal dimension in Zinbiel algebras* (`arXiv:2202.03214`). Every definition, structural theorem,
example, and low-dimensional classification-table entry in the compiled source
(`main.tex`) is formalized and verified under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with no extra axioms or megatheorems.

## Formalization Notes

The notes below record statement discrepancies found during the formalization of Manuel Ceballos
and David A. Towers, *Abelian subalgebras and ideals of maximal dimension in Zinbiel algebras*
(`arXiv:2202.03214`, compiled source `main.tex`). Every item below
pertains to a compiled claim that does not hold as printed over $\mathbb{C}$ under the paper's
standing assumptions, and is paired with a compiling counterexample and a proved corrected statement
under standard Lean axioms.

---

### 1. Section 4, Proposition 4.3 (`main.tex`:211–224): Filiform Dimension Formula, Parity, and Threshold

- **Compiled statement (`main.tex`:213)**: For an $n$-dimensional complex filiform Zinbiel algebra
  $Z$, there is a unique abelian ideal of maximal dimension and either
  $\alpha(Z) = \beta(Z) = n - \lfloor \frac{n+1}{2} \rfloor$ or
  $\alpha(Z) = \beta(Z) = n - \lfloor \frac{n+1}{2} + 1 \rfloor$.
- **Discrepancies**:
  1. **Dimension counting off-by-one**: The proof (`main.tex`:223) identifies the abelian ideals
     $A = \mathrm{span}\{e_{\lfloor (n+1)/2 \rfloor}, \ldots, e_n\}$ for $\mathcal{F}_n^1,
     \mathcal{F}_n^2$ and $B = \mathrm{span}\{e_{\lfloor (n+1)/2 \rfloor}, \ldots, e_{n-1}\}$ for
     even-dimensional $\mathcal{F}_n^3$. Counting their basis elements yields
     $\dim A = n + 1 - \lfloor \frac{n+1}{2} \rfloor$ and
     $\dim B = n - \lfloor \frac{n+1}{2} \rfloor$, each greater by $1$ than the two values written
     at `main.tex`:213.
  2. **Odd-dimensional $\mathcal{F}_n^3$ ($n = 2k + 1 \ge 5$)**: In $\mathcal{F}_{2k+1}^3$,
     $[e_k, e_k] = \binom{2k-1}{k} e_{2k}$ and $[e_{2k+1}, e_{2k+1}] = e_{2k}$. Over $\mathbb{C}$,
     the two roots $\pm r$ of $r^2 + \binom{2k-1}{k} = 0$ yield **two distinct**
     $(k+1)$-dimensional abelian ideals
     $\mathrm{span}\{e_k \pm r e_{2k+1}, e_{k+1}, \ldots, e_{2k}\}$. Consequently
     $\alpha(\mathcal{F}_{2k+1}^3) = \beta(\mathcal{F}_{2k+1}^3) = k + 1 =
     n + 1 - \lfloor \frac{n+1}{2} \rfloor$ and the maximal abelian ideal is not unique.
  3. **Low-dimension threshold ($n \ge 5$)**: The cited classification into
     $\mathcal{F}_n^1, \mathcal{F}_n^2, \mathcal{F}_n^3$ (Adashev–Khudoyberdiyev–Omirov,
     *J. Gen. Lie Theory Appl.* **4** (2010), Theorem 2.2) holds for $n \ge 5$. In dimension
     $n = 3$, the $1$-filiform algebra $Z_3^2$ has infinitely many $2$-dimensional abelian ideals
     (witnessed by three distinct maximal abelian ideals in `Z3_2_filiform_three_max_ideals`), and
     in dimension $n = 4$, the $1$-filiform algebra $Z_4^5$ is not isomorphic to any of
     $\mathcal{F}_4^1, \mathcal{F}_4^2, \mathcal{F}_4^3$ (`Z4_5_filiform_not_iso_models`).
- **Counterexamples**:
  - `Papers.arxiv_2202_03214.filiformModel1_dim4_counterexample`,
    `filiformModel1_dim5_counterexample`, and `filiformModel1_dim6_counterexample`
    (`FiliformModelIdeals.lean`): $1$-filiform complex Zinbiel algebras in dimensions $4, 5, 6$
    whose $\alpha = \beta$ values ($3, 3, 4$) lie outside
    $\{n - \lfloor (n+1)/2 \rfloor, n - (\lfloor (n+1)/2 \rfloor + 1)\}$.
  - `Papers.arxiv_2202_03214.filiformModel3_dim5_not_unique` (`FiliformModelIdeals.lean`):
    $\mathcal{F}_5^3$ is $1$-filiform with $\alpha = \beta = 3 \notin \{2, 1\}$ and has two
    distinct $3$-dimensional abelian ideals.
  - `Papers.arxiv_2202_03214.Z3_2_filiform_three_max_ideals` and `Z4_5_filiform_not_iso_models`
    (`Filiform.lean`): sharpness of $n \ge 5$.
- **Amended theorems**: `Papers.arxiv_2202_03214.filiform_classification_ge_five`
  (`FiliformClassification.lean`), `filiform_alpha_beta_dichotomy`,
  `filiform_even_invariants_and_unique_ideal`, and `filiform_odd_invariants_and_ideals`
  (`Filiform.lean`).

---

### 2. Section 5, Table 1, Row $Z_3^3(\alpha)$ (`main.tex`:248)

- **Compiled statement**: Table 1 lists $\alpha(Z_3^3(\alpha)) = \beta(Z_3^3(\alpha)) = 1$ for
  $\alpha \neq 0$, where $[e_1, e_1] = e_3$, $[e_1, e_2] = e_3$, and $[e_2, e_2] = \alpha e_3$.
- **Note**: Over $\mathbb{C}$, any root $r$ of $r^2 + r + \alpha = 0$ defines a
  $2$-dimensional abelian ideal $\mathrm{span}\{r e_1 + e_2, e_3\}$ because
  $[r e_1 + e_2, r e_1 + e_2] = (r^2 + r + \alpha) e_3 = 0$ and $(Z_3^3(\alpha))^2 = \mathbb{C} e_3$.
  Hence $\alpha(Z_3^3(\alpha)) = \beta(Z_3^3(\alpha)) = 2$ for every $\alpha \in \mathbb{C}$.
- **Counterexample**: `Papers.arxiv_2202_03214.Z3_3_one_alpha_ne_one` (`TablesDim2to4.lean`),
  showing $\alpha(Z_3^3(1)) \neq 1 \land \beta(Z_3^3(1)) \neq 1$.
- **Formalized statement**: `Papers.arxiv_2202_03214.Z3_3_alpha_beta` (`TablesDim2to4.lean`), proving
  $\alpha(Z_3^3(\alpha)) = 2 \land \beta(Z_3^3(\alpha)) = 2$ for all $\alpha \in \mathbb{C}$.

---

### 3. Section 5, Table 1, Row $Z_4^9(\alpha)$ (`main.tex`:282–284)

- **Compiled statement**: Table 1 lists $\alpha(Z_4^9(\alpha)) = \beta(Z_4^9(\alpha)) = 1$, where
  $[e_1, e_1] = e_4$, $[e_1, e_2] = \alpha e_4$, $[e_2, e_1] = -\alpha e_4$, $[e_2, e_2] = e_4$,
  and $[e_3, e_3] = e_4$.
- **Note**: Over $\mathbb{C}$, $\mathrm{span}\{e_1 + i e_2, e_4\}$ is a $2$-dimensional
  abelian ideal for every $\alpha \in \mathbb{C}$, since
  $[e_1 + i e_2, e_1 + i e_2] = (1 + i \alpha - i \alpha + i^2) e_4 = 0$ and
  $(Z_4^9(\alpha))^2 = \mathbb{C} e_4$. No $3$-dimensional abelian subalgebra exists, so
  $\alpha(Z_4^9(\alpha)) = \beta(Z_4^9(\alpha)) = 2$ for all $\alpha \in \mathbb{C}$.
- **Counterexample**: `Papers.arxiv_2202_03214.Z4_9_zero_alpha_ne_one` (`TablesDim2to4.lean`),
  showing $\alpha(Z_4^9(0)) \neq 1 \land \beta(Z_4^9(0)) \neq 1$.
- **Formalized statement**: `Papers.arxiv_2202_03214.Z4_9_alpha_beta` (`TablesDim2to4.lean`), proving
  $\alpha(Z_4^9(\alpha)) = 2 \land \beta(Z_4^9(\alpha)) = 2$ for all $\alpha \in \mathbb{C}$.

---

### 4. Section 5, Table 2, Row $Z_5^2$ (`main.tex`:323)

- **Compiled statement**: Table 2 lists $\alpha(Z_5^2) = \beta(Z_5^2) = 3$, where
  $[e_1, e_1] = e_2$, $[e_1, e_2] = e_4$, $[e_1, e_3] = e_4$, and $[e_2, e_1] = 2 e_4$.
- **Note**: All products among $e_2, e_3, e_4, e_5$ vanish and
  $(Z_5^2)^2 = \mathrm{span}\{e_2, e_4\} \subseteq \mathrm{span}\{e_2, e_3, e_4, e_5\}$, so
  $\mathrm{span}\{e_2, e_3, e_4, e_5\}$ is a $4$-dimensional abelian ideal. Since $Z_5^2$ is
  non-abelian, $\alpha(Z_5^2) = \beta(Z_5^2) = 4$.
- **Counterexample**: `Papers.arxiv_2202_03214.Z5_2_alpha_beta_ne_three` (`TablesDim5A.lean`),
  showing $\alpha(Z_5^2) \neq 3 \land \beta(Z_5^2) \neq 3$.
- **Formalized statement**: `Papers.arxiv_2202_03214.Z5_2_alpha_beta` (`TablesDim5A.lean`), proving
  $\alpha(Z_5^2) = 4 \land \beta(Z_5^2) = 4$.

---

### 5. Section 5, Table 6, Row $Z_5^{49}$ (`main.tex`:471–472)

- **Compiled statement**: Table 6 lists $\alpha(Z_5^{49}) = \beta(Z_5^{49}) = 3$, where
  $[e_1, e_1] = e_3$, $[e_1, e_2] = e_4$, $[e_1, e_3] = -e_5$, $[e_1, e_4] = e_5$,
  $[e_2, e_1] = -e_3$, $[e_2, e_2] = -e_4$, $[e_2, e_3] = e_5$, $[e_2, e_4] = -e_5$,
  $[e_3, e_1] = -2 e_5$, $[e_3, e_2] = 2 e_5$, $[e_4, e_1] = 2 e_5$, and $[e_4, e_2] = -2 e_5$.
- **Note**: For every basis vector $e_k$, $[e_1 + e_2, e_k] = [e_k, e_1 + e_2] = 0$, so
  $e_1 + e_2$ lies in the centre of $Z_5^{49}$. Because
  $(Z_5^{49})^2 = \mathrm{span}\{e_3, e_4, e_5\}$ is abelian,
  $\mathrm{span}\{e_1 + e_2, e_3, e_4, e_5\}$ is a $4$-dimensional abelian ideal, giving
  $\alpha(Z_5^{49}) = \beta(Z_5^{49}) = 4$.
- **Counterexample**: `Papers.arxiv_2202_03214.Z5_49_alpha_beta_ne_three` (`TablesDim5D.lean`),
  showing $\alpha(Z_5^{49}) \neq 3 \land \beta(Z_5^{49}) \neq 3$.
- **Formalized statement**: `Papers.arxiv_2202_03214.Z5_49_alpha_beta` (`TablesDim5D.lean`), proving
  $\alpha(Z_5^{49}) = 4 \land \beta(Z_5^{49}) = 4$.

## Source & Attribution

- **Title**: *Abelian subalgebras and ideals of maximal dimension in Zinbiel algebras*
- **Author(s)**: Manuel Ceballos, David A. Towers
- **Copyright**: Copyright © 2022 Manuel Ceballos, David A. Towers (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.03214 (`arXiv:2202.03214v2`); DOI: https://doi.org/10.1080/00927872.2022.2134409; *Communications in Algebra*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

- **Axiom footprint**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`). The
  cited structure theorems for complex null-filiform and filiform Zinbiel algebras
  (Adashev–Khudoyberdiyev–Omirov, *J. Gen. Lie Theory Appl.* **4** (2010), Theorems 2.4 and 2.2)
  are proved directly from first principles in `NullFiliform.lean` and `FiliformClassification.lean`.
- **Canonical carrier**: `ZinbielAlgebra` (`PaperLib.RingTheory.RotaBaxter.Tridendriform`) and
  `FreeMagma` (`Mathlib.Algebra.Free`). All declarations live in `namespace Papers.arxiv_2202_03214`.
- **Statement discrepancies**: Five compiled claims in `arXiv:2202.03214` (the unamended filiform
  proposition at `main.tex`:213 and four table rows: $Z_3^3(\alpha)$, $Z_4^9(\alpha)$, $Z_5^2$,
  and $Z_5^{49}$) require mathematical refinement over $\mathbb{C}$. Each discrepancy is documented
  in `## Formalization Notes` together with a compiling counterexample and a proved sharp statement.

## Module Map

| Module | Source Section | Main Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2202_03214.lean` | Umbrella | Re-exports all 15 modules below |
| `Basic.lean` | Sections 1–2 (`main.tex`:39–96) | `IsSubalgebra`, `IsIdeal`, `IsAbelian`, `centre`, `lowerSeries`, `derivedSeries`, `IsNilpotent`, `IsSolvable`, `IsSupersolvable`, `IsPFiliform`, `alphaInv`, `betaInv`, `nilp_lemma`, `abelian_subalgebra_codim_one_isIdeal`, `betaInv_eq_sub_one_of_alphaInv_eq_sub_one`, `structPrec`, `ofStruct` |
| `CodimTwo.lean` | Section 3 (`main.tex`:98–167) | `IsMaximalSubalgebra`, `quotientAlg`, `IsSupersolvable.maximalSubalgebra_codim_one`, `betaInv_eq_sub_two_or_sub_three`, `exDim6`, `isNilpotent_exDim6`, `isSupersolvable_exDim6`, `alphaInv_exDim6`, `betaInv_exDim6` |
| `AdaptedBasis.lean` | Section 4 (`main.tex`:176–190) | `IsPFiliform.exists_basis_prec_eq_succ`, `lemmafiliform` |
| `NullFiliform.lean` | Section 4 (`main.tex`:193–209) | `nullFiliform_basis_formula`, `nullfiliform_alphaInv`, `nullfiliform_betaInv`, `nullfiliform_unique_max_abelianIdeal`, `nullfiliform` |
| `FiliformModels.lean` | Section 4 (`main.tex`:220–222) | `filiformModel1`, `filiformModel2`, `filiformModel3`, `isPFiliform_filiformModel1`–`3`, `leftAnnihilator`, `not_iso_filiformModel1_filiformModel2`, `not_iso_filiformModel1_filiformModel3`, `not_iso_filiformModel2_filiformModel3` |
| `FiliformModelIdeals.lean` | Section 4 (`main.tex`:211–224) | `filiformIdealA`, `filiformIdealB`, `filiformModel1_alpha_beta_unique`, `filiformModel2_alpha_beta_unique`, `filiformModel3_even_alpha_beta_unique`, `filiformModel3_odd_alpha_beta_two_ideals`, `filiformModel1_dim4_counterexample`, `filiformModel1_dim5_counterexample`, `filiformModel1_dim6_counterexample`, `filiformModel3_dim5_not_unique` |
| `FiliformClassification.lean` | Section 4 (`main.tex`:219–222) | `filiform_classification_ge_five` |
| `Filiform.lean` | Section 4 (`main.tex`:211–224) | `filiform_alpha_beta_dichotomy`, `filiform_even_invariants_and_unique_ideal`, `filiform_odd_invariants_and_ideals`, `Z3_2_filiform_three_max_ideals`, `Z4_5_filiform_not_iso_models` |
| `TablesDim2to4.lean` | Section 5, Table 1 (`main.tex`:235–312) | `Z2_1`, `Z3_1`–`Z3_4`, `Z4_1`–`Z4_16`, `*_alpha_beta`, `Z3_3_one_alpha_ne_one`, `Z4_9_zero_alpha_ne_one` |
| `DimFiveCriteria.lean` | Section 5, Tables 2–8 (`main.tex`:314–576) | Shared structure-constant, coordinate-ideal, and dimension-bound criteria for `Fin 5 → ℂ` |
| `TablesDim5A.lean` | Section 5, Table 2 (`main.tex`:314–359) | `Z5_1`–`Z5_18`, `Z5_1_alpha_beta`–`Z5_18_alpha_beta`, `Z5_2_alpha_beta_ne_three` |
| `TablesDim5B.lean` | Section 5, Tables 3–4 (`main.tex`:362–410) | `Z5_19`–`Z5_31`, `Z5_19_alpha_beta`–`Z5_31_alpha_beta` |
| `TablesDim5C.lean` | Section 5, Table 5 (`main.tex`:413–456) | `Z5_32`–`Z5_47`, `Z5_32_alpha_beta`–`Z5_47_alpha_beta` |
| `TablesDim5D.lean` | Section 5, Table 6 (`main.tex`:461–501) | `Z5_48`–`Z5_59`, `Z5_48_alpha_beta`–`Z5_59_alpha_beta`, `Z5_49_alpha_beta_ne_three`, `Z5_53_neg_one_alpha_beta` |
| `TablesDim5E.lean` | Section 5, Tables 7–8 (`main.tex`:505–576) | `Z5_60`–`Z5_82`, `Z5_60_alpha_beta`–`Z5_82_alpha_beta` |
