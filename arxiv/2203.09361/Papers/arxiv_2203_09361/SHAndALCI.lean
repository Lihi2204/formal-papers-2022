module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Borgwardt, Jörg Hoffmann, Alisa
   Kovtunova, Markus Krötzsch, Bernhard Nebel, Marcel Steinmetz, "Expressivity of Planning with
   Horn Description Logic Ontologies (Technical Report)", arXiv:2203.09361,
   https://arxiv.org/abs/2203.09361. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09361.SH
public import Papers.arxiv_2203_09361.ALCI

/-!
# Non-Compilability of $\mathcal{SH}$ and $\mathcal{ALCI}$ eKABs (Theorem 6)

This module combines `sh_no_poly_compilation` (`SH.lean`) and `alci_no_poly_compilation`
(`ALCI.lean`) into **Theorem 6** (`no-compilation.tex`, `thm:sh-alci-no-polynomial-compilation`):
there is no polynomial compilation scheme from $\mathcal{SH}$ or $\mathcal{ALCI}$ eKABs to PDDL with
derived predicates that preserves plan size polynomially.
-/

public section

namespace Papers.arxiv_2203_09361

/-- **Theorem 6** (`no-compilation.tex`, `thm:sh-alci-no-polynomial-compilation`):
There is no polynomial compilation scheme from $\mathcal{SH}$ eKABs or from $\mathcal{ALCI}$ eKABs
to PDDL with derived predicates that preserves plan size polynomially. -/
theorem sh_alci_no_poly_compilation :
    (¬ ∃ f : CompilationScheme SHDomains, f.IsPolynomial ∧ f.PreservesPlanSizePoly) ∧
    (¬ ∃ f : CompilationScheme ALCIDomains, f.IsPolynomial ∧ f.PreservesPlanSizePoly) :=
  ⟨sh_no_poly_compilation, alci_no_poly_compilation⟩

/-- **Theorem 6 (Full FO-Rule PDDL)** (`preliminaries.tex:190`, `no-compilation.tex`,
`thm:sh-alci-no-polynomial-compilation`):
There is no polynomial compilation scheme from $\mathcal{SH}$ eKABs or from $\mathcal{ALCI}$ eKABs
to full FO-rule PDDL with derived predicates (`CompilationSchemeFO`) that preserves plan size
polynomially. -/
theorem sh_alci_no_poly_compilation_fo :
    (¬ ∃ f : CompilationSchemeFO SHDomains, f.IsPolynomial ∧ f.PreservesPlanSizePoly) ∧
    (¬ ∃ f : CompilationSchemeFO ALCIDomains, f.IsPolynomial ∧ f.PreservesPlanSizePoly) :=
  ⟨sh_no_poly_compilation_fo, alci_no_poly_compilation_fo⟩

end Papers.arxiv_2203_09361
