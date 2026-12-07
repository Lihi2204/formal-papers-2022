# On Schreier Varieties of Racks (`arXiv:2210.04274v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Georgii Kadantsev and Aleksandra Shutova, *On Schreier varieties of racks* (`arXiv:2210.04274v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Georgii Kadantsev and Aleksandra Shutova, *On Schreier varieties of racks*, `arXiv:2210.04274v1` (`main.tex`), formalized under standard Lean axioms.

### 1. Inverse Self-Distributivity Exponent in Axiom R1 (`main.tex`, *Introduction*, line 59)

- **Compiled source statement**: In *Introduction* (`main.tex`, lines 58–59), the two equations of R1 are printed as
  $$(x \triangleright y) \triangleright z = (x \triangleright z) \triangleright (y \triangleright z), \qquad (x \triangleright^{-1} y) \triangleright^{-1} z = (x \triangleright^{-1} z) \triangleright^{-1} (y \triangleright z).$$
- **Note**: In the second equation, the final factor is written $(y \triangleright z)$ rather than $(y \triangleright^{-1} z)$. Because $x \mapsto x \triangleright^{-1} z$ is the inverse automorphism to $x \mapsto x \triangleright z$, inverse right self-distributivity requires $y \triangleright^{-1} z$ in the rightmost position; the printed identity fails on both the two-generator Fenn–Rourke free rack $\mathrm{FR}(\{0, 1\})$ (`main.tex`, lines 106–108) and the conjugation quandle $\mathrm{Conj}(S_4)$ (`main.tex`, line 70).
- **Counterexamples & formalized statement**:
  - `Papers.arxiv_2210_04274.not_forall_literal_r1_inv_freeRack_bool` (`Papers/arxiv_2210_04274/Defs.lean`) refutes $(x \triangleright^{-1} y) \triangleright^{-1} z = (x \triangleright^{-1} z) \triangleright^{-1} (y \triangleright z)$ on `FreeRack Bool`.
  - `Papers.arxiv_2210_04274.not_forall_literal_r1_inv_rightConj_perm_fin4` (`Papers/arxiv_2210_04274/Defs.lean`) refutes the same literal identity on the finite quandle `RightConj (Equiv.Perm (Fin 4))`.
  - `Papers.arxiv_2210_04274.rightInvAct_self_distrib` (`Papers/arxiv_2210_04274/Defs.lean`) proves $(x \triangleright^{-1} y) \triangleright^{-1} z = (x \triangleright^{-1} z) \triangleright^{-1} (y \triangleright^{-1} z)$ for every `Rack`.

### 2. Reduced-Tail Condition and Zero Self-Power Exponent in Normal-Form Uniqueness (`main.tex`, *Proof*, lines 142 and 151–157)

- **Compiled source statement**: In *Proof* (`main.tex`, lines 150–157), uniqueness of the basis representation
  $$x_0^k \triangleright^{\varepsilon_1} x_1 \triangleright^{\varepsilon_2} \cdots \triangleright^{\varepsilon_n} x_n = y_0^l \triangleright^{\xi_1} y_1 \triangleright^{\xi_2} \cdots \triangleright^{\xi_m} y_m$$
  is stated under $k, l \neq 0$, $x_0 \neq x_1$, and $y_0 \neq y_1$, concluding $n = m$, $\varepsilon_i = \xi_i$, $\overline{x_i} = \overline{y_i}$, and $k = l$.
- **Note**: Two standard normal-form conventions are needed for existence and uniqueness simultaneously:
  1. The signed tail $(x_1, \varepsilon_1), \dots, (x_n, \varepsilon_n)$ must be reduced in the free group on the basis indices (no adjacent inverse pairs $(b, \varepsilon), (b, -\varepsilon)$); otherwise R2 cancellation $(u \triangleright b) \triangleright^{-1} b = u$ produces distinct signed words with $x_0 \neq x_1$ evaluating to the same element.
  2. Under the paper's self-power convention $(x, w)^n = (x, x^n w)$ for $n \in \mathbb{Z}$ (`main.tex`, lines 118 and 128), each lifted basis element $r_i \in S_R$ itself has exponent $k = 0$ and empty tail ($r_i = r_i^0$), so $k, l$ range over all of $\mathbb{Z}$ including $0$.
- **Counterexamples & formalized statement**:
  - `Papers.arxiv_2210_04274.not_unique_unreduced_signedWord_freeRack_bool` (`Papers/arxiv_2210_04274/SchreierRack.lean`) exhibits $(((a^1 \triangleright b) \triangleright^{-1} b) \triangleright b) = a^1 \triangleright b$ in `FreeRack Bool` with $k = l = 1 \neq 0$ and $a \neq b$ of distinct tail lengths $3 \neq 1$.
  - `Papers.arxiv_2210_04274.not_exists_nonzero_zpow_reducedNormalForm_of_true` (`Papers/arxiv_2210_04274/SchreierRack.lean`) shows that `FreeRack.of true` in `FreeRack Bool` admits no reduced normal form with $k \neq 0$.
  - `Papers.arxiv_2210_04274.existsUnique_freeQuandle_normalForm`, `Papers.arxiv_2210_04274.existsUnique_freeRack_normalForm`, and `Papers.arxiv_2210_04274.FreeRackBasis.ofExistsUniqueNormalForm` (`Papers/arxiv_2210_04274/SchreierRack.lean`) establish existence and uniqueness over `IsReducedSignedTail` and $n \in \mathbb{Z}$, while `Subrack.isFreeRack` proves the main theorem unconditionally via `bijective_lift_subrackBasisGen`.

## Source & Attribution

- **Title**: *On Schreier varieties of racks*
- **Author(s)**: Georgii Kadantsev, Aleksandra Shutova
- **Copyright**: Copyright © 2022 Georgii Kadantsev, Aleksandra Shutova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.04274 (`arXiv:2210.04274v1`, `arXiv:2210.04274`, submitted 2022-10-09); arXiv math.GR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

Every definition, algebraic representation, intermediate lemma, and theorem of `arXiv:2210.04274v1` is formalized inside `namespace Papers.arxiv_2210_04274` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), built on `Mathlib` (`Rack`, `Quandle`, `FreeGroup`, `CoxeterMatrix`, `CoxeterSystem`) and `PaperLib` (`ShelfEquiv`, `Subrack`, `Subquandle`, `CoxeterSystem.IsReflectionSubgroup`):

1. **Schreier property for free quandles (`Subquandle.instIsFreeQuandle`, `Subquandle.isFreeQuandle`)**: Every subquandle of a free quandle is a free quandle, proved unconditionally via geodesic loop-edge Schreier transversals on left cosets in `FreeGroup X`.
2. **Schreier property for free racks (`Subrack.instIsFreeRack`, `Subrack.isFreeRack`)**: Every subrack of a free rack is a free rack, proved by analyzing the integer self-power fibers `{(x, x^n w) | n : ℤ}` of `toFreeQuandle : FreeRack X →◃ FreeQuandle X`, establishing full fiber containment `f⁻¹(x^w) ⊆ R`, lifting a free quandle basis of `R.map toFreeQuandle` along the unique reduced-tail section `canonicalSection`, and proving normal-form existence and uniqueness (`existsUnique_freeRack_normalForm`, `FreeRackBasis.ofExistsUniqueNormalForm`).
3. **Schreier property for free involutory quandles and free involutory racks (`subrack_isFreeInvolutoryRack_of_subquandle_free`, `Subquandle.isFreeInvolutoryQuandle`, `Subrack.isFreeInvolutoryRack`)**: Over the universal Coxeter group `UniversalCoxeterGroup X` ($\langle X \mid x^2 = 1 \;\forall x \in X \rangle$), we formalize both the paper's conditional fiber-lifting reduction from involutory racks to involutory quandles and an unconditional proof via the Dyer–Deodhar reflection-subgroup theorem that every subquandle of a free involutory quandle is free, yielding unconditionally that every subrack of a free involutory rack is a free involutory rack.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2210_04274/Defs.lean` | Right-action rack/quandle conventions (`rightAct`, `rightInvAct`), integer self-powers (`selfApplyZPow`) and signed word evaluation (`evalSignedWord`), right-conjugation quandles (`RightConj`) and the $\mathrm{Adconj} \dashv \mathrm{Conj}$ adjunction (`adconjAdjunction`), Fenn–Rourke free racks (`FreeRack`, `FreeRackBasis`, `IsFreeRack`), and R1b counterexamples. |
| `Papers/arxiv_2210_04274/FreeQuandle.lean` | Joyce's free quandle (`FreeQuandle`, `FreeQuandleBasis`, `IsFreeQuandle`), rack-to-quandle projection (`toFreeQuandle`), generator conjugacy separation and centralizers in `FreeGroup X`, fiber characterization (`toFreeQuandle_eq_iff`), and finite dihedral sharpness witness. |
| `Papers/arxiv_2210_04274/SchreierQuandle.lean` | Conjugation closure of subquandles of `FreeQuandle X`, geodesic Schreier basis construction on `FreeGroup X`, and unconditional proof of `Subquandle.isFreeQuandle`. |
| `Papers/arxiv_2210_04274/SchreierRack.lean` | Fiber subrack generation and preimage containment (`fiber_subset_subrack`, `comap_map_toFreeQuandle`), reduced-tail canonical section (`canonicalSection`), unconditional proof of `Subrack.isFreeRack`, normal-form existence/uniqueness (`existsUnique_freeQuandle_normalForm`, `existsUnique_freeRack_normalForm`, `FreeRackBasis.ofExistsUniqueNormalForm`), and `FreeRack Bool` / quandle benchmarks. |
| `Papers/arxiv_2210_04274/UniversalCoxeter.lean` | Universal Coxeter group (`UniversalCoxeterGroup`), universal property, adjacent-distinct reduced-word normal form (`redWordEquiv`), generator conjugacy separation, generator centralizers (`comm_of_iff_involutory`), and infinite order of products of distinct reflections (`orderOf_mul_eq_zero_of_isReflection_ne`). |
| `Papers/arxiv_2210_04274/FreeInvolutory.lean` | Free involutory racks (`FreeInvolutoryRack`, `IsFreeInvolutoryRack`) and free involutory quandles (`FreeInvolutoryQuandle`, `IsFreeInvolutoryQuandle`), universal properties, and two-element fiber theorem (`toFreeInvolutoryQuandle_eq_iff`). |
| `Papers/arxiv_2210_04274/InvolutoryRack.lean` | Two-element fiber containment and reduced-tail section (`involutoryCanonicalSection`), conditional reduction (`subrack_isFreeInvolutoryRack_of_subquandle_free`), unconditional Dyer–Deodhar proof of `Subquandle.isFreeInvolutoryQuandle`, unconditional proof of `Subrack.isFreeInvolutoryRack`, and `Fin 3` / `Quandle.Dihedral 3` benchmarks. |
| `Papers/arxiv_2210_04274.lean` | Top-level umbrella module re-exporting all modules of the formalization. |

See `## Formalization Notes` for formalization notes on minor statement discrepancies in `arXiv:2210.04274v1`.
