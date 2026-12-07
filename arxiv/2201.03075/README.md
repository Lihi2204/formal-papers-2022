# A Logical Analysis of Universal Properties (`arXiv:2201.03075`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Talal H. Alrawajfeh's paper *"A Logical Analysis of Universal Properties"*.

## Formalization Notes

Formalization target: Talal H. Alrawajfeh, *"A Logical Analysis of Universal Properties"* (`arXiv:2201.03075v2`, submitted `2022-01-09`, updated `2022-02-14`).

All items below concern statements in the source paper (`paper.tex`). Each discrepancy is accompanied by a compiling Lean counterexample on canonical mathematical carriers and a proved sharp amended statement.

---

### 1. Strict Inequality in the Natural-Numbers Example (`paper.tex`, line 108)

- **Compiled source statement**: After Definition 2.1, the paper considers $\mathbb{N}$ with least element $1$ and defines $R(a, b) := a > b$, asserting that $u = 1$ is $R$-universal.
- **Note**: For any $u$, the condition $\forall x,\, R(x, u)$ requires $R(u, u)$, i.e. $u > u$, which is false. Thus no element of $\mathbb{N}^+$ (or $\mathbb{N}$) is $R$-universal for strict $>$.
- **Lean counterexamples**:
  - `Papers.arxiv_2201_03075.not_isEqUniversal_gt_pnat` (`∀ u : ℕ+, ¬ IsEqUniversal (fun a b ↦ a > b) u`)
  - `Papers.arxiv_2201_03075.not_isEqUniversal_gt_one_pnat` (`¬ IsEqUniversal (fun a b ↦ a > b) (1 : ℕ+)`)
  - `Papers.arxiv_2201_03075.not_isEqUniversal_gt_nat` (`∀ u : ℕ, ¬ IsEqUniversal (fun a b ↦ a > b) u`)
- **Amended statements** (`Papers/arxiv_2201_03075/UniversalRel.lean`):
  - Replacing strict $>$ by non-strict $\ge$ makes $1 \in \mathbb{N}^+$ (and $0 \in \mathbb{N}$) uniquely $R$-universal: `Papers.arxiv_2201_03075.isEqUniversal_ge_pnat`, `Papers.arxiv_2201_03075.isEqUniversal_ge_pnat_iff`, and `Papers.arxiv_2201_03075.isEqUniversal_ge_nat`.

---

### 2. Propositional Implication vs. Equivalence Universality (`paper.tex`, lines 116–126)

- **Compiled source statement**: Having introduced Equation (1) (requiring $v \equiv u$) and Equation (2) (requiring $v \implies u$), line 126 proves that any two propositions $u_1, u_2$ satisfying Equation (2) are equivalent ($u_1 \equiv u_2$) and concludes: *"Therefore, (1) and (2) are equivalent."*
- **Note**: While Equation (1) implies Equation (2) (and its dual $u \implies v$), Equation (2) does not imply Equation (1) for a fixed $(R, u)$: a proposition $v$ satisfying $\forall x,\, R(x, v)$ need not itself satisfy Equation (2), so $v \implies u$ does not yield $u \implies v$.
- **Lean counterexamples**:
  - `Papers.arxiv_2201_03075.prop_counterexample_impl_not_equiv`: for `R := fun _ _ : Prop ↦ True` and `u := True`, `IsPropImplUniversal R True` holds while `IsPropEquivUniversal R True` fails (refuted at `v := False`).
  - `Papers.arxiv_2201_03075.prop_counterexample_dualImpl_not_equiv`: dual counterexample at `u := False` for `IsPropDualImplUniversal`.
- **Amended statements** (`Papers/arxiv_2201_03075/UniversalRel.lean`):
  - Any two propositions satisfying Equation (2) (resp. its dual) are logically equivalent: `Papers.arxiv_2201_03075.iff_of_isPropImplUniversal` and `Papers.arxiv_2201_03075.iff_of_isPropDualImplUniversal`.
  - Equation (1) is equivalent to the conjunction of Equation (2) and its dual: `Papers.arxiv_2201_03075.isPropEquivUniversal_iff_impl_and_dualImpl`.

---

### 3. Categorical Unique-Arrow vs. Isomorphism Universality (`paper.tex`, lines 128–140)

- **Compiled source statement**: Having introduced Equation (3) (requiring $v \cong u$) and Equation (4) (requiring $\exists!\, m : v \to u$), line 140 proves that any two objects $u_1, u_2$ satisfying Equation (4) admit a unique isomorphism $u_1 \cong u_2$ and concludes: *"Therfore, (4) and (3) are equivalent."*
- **Note**: Even in the category `GrpCat` of groups, neither Equation (4) nor Equation (3) implies the other for a fixed $(R, u)$:
  1. For a terminal object $u$ with $R(a, b) := \top$, every object $v$ has a unique arrow $v \to u$ (so Equation (4) holds), even when non-isomorphic objects $v$ satisfy $\forall x,\, R(x, v)$ (so Equation (3) fails).
  2. Conversely, if $R(a, b) := (b \cong u)$ and $u$ has multiple endomorphisms (such as $\mathrm{id}_{\mathbb{Z}}$ and the trivial homomorphism on $\mathbb{Z}$), then Equation (3) holds while Equation (4) fails at $v = u$.
  (In addition, the prose on line 140 states that the isomorphism is unique, whereas Equation (3) as displayed states $v \cong u$ without uniqueness.)
- **Lean counterexamples**:
  - `Papers.arxiv_2201_03075.grpCat_counterexample_uniqueArrow_not_iso`: in `GrpCat.{0}` with `R := fun _ _ ↦ True`, `GrpCat.of PUnit` satisfies `IsCatUniqueArrowUniversal` but fails `IsCatIsoUniversal` (witnessed by `GrpCat.of (Multiplicative ℤ)`).
  - `Papers.arxiv_2201_03075.grpCat_counterexample_iso_not_uniqueArrow`: in `GrpCat.{0}` with `u := GrpCat.of (Multiplicative ℤ)` and `R := fun _ b ↦ Nonempty (b ≅ u)`, `u` satisfies `IsCatIsoUniversal` but fails `IsCatUniqueArrowUniversal`.
- **Amended statements** (`Papers/arxiv_2201_03075/UniversalRel.lean`):
  - Any two objects satisfying Equation (4) (resp. its dual) admit a unique isomorphism: `Papers.arxiv_2201_03075.exists_unique_iso_of_isCatUniqueArrowUniversal`, `Papers.arxiv_2201_03075.uniqueIso_of_isCatUniqueArrowUniversal`, and `Papers.arxiv_2201_03075.uniqueIso_of_isCatDualUniqueArrowUniversal`.
  - Under the stronger assumption that all objects satisfying $\forall x,\, R(x, \cdot)$ admit unique morphisms between one another, Equation (4) implies Equation (3): `Papers.arxiv_2201_03075.isCatIsoUniversal_of_isCatUniqueArrowUniversal_of_all`.

---

### 4. Unique Cone Morphism as a Preorder on Binary Fans (`paper.tex`, lines 188–196)

- **Compiled source statement**: In the binary product discussion following Remark 3.2, line 196 states that the relation *"existence of a unique arrow $u : X \to A \times B$ that satisfies $\pi_A \circ u = p_A$ and $\pi_B \circ u = p_B$"* defines a preorder $\preccurlyeq$ between cone structures.
- **Note**: On the category `Limits.BinaryFan A B` in a general category, the relation $\exists!\, m : c_1 \to c_2$ is neither reflexive nor transitive:
  - *Reflexivity fails* whenever a cone $c$ admits more than one cone endomorphism.
  - *Transitivity fails* when `cx ⟶ cy` and `cy ⟶ cz` are singletons while `cx ⟶ cz` contains two distinct cone morphisms.
- **Lean counterexamples**:
  - `Papers.arxiv_2201_03075.not_refl_uniqueConeHom_type`: in `Type 0`, the binary fan over `(PUnit, PUnit)` with vertex `Bool` has distinct constant endomorphisms, giving a counterexample to reflexivity.
  - `Papers.arxiv_2201_03075.not_trans_uniqueConeHom`: on the finite four-object category `Papers.arxiv_2201_03075.FourObj` (`x, y, z, t` with `t` terminal, unique `x ⟶ y` and `y ⟶ z`, and two arrows `xz₀ ≠ xz₁ : x ⟶ z`), `cx ⟶ cy` and `cy ⟶ cz` are unique while `cx ⟶ cz` is not.
- **Amended statements** (`Papers/arxiv_2201_03075/PreorderUniversal.lean`, `UniversalRel.lean`):
  - Existence of *at least one* cone morphism `Nonempty (c₁ ⟶ c₂)` gives a genuine preorder via `Papers.arxiv_2201_03075.ArrowPreorder (Limits.BinaryFan A B)` in which every limit fan is universal (`Papers.arxiv_2201_03075.binaryFan_homPreorder_isPreorderRelUniversal_iff`, `Papers.arxiv_2201_03075.binaryFan_isLimit_implies_homPreorder_universal`).
  - Existence of a *unique* cone morphism into `p` is the terminal-cone / Equation (4) condition `IsCatUniqueArrowUniversal`, which characterizes `Limits.IsLimit p` (`Papers.arxiv_2201_03075.binaryFan_isLimit_iff_isCatUniqueArrowUniversal`).

---

### 5. Missing `P(v)` Guard in Remark 4.2 and Proposition 4.3 (`paper.tex`, lines 241–298)

- **Compiled source statement**: Equations (7) and (8) (Remark 4.2, lines 249 and 253) write:
  $$P(u) \wedge [\forall x : P(x) \wedge P(u) \implies x \preccurlyeq u] \wedge \forall v : [\forall x : P(x) \wedge P(v) \implies x \preccurlyeq v] \implies v \approx u$$
  (and dually with $\succcurlyeq$), while the accompanying text writes $\phi(P(a), P(b)) = P(a) \wedge P(b)$ rather than $(P(a) \wedge P(b)) \implies a \preccurlyeq b$. Proposition 4.3 (lines 259–269) asserts that this condition holds if and only if $P(u) \wedge \forall x : P(x) \implies x \preccurlyeq u$ (and dually $x \succcurlyeq u$).
- **Note**: In Equations (7)–(8), the quantifier over $v$ omits the hypothesis $P(v)$. Any $v$ with $\neg P(v)$ makes $\forall x,\, P(x) \wedge P(v) \implies x \preccurlyeq v$ vacuously true, forcing $v \approx u$. Thus the converse direction of Proposition 4.3 fails whenever some $v$ with $\neg P(v)$ is not $\preccurlyeq$-equivalent to $u$ (and indeed line 295 of the proof only concludes $P(u) \wedge P(v) \implies u \approx v$).
  - *Minor companion notes in Section 4*: Line 212 writes $\mathrm{dom}(g) = X$ instead of $\mathrm{dom}(g) = Y$ in the product-triple predicate $P(Y, f, g)$; line 298 parenthetically labels $\forall x,\, P(x) \implies x \preccurlyeq u$ as *"minimal"* and $x \succcurlyeq u$ as *"maximal"*, reversing standard greatest/least terminology for $\preccurlyeq$.
- **Lean counterexamples**:
  - `Papers.arxiv_2201_03075.fin2_counterexample_isPredUMPUnamended`: on `Fin 2` with `P x := (x = 1)`, `1` is the greatest element satisfying `P` yet `IsPredUMPUnamended P 1` fails (refuted at `v = 0`).
  - `Papers.arxiv_2201_03075.fin2_counterexample_isPredUMPDualUnamended`: on `Fin 2` with `P x := (x = 0)`, `0` is the least element satisfying `P` yet `IsPredUMPDualUnamended P 0` fails (refuted at `v = 1`).
  - `Papers.arxiv_2201_03075.real_counterexample_isPredUMPUnamended`: on `ℝ` with `P x := (x ≤ 0)`, `0` is greatest yet `IsPredUMPUnamended P 0` fails (refuted at `v = 1`).
- **Amended statements** (`Papers/arxiv_2201_03075/PropertyUniversal.lean`):
  - Exact characterization of the unamended formula: `Papers.arxiv_2201_03075.isPredUMPUnamended_iff_forall_le_and_off_pred` and `Papers.arxiv_2201_03075.isPredUMPDualUnamended_iff_forall_ge_and_off_pred`.
  - Guarded uniqueness (`∀ v, P v → ...`) restores the full equivalence in both primal and dual forms: `Papers.arxiv_2201_03075.isPredUMP_iff_forall_le`, `Papers.arxiv_2201_03075.isPredUMPDual_iff_forall_ge`, and `Papers.arxiv_2201_03075.isPredUMPDual_iff_orderDual`.
  - Optimization equivalence: `Papers.arxiv_2201_03075.isPredUMP_iff_isGreatest` (`IsGreatest {x | P x} u`) and `Papers.arxiv_2201_03075.isPredUMPDual_iff_isLeast` (`IsLeast {x | P x} u`), with concrete real-interval witnesses `Papers.arxiv_2201_03075.real_interval_witness_isPredUMP` and `Papers.arxiv_2201_03075.real_interval_witness_isPredUMPDual`.

## Source & Attribution

- **Title**: *A Logical Analysis of Universal Properties*
- **Author**: Talal H. Alrawajfeh
- **Copyright**: Copyright © 2022 Talal H. Alrawajfeh (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2201.03075 (`arXiv:2201.03075v2`, submitted `2022-01-09`, updated `2022-02-14` in `arXiv math.LO`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Both the source preprint and this adapted formalization are provided "as-is", without warranties of any kind (see Section 5 of CC BY 4.0 at https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2201_03075.lean`, `Papers/arxiv_2201_03075/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the source preprint. Mathematical definitions, examples, remarks, and propositions were translated and proved in Lean 4, with statement discrepancies and repaired formulations documented in `## Formalization Notes`.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

- **Scope**: Complete formalization of all definitions, examples, equations, remarks, and propositions across Sections 1–4 of the source paper (`paper.tex`), together with compiling counterexamples and amended formulations for five statement discrepancies recorded in `## Formalization Notes`.

## Module Mapping

| Paper section / labels | Lean module | Summary of contents |
|:--- |:--- |:--- |
| Core definitions (Sections 2–4) | [`Defs.lean`](Papers/arxiv_2201_03075/Defs.lean) | `IsEqUniversal`, `IsPropEquivUniversal`, `IsPropImplUniversal`, `IsPropDualImplUniversal`, `IsCatIsoUniversal`, `IsCatUniqueArrowUniversal`, `IsCatDualUniqueArrowUniversal`, `IsPreorderRelUniversal`, `relOfImpliesLe`, `relOfImpliesGe`, `propRel*`, `IsPredUniversal`, `IsPredUMPUnamended`, `IsPredUMPDualUnamended`, `IsPredUMP`, `IsPredUMPDual`, and `*_def` / `@[simp, grind =] *_iff` APIs |
| Section 1 (Product UMP) & Section 2 (Definition 2.1, Equations (1)–(4)) | [`UniversalRel.lean`](Papers/arxiv_2201_03075/UniversalRel.lean) | `Limits.BinaryFan` / `Limits.IsLimit` product UMP and unique isomorphism; `ℕ+`/`ℕ` strict vs. non-strict order results; propositional implication vs. equivalence proofs and counterexamples; categorical / `GrpCat` unique-morphism vs. isomorphism theorems and counterexamples |
| Section 3 (Definition 3.1, Remark 3.2, cone preorders) | [`PreorderUniversal.lean`](Papers/arxiv_2201_03075/PreorderUniversal.lean) | `AntisymmRel` and quotient/antisymmetrization preorders via `Preorder.lift`; `IsPreorderRelUniversal` specializations (`PartialOrder`, `Prop`, `OrderDual`); implication-induced UMPs; reflexivity (`Type 0`) and transitivity (`FourObj`) counterexamples for unique-cone-morphism reachability and positive `ArrowPreorder (Limits.BinaryFan A B)` characterization |
| Section 4 (Definition 4.1, Remark 4.2, Proposition 4.3, optimization) | [`PropertyUniversal.lean`](Papers/arxiv_2201_03075/PropertyUniversal.lean) | Property-induced relations and `isProductFanTriple` / `productFanTripleToBinaryFan`; unamended forward implications, exact off-predicate characterizations, and `Fin 2` / `ℝ` counterexamples; repaired primal/dual `IsPredUMP` / `IsPredUMPDual` equivalences; `IsGreatest` / `IsLeast` optimization equivalences and real / non-antisymmetric preorder witnesses |
| Umbrella export | [`../arxiv_2201_03075.lean`](Papers/arxiv_2201_03075/) | Top-level re-export of all four modules |
| Statement discrepancies | `## Formalization Notes` | Detailed mathematical discrepancies, Lean counterexamples, and amended statements |

## Building & Checking

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2201_03075'
```
