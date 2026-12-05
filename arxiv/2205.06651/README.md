# Univalent Typoids (`arXiv:2205.06651v1`)

Lean 4 formalization of Iosif Petrakis, *Univalent typoids* (`arXiv:2205.06651v1`), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms or
megatheorems.

## Formalization Notes

Source: Iosif Petrakis, *Univalent typoids* (`arXiv:2205.06651v1`), compiled LaTeX source
`main.tex`.

All counterexamples and repairs below are formalized under standard Lean axioms in
`Papers/arxiv_2205_06651/Exponential.lean`.

### 1. Section 5 (`main.tex`, line 1902): Unspecified 2-level equivalence $\cong_{\mathcal{B}^{\mathcal{A}}}$ in the exponential typoid

- **Compiled statement**: Line 1902 introduces the exponential typoid as the 6-tuple
  $\mathcal{B}^{\mathcal{A}} := (B^A, \simeq_{\mathcal{B}^{\mathcal{A}}}, \mathrm{eqv}_{\mathcal{B}^{\mathcal{A}}}, \ast_{\mathcal{B}^{\mathcal{A}}}, ^{-1_{\mathcal{B}^{\mathcal{A}}}}, \cong_{\mathcal{B}^{\mathcal{A}}})$,
  while lines 1903--2070 specify only the carrier $B^A \equiv \sum_{f : A \to B} \mathrm{Typfun}(f)$,
  the 1-equivalence $\simeq_{\mathcal{B}^{\mathcal{A}}}$, reflexivity $\mathrm{eqv}$, composition
  $\ast$, and inversion $^{-1}$, omitting the definition of $\cong_{\mathcal{B}^{\mathcal{A}}}$.
- **Resolution**: `Papers.arxiv_2205_06651.ExpCong` supplies the canonical pointwise 2-level
  equivalence comparing the 1-components $\Theta_{f,g}$ pointwise via $\cong_{\mathcal{B}}$:
  $$e \cong_{\mathcal{B}^{\mathcal{A}}} d :\equiv \prod_{x : A} \big(\Theta_e(x) \cong_{\mathcal{B}} \Theta_d(x)\big).$$
  With this definition, `Typoid.exp 𝒜 ℬ` satisfies all typoid axioms unconditionally for arbitrary
  typoids $\mathcal{A}, \mathcal{B}$ and preserves both 2-extensionality
  (`Typoid.exp_isTwoExtensional`) and 2-propositionality (`Typoid.exp_isTwoProp`).

### 2. Section 5, Proposition 5.1 (`main.tex`, lines 2076--2086): Missing 2-extensionality and 2-propositionality hypotheses on $\mathcal{B}$

- **Compiled statement**: *"Let $\mathcal{A}, \mathcal{B}$ be typoids. If $\mathcal{B}$ is univalent,
  then $\mathcal{B}^{\mathcal{A}}$ is univalent."*
- **Note**: The proof sketch (`main.tex`, lines 2080--2086) extracts from
  $(\Theta_{f,g}, \Theta_{f,g}^2) : \phi \simeq_{\mathcal{B}^{\mathcal{A}}} \theta$ a path
  $\alpha : f =_{A \to B} g$ via univalence of $\mathcal{B}$ and function extensionality, and then
  invokes Theorem 2.7.2 of the HoTT Book to deduce $\phi =_{B^A} \theta$. However, for
  $\phi = (f, \Phi_f, U, \Phi_f^2)$ and $\theta = (g, \Phi_g, W, \Phi_g^2)$, Theorem 2.7.2 requires
  an equality $\alpha_*(\Phi_f, U, \Phi_f^2) = (\Phi_g, W, \Phi_g^2)$ inside $\mathrm{Typfun}(g)$.
  In general:
  1. The commuting squares $\Theta_{f,g}^2$ imply only a 2-equivalence
     $\alpha_*(\Phi_f)(x, y, e) \cong_{\mathcal{B}} \Phi_g(x, y, e)$, not an equality
     $\alpha_*(\Phi_f)(x, y, e) = \Phi_g(x, y, e)$, unless $\cong_{\mathcal{B}}$ is
     *2-extensional* ($e \cong_{\mathcal{B}} d \to e = d$).
  2. Even when $\alpha_*(\Phi_f) = \Phi_g$, the hypothesis $\phi \simeq_{\mathcal{B}^{\mathcal{A}}} \theta$
     imposes no compatibility between the transported 2-cell proofs $\alpha_*(U, \Phi_f^2)$ and
     $(W, \Phi_g^2)$, which need not be equal unless $\cong_{\mathcal{B}}$ is *2-propositional*
     (every type $e \cong_{\mathcal{B}} d$ is a subsingleton / mere proposition).
- **Compiling counterexamples** (both on the genuinely non-UIP groupoid `Core (Type 0)`, witnessed
  by `coreType_not_subsingleton_hom`, and valid independently of the choice of
  $\cong_{\mathcal{B}^{\mathcal{A}}}$ since they refute the existence of any path
  $\phi \longrightarrow \theta$ in $B^A$):
  1. `Papers.arxiv_2205_06651.exp_counterexample_not_twoExtensional`: constructs a strictly
     univalent, 2-propositional typoid $\mathcal{B}$ on `Core (Type 0)` whose equivalences carry an
     inert `Bool` tag ignored by $\cong_{\mathcal{B}}$ (so `¬ ℬ.IsTwoExtensional`), together with
     $\phi, \theta \in B^A$ (with $\mathcal{A} = \mathcal{A}_0$) that are equivalent in
     $\mathcal{B}^{\mathcal{A}}$ yet satisfy `IsEmpty (φ ⟶ θ)`, yielding
     `IsEmpty (IsUnivalent (Typoid.exp 𝒜 ℬ))`.
  2. `Papers.arxiv_2205_06651.exp_counterexample_not_twoProp`: constructs a strictly univalent,
     2-extensional typoid $\mathcal{B}$ on `Core (Type 0)` whose 2-congruences carry a
     transport-preserved `Bool` tag (`PLift (p = q) × Bool`, so `¬ ℬ.IsTwoProp`), together with
     $\phi, \theta \in B^A$ admitting an explicit data-valued equivalence $(\Theta, \Theta^2)$
     (hence also an inhabitant of `ExpRel φ θ`) yet satisfying `IsEmpty (φ ⟶ θ)`, yielding
     `IsEmpty (IsUnivalent (Typoid.exp 𝒜 ℬ))`.
- **Formalization**: `Papers.arxiv_2205_06651.IsUnivalent.exp` (and strictness
  `IsUnivalent.exp_isStrict`) proves that if $\mathcal{B}$ is univalent, 2-extensional
  (`Typoid.IsTwoExtensional ℬ`), and 2-propositional (`Typoid.IsTwoProp ℬ`), then
  $\mathcal{B}^{\mathcal{A}}$ is (strictly) univalent for every typoid $\mathcal{A}$. Both
  conditions hold for every standard example in the paper ($\mathcal{A}_0$, $\mathrm{Fun}(A, B)$,
  $\mathrm{DepFun}(A, P)$, $\mathcal{U}$, $\mathcal{A}^t$; see e.g. `Typoid.expEqIsUnivalent`)
  and are preserved by forming exponentials (`Typoid.exp_isTwoExtensional`,
  `Typoid.exp_isTwoProp`).

## Source & Attribution

- **Title**: *Univalent typoids*
- **Author(s)**: Iosif Petrakis
- **Copyright**: Copyright © 2022 Iosif Petrakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.06651 (`arXiv:2205.06651v1`); arXiv math.CT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Setting & Scope

The source paper develops the theory of typoids and univalent typoids in informal univalent type
theory (Martin-Löf intensional type theory extended with Voevodsky's univalence axiom). Because
Lean's built-in `Eq` satisfies uniqueness of identity proofs (UIP), this formalization works inside
the **Hofmann–Streicher groupoid model** (`CategoryTheory.Groupoid`), where:

- types are groupoids `A` and 1-paths `x =_A y` are groupoid morphisms `x ⟶ y` (genuinely non-UIP,
  witnessed concretely on `Core (Type 0)` and `SingleObj (Multiplicative (ZMod 2))`);
- functions are functors `f : A ⥤ B`, dependent families are functors into `Type` (or
  `GroupoidFamily A` for groupoid-valued families), and $\Sigma$-types are Grothendieck categories of
  elements `Functor.Elements`;
- products are product groupoids `A × B`, function spaces are functor groupoids `A ⥤ B`, and the
  universe of sets is the core groupoid `Core (Type u)`.

All results of Sections 2–6 of `main.tex` are formalized under
standard Lean axioms, with the following documented modeling notes and repairs:

- **Section 5 (Proposition 5.1 and $\cong_{\mathcal{B}^{\mathcal{A}}}$)**: As documented in
  `## Formalization Notes`, the paper leaves $\cong_{\mathcal{B}^{\mathcal{A}}}$ unspecified on line
  1902, and Proposition 5.1 (`main.tex` lines 2076–2086) requires `ℬ` to be both
  2-extensional (`Typoid.IsTwoExtensional ℬ`) and 2-propositional (`Typoid.IsTwoProp ℬ`). We supply
  the canonical pointwise 2-congruence `ExpCong`, prove the sharp amended theorem
  (`IsUnivalent.exp`), and commit two compiling non-UIP counterexamples
  (`exp_counterexample_not_twoExtensional` and `exp_counterexample_not_twoProp`) showing that
  neither condition can be dropped. In `ExpRel`, the square-commutativity field `theta₂` uses
  `Nonempty` so that `Typoid.exp 𝒜 ℬ` is functorial for arbitrary typoids `𝒜, ℬ` without 3-level
  coherence axioms, coinciding with the data-valued $\Sigma$-type under `IsTwoProp ℬ` (and
  `ExpRel.mkOfCong` accepts explicit 2-cells).
- **Strict univalence in the 1-groupoid model**: In the 1-groupoid model, Hom-types `x ⟶ y` are
  sets, so level-2 propositional and judgmental equalities both interpret as `=` and
  `IsUnivalent.IsStrict` is already inhabited via `IsUnivalent.ua_eqv`; `IsUnivalent.IsStrict` is
  retained explicitly to match the signature of Theorem 4.3 (ii).

## Module Map & Source Correspondence

All declarations live in `namespace Papers.arxiv_2205_06651` and are re-exported by
[`Papers/arxiv_2205_06651.lean`](Papers/arxiv_2205_06651/).

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2205_06651/Basic.lean) | Section 2 (Definitions 2.1, 2.6; Propositions 2.2, 2.7, 2.9, 2.10; Examples 2.3, 2.8) | `Setoid₁`, `Typoid`, `Typoid.eqv_inv_cong`, `Typoid.inv_inv_cong`, `Typoid.inv_cong`, `Typoid.eq`, `SetoidFun`, `TypoidFun`, `TypoidFun.IsStrict`, `TypoidFun.map_inv_cong`, `TypoidFun.ofEqFun`, `TypoidFun.comp`, `Typoid.idtoEqv`, `Typoid.strict_idtoEqv_phi_eq`, `Typoid.idtoEqv_eq_self` |
| [`Product.lean`](Papers/arxiv_2205_06651/Product.lean) | Section 3 (Propositions 3.1, 3.3; Corollaries 3.2, 3.4–3.6) & Section 4 (`epair`, `paire`, Lemma 4.6) | `Setoid₁.prod`, `prodT`, `prodUpsilon`, `Setoid₁.fstSetoidFun`, `Setoid₁.sndSetoidFun`, `Typoid.prod`, `Typoid.fstTypoidFun`, `Typoid.sndTypoidFun`, `Typoid.prodT_eta_cong`, `Typoid.prodT_cong`, `eqPair`, `pairEq`, `Typoid.prodIdtoEqv` |
| [`Univalent.lean`](Papers/arxiv_2205_06651/Univalent.lean) | Section 4 (Definition 4.1, `𝒜₀` univalence, Propositions 4.2, 4.4; Theorem 4.3; Corollary 4.5) | `IsUnivalent`, `IsUnivalent.IsStrict`, `Typoid.eqIsUnivalent`, `IsUnivalent.uaTypoidFun`, `IsUnivalent.typoidFunOfFunctorWith`, `IsUnivalent.typoidFunOfFunctor`, `IsUnivalent.ua_phi_idtoEqv`, `IsUnivalent.ua_phi_eq_map_ua` |
| [`UnivalentProduct.lean`](Papers/arxiv_2205_06651/UnivalentProduct.lean) | Section 4 (Theorem 4.7, Proposition 4.8) | `IsUnivalent.prod`, `IsUnivalent.prod_isStrict`, `IsUnivalent.ofProdLeft`, `IsUnivalent.ofProdRight` |
| [`Examples.lean`](Papers/arxiv_2205_06651/Examples.lean) | Sections 2 & 4 (Examples 2.4–2.5, univalence of `Fun`, `DepFun`, `Uni`) | `FunHomotopy`, `Typoid.funTypoid`, `Typoid.funTypoidIsUnivalent`, `GroupoidFamily`, `DepSection`, `Typoid.depFunTypoid`, `Typoid.depFunTypoidIsUnivalent`, `IsEquiv`, `VEquiv`, `Typoid.univ`, `Typoid.univ_idtoEqv_phi_eq`, `Typoid.univIsUnivalent`, non-UIP witnesses |
| [`Exponential.lean`](Papers/arxiv_2205_06651/Exponential.lean) | Section 5 (`Typfun`, `B^A`, `ℬ^𝒜`, repaired Proposition 5.1 + counterexamples) | `Typoid.IsTwoExtensional`, `Typoid.IsTwoProp`, `typfunFunctor`, `ExpCarrier`, `ExpRel`, `ExpCong`, `Typoid.exp`, `IsUnivalent.exp`, `Typoid.expEqIsUnivalent`, `exp_counterexample_not_twoExtensional`, `exp_counterexample_not_twoProp` |
| [`Truncated.lean`](Papers/arxiv_2205_06651/Truncated.lean) | Section 6 (Definition 6.1; Propositions 6.2, 6.4, 6.6; Corollaries 6.3, 6.5) | `IsProp`, `IsSet`, `IsProp.toIsSet`, `Typoid.trunc`, `TypoidFun.toTrunc`, `TypoidFun.truncMap`, `Typoid.truncIsUnivalent`, `TypoidFun.ofTruncProp`, `TypoidFun.ofTruncCodomainProp`, `Codiscrete Bool` & `ZMod 2` sharpness witnesses |

## Verification

Build and check all modules under standard Lean axioms:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2205_06651'
lake exe axioms --module 'Papers.arxiv_2205_06651'
```
