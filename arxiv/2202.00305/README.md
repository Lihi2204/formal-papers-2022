# Local Derivations of Semisimple Leibniz Algebras

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Ivan Kaygorodov, Karimbergen Kudaybergenov, and Inomjon Yuldashev,
*Local derivations of semisimple Leibniz algebras*, Communications in Mathematics **30**(2) (2022),
`arXiv:2202.00305v2`.

## Source & Attribution

- **Title**: *Local derivations of semisimple Leibniz algebras*
- **Author(s)**: Ivan Kaygorodov, Karimbergen Kudaybergenov, Inomjon Yuldashev
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/2202.00305 (`arXiv:2202.00305v2`, submitted 2022-02-01); DOI:
  https://doi.org/10.46298/cm.9274; *Communications in Mathematics*, Volume 30 (2022), Issue 2
  (published June 22, 2022).
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file
  are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, structural decomposition, derivation classification, lemma (Lemma 2.2,
Lemma 2.3), and main theorem (Theorem 2.1)
in `959-Kaygorodov_Kudaybergenov_Yuldashev.tex` is formalized
inside `namespace Papers.arxiv_2202_00305` over an arbitrary algebraically closed field `K` of
characteristic zero and specialized to `ℂ` (`exists_derivation_of_isLocalDerivation_complex`,
`exists_derivation_of_isLocalDerivation_semiDirect_complex`), together with concrete non-Lie
semisimple witnesses, a nilpotent sharpness witness, and compiling counterexamples + generalized
formulations for four statement nuances in `arXiv:2202.00305v2` (documented under
[Formalization Notes](#formalization-notes)).

## Module Map

### Paper Modules (`Papers/arxiv_2202_00305/`)

- [`Papers.arxiv_2202_00305`](Papers/arxiv_2202_00305/): root module re-exporting all paper modules.
- [`Structure.lean`](Papers/arxiv_2202_00305/Structure.lean): `localDerivationSubmodule` (Definition 0.1), conjugation
  transport, direct-product splitting of derivations and local derivations (Equation (1)),
  irreducible hemisemidirect decomposition (`exists_semiDirect_irreducible_equiv_of_isSemisimple`),
  full classification of derivations on semisimple hemisemidirect products (Equation (2)),
  and block projections `deltaProj` (Equation (3)).
- [`AdjointCase.lean`](Papers/arxiv_2202_00305/AdjointCase.lean): Schur reduction for nonzero `S →ₗ⁅K,S⁆ V k` maps and
  proof of Lemma 2.2 generalized to arbitrary semisimple `S`.
- [`Sl2Lowering.lean`](Papers/arxiv_2202_00305/Sl2Lowering.lean): Cartan/root/weight-space homogeneous projection lemmas
  and `sl₂(α)`-subquotient lowering (`exists_sl2_lowering_pair`), avoiding any unit-multiplicity
  assumption in Case 2 of Lemma 2.3.
- [`NonAdjointCase.lean`](Papers/arxiv_2202_00305/NonAdjointCase.lean): off-diagonal block equivariance, diagonal
  weight-space scalar matching via Cases 1 & 2, and full Lemma 2.3 for
  both arbitrary semisimple `S` (`Subsingleton (S →ₗ⁅K,S⁆ V k)`) and simple `S` (`IsEmpty (S ≃ₗ⁅K,S⁆ V k)`).
- [`MainTheorem.lean`](Papers/arxiv_2202_00305/MainTheorem.lean): finite direct-product decomposition into indecomposable
  semisimple summands (Equation (1)), mixed adjoint/non-adjoint assembly, and full
  Theorem 2.1 over `K` and over `ℂ` (`derivationSubmodule`,
  `localDerivationSubmodule_eq_derivationSubmodule_of_isSemisimple`).
- [`Witnesses.lean`](Papers/arxiv_2202_00305/Witnesses.lean): simplicity of `sl (Fin (n + 2)) K`, concrete non-Lie
  semisimple witnesses (`sl₂(ℂ) ⋉ sl₂(ℂ)`, `sl₂(ℂ) ⋉ Sl2Std ℂ 1`), nilpotent sharpness witness
  (`RightLeibnizWitness ℂ`), and compiling counterexamples for Formalization Notes 1–3.
- [`Sl3Counterexample.lean`](Papers/arxiv_2202_00305/Sl3Counterexample.lean): explicit construction of the 15-dimensional
  irreducible `sl₃(ℂ)`-module `Sl3V21` (`V(2ω₁ + ω₂)`), explicit simple root base `slThreePosBase`,
  and compiling counterexample (`erratum4_sl3V21_weight_multiplicity`) for Formalization Note 4.

### Supporting General Theory (`PaperLib/`)

- `PaperLib/Algebra/NonAssociative/Leibniz/{Right,RightIdeal,Liezation,LeviDecomposition}.lean`:
  right Leibniz algebras, derivations, local derivations, ideals, quotients, Liezation,
  hemisemidirect products `SemiDirect R G V`, semisimplicity, simplicity, indecomposability,
  solvable radical, and Barnes's Levi decomposition (`barnes_levi_decomposition`,
  `exists_semiDirectEquiv_of_isSemisimple`, `isSemisimple_semiDirect_iff`).
- `PaperLib/Algebra/Lie/{LocalMaps,SemisimpleLocalDerivation}.lean`: local Lie derivations and
  Ayupov–Kudaybergenov (2016) Theorem 3.1 (`exists_eq_ad_of_isSemisimple`).

## Source Correspondence

| Source item (`arXiv:2202.00305v2`) | Lean declaration(s) |
| :--- | :--- |
| Intro Def. 0.1 (`local derivation`) | `RightLeibnizAlgebra.IsLocalDerivation`, `localDerivationSubmodule` |
| §1.1 Leibniz algebras, $\mathcal{I}$, $\mathcal{G}_{\mathcal{L}}$ | `RightLeibnizRing`, `RightLeibnizAlgebra`, `leibnizKernel`, `Liezation`, `IsSimple`, `IsSemisimple` |
| §1.1 Hemisemidirect product $\mathcal{G} \ltimes \mathcal{V}$ | `RightLeibnizAlgebra.SemiDirect`, `isSemisimple_semiDirect_iff` |
| §1.1 Barnes's Theorem (see Note 1) | `RightLeibnizAlgebra.barnes_levi_decomposition`, `RightLeibnizAlgebra.exists_semiDirectEquiv_of_isSemisimple` |
| §1.1 Decomposability & Equation (1) | `IsDecomposable`, `IsIndecomposable`, `exists_pi_semiDirect_indecomposable_equiv_of_isSemisimple` |
| §1.2 Direct sum of (local) derivations | `RightLeibnizDerivation.ofPi`, `derivation_eq_ofPi_of_isSemisimple`, `exists_derivation_iff_forall_piBlockEnd`, `isLocalDerivation_piBlockEnd_of_isLocalDerivation` |
| §1.2 Equation (2) (see Notes 2 & 3) | `semiDirectDerivOfParts`, `exists_derivation_of_isSemisimple_semiDirect`, `derivation_eq_rightMul_add_of_isSemisimple_pi` |
| §2 Equation (3) ($\Delta_{p,q}$) | `deltaProj`, `deltaProj_eq_of_local_pointwise` |
| §2 Lemma 2.2 | `exists_derivation_of_isLocalDerivation_adjoint_case`, `exists_derivation_of_isLocalDerivation_iso_self` |
| §2 Lemma 2.3 (see Note 4) | `exists_sl2_lowering_pair`, `exists_derivation_of_isLocalDerivation_nonAdjoint_case`, `exists_derivation_of_isLocalDerivation_not_iso_self` |
| §2 Theorem 2.1 | `exists_derivation_of_isLocalDerivation_semiDirect_pi`, `exists_derivation_of_isLocalDerivation_complex`, `exists_derivation_of_isLocalDerivation_semiDirect_complex`, `localDerivationSubmodule_eq_derivationSubmodule_of_isSemisimple` |

## Formalization Notes

Four statements in `arXiv:2202.00305v2` (`959-Kaygorodov_Kudaybergenov_Yuldashev.tex`) admit
sharper hypotheses or general formulations; each is paired below with a compiling Lean 4
counterexample and the repaired/generalized theorem used in the proof of Theorem 2.1.

### 1. Barnes's Theorem Splits the Solvable Radical, Not Always the Leibniz Kernel

- **Source location**: `959-Kaygorodov_Kudaybergenov_Yuldashev.tex:123` (lines 123–125, Section 1.1,
  `arXiv:2202.00305v2`), citing Barnes (2012).
- **Clarification**: The text states that every finite-dimensional Leibniz algebra $\mathcal{L}$
  over a field of characteristic zero splits as $\mathcal{L} = \mathcal{S} \ltimes \mathcal{I}$,
  where $\mathcal{S}$ is a semisimple Lie subalgebra and $\mathcal{I}$ is the Leibniz kernel
  $\mathrm{span}\{[x, x] : x \in \mathcal{L}\}$ (lines 106–108). Outside the semisimple case (when
  the Liezation $\mathcal{L}/\mathcal{I}$ has a nontrivial solvable radical), $\mathcal{I}$ can be
  strictly smaller than the solvable radical and need not admit a complementary subalgebra.
- **Counterexample**:
  `Papers.arxiv_2202_00305.not_exists_isCompl_leibnizKernel_rightLeibnizWitness` in
  [`Witnesses.lean`](Papers/arxiv_2202_00305/Witnesses.lean) proves on the 2-dimensional nilpotent right Leibniz algebra
  `RightLeibnizWitness ℂ` (basis $\{e, z\}$ with $[e, e] = z$ and all other brackets zero) that
  no right Leibniz subalgebra $S$ satisfies `IsCompl (leibnizKernel ℂ (RightLeibnizWitness ℂ)) S.toSubmodule`.
- **Repaired formalization**: `RightLeibnizAlgebra.barnes_levi_decomposition` splits the solvable
  radical `radical K A` in general, while `RightLeibnizAlgebra.exists_semiDirectEquiv_of_isSemisimple`
  splits `leibnizKernel K A` whenever `A` is semisimple (`radical K A = leibnizKernelIdeal K A`).

### 2. Single-Summand Components $\mathcal{S} \ltimes \mathcal{V}_k$ Need Not Be Indecomposable

- **Source location**: `959-Kaygorodov_Kudaybergenov_Yuldashev.tex:152` (lines 152–156, Section 1.2,
  `arXiv:2202.00305v2`).
- **Clarification**: The text remarks that when an indecomposable semisimple Leibniz algebra is
  written as $\mathcal{L} = \mathcal{S} \ltimes \bigl(\bigoplus_{k=1}^m \mathcal{V}_k\bigr)$, each
  individual summand $\mathcal{S} \ltimes \mathcal{V}_k$ is also indecomposable. When $\mathcal{S}$
  has multiple simple ideals and one simple ideal acts trivially on $\mathcal{V}_k$, that ideal
  splits off as a direct ideal summand of $\mathcal{S} \ltimes \mathcal{V}_k$, even if $\mathcal{L}$
  as a whole is indecomposable because another irreducible summand couples the factors of $\mathcal{S}$.
- **Counterexample**: On `Sl2Prod := sl₂(ℂ) × sl₂(ℂ)` with two irreducible modules `Sl2LeftAdj`
  (adjoint on the first factor, trivial on the second) and `Sl2TensorSq` ($M_2(\mathbb{C}) \cong
  \mathbb{C}^2 \otimes (\mathbb{C}^2)^*$ with `[(A, B), M] = AM - MB`), [`Witnesses.lean`](Papers/arxiv_2202_00305/Witnesses.lean)
  proves `isSemisimple_sl2ProdWitness`, `isIndecomposable_sl2ProdWitness`, and
  `isDecomposable_sl2LeftAdj_semiDirect` (its first component `SemiDirect ℂ Sl2Prod Sl2LeftAdj`
  decomposes nontrivially).
- **Formalization note**: The proof of Theorem 2.1 in [`MainTheorem.lean`](Papers/arxiv_2202_00305/MainTheorem.lean) does
  not require individual components $\mathcal{S} \ltimes \mathcal{V}_k$ to be indecomposable; it
  operates directly on any finite family of nontrivial irreducible $\mathcal{S}$-modules over any
  finite-dimensional semisimple Lie algebra $\mathcal{S}$.

### 3. Cross-Terms $\mathrm{Hom}_{\mathcal{S}}(\mathcal{S}, \mathcal{V}_k)$ When $\mathcal{S}$ Is Semisimple but Not Simple

- **Source location**: `959-Kaygorodov_Kudaybergenov_Yuldashev.tex:163` (lines 158–167, Equation (2);
  lines 210, 219–221, Equation (3); and lines 542–546, `arXiv:2202.00305v2`).
- **Clarification**: The text defines $\Gamma_{\mathcal{S}}$ as the set of indices $k$ for which
  $\mathcal{V}_k \cong \mathcal{S}$ as an $\mathcal{S}$-module and sums $\varpi_k \theta_k$ in
  Equation (2) only over $k \in \Gamma_{\mathcal{S}}$. When $\mathcal{S}$ is semisimple with
  at least two simple ideals, $\mathrm{Hom}_{\mathcal{S}}(\mathcal{S}, \mathcal{V}_k)$ can contain
  nonzero projections even when $\mathcal{V}_k \not\cong \mathcal{S}$ (whenever $\mathcal{V}_k$ is
  isomorphic to a proper simple ideal of $\mathcal{S}$), yielding global right Leibniz derivations
  not captured by the restricted sum.
- **Counterexample**: `Papers.arxiv_2202_00305.exists_derivation_not_eq_zero_theta_sl2ProdWitness`
  in [`Witnesses.lean`](Papers/arxiv_2202_00305/Witnesses.lean) proves on `SemiDirect ℂ Sl2Prod (∀ k : Bool, Sl2ProdMod k)`
  that `Sl2Prod ≃ₗ⁅ℂ, Sl2Prod⁆ Sl2ProdMod k` is empty for every `k : Bool` (dimension $6$ vs. $3$
  and $4$), yet projecting the first $\mathfrak{sl}_2(\mathbb{C})$ factor onto `Sl2LeftAdj`
  produces a global right Leibniz derivation not of the form `semiDirectDerivOfParts a 0 π`.
- **Repaired formalization**: `exists_derivation_of_isSemisimple_semiDirect` and
  `derivation_eq_rightMul_add_of_isSemisimple_pi` ([`Structure.lean`](Papers/arxiv_2202_00305/Structure.lean)) classify all
  derivations using the full space `S →ₗ⁅K,S⁆ V k`, and [`AdjointCase.lean`](Papers/arxiv_2202_00305/AdjointCase.lean) /
  [`NonAdjointCase.lean`](Papers/arxiv_2202_00305/NonAdjointCase.lean) / [`MainTheorem.lean`](Papers/arxiv_2202_00305/MainTheorem.lean) partition
  summands according to whether `S →ₗ⁅K,S⁆ V k` is nontrivial or `Subsingleton`.

### 4. Weight Multiplicities in Case 2 of Lemma 2.3 When $\beta_1 - \beta_i$ Is a Root

- **Source location**: `959-Kaygorodov_Kudaybergenov_Yuldashev.tex:445` (lines 445–448, Section 2,
  Lemma 2.3, Case 2, `arXiv:2202.00305v2`).
- **Clarification**: In Case 2 of Lemma 2.3, the text writes that if $\beta_1$ is the highest weight
  of an irreducible module $\mathcal{V}_1$ ($\dim \mathcal{V}_{\beta_1} = 1$) and $\beta_1 - \beta_i$
  is a root, then `[Good, Lemma 3.2.9]` implies $\dim \mathcal{V}_{1, \beta_i} = \dim \mathcal{V}_{1, \beta_1} = 1$.
  That equality holds for weights in the same Weyl-group orbit, whereas $\beta_1 - \beta_i$ being a
  root does not force $\beta_i$ to be Weyl-conjugate to $\beta_1$, and $\dim \mathcal{V}_{1, \beta_i}$
  can exceed $1$.
- **Counterexample**: `Papers.arxiv_2202_00305.erratum4_sl3V21_weight_multiplicity` in
  [`Sl3Counterexample.lean`](Papers/arxiv_2202_00305/Sl3Counterexample.lean) constructs the 15-dimensional irreducible
  $\mathfrak{sl}_3(\mathbb{C})$-module `Sl3V21` ($V(2\omega_1 + \omega_2)$) with diagonal Cartan
  subalgebra `TauCeti.specialLinearDiagonalCartan 2 ℂ` and simple root base `slThreePosBase`,
  showing that $\beta_1 = 2\omega_0 + \omega_1 = 2\varepsilon_0 - \varepsilon_2$ is the highest
  weight ($\dim V_{\beta_1} = 1$) and $\beta_i = \omega_0 = \varepsilon_0$ is a weight with root
  difference $\beta_1 - \beta_i = \varepsilon_0 - \varepsilon_2$, yet $2 \le \dim V_{\beta_i}$.
- **Repaired formalization**: `exists_sl2_lowering_pair` ([`Sl2Lowering.lean`](Papers/arxiv_2202_00305/Sl2Lowering.lean)) and
  `exists_weightSpace_scalar` / `exists_scalar_diag_of_vanish_fst_zero_inl`
  ([`NonAdjointCase.lean`](Papers/arxiv_2202_00305/NonAdjointCase.lean)) replace the multiplicity-1 step with an
  $\mathfrak{sl}_2(\alpha)$-subquotient and complete reducibility argument valid for weight spaces
  of arbitrary finite multiplicity, proving Lemma 2.3 in full.
