# Essential Fierz Identities for a Fermionic Field (`arXiv:2206.00639v1`)

Formalization in Lean 4 of Roberto Dale, Alicia Herrero, and Juan Antonio Morales-Lladosa, *"Essential Fierz identities for a fermionic field"* (`arXiv:2206.00639v1`). All sound sections (Sections 2, 3, 4(a)–(b), 5, and 6) are proved under standard Lean axioms, five sign and cross-reference discrepancies are repaired with explicit counterexamples, and the zero-spin-two-form (`S = 0`) claims in the Abstract, Section 4 Statement (c), and Subsection 4.3 are formally refuted below.

## Formalization Notes

This document records the discrepancies observed between the compiled source `main.tex` (`arXiv:2206.00639v1`, *"Essential Fierz identities for a fermionic field"* by Roberto Dale, Alicia Herrero, and Juan Antonio Morales-Lladosa) and the Lean 4 formalization under signature `(-,+,+,+)`, volume element `\eta_{0123} = -1`, and `\gamma^5 = -\mathrm{i}\,\gamma^0\gamma^1\gamma^2\gamma^3`. All counterexamples and disproofs below are formalized without `sorry` and solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### Refuted Key Claims (No Routine Repair Saves the Literal Statement)

### 1. Zero spin 2-form (`S = 0`) claims in Abstract, Statement (c), and Subsection 4.3

- **Source locations (`arXiv:2206.00639v1`)**:
  - Abstract (`main.tex:57`): *"When $S = 0$, the Fierz identities reduce to three constraints on the current densities associated with the spinor field, saying that they are orthogonal, equimodular, the vector current being timelike and the axial one being spacelike."*
  - Section 4, Statement (c) (`main.tex:459-461`): *"For a zero spin 2-form, $S = 0$, the Fierz identities for a fermionic field are equivalent to the existence of two non-collinear density spinor currents, $l$ and $n$, that are null, $l^2 = n^2 = 0$, and may be parametrized by taking $l \cdot n = -1$."*
  - Subsection 4.3 (`main.tex:558-563`): *"Statement (c) says that there exist two density equimodular and orthogonal four-currents, $J$ and $K$, one being time-like and the other one being space-like, that is $J^2 = -K^2 < 0$ and $J \cdot K = 0$."*
- **Why the literal claims fail**:
  For any Dirac matrix representation `rep : DiracGammaRep` and any Dirac spinor `\Psi`, the Crawford identity `\Omega_2 S - \Omega_1 *S = J \wedge K` together with `S = 0` yields `J \wedge K = 0`. Combined with the Pauli identities `-J^2 = K^2 = \Omega_1^2 + \Omega_2^2` and `J \cdot K = 0`, taking `i(K)(J \wedge K) = 0` forces `(\Omega_1^2 + \Omega_2^2)^2 = 0`, hence `\Omega_1 = 0`, `\Omega_2 = 0`, and `J^2 = K^2 = J \cdot K = 0`. Using the rank-1 matrix factorization `Z = 4 \Psi \bar\Psi`, a nonzero spinor with `S = 0` necessarily satisfies `K = J` or `K = -J` (Weyl / chiral eigenspinors), so `J` and `K` are collinear null vectors rather than timelike/spacelike or non-collinear. Consequently, the chiral boost `Ψ_ξ = \cosh(\xi/2)\Psi + \sinh(\xi/2)\gamma^5\Psi` merely rescales the collinear null ray by `e^{\pm \xi}` instead of sweeping out a timelike 2-plane (`main.tex:562`).
- **Formalized results**:
  - Exact characterization: `Papers.arxiv_2206_00639.spinTwoForm_eq_zero_imp` (`DiracSpinorFierz.lean`) and `Papers.arxiv_2206_00639.spinTwoForm_eq_zero_chiralBoostSpinor` (`EssentialFierz.lean`).
  - Standing-hypothesis non-vacuity witness: `Papers.arxiv_2206_00639.exists_nonzero_spinor_spinTwoForm_eq_zero` via the Weyl spinor `weylBasisSpinor` in `weylGammaRep` (`EssentialFierz.lean`).
  - Formal disproof theorems:
    - `Papers.arxiv_2206_00639.not_timelike_vectorCurrent_when_spinTwoForm_eq_zero` (`EssentialFierz.lean`),
    - `Papers.arxiv_2206_00639.not_noncollinear_spinor_currents_when_spinTwoForm_eq_zero` (`EssentialFierz.lean`),
    - `Papers.arxiv_2206_00639.not_exists_null_pair_in_currentSpan_when_spinTwoForm_eq_zero` (`EssentialFierz.lean`).
- **Downstream impact**: Sections 5 and 6 do not rely on Statement (c) (Type (vi) in Section 6 simply characterizes `S = 0, J \neq 0, K \neq 0`, which holds cleanly for Weyl spinors); therefore no downstream theorem needed to be omitted.

---

### Amended Sign and Cross-Reference Discrepancies (with Counterexamples)

### 2. Sign of `B = (1/2) \tr(S \times *S)` and `\tr(S \times *S)`

- **Source locations (`arXiv:2206.00639v1`)**:
  - Eq. (2.14) (`main.tex:276`): states `B = 2 \alpha \beta`.
  - Section 3 unnumbered display (`main.tex:386`): states `\tr(S \times *S) = 4 \Omega_1 \Omega_2`.
  - Eq. (4.4) (`main.tex:435`): states `\tr(S \times *S) = 4 \alpha \beta`.
  - Eq. (5.9) (`main.tex:611`): states `b g = \vec{c} \cdot \vec{d}`.
- **Discrepancy and repair**:
  With `S = \alpha \, n \wedge l + \beta \, *(n \wedge l)`, `l \cdot n = -1`, `l^2 = n^2 = 0`, `\eta_{0123} = -1`, and `\gamma^5 = -\mathrm{i}\,\gamma^0\gamma^1\gamma^2\gamma^3`, the electric and magnetic parts satisfy `2 \vec{e} \cdot \vec{h} = -2 \alpha \beta = -2 \Omega_1 \Omega_2`. Thus the true identities are:
  - `B = -2 \alpha \beta` (`regular_form_invariantB` in `TwoFormEigenstructure.lean`),
  - `\tr(S \times *S) = -4 \Omega_1 \Omega_2 = -4 \alpha \beta` (`trMulHodgeStar_spinTwoForm` in `DiracSpinorFierz.lean`; `SatisfiesCrawfordFierz` in `MinoginComparison.lean`),
  - `-(b g) = \vec{c} \cdot \vec{d}` (`SatisfiesMinogin21` and `SatisfiesMinoginEuclidean` in `MinoginComparison.lean`).
- **Formal counterexamples (`ErrataCounterexamples.lean`)**:
  - `Papers.arxiv_2206_00639.errata_ab_bis_counterexample`,
  - `Papers.arxiv_2206_00639.errata_craw4_counterexample`,
  - `Papers.arxiv_2206_00639.errata_minogin_S_invariant1_counterexample`,
  - `Papers.arxiv_2206_00639.errata_spinor_trMulHodgeStar_counterexample`.

### 3. Missing minus sign on `\beta` / `b` in the dual 3+1 and Minogin equations

- **Source locations (`arXiv:2206.00639v1`)**:
  - Eq. (3.4) (`main.tex:355`): states `\beta l^0 = \vec{l} \cdot \vec{h}` and `\beta \vec{l} = l^0 \vec{h} - \vec{l} \times \vec{e}`.
  - Eq. (3.5) (`main.tex:358`): states `\beta n^0 = -\vec{n} \cdot \vec{h}` and `\beta \vec{n} = -n^0 \vec{h} + \vec{n} \times \vec{e}`.
  - Eqs. (4.13)–(4.14) (`main.tex:524-525`): state `\beta j^0 = \vec{k} \cdot \vec{h}` and `\beta k^0 = \vec{j} \cdot \vec{h}`.
  - Eqs. (4.17)–(4.18) (`main.tex:532-533`): state `\beta \vec{j} = k^0 \vec{h} - \vec{k} \times \vec{e}` and `\beta \vec{k} = j^0 \vec{h} - \vec{j} \times \vec{e}`.
  - Eqs. (5.13)–(5.14) (`main.tex:626-627`): state `b j^0 = -\vec{f} \cdot \vec{c}` and `b f^0 = -\vec{j} \cdot \vec{c}`.
  - Eqs. (5.17)–(5.18) (`main.tex:640-641`): state `b \vec{j} = -f^0 \vec{c} + \vec{f} \times \vec{d}` and `b \vec{f} = -j^0 \vec{c} + \vec{j} \times \vec{d}`.
- **Discrepancy and repair**:
  Replacing `S = u \wedge \vec{e} - *(u \wedge \vec{h})` by `*S = u \wedge \vec{h} + *(u \wedge \vec{e})` sends `(\vec{e}, \vec{h}) \mapsto (\vec{h}, -\vec{e})`, while passing from `i(l)S = -\alpha l` to `i(l)*S = +\beta l` flips `\alpha \mapsto -\beta` (not `+\beta`). All eight dual equations therefore have `-\beta` (equivalently `-b`) on the left-hand side (`interiorProd_hodgeStarTwo_smul_iff_threeOne`, `interiorProd_hodgeStarTwo_neg_smul_iff_threeOne` in `TwoFormEigenstructure.lean`; `SatisfiesRelativeFierz16`, `SatisfiesMinogin21`, `SatisfiesMinoginEuclidean` in `MinoginComparison.lean`).
- **Formal counterexamples (`ErrataCounterexamples.lean`)**:
  - `Papers.arxiv_2206_00639.errata_eleS_dual_counterexample`,
  - `Papers.arxiv_2206_00639.errata_eneS_dual_counterexample`,
  - `Papers.arxiv_2206_00639.errata_relative_beta_counterexamples`,
  - `Papers.arxiv_2206_00639.errata_minogin_b_counterexamples`.

### 4. Sign of the vector term `-J_\mu \gamma^\mu` in Footnote 5 (`Z = 4 \Psi \bar\Psi`)

- **Source location (`arXiv:2206.00639v1`)**: Footnote 5 (`main.tex:381`) writes `+ J_\mu \gamma^\mu` in `Z = 4 \Psi \bar\Psi`.
- **Discrepancy and repair**: Since `\gamma^\mu \gamma^\nu + \gamma^\nu \gamma^\mu = -2 g^{\mu\nu} I` gives `\tr(\gamma^\mu \gamma^\nu) = -4 g^{\mu\nu}`, expanding `Z = 4 \Psi \bar\Psi` gives `-J_\mu \gamma^\mu` (`spinorOuterProd_eq` in `DiracOuterProduct.lean`).
- **Formal counterexample (`ErrataCounterexamples.lean`)**: `Papers.arxiv_2206_00639.errata_footnote5_plus_gamma_counterexample`.

### 5. Sign in duality rotation of `(A, B)` (Eq. (6.3))

- **Source location (`arXiv:2206.00639v1`)**: Eq. (6.3) (`main.tex:702`) writes `\tilde{A} = A \cos 2\theta - B \sin 2\theta` and `\tilde{B} = A \sin 2\theta + B \cos 2\theta`.
- **Discrepancy and repair**: While Eq. (6.2) (`\tilde{\alpha} = \alpha \cos\theta - \beta \sin\theta`, `\tilde{\beta} = \alpha \sin\theta + \beta \cos\theta`) and Eq. (6.4) (`main.tex:708-711`) hold verbatim, substituting `B = -2\alpha\beta` reverses the off-diagonal sign in `(A, B)`:
  `\tilde{A} = A \cos 2\theta + B \sin 2\theta` and `\tilde{B} = -A \sin 2\theta + B \cos 2\theta` (`dualityRotate_invariantA_invariantB` in `LounestoClassification.lean`).
- **Formal counterexample (`ErrataCounterexamples.lean`)**: `Papers.arxiv_2206_00639.errata_dualityRotate_AB_counterexample`.

### 6. Typographical and equation cross-reference slips

- Eq. (3.9) (`main.tex:395`): `\frac{|}{\sqrt{2}}` is a typographical slip for `\frac{1}{\sqrt{2}}`.
- Subsection 4.2, item `(b2)` (`main.tex:551`): the text states that Eq. (3.6) is equivalent to Eqs. (4.14) and (4.18) by taking `\alpha = 0`, or `(k^0, \vec{k}) = 0`, and replacing `(j^0, \vec{j}) \hookrightarrow (l^0, \vec{l})`. Because Eq. (4.14) (`-\beta k^0 = \vec{j} \cdot \vec{h}`) and Eq. (4.18) (`-\beta \vec{k} = j^0 \vec{h} - \vec{j} \times \vec{e}`) have `(k^0, \vec{k})` on the left-hand side, setting `(k^0, \vec{k}) = 0` with `(j^0, \vec{j}) \hookrightarrow (l^0, \vec{l})` eliminates `\beta` and yields Eq. (3.7) (`i(l) *S = 0`) rather than Eq. (3.6) (`i(l) S = 0`), while taking `\alpha = 0` alone (with `k \neq 0`) retains `-\beta (k^0, \vec{k})` on the left-hand side. Rather, Eqs. (4.12) and (4.16) yield Eq. (3.6) under either `\alpha = 0` or `(k^0, \vec{k}) = 0` with `(j^0, \vec{j}) \hookrightarrow (l^0, \vec{l})`, whereas Eqs. (4.14) and (4.18) yield Eq. (3.7) under `\beta = 0` (as stated in the following sentence). Formalized in `errata_singular_b2_crossref_counterexample` (`ErrataCounterexamples.lean`).

## Source & Attribution

- **Title**: *Essential Fierz identities for a fermionic field*
- **Author(s)**: Roberto Dale, Alicia Herrero, Juan Antonio Morales-Lladosa
- **Copyright**: Copyright © 2022 Roberto Dale, Alicia Herrero, Juan Antonio Morales-Lladosa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.00639 (`arXiv:2206.00639v1`); DOI: https://doi.org/10.1088/1402-4896/ace1b3; arXiv hep-th (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, proofs, counterexamples, and formal refutations live in `namespace Papers.arxiv_2206_00639` and compile with zero `sorry` solely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom pillars (`megatheorem`s).

The definitions, constructions, and sections of the paper (Sections 2, 3, 4(a)–(b), 5, and 6) are formalized faithfully on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (the Lorentzian bilinear form `lorentzForm`, exterior powers and Hodge star `exteriorPower.hodgeStar`, `TauCeti.koszulDifferential`, `TauCeti.diracGamma`, `TauCeti.pauli`, and `Fin 3` cross products). Five sign and cross-reference discrepancies (see [Formalization Notes](#formalization-notes) and `ErrataCounterexamples.lean`) are amended alongside explicit counterexamples, and the zero-spin-two-form (`S = 0`) claims in Statement (c), Subsection 4.3, and the Abstract that do not hold as written are paired with formal disproofs alongside the exact characterization `spinTwoForm_eq_zero_imp`.

## Refuted Key Results

The source paper asserts that when the spin 2-form vanishes (`S = 0`), the Fierz identities reduce to three constraints making the vector current `J` timelike, the axial current `K` spacelike, `J^2 = -K^2 < 0`, `J \cdot K = 0`, and yielding two non-collinear null currents `l, n` with `l \cdot n = -1`. In fact, for any Dirac gamma-matrix representation and any spinor `\Psi` with `S = 0`, the Crawford identity `\Omega_2 S - \Omega_1 *S = J \wedge K` forces `J \wedge K = 0`, which with `-J^2 = K^2 = \Omega_1^2 + \Omega_2^2` and `J \cdot K = 0` implies `\Omega_1 = \Omega_2 = 0`, `J^2 = K^2 = 0`, and `K = \pm J` (collinear null currents):

- **Section 4, Statement (c)** (`main.tex:459–461`; see also Abstract at `main.tex:57` and Subsection 4.3 at `main.tex:558–563`, `arXiv:2206.00639v1`): formally disproved by `Papers.arxiv_2206_00639.not_timelike_vectorCurrent_when_spinTwoForm_eq_zero`, `Papers.arxiv_2206_00639.not_noncollinear_spinor_currents_when_spinTwoForm_eq_zero`, and `Papers.arxiv_2206_00639.not_exists_null_pair_in_currentSpan_when_spinTwoForm_eq_zero` (`EssentialFierz.lean`); see [Formalization Notes](#formalization-notes).

Downstream results not formalized (depend on refuted Statement (c)): none — Sections 5 and 6 remain sound and are formalized in full in `MinoginComparison.lean` and `LounestoClassification.lean` (while Section 7 is prose Conclusions).

## Non-Vacuity Witness and Characterization

- Standing-hypothesis non-vacuity witness: `Papers.arxiv_2206_00639.exists_nonzero_spinor_spinTwoForm_eq_zero` (`EssentialFierz.lean`, using the Weyl spinor `weylBasisSpinor` in `weylGammaRep`).
- Exact characterization replacing Statement (c): `Papers.arxiv_2206_00639.spinTwoForm_eq_zero_imp` (`DiracSpinorFierz.lean`) and `Papers.arxiv_2206_00639.spinTwoForm_eq_zero_chiralBoostSpinor` (`EssentialFierz.lean`).

## Module Map

- `Papers/arxiv_2206_00639.lean` — Root import module exporting the full formalization.
- `Papers/arxiv_2206_00639/MinkowskiSpace.lean` — Section 2(i), (iii)–(v): `MinkowskiVec`, `minkowskiBilin`, `minkowskiVol`, Hodge stars `hodgeStarTwo`/`hodgeStarThree`, `interiorProd`, `twoFormOp`, quadratic scalars `A`, `B`, observer 3+1 splits, `observerCross`, and `S = u \wedge e - *(u \wedge h)`.
- `Papers/arxiv_2206_00639/ObserverDecomposition.lean` — Proper Lorentz observer transformations `observerLorentz`, equivariance of `hodgeStarTwo`/`interiorProd`/`electricPart`/`magneticPart`/`observerCross`, 3+1 expressions for `A`, `B`, traces, characteristic polynomial `\lambda^4 - A \lambda^2 - B^2 / 4`, 3+1 interior products, and observer BAC-CAB identities.
- `Papers/arxiv_2206_00639/TwoFormEigenstructure.lean` — Section 2(vi)–(vii) and Section 3 (2-form side): `IsRegularTwoForm`/`IsSingularTwoForm`, eigenvalue moduli/signs, basis-free regular canonical form `S = \alpha \, n \wedge l + \beta \, *(n \wedge l)` and singular wedge characterization `S = l \wedge p`, 3+1 relative eigenvector equivalences, adapted null/orthonormal pairs, and parity swap.
- `Papers/arxiv_2206_00639/MinoginComparison.lean` — Sections 4.1.1 and 5: `SatisfiesPauliIdentities`, `SatisfiesCrawfordFierz`, `SatisfiesRelativeFierz16`, `SatisfiesMinogin21`, 3D Euclidean `SatisfiesMinoginEuclidean`, and equivalence theorems between Minogin's 21 equations, the 16 relative equations, and the regular covariant Fierz/eigenvalue equations.
- `Papers/arxiv_2206_00639/DiracClifford.lean` — Section 2(i)–(ii) and Footnotes 1–2: abstract `DiracGammaRep`, concrete `diracGammaRep` and `weylGammaRep`, general frame `frameGamma`, Derrick symmetric frame witness, `\gamma^5`, Dirac adjoint, real-valued bilinear covariants (`\Omega_1, J, S, K, \Omega_2`), and `U(1)` phase invariance.
- `Papers/arxiv_2206_00639/DiracOuterProduct.lean` — Clifford trace orthogonality and representation-independent matrix expansion `Z = 4 \Psi \bar\Psi` (`spinorOuterProd_eq`, repairing Footnote 5).
- `Papers/arxiv_2206_00639/DiracSpinorFierz.lean` — Quadratic outer-product identities and representation-independent Fierz identities (`\tr(S^2)`, repaired `\tr(S \times *S)`, Pauli identities, Crawford identities Eqs. (4.1)–(4.4), and `spinTwoForm_eq_zero_imp`).
- `Papers/arxiv_2206_00639/EssentialFierz.lean` — Section 4: spinor satisfaction of all Fierz systems, boost family `(J_\xi, K_\xi)` and chiral spinor family `\Psi_\xi` with parity/time-reversal covariance, Statement (a) equivalence, Statement (b) singular limits `(b1)`/`(b2)` and spinor characterization, and formal refutation of Statement (c).
- `Papers/arxiv_2206_00639/LounestoClassification.lean` — Section 6: six-class Lounesto spinor classification, exhaustiveness/uniqueness, explicit `weylGammaRep` witnesses for Types (i)–(vi), 2-form duality rotations `dualityRotate` (repaired Eq. (6.3)), and chiral spinor duality lift `chiralDualitySpinor`.
- `Papers/arxiv_2206_00639/ErrataCounterexamples.lean` — Genuine-carrier counterexamples for all amended sign and cross-reference discrepancies.
- [Formalization Notes](#formalization-notes) — Detailed summary of the formal refutations and sign/cross-reference repairs.
