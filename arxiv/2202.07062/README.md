# The Core of a Grassmannian Frame (`arXiv:2202.07062`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *The core of a Grassmannian frame* by Peter G. Casazza, Ian Campbell, and
Tin T. Tran (`main.tex`, `arXiv:2202.07062v1` / staged as
`arXiv:2202.07062` in `NOTICE`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `megatheorem` axioms and zero conditional conjecture
hypotheses.

## Formalization Notes

The notes below record minor statement discrepancies and omitted boundary guards in
`main.tex` (`arXiv:2202.07062v1`, staged as `arXiv:2202.07062` in
`NOTICE`), together with the corresponding adjustments and machine-checked witnesses in
`Papers.arxiv_2202_07062.ErrataWitnesses`.

1. **Definition of isolable vector (`arXiv:2202.07062v1`, `main.tex` lines 79 and 180; Lemma
   , line 187)**
   - *Source text*: The abstract (line 79) writes *"if there are no unit vectors $x'$ arbitrarily
     close to $x$ such that $|\langle x', y \rangle| < \mathrm{coh}(X)$"*, whereas Section 3
     (line 180) writes *"there exists a unit vector $x'$ such that $\|x - x'\| < \epsilon$ and $x'$
     is an isolated vector of $(X \setminus \{x\}) \cup \{x'\}$"*.
   - *Discrepancy*: The word *"no"* in the abstract is a typographical slip for *"there exist"*.
     Meanwhile, requiring $x'$ to be isolated in $X' := (X \setminus \{x\}) \cup \{x'\}$ compares
     $|\langle x', y \rangle|$ against $\mathrm{coh}(X')$ rather than $\mathrm{coh}(X)$. For the
     two-element unit-norm frame $X = \{(1, 0), (1/2, \sqrt{3}/2)\} \subset \mathbb{R}^2$ with
     $\mathrm{coh}(X) = 1 / 2 > 0$, $x_0 = (1, 0)$ is deficient (its $(1 / 2)$-neighbor spans a
     $1$-dimensional subspace of $\mathbb{R}^2$), yet for every perturbation $x' \neq y_0$,
     $\mathrm{coh}(\{x', y_0\}) = |\langle x', y_0 \rangle|$, so $x'$ is never isolated in
     $\{x', y_0\}$. Every proof in the paper (lines 195, 219, 224, 237, 255, 294) uses the
     fixed-threshold condition $|\langle x', y \rangle| < \mathrm{coh}(X)$ for all
     $y \in X \setminus \{x\}$.
   - *Formalization*: `IsIsolable` in `CoreDefs.lean` uses `< setCoherence X` (under which Lemma
      holds as `isIsolable_of_isDeficient`); the self-coherence variant is defined as
     `IsIsolableSelfCoh` in `ErrataWitnesses.lean` and shown not to satisfy Lemma  on
     $\{(1, 0), (1/2, \sqrt{3}/2)\} \subset \mathbb{R}^2$ in
     `not_isIsolableSelfCoh_of_isDeficient_two_finTwo`.

2. **Parameter range in the Section 3 non-deficient isolable example (`arXiv:2202.07062v1`,
   `main.tex` lines 214–220)**
   - *Source text*: In $\mathbb{R}^3$, $x = (0, 0, 1)$, $y_1 = (\sqrt{1 - \alpha^2}, 0, \alpha)$,
     $y_2 = (0, \sqrt{1 - \alpha^2}, \alpha)$, $y_3 = (0, -\sqrt{1 - \alpha^2}, \alpha)$ for
     $\alpha \in (0, 1)$ is stated to have $x$ not deficient and isolable.
   - *Discrepancy*: Because $\langle y_2, y_3 \rangle = -(1 - \alpha^2) + \alpha^2 = 2\alpha^2 - 1$,
     we have $|\langle y_2, y_3 \rangle| \le \alpha$ if and only if $1 / 2 \le \alpha \le 1$. When
     $0 < \alpha < 1 / 2$, $\mathrm{coh}(X) = 1 - 2\alpha^2 > \alpha$, so the
     $\mathrm{coh}(X)$-neighbors of $x$ are empty and $x$ becomes deficient.
   - *Formalization*: `CoreLemmas.lean` proves `setCoherence_isolableNonDeficientExample`,
     `not_isDeficient_isolableNonDeficientExample`, and `isIsolable_isolableNonDeficientExample` for
     $1 / 2 \le \alpha < 1$ (instantiating `exists_isIsolable_not_isDeficient_finThree` at
     $\alpha = 1 / 2$). `ErrataWitnesses.lean` verifies at $\alpha = 1 / 3$ that
     `setCoherence (isolableNonDeficientExample (1 / 3)) = 7 / 9` and that $(0, 0, 1)$ is deficient
     (`setCoherence_isolableNonDeficientExample_one_third`,
     `isDeficient_isolableNonDeficientExample_one_third`).

3. **Singleton $(1, 1)$ Grassmannian ETF boundary case (`arXiv:2202.07062v1`, `main.tex` lines 260,
   275, 291)**
   - *Source text*: Theorem  ($\bigcap_{k=1}^\infty Y_k \neq \emptyset$),
     Theorem (1) ($\alpha = 0 \implies C(X) = X$), and the Section 3 ETF theorem
     ($X \text{ ETF} \implies C(X) = X$) do not exclude $m = n = 1$.
   - *Discrepancy*: For the singleton unit-norm frame $X = \{e_1\} \subset \mathbb{R}^1$, $X$ is an
     orthonormal basis, an ETF, and a Grassmannian frame with $\mathrm{coh}(X) = 0$. Because
     $X \setminus \{e_1\} = \emptyset$, the condition $|\langle x', y \rangle| < 0$ for all
     $y \in X \setminus \{e_1\}$ holds vacuously, so $I(X) = X$, $Y_1 = \emptyset$, and
     $C(X) = \emptyset \neq X$.
   - *Formalization*: `CoreTheory.lean` adds the sharp hypothesis `2 ≤ X.card` to
     `frameCore_nonempty_of_isGrassmannian`, `iInter_ge_one_coreIter_nonempty`,
     `frameCore_eq_self_of_setCoherence_eq_zero`, and `frameCore_eq_self_of_isETF`.
     `ErrataWitnesses.lean` constructs `singletonFinOneSet` and proves `isETF_singletonFinOneSet`,
     `isGrassmannian_singletonFinOneSet`, `setCoherence_singletonFinOneSet_eq_zero`,
     `frameCore_singletonFinOneSet_eq_empty`,
     `iInter_ge_one_coreIter_singletonFinOneSet_eq_empty`, and `frameCore_singletonFinOneSet_ne_self`.

4. **Dimension-one antipodal pair in Lemma  (`arXiv:2202.07062v1`, `main.tex` lines
   300–305)**
   - *Source text*: For a unit-norm tight frame $X$ in $\mathbb{R}^n$ with coherence $\alpha$,
     $x_X^\alpha = X \setminus \{x\}$ for some $x \in X$ iff $X$ is an ETF.
   - *Discrepancy*: Since $x_X^\alpha = \{y \in X : |\langle x, y \rangle| = \alpha\}$ (line 172),
     when $n = 1$ and $X = \{1, -1\} \subset \mathbb{R}^1$, $X$ is a $(2, 1)$ ETF with coherence
     $\alpha = 1$, so $|\langle x, x \rangle| = 1 = \alpha$ puts $x \in x_X^1$, giving
     $x_X^1 = X \neq X \setminus \{x\}$.
   - *Formalization*: `exists_alphaNeighbors_eq_erase_iff_isETF` in `Properties.lean` assumes the
     sharp guard `X.card = 1 ∨ 2 ≤ finrank ℝ E`; `signPairFinOne` in `ErrataWitnesses.lean` proves
     `isUnitNormTight_signPairFinOne`, `isETF_signPairFinOne`, `setCoherence_signPairFinOne`, and
     `alphaNeighbors_signPairFinOne_ne_erase`.

5. **Orthonormal-basis boundary case $m = n$ in the Complement Eigenvalue Theorem
   (`arXiv:2202.07062v1`, `main.tex` lines 379–383) and Theorem 
   (`arXiv:2202.07062v1`, `main.tex` line 442)**
   - *Source text*: Both results construct a unit-norm (or FUNTF) family of $m$ vectors in
     $\mathbb{R}^{m - k}$ (respectively $\mathbb{F}^{m - n}$) without stating $m > n$.
   - *Discrepancy*: When $m = n$, an orthonormal basis is a $1$-tight Grassmannian and
     $1$-Grassmannian frame whose frame operator $S = I$ has largest eigenvalue $\lambda_1 = 1$ with
     multiplicity $k = n = m$, making $1 - \lambda_1 = 0$ and the complementary dimension
     $m - k = m - n = 0$ (which contains no unit vectors).
   - *Formalization*: `ComplementEigenvalue.lean` proves `1 < λ₁` whenever `finrank ℝ E < m`
     (`one_lt_max_eigenvalue_of_finrank_lt_card`) and states the complement construction under
     `1 < λ₁` (or `finrank ℝ E < m`); `OneGrassmannian.lean` states Naimark duality under
     `1 ≤ n < m`. `ErrataWitnesses.lean` proves
     `not_exists_complement_unit_of_stdOrthonormalBasis_finTwo` and
     `exists_oneGrassmannian_empty_complement_finTwo` at $m = n = 2$ (alongside dimensional
     sharpness witnesses `exists_isETF_three_finOne` and `exists_tight_isGrassmannian_four_finTwo`
     for $n \ge 2$ and $n > 2$).

## Source & Attribution

- **Title**: *The core of a Grassmannian frame*
- **Author(s)**: Peter G. Casazza, Ian Campbell, Tin T. Tran
- **Copyright**: Copyright © 2023 Peter G. Casazza, Ian Campbell, Tin T. Tran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.07062 (`arXiv:2202.07062v1`); DOI: https://doi.org/10.1007/s00041-023-09998-y; Journal of Fourier Analysis and Applications (Rank #168)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All definitions, lemmas, propositions, theorems, corollaries, and examples from Sections 1–6 of
`main.tex` (`arXiv:2202.07062v1`, up to `\end{document}` at line 608)
are formalized on canonical finite-dimensional inner product spaces (`InnerProductSpace ℝ E` and
`EuclideanSpace ℝ (Fin n)`) over standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

General reusable prerequisites on finite frames, pairwise coherence, equiangular tight frames, the
Welch bound, `1`-Grassmannian frames, Naimark complements, and line packings / Grassmannian angles
live in `PaperLib.Analysis.GrassmannianFrame.{Defs,Welch,Harmonic,LinePacking}` (built on
`TauCeti.Analysis.InnerProductSpace.Frame` and
`PaperLib.Analysis.InnerProductSpace.{FiniteFrame,EqualNormFrame}`). All paper-specific core
constructions, theorems, counterexamples, and sharpness witnesses live inside
`namespace Papers.arxiv_2202_07062` and are re-exported by `Papers/arxiv_2202_07062.lean`.

Note: in Section 4 (lines 347–353), the paper briefly lists four congruence-family Grassmannian
angle formulas from Bukh and Cox (`\cite{BC}`) as literature background; the codimension-two case
($m = n + 2$, $\alpha_{m, m - 2} \ge 3 / (2m - 3)$, specializing to $\alpha_{6, 4} = 1 / 3$ needed
for the $(6, 4)$ staircase example on lines 337–345) is proved in full in `StaircaseSixFour.lean`,
while the three higher-codimension survey bullets ($m = n + 3, n + 7, n + 23$) are not used
anywhere in the paper's results and are outside the scope of the paper's own theorems. Similarly,
the Gerzon bound, SIC-POVM / Zauner background, and orthoplex-bound survey prose in Section 1 are
purely motivational narrative rather than numbered theorems of the paper. Minor editorial slips in
`main.tex` requiring no theorem-statement modification — a duplicated draft sentence preceding the
intended $\mathrm{coh}(Y) = \alpha$ maximality clause in Theorem (2) (line 277,
formalized in `subset_frameCore_of_isolableVectors_eq_empty`, with sharpness of
$\mathrm{coh}(Y) = \mathrm{coh}(X)$ on general unit-norm sets recorded in
`exists_subset_isolableVectors_empty_not_subset_frameCore`), writing $\|x + \epsilon y\|$ for
$\|x + \epsilon z\|$ in a proof display of Lemma  (line 194), and writing
$\lambda_1^2$ for $\lambda_1$ at the end of line 427 — are handled directly in the proofs.

## Module Overview

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2202_07062.CoreDefs` | `setCoherence`, `alphaNeighbors`, `IsIsolated`, `isolatedVectors`, `IsIsolable`, `isolableVectors`, `IsDeficient`, and subset/coherence APIs (Section 3, lines 170–186). |
| `Papers.arxiv_2202_07062.CoreLemmas` | Deficiency implies isolability (`isIsolable_of_isDeficient`, ), repaired non-deficient isolable example in $\mathbb{R}^3$ (`isolableNonDeficientExample`), isolation-peeling lemma (`isolableVectors_sdiff_union_isolatedVectors`, ), and simultaneous isolated replacement (`exists_isolated_replacement_of_isolableVectors`, ). |
| `Papers.arxiv_2202_07062.CoreTheory` | Equivalence of the isolated-vector and isolable-vector Grassmannian existence problems (Section 3 Problem, lines 200–202), Grassmannian replacement and the $n + 1$ non-isolable lower bound, descending core iteration `coreIter` and core `frameCore`, structural characterization and maximality of `frameCore`, and `frameCore_eq_self_of_isETF` (lines 291–295). |
| `Papers.arxiv_2202_07062.StaircaseSixFour` | Bukh--Cox codimension-two coherence lower bound `three_div_two_mul_sub_three_le_grassmannianAngle` and exact verification of the $(6, 4)$ equiangular Grassmannian staircase frame (`staircaseSixFourFrame`, $\alpha_{6, 4} = 1 / 3$, non-tightness, and failure to span after dropping the first two vectors; Section 4, lines 337–349). |
| `Papers.arxiv_2202_07062.Properties` | Neighbor characterization of ETFs (`exists_alphaNeighbors_eq_erase_iff_isETF`, ), tight non-ETF neighbor bounds including odd-cardinality parity sharpening, single-vector removal spanning (`span_erase_eq_top_of_isGrassmannian_set`, `span_ne_eq_top_of_isGrassmannian`, ), and strict Grassmannian angle monotonicity (`grassmannianAngle_le_grassmannianAngle_succ`, `grassmannianAngle_succ_succ_lt`, `grassmannianAngle_succ_lt`; Section 4, lines 300–373). |
| `Papers.arxiv_2202_07062.ComplementEigenvalue` | Spectral completion and Naimark projection yielding the complementary unit-norm frame in $\mathbb{R}^{m - k}$ from the largest frame-operator eigenvalue $\lambda_1 > 1$ of multiplicity $k$, coherence scaling $\alpha / (\lambda_1 - 1)$, and the Welch-type eigenvalue bound (Section 4, lines 379–409). |
| `Papers.arxiv_2202_07062.MaxEigenvalueSpanning` | Compactness existence of largest-eigenvalue-maximizing Grassmannian frames (`exists_max_eigenvalue_isGrassmannian`) and membership of top eigenvectors in $\mathrm{span}(\{x\} \cup x_X^\alpha)$ (`eigenvector_mem_span_insert_alphaNeighbors`, `eigenvector_mem_span_insert_alphaNeighbors_of_max_le`; Section 4, lines 411–432). |
| `Papers.arxiv_2202_07062.OneGrassmannian` | Casazza--Haas Naimark duality for `1`-Grassmannian frames, exact codimension-two tight coherence $\mu_{n+2, n} = \frac{2}{n}\cos\frac{\pi}{n+2}$ (`oneGrassmannianCoherence_real_add_two`), nonexistence of $(n + 2, n)$ real ETFs for $n \ge 2$ (`not_isETF_of_card_eq_finrank_add_two`), and the split-doubling construction proving $\mu_{2m, 2n} \le \mu_{m, n}$ (`doubleSplitFrame`, `oneGrassmannianCoherence_two_mul_le`; Section 5, lines 434–487). |
| `Papers.arxiv_2202_07062.CodimTwo` | Codimension-two core dichotomy (`frameCore_eq_self_or_exists_equiangular_subset`, ), nonexistence of tight $(n + 2, n)$ Grassmannian frames for $n > 2$ (`not_isUnitNormTight_of_isGrassmannian_finrank_add_two_set`, `not_isTight_of_isGrassmannian_finrank_add_two`), and the tight $(4, 2)$ MUB union witness (`isTight_and_isGrassmannian_mubUnionFrame`; Section 6, lines 489–520). |
| `Papers.arxiv_2202_07062.ErrataWitnesses` | Explicit counterexamples and dimensional sharpness witnesses accompanying `## Formalization Notes`. |

See `## Formalization Notes` for statement discrepancies and boundary-case notes encountered during
formalization.
