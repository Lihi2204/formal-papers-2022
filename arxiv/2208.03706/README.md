# Formalization of *"A Carleson type measure and a family of Möbius invariant function spaces"* (`arXiv:2208.03706v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

**Paper**: Guanlong Bao and Fangqin Ye, *"A Carleson type measure and a family of Möbius invariant function spaces"*, `arXiv:2208.03706v2` (https://arxiv.org/abs/2208.03706, 2022).

All main theorems, propositions, and lemmas of `arXiv:2208.03706v2` hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Two minor statement discrepancies in auxiliary/background items in `main.tex` were identified during formalization; neither affects any main result of the paper.

---

### 1. Section 3, Lemma D (`main.tex` lines 409–415): Unbounded Analytic Weights at $p^* > 0$

- **Source statement (`arXiv:2208.03706v2`, `main.tex` lines 409–415)**: Citing Corollary 2.4 of F. Pérez-González and J. Rättyä (*Inner functions in the Möbius invariant Besov-type spaces*, Proc. Edinb. Math. Soc. **52** (2009), 751–770), Lemma D states that for any inner function $S$, exponents $1 \le p < \infty$, $-2 < q < \infty$, and $0 \le s, p^* < \infty$ with $p > q + s + 1 > 0$, any analytic function $f \in H(\mathbb{D})$, and any $a \in \mathbb{D}$, the weighted integrals
  $$\text{(a)}\quad \int_{\mathbb{D}} |f(z)|^{p^*} (1 - |S(z)|^2)^p (1 - |z|^2)^{q - p} (1 - |\sigma_a(z)|^2)^s \, dm(z)$$
  and
  $$\text{(b)}\quad \int_{\mathbb{D}} |f(z)|^{p^*} |S'(z)|^p (1 - |z|^2)^q (1 - |\sigma_a(z)|^2)^s \, dm(z)$$
  are comparable.
- **Note**: When $p^* > 0$ and $f \in H(\mathbb{D})$ is allowed to be unbounded near a singular boundary point of $S$, the upper bound $\text{(a)} \lesssim \text{(b)}$ can fail. Specifically, take $p = 5$, $q = 3$, $s = 0$, $p^* = 2$, and $a = 0$ (satisfying $1 \le p$, $-2 < q$, $0 \le s$, $0 < p^*$, and $p = 5 > q + s + 1 = 4 > 0$), together with the atomic singular inner function
  $$S(z) = \exp\!\left(\frac{z + 1}{z - 1}\right)$$
  and the analytic weight
  $$f(z) = (1 - z)^{10} \exp\!\left(-2\,\frac{z + 1}{z - 1}\right) \in H(\mathbb{D}).$$
  On $\mathbb{D}$, $|f(z)|^2 |S'(z)|^5 = 32\,|1 - z|^{10} \exp\!\left(5\,\mathrm{Re}\frac{z+1}{z-1} - 4\,\mathrm{Re}\frac{z+1}{z-1}\right) = 32\,|1 - z|^{10} \exp\!\left(\mathrm{Re}\frac{z+1}{z-1}\right)$ is bounded, so $\text{(b)} < \infty$. Along tangential boxes near $z = 1$ where $1 - \mathrm{Re}\,z \asymp 2^{-4j}$ and $\mathrm{Im}\,z \asymp 2^{-3j}$, however, $-\mathrm{Re}\frac{z+1}{z-1} \asymp 2^{2j} \to +\infty$ makes $1 - |S(z)|^2$ approach $1$ while $|f(z)|^2$ grows super-exponentially, causing $\text{(a)} = +\infty$.
- **Counterexample in Lean**: `Papers.arxiv_2208_03706.not_innerDefectIntegral_comparable_of_pStar_pos` in `Papers/arxiv-2208.03706/LemmaDCounterexample.lean`.
- **Amended statements and downstream impact**:
  1. The one-sided Schwarz–Pick inequality $\text{(b)} \le \text{(a)}$ holds unconditionally for all $p \ge 0$ and all $q, s, p^* \in \mathbb{R}$ (`Papers.arxiv_2208_03706.innerDerivIntegral_le_innerDefectIntegral` in `Papers/arxiv-2208.03706/ForelliRudin.lean`).
  2. Full two-sided comparability $\text{(a)} \asymp \text{(b)}$ holds at $p^* = 0$ across the stated parameter range $1 \le p < \infty$, $-2 < q < \infty$, $0 \le s < \infty$, $p > q + s + 1 > 0$ (`Papers.arxiv_2208_03706.innerDefectIntegral_comparable_zero` in `Papers/arxiv-2208.03706/LemmaD.lean`).
  3. In `arXiv:2208.03706v2`, Lemma D is applied solely with $p^* = 0$ ($f \equiv 1$) in Equation (3.8) of the proof of Lemma 3.2 (`main.tex` line 464), so Lemma 3.2, Theorem 3.3, and all other results of the paper remain unaffected.

---

### 2. Section 4, Inline Remark on $N_{p, s}$ (`main.tex` line 675): Triviality for $2p + s \le 1$

- **Source statement (`arXiv:2208.03706v2`, `main.tex` lines 671–675)**: After defining $N_{p, s}$ as the space of analytic functions $A \in H(\mathbb{D})$ satisfying
  $$\sup_{w \in \mathbb{D}} \int_{\mathbb{D}} |A(z)|^p (1 - |z|^2)^{2p - 2} (1 - |\sigma_w(z)|^2)^s \, dm(z) < \infty,$$
  line 675 remarks: *"Clearly, if $0 < p < \infty$ and $0 < s < \infty$ with $2p + s \le 1$, then $N_{p, s}$ contains only constant functions."*
- **Note**: Unlike $F(p, p-2, s)$, whose defining integral weights $|f'(z)|^p$ (vanishing on all constants), the defining integral of $N_{p, s}$ weights $|A(z)|^p$ directly without a derivative. Evaluating at $w = 0$ gives $\int_{\mathbb{D}} |A(z)|^p (1 - |z|^2)^{2p + s - 2} \, dm(z)$; when $2p + s \le 1$, the radial exponent satisfies $2p + s - 2 \le -1$, so $\int_{\mathbb{D}} (1 - |z|^2)^{2p + s - 2} \, dm(z) = +\infty$. Consequently, no nonzero constant function belongs to $N_{p, s}$, and $N_{p, s} = \{0\}$ consists solely of the zero function on $\mathbb{D}$.
- **Counterexamples in Lean**: `Papers.arxiv_2208_03706.not_memNSpace_const_one_of_two_mul_add_le_one` and `Papers.arxiv_2208_03706.not_memNSpace_quarter_quarter_const_one` in `Papers/arxiv-2208.03706/SpaceEmbeddings.lean`.
- **Amended statement and downstream impact**: `Papers.arxiv_2208_03706.memNSpace_iff_eq_zero_of_two_mul_add_le_one` (`Papers/arxiv-2208.03706/SpaceEmbeddings.lean`) proves that for $0 < p < \infty$ and $2p + s \le 1$, an analytic function $A \in H(\mathbb{D})$ belongs to $N_{p, s}$ if and only if $A(z) = 0$ for all $z \in \mathbb{D}$. All theorems in Section 4 work in the non-trivial regime $0 < s \le 1$ and $q > \max\{s, 1 - s\}$ (or $q = 2$), where $2q + s > 1$, so no theorem of the paper is affected.

## Source & Attribution

- **Title**: *A Carleson type measure and a family of Möbius invariant function spaces*
- **Author(s)**: Guanlong Bao, Fangqin Ye
- **Copyright**: Copyright © 2022 Guanlong Bao, Fangqin Ye (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.03706 (`arXiv:2208.03706v2`); arXiv math.CV (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint `arXiv:2208.03706v2`. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Scope

This directory formalizes Guanlong Bao and Fangqin Ye, *"A Carleson type measure and a family of Möbius invariant function spaces"* (`arXiv:2208.03706v2`) in Lean 4 inside `namespace Papers.arxiv_2208_03706`.

- **Cited results proved from first principles**: Including Pérez-González and Rättyä's inner-function characterization in $F(p, p-2, s)$ (Theorem A), Kerr-Lawson's and Ye's interpolating Blaschke product lower bounds (Lemmas B and C), the $p^* = 0$ Hardy-type defect–derivative comparability for inner functions (Lemma D), Gröhn's local vanishing estimate in $H^\infty_\alpha$ (Lemma E), Earl's constructive $H^\infty$ interpolation theorem, Duren–Romberg–Shields boundedness of multipliers on Banach spaces of analytic functions, and Gröhn's and Ye's prescribed-zero second-order complex ODE theorems (Theorems F and G).
- **Statement discrepancies**: Two minor auxiliary/background discrepancies in `arXiv:2208.03706v2` (Lemma D at $p^* > 0$, `main.tex` lines 409–415, and an inline remark on $N_{p, s}$ for $2p + s \le 1$, `main.tex` line 675) are formalized with counterexamples and sharp amended statements; see `## Formalization Notes`.

---

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2208.03706.lean` | Top-level umbrella exporting all modules in `Papers.arxiv_2208_03706` |
| `Defs.lean` | $\mathrm{Aut}(\mathbb{D})$ (`IsDiskAutomorphism`, `DiskAut`, `diskAutHomeomorph`), spaces $H(\mathbb{D})$, $H^\infty(\mathbb{D})$, $\mathcal{B}$, $H^\infty_\alpha$, $\mathcal{B}^3$, $F(p, p-2, s)$, $N_{p, s}$, Carleson boxes and $s$-Carleson measures, interpolating and Carleson–Newman Blaschke products, Volterra/multiplier/Cesàro operators, and second-order ODEs $f'' + A f = 0$ |
| `BasicProperties.lean` | Möbius-kernel characterization of $s$-Carleson measures (Eq. (1.1) and Eq. (3.3)), automorphism invariance of discrete $s$-Carleson measures, subharmonic mean bounds, and growth-space $H^\infty_\alpha$ derivative equivalences |
| `SpaceEmbeddings.lean` | $F(p, p-2, s)$ monotonicity, triviality for $p + s \le 1$, $F(p, p-2, s) = \mathcal{B}$ ($s > 1$), $F(2, 0, 1) = \mathrm{BMOA}$, $H^\infty(\mathbb{D})$ embeddings, $N_{p, s}$ properties (including $2p + s \le 1$ triviality and constant-$1$ counterexample), and Cauchy–Tonelli bounds $F(q, q-2, s) \to N_{q, s}$ |
| `InterpolatingBlaschke.lean` | $H^\infty(\mathbb{D})$ interpolating and Carleson–Newman characterizations, Lemmas B, C, and E, finite-union partitions of $1$-Carleson sequences, and pseudo-hyperbolic perturbation stability |
| `ForelliRudin.lean` | Polar coordinates on `Complex.diskArea`, Forelli–Rudin weighted area kernel bounds, and general Schwarz–Pick inequality `(b) ≤ (a)` for Lemma D |
| `LemmaD.lean` | Two-sided comparability `(a) ≈ (b)` at $p^* = 0$ (`innerDefectIntegral_comparable_zero`) for Lemma D |
| `LemmaDCounterexample.lean` | Counterexample (`not_innerDefectIntegral_comparable_of_pStar_pos`) showing failure of `(a) ≲ (b)` in Lemma D when $p^* > 0$ |
| `BlaschkeFSpace.lean` | Theorem A: characterization of Blaschke products and general inner functions in $F(p, p-2, s)$ for $0 < s < 1$, $p > \max\{s, 1 - s\}$, plus dyadic non-vacuity benchmarks |
| `VolterraOperators.lean` | Theorem 2.1 characterizing boundedness of $I_g$, $J_g$, and $M_g$ from $H^\infty(\mathbb{D})$ to $F(p, p-2, s)$, and Theorem 2.2 characterizing boundedness of $J_B$ for Blaschke products $B$ |
| `CesaroOperator.lean` | Membership $-\log(1 - z) \in F(p, p-2, s)$ and Theorem 2.3: $\mathcal{C}(H^\infty) \subseteq F(p, p-2, s)$ for $p, s > 0$, $p + s > 1$ |
| `BlaschkeReciprocal.lean` | Nolder reciprocal equivalence (Eqs. (3.1)–(3.2)), Lemma 3.1, Lemma 3.2, and Theorem 3.3 characterizing separated $s$-Carleson Blaschke zero sequences via reciprocal integrals |
| `Earl.lean` | Earl's constructive Blaschke-product interpolation theorem (`earl_interpolation`) for uniformly separated sequences in $\mathbb{D}$ |
| `PrescribedZerosProp.lean` | Constructive Earl–Blaschke ODE decomposition, Proposition 4.1, Remark 1 (Carleson–Newman perturbation variant), and Remark 2 (multiplier spaces $M(X) \subseteq H^\infty(\mathbb{D})$ via Closed Graph Theorem) |
| `PrescribedZerosPotential.lean` | Algebra and exponential closure of $F(p, p-2, s) \cap H^\infty(\mathbb{D})$, $N_{q, s}$ ($s$-Carleson) bounds for the ODE potential $A = -f''/f$, $s = 1$ prescribed-zero theorems, and the infinite dyadic radial witness $z_n = 1 - 2^{-(n+1)}$ |
| `PrescribedZerosMain.lean` | Verification of Proposition 4.1 for $X = F(p, p-2, s)$, Theorem F (Gröhn's theorem), Theorem G (Ye's theorem), Theorem 4.2, $N_{q, s} \subseteq H^\infty_2$ potential growth comparison, and dyadic non-vacuity benchmarks |
