# Fractional Revival on Abelian Cayley Graphs (`arXiv:2208.05107v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory formalizes Xiwang Cao and Gaojun Luo, *"Fractional revival on abelian Cayley
graphs"* (`arXiv:2208.05107v1`), in Lean 4 under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) using canonical `Mathlib` and `PaperLib` carriers. All
paper declarations live inside `namespace Papers.arxiv_2208_05107` and are re-exported by
`Papers.arxiv_2208_05107`.

Every definition, lemma, proposition, theorem, corollary, example, and remark from Sections 1–4
of `main.tex` is formalized. Where the preprint omits boundary
hypotheses or contains local sign, amplitude, or time discrepancies (for example at $|G| = 2$
in Lemma 2.3 / Corollary 2.4, the congruence hypotheses of Corollaries 2.6 and 2.10, the
$p^{r_0} = 2$ PST boundary in Theorem 3.7, the semi-bent support sizes in
Lemma 4.4(2), and the $f(0) = 0$ guard, bent phase sign, and semi-bent revival time in
Corollary 4.5), we prove both sharp repaired theorems and formal counterexamples to the unguarded
preprint claims under standard Lean axioms; see `## Formalization Notes`.

## Formalization Notes

### Statement Discrepancies and Repairs (`arXiv:2208.05107v1`)

All citations refer to `main.tex` (`arXiv:2208.05107v1`). Every
counterexample and sharp repair below is verified in Lean 4 under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2208_05107`.

### 1. Phase Rationality in Remark 1 (`main.tex:392-402`)

- **Preprint text**: Remark 1 (`main.tex:392-402`) writes $(\alpha', \beta')$-FR as
  $e^{i\theta}(\alpha, \beta)$-FR with $\theta, \alpha \in \mathbb{R}$ and $\beta \in \mathbb{C}$,
  and concludes (`main.tex:393, 401`) that *$\theta$ is a rational number* whenever
  $\mathrm{Cay}(G, S)$ has $e^{i\theta}(\alpha, \beta)$-FR.
- **Discrepancy**: The relation $e^{i t (|S| + \lambda_g) - 2 i \theta} = 1$ with
  $t \in 2\pi\mathbb{Q}$ (`main.tex:401`) yields $\theta \in \pi\mathbb{Q}$, i.e.,
  $\theta / \pi \in \mathbb{Q}$, rather than $\theta \in \mathbb{Q}$. For the connected integral
  order-6 graph `SimpleGraph.addCayley example29Set` on $\mathbb{Z}_2 \times \mathbb{Z}_3$,
  proper $e^{i \pi / 3}(1/2, -i\sqrt{3}/2)$-FR holds at $t = 2\pi / 3$, and every representation
  $e^{i\theta}(\alpha_0, \beta_0)$ with $\theta, \alpha_0 \in \mathbb{R}$ at any time $t$
  satisfies $e^{6 i \theta} = 1 \neq e^{2 i \theta}$, forcing $\theta \in \pi (\mathbb{Q} \setminus \{0\})$
  and hence $\theta \notin \mathbb{Q}$.
- **Formal counterexample & repair** (`Characterization.lean`, `RamanujanConstructions.lean`):
  `Papers.arxiv_2208_05107.example29_hasProperFractionalRevivalAt` and
  `Papers.arxiv_2208_05107.not_rat_phase_of_example29` prove that proper
  $e^{i\theta}(\alpha_0, \beta_0)$-FR occurs on `example29Set` while any such representation has
  $\theta \notin \mathbb{Q}$. The sharp repaired statement in `Characterization.lean` is
  `re_eq_zero_and_div_pi_mem_rat_of_phase_properFractionalRevivalAt`
  ($\beta_0.\mathrm{re} = 0 \land \theta / \pi \in \mathbb{Q}$).

### 2. $|G| = 2$ Boundary in Lemma 2.3 and Corollary 2.4 (`main.tex:423-456`)

- **Preprint text**: Lemma 2.3 (`main.tex:423-424`) asserts that for any
  abelian group $G$ of order $n$ and any integral Cayley graph $\mathrm{Cay}(G, S)$, the
  spectral GCD $M$ defined in `(2.11)` divides $n$, choosing $z \in S$ with $z \neq 0, a$ at
  `main.tex:429`. Corollary 2.4 (`main.tex:451-453`) deduces that $e^{it}$ is an $n$-th root
  of unity whenever $\mathrm{Cay}(G, S)$ admits fractional revival at time $t$.
- **Discrepancy**: For $G = \mathbb{Z}_2$, $S = \{1\}$, and $a = 1$, there is no element
  $z \in S \setminus \{0, a\}$. Both character cosets $G_0 = \{0\}$ and $G_1 = \{\chi_1\}$ are
  singletons, so $M_0 = M_1 = M = 0$ does not divide $n = 2$. Moreover, the connected integral
  graph $K_2 = \mathrm{Cay}(\mathbb{Z}_2, \{1\})$ admits proper fractional revival at
  $t = \pi / 3$ with $(e^{i \pi / 3})^2 = e^{2\pi i / 3} \neq 1$.
- **Formal counterexamples & repair** (`Characterization.lean`):
  `Papers.arxiv_2208_05107.not_spectralGcd_zmodTwo_dvd_card` and
  `Papers.arxiv_2208_05107.exp_I_pi_div_three_pow_card_zmodTwo_ne_one` establish the
  counterexample on `ZMod 2`. Requiring `∃ z ∈ SimpleGraph.addCayleyAdjSet S, z ≠ a`
  (automatic whenever `SimpleGraph.addCayley S` is connected and `2 < Fintype.card G`) yields
  the positive-divisor theorem `spectralGcd_pos_and_dvd_card` /
  `spectralGcd_pos_and_dvd_card_of_connected` and the root-of-unity conclusion
  `exp_I_mul_pow_card_eq_one` / `exp_I_mul_pow_card_eq_one_of_connected`.

### 3. Missing Congruence Hypothesis and Sign Typo in Corollaries 2.6, 2.10, and Remark 2(1) (`main.tex:472-495, 641-645`)

- **Preprint text**: Corollary 2.6 (`main.tex:472-473`) and Corollary 2.10
  (`main.tex:641-642`) state that for $G = \mathbb{Z}_2^s \times H$ (resp.
  $\mathbb{Z}_{2^s} \times H$) with $s \ge 1$ and an integral Cayley graph $\mathrm{Cay}(G, S)$,
  the condition $|S| / M \notin \frac{1}{4}\mathbb{Z}$ implies
  $(\cos(2\pi |S| / M), i\sin(2\pi |S| / M))$-fractional revival at $t = 2\pi / M$. In
  `main.tex:482-488`, the factor $e^{2\pi i (\lambda_z - \lambda_g) / M}$ is dropped in the
  simplification of $|H(2\pi / M)_{\mu,\mu}|^2 + |H(2\pi / M)_{\mu,\nu}|^2$, and Remark 2(1)
  (`main.tex:488, 491-495`) both omits the compatibility relation between $\lambda_0 = |S|$ and
  $\lambda_{\chi_1}$ for $\chi_1 \in G_1$ and writes $|S| / M + v \notin \frac{1}{4}\mathbb{Z}$
  in place of $|S| / M - v \notin \frac{1}{4}\mathbb{Z}$.
- **Discrepancy**: At $t = 2\pi / M$, fractional revival occurs if and only if
  $e^{2\pi i d / M}$ and $e^{2\pi i \lambda_{\chi_1} / M}$ are not antipodal or equal, i.e.,
  proper fractional revival occurs iff $M \nmid 2 (d - \lambda_{\chi_1})$. In particular, when
  $M \mid (d - \lambda_{\chi_1})$, the walk matrix at $t = 2\pi / M$ is a scalar multiple of the
  identity (periodic) even if $d / M \notin \frac{1}{4}\mathbb{Z}$. Moreover, for a phase shift
  $e^{2\pi i d / M} = e^{2\pi i v}(\alpha + \beta)$ ($\alpha \in \mathbb{R}$,
  $\beta \in i\mathbb{R}$), compatibility requires $(d + \lambda_{\chi_1}) / M - 2v \in \mathbb{Z}$
  (reducing to $M \mid (d + \lambda_{\chi_1})$ when $v = 0$), while non-vanishing $\alpha \beta \neq 0$
  is equivalent to $d / M - v \notin \frac{1}{4}\mathbb{Z}$ rather than
  $d / M + v \notin \frac{1}{4}\mathbb{Z}$.
- **Formal counterexamples & repair** (`ProductConstructions.lean`):
  `Papers.arxiv_2208_05107.counterexample26Set` on $\mathbb{Z}_2 \times \mathbb{Z}_9$ has a
  connected integral Cayley graph of degree $d = 11$ with $M_0 = M_1 = M = 3$ and
  $11 / 3 \notin \frac{1}{4}\mathbb{Z}$, yet $U(2\pi/3)_{(0,0),(1,0)} = 0$. This is packaged on
  the exact product carriers `(Fin 1 → ZMod 2) × ZMod 9`
  (`counterexample26_refutes_unguarded_elemTwoPowProd`) and `ZMod (2 ^ 1) × ZMod 9`
  (`counterexample26_refutes_unguarded_zmodTwoPowProd`). With $v = 2/3$ and $(\alpha_0, \beta_0) = (1, 0)$,
  `counterexample26_refutes_remark2_add_sign` further verifies that `counterexample26VecSet`
  satisfies $e^{2\pi i d / M} = e^{2\pi i v}(\alpha_0 + \beta_0)$, the repaired compatibility
  condition $(d + \lambda_{\chi_1}) / M - 2v \in \mathbb{Z}$ for every $\chi_1 \in G_1$, and
  the preprint's $d / M + v = 13/3 \notin \frac{1}{4}\mathbb{Z}$ condition, while still failing
  fractional revival ($d / M - v = 3 \in \frac{1}{4}\mathbb{Z}$). The sharp repaired statements
  are `elemTwoPowProd_properFR_or_pst_or_periodic`,
  `elemTwoPowProd_exists_hasProperFractionalRevivalAt_iff`,
  `elemTwoPowProd_hasProperFractionalRevivalAt_phase`, and
  `elemTwoPowProd_hasProperFractionalRevivalAt_cos_sin` (and their `zmodTwoPowProd_*`
  counterparts).

### 4. Omitted Imaginary Unit in Example 2.8 (`main.tex:583, 597-610`)

- **Preprint text**: In Example 2.8 (`main.tex:593`), the text correctly
  obtains $(\cos(2\pi/3), i\sin(2\pi/3))$-FR at $t = 2\pi/3$, but `main.tex:597-610` omits the
  imaginary unit $i$ from the off-diagonal block entries and writes $(-1/2, \sqrt{3}/2)$-FR.
  (Also `main.tex:583` prints $G_0$ twice instead of $G_1 = \{(1, y)\}$.)
- **Discrepancy**: Because $\alpha \overline{\beta} + \overline{\alpha} \beta = 0$ holds for
  any fractional revival pair, the real pair $(-1/2, \sqrt{3}/2)$ cannot satisfy
  fractional revival on `example28Set`.
- **Formal disproof & repair** (`RamanujanConstructions.lean`):
  `Papers.arxiv_2208_05107.not_hasFractionalRevivalAt_example28Set_real_offDiag` refutes
  $(-1/2, \sqrt{3}/2)$-FR, while `example28_hasProperFractionalRevivalAt` and
  `quantumWalk_example28Set_two_pi_div_three` prove the exact $(-1/2, i\sqrt{3}/2)$ walk
  entries.

### 5. Eigenvalue Formula Typo in the Proof of Proposition 2.11 (`main.tex:666-673`)

- **Preprint text**: In the proof of Proposition 2.11 (`main.tex:666-668`),
  the first displayed case prints $\prod_{i=0}^s p_i^{r_1 - 1}(p_1 - 1)$ instead of
  $\prod_{i=0}^s p_i^{r_i - 1}(p_i - 1)$, and the middle case prints $1 + A$ instead of
  $(-1)^{x_0} + A$.
- **Discrepancy**: When $r_0 = 1$ and $x_0 = 1$, we have $x_0 \neq 0$ and
  $v_2(x_0) = 0 = r_0 - 1$, so the true eigenvalue is $-1 + A$ rather than $1 + A$.
  (Notice that the conclusion of Proposition 2.11 itself still holds because
  $-1 + A \equiv -1 \pmod{M}$ since $M \mid A$.)
- **Formal witness & proof** (`MultiPrimeConstructions.lean`):
  `Papers.arxiv_2208_05107.prop211_eig_one_zero_counterexample` verifies that for $s = 1$,
  $p = (2, 3)$, $r = (1, 2)$, and $x = (1, 0)$, the eigenvalue is $-7 \neq 1 + (-6) = -5$, while
  `prop211_hasProperFractionalRevivalAt` proves Proposition 2.11 unconditionally.

### 6. $p^{r_0} = 2$ Perfect-State-Transfer Boundary in Theorem 3.7 (`main.tex:803-810`)

- **Preprint text**: Under the standing convention $\alpha \beta \neq 0$ (`main.tex:268`),
  Theorem 3.7 (`main.tex:803-810`; note `\newtheorem{defn}[thm]` shares the
  `[thm]` counter) asserts fractional revival at time $t = \pi / p^{r_0}$ whenever
  $r_0 = \min(r, v_p(d)) \ge 1$.
- **Discrepancy**: When $p = 2$ and $r_0 = 1$ (so $p^{r_0} = 2$), the time $t = \pi / 2$ gives
  $\alpha = \cos(\pi / 2) = 0$ and $\beta = i \sin(\pi / 2) = i$, which is perfect state
  transfer ($\alpha = 0$) rather than proper fractional revival ($\alpha \neq 0$).
- **Formal counterexample & repair** (`PlateauedFunctions.lean`):
  `Papers.arxiv_2208_05107.counterexample_thm36_two` constructs the connected Cayley graph on
  $\mathbb{Z}_2 \times (\mathbb{Z}_2 \times \mathbb{Z}_2)$ generated by
  `counterexample36S1 = {(1, 0), (0, 1)}`, proving all hypotheses of Theorem 3.7 hold with
  $p = 2, r = 1, r_0 = 1$, yet only PST occurs at $t = \pi / 2$ (and no proper FR occurs between
  $(1, (0, 0))$ and $(0, (0, 0))$ at $t = \pi / 2$). Generalized FR holds unconditionally
  (`hasFractionalRevivalAt_thm36Set`), and proper FR holds under $p^{r_0} \neq 2$
  (`hasProperFractionalRevivalAt_thm36Set`).

### 7. Sign Typo in Example 3.8 (`main.tex:864-876`)

- **Preprint text**: Example 3.8 (`main.tex:864-876`) displays $H(\pi / 3)$ as block diagonal
  with $2 \times 2$ blocks $\begin{pmatrix} -1/2 & \sqrt{3}/2 \\ \sqrt{3}/2 & -1/2 \end{pmatrix}$.
- **Discrepancy**: By Theorem 3.7, the amplitudes at $t = \pi / 3$ are
  $(\cos(\pi / 3), i \sin(\pi / 3)) = (1/2, i\sqrt{3}/2)$. Neither the diagonal sign $-1/2$ nor
  the real off-diagonal entry $\sqrt{3}/2$ matches $H(\pi / 3)$.
- **Formal disproof & repair** (`PlateauedFunctions.lean`):
  `Papers.arxiv_2208_05107.not_hasFractionalRevivalAt_example37S1_neg_half` disproves
  $(-1/2, \sqrt{3}/2)$-FR on `example37S1` at $t = \pi / 3$, while
  `quantumWalk_example37S1_pi_div_three` establishes the exact block entries.

### 8. Phase Sign in Example 4.2 (`main.tex:956-968`)

- **Preprint text**: Example 4.2 (`main.tex:956-968`) establishes
  $\lambda_{\mathbf{x}} \equiv 5 \pmod 8$ for $\mathbf{x} \in G_0$ and
  $\lambda_{\mathbf{x}} = -1$ for $\mathbf{x} \in G_1$, then writes
  $e^{i (\pi / 4)\lambda_{\mathbf{x}}} = e^{i \pi / 4}$ on $G_0$.
- **Discrepancy**: Since $\lambda_{\mathbf{x}} \equiv 5 \pmod 8$ on $G_0$, we have
  $e^{i (\pi / 4)\lambda_{\mathbf{x}}} = e^{5\pi i / 4} = -e^{i \pi / 4}$ on $G_0$, yielding
  proper $(-i\sqrt{2}/2, -\sqrt{2}/2)$-fractional revival at $t = \pi / 4$ rather than
  $(\cos(\pi / 4), i\sin(\pi / 4))$-fractional revival.
- **Formal disproof & repair** (`BentCubelikeConstructions.lean`):
  `Papers.arxiv_2208_05107.not_hasFractionalRevivalAt_example42_cos_sin` disproves
  $(\cos(\pi/4), i\sin(\pi/4))$-FR at $t = \pi / 4$, while `eigenvalues_addCayley_example42Set`
  and `example42_hasProperFractionalRevivalAt` prove the exact congruences and amplitudes.

### 9. Semi-Bent Support Sizes and Table 1 Range in Lemma 4.4(2) (`main.tex:1007-1023`)

- **Preprint text**: Lemma 4.4(2) (`main.tex:1007`) claims that for a
  semi-bent Boolean function $f$ on $\mathbb{F}_{2^n}$ ($n = 2k$),
  $|\mathrm{supp}(f)| \in \{2^{n-1}, 2^{n-1} \pm 2^{k-1}\}$, and Table 1 (`main.tex:1008-1022`)
  lists frequencies $2^{n-1} + 2^{n-2}$ and $2^{n-3} \pm 2^{k-2}$ when $f(0) = 0$.
- **Discrepancy**: Because the Walsh transform at $0$ satisfies
  $\widehat{f}_w(0) = 2^{2k} - 2|\mathrm{supp}(f)| \in \{0, \pm 2^{k+1}\}$, the support size
  actually belongs to $\{2^{2k-1}, 2^{2k-1} \pm 2^k\}$. Furthermore, Table 1's formulas
  $2^{2k-3} \pm 2^{k-2}$ require $k \ge 2$ to take integer values (at $k = 1$, $2^{-1} \pm 2^{-1}$
  are non-integer expressions unless doubled).
- **Formal counterexamples & repair** (`BentBooleanSpectrum.lean`):
  `Papers.arxiv_2208_05107.counterexample_lem44_semiBent_support` (on `Fin 4 → ZMod 2`) and
  `counterexample_lem44_semiBent_support_field` (on any $16$-element characteristic-$2$ field)
  show `semiBentCounterexample4 x = x 0 * x 1` is semi-bent ($k = 2$) with $f(0) = 0$ and
  $|\mathrm{supp}(f)| = 4 \notin \{8, 6, 10\}$. Repaired identities are
  `IsSemiBentFieldBool.card_boolSupportFinset`, `IsSemiBentVecBool.card_boolSupportFinset`,
  `two_mul_walsh_frequencies` (all $k \ge 1$), and `walsh_frequencies` ($k \ge 2$).

### 10. Missing $f(0) = 0$ Guard, Bent Phase Sign, and Semi-Bent Revival Time in Corollary 4.5 (`main.tex:1028-1057`)

- **Preprint text**: Corollary 4.5 (`main.tex:1028-1033`) takes an
  arbitrary bent (resp. semi-bent) function $f$ on $\mathbb{F}_2^n$ with $n = 2k \ge 4$ and
  sets $S_0 = \mathrm{supp}(f)$, claiming fractional revival on $\mathrm{Cay}(\mathbb{F}_2^{n+1}, S)$
  at $t = \pi / 2^k$ (resp. $t = \pi / 2^{k+1}$). The proof (`main.tex:1048-1054`) also writes
  $e^{i (\pi / 2^k)\lambda_{(0,\mathbf{y})}} = e^{i \pi / 2^k}$.
- **Discrepancy**:
  1. **Missing $f(0) = 0$ guard**: Because $0 \notin \mathrm{addCayleyAdjSet}\, S$, removing $0$
     from $S_0$ shifts $\lambda_{(0,\mathbf{y})}$ by $-2$ whenever $f(0) = 1$. For bent $f$ with
     $f(0) = 1$, the graph exhibits perfect state transfer ($\alpha = 0$) at $t = \pi / 2^k$
     rather than proper fractional revival; for semi-bent $f$ with $f(0) = 1$,
     $U(\pi / 2^k) = e^{-i \pi / 2^k} I$ is periodic.
  2. **Bent phase sign**: When $f$ is bent and $f(0) = 0$,
     $\lambda_{(0,\mathbf{y})} \equiv 1 + 2^k \pmod{2^{k+1}}$, so
     $e^{i (\pi / 2^k)\lambda_{(0,\mathbf{y})}} = -e^{i \pi / 2^k}$, giving proper
     $(-i\sin(\pi / 2^k), -\cos(\pi / 2^k))$-FR.
  3. **Semi-bent revival time**: When $f$ is semi-bent ($n = 2k \ge 4$) and $f(0) = 0$,
     $\widehat{f}_w(\mathbf{y}) \in \{0, \pm 2^{k+1}\}$ implies
     $\lambda_{(0,\mathbf{y})} \equiv 1 \pmod{2^{k+1}}$, so proper fractional revival occurs at
     $t = \pi / 2^k$ rather than $t = \pi / 2^{k+1}$.
- **Formal counterexamples & repair** (`BentCubelikeConstructions.lean`):
  - `Papers.arxiv_2208_05107.counterexample_cor45_bent_one_at_zero` (with `quadBent4One`)
    gives a connected $f(0) = 1$ bent cubelike graph exhibiting PST ($\alpha = 0$) at
    $t = \pi / 4$ and no proper fractional revival at `(0, Fin.cons 1 0)`.
  - `Papers.arxiv_2208_05107.counterexample_cor45_semiBent_time` (with
    `connectedSemiBent4`) gives a connected $f(0) = 0$ semi-bent cubelike graph ($k = 2$)
    admitting **no** fractional revival at $t = \pi / 8 = \pi / 2^{k+1}$ between **any** pair of
    vertices.
  - `cor45_bent_hasProperFractionalRevivalAt`, `cor45_bent_hasFractionalRevivalAt`,
    `cor45_semiBent_hasProperFractionalRevivalAt`, and
    `cor45_semiBent_periodic_of_apply_zero_eq_one` supply the complete repaired statements.

## Source & Attribution

- **Title**: *Fractional revival on abelian Cayley graphs*
- **Author(s)**: Xiwang Cao, Gaojun Luo
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/2208.05107 (`arXiv:2208.05107` / `arXiv:2208.05107v1`);
  arXiv math.CO (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (http://creativecommons.org/publicdomain/zero/1.0/,
  https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion
  `README.md`/`## Formalization Notes` files are an AI-generated mathematical formalization adapted from the
  source preprint. No endorsement by or affiliation with the original authors or copyright
  holders is implied.

## Shared Upstream Infrastructure (`PaperLib`)

Paper-independent spectral graph theory and finite-abelian Fourier/number-theory carriers are
shared via `PaperLib` modules:

- `PaperLib.Combinatorics.SpectralGraph.AbelianCayleyWalk`:
  `SimpleGraph.isIntegral_iff_spectrumMultiset` (bridging `SimpleGraph.IsIntegral` from
  `PaperLib.Combinatorics.WeightedSpectrum.MatrixEnergy`), `SimpleGraph.addCayleyAdjSet`,
  `SimpleGraph.addCayleyAdjEig`, character eigenvector and characteristic polynomial identities,
  `SimpleGraph.isIntegral_addCayley_iff`, `SimpleGraph.addCayley_quantumWalk_apply`, Fourier
  inversion, `SimpleGraph.HasFractionalRevivalAt`, `SimpleGraph.fractionalRevivalTimeSet`,
  `SimpleGraph.HasFractionalRevival`, and witnesses on `pathGraph 2`, `ZMod 2`, and `Unique`
  graphs.
- `PaperLib.Analysis.Fourier.FiniteAbelian` (`AddChar.dft`, `AddChar.dftInv`, Parseval).
- `PaperLib.Analysis.Fourier.CyclicPlancherel` (`ZMod.stdAddCharEquiv`).
- `PaperLib.NumberTheory.DirichletCharacter.RamanujanSum` (`ZMod.ramanujanSum`,
  `ZMod.intRamanujanSum`).
- `PaperLib.NumberTheory.Cyclotomic.RamanujanSum` (Galois integrality of character sums).
- `PaperLib.Combinatorics.BooleanFunction.BentDuality` (`BooleanFunction.IsBentFunction`,
  `BooleanFunction.walshHadamardTransform`).

## Module Map (`Papers.arxiv_2208_05107`)

| Module | Scope & Key Declarations |
| :--- | :--- |
| `Papers/arxiv_2208_05107.lean` | Root export importing all 11 paper modules. |
| `Defs.lean` | Proper fractional revival (`HasProperFractionalRevivalAt`, `HasProperFractionalRevival`), Cayley translation automorphisms (`addCayleyTranslateIso`), permutation matrices (`permMatrix`, `IsPermMatrix`), order-2 character partition (`charSet0`, `charSet1`, `charFinset0`, `charFinset1`), spectral GCD invariants (`cayleyDeg`, `intCayleyEig`, `spectralGcd0`, `spectralGcd1`, `spectralGcd`), Boolean support bijection (`boolSupportEquiv`), and class/bent/plateaued predicates (`IsAbelianBent`, `IsClassFunctionOver`, `IsPlateauedOver`, `IsRPlateauedVecBool`, `IsBentFieldBool`, `IsSemiBentFieldBool`, `IsBentVecBool`, `IsSemiBentVecBool`, `bentDualField`, `bentDualVec`). |
| `Characterization.lean` | Definition 1.1 & Remark 1 phase normalizations (`exists_hasFractionalRevivalAt_iff_phase`, `re_eq_zero_and_div_pi_mem_rat_of_phase_properFractionalRevivalAt`, `exists_hasProperFractionalRevivalAt_addCayley_iff_phase`), Lemma 2.1 (`hasFractionalRevivalAt_iff_permMatrix`, `quantumWalk_addCayley_eq_permMatrix`), odd-order impossibility (`even_card_of_hasFractionalRevivalAt`, `not_hasProperFractionalRevival_addCayley_of_odd_card`), Theorem 2.2 (`hasFractionalRevivalAt_addCayley_iff`, `hasProperFractionalRevivalAt_addCayley_iff`, `isIntegral_of_hasFractionalRevivalAt`), repaired Lemma 2.3 & Corollary 2.4 (`spectralGcd_pos_and_dvd_card`, `exp_I_mul_pow_card_eq_one`) + `ZMod 2` counterexamples (`not_spectralGcd_zmodTwo_dvd_card`, `exp_I_pi_div_three_pow_card_zmodTwo_ne_one`), Proposition 2.5 (`not_hasProperFractionalRevival_of_spectralGcd_eq_one`), and Remark 3(1) (`four_dvd_card_of_connected_hasPerfectStateTransfer`). |
| `ProductConstructions.lean` | Repaired Corollaries 2.6 & 2.10 and Remark 2 over `(Fin s → ZMod 2) × H` and `ZMod (2 ^ s) × H` (`elemTwoPowProd_*`, `zmodTwoPowProd_*`), together with connected integral counterexamples (`counterexample26Set`, `counterexample26_refutes_unguarded_elemTwoPowProd`, `counterexample26_refutes_unguarded_zmodTwoPowProd`, `counterexample26_refutes_remark2_add_sign`). |
| `PrimePowerRamanujan.lean` | Prime-power Ramanujan-sum formulas (`intRamanujanSum_prime_pow_val`, `ramanujanSum_prime_pow_padicValNat`), reachability, and additive-equivalence spectral transport helpers (`isIntegral_of_mod_eig`). |
| `RamanujanConstructions.lean` | Proposition 2.7 (`prop27Set`, `prop27_hasProperFractionalRevivalAt`, `prop27_hasProperFractionalRevival`), Example 2.8 (`example28Set`, `example28_hasProperFractionalRevivalAt`, `quantumWalk_example28Set_two_pi_div_three`, `not_hasFractionalRevivalAt_example28Set_real_offDiag`), Example 2.9 (`example29Set`, `example29_hasProperFractionalRevivalAt`, `example29_singlyEven_witness`, `not_rat_phase_of_example29`), and Remark 3(2) (`exists_connected_addCayley_hasProperFractionalRevival_of_even_of_odd_prime_sq_dvd`). |
| `MultiPrimeConstructions.lean` | Proposition 2.11 (`prop211Set`, `prop211_hasProperFractionalRevivalAt`, `prop211_hasProperFractionalRevival`), Remark 3(1)–(2) (`exists_prop211_singlyEven_hasProperFractionalRevival`, `prop211_order18_hasProperFractionalRevival`, `exists_prop211_connected_hasProperFractionalRevival_of_even_of_odd_prime_sq_dvd`), and `r₀ = 1` eigenvalue witness (`prop211_eig_one_zero_counterexample`). |
| `PlateauedFunctions.lean` | Definitions 3.1–3.3 & abelian bent Parseval (`IsAbelianBent.sum_norm_sq`), Lemma 3.4 (`IsClassFunctionOver.dft_mem_range_intCast`), Definition 3.5 & Example 3.6 (`example35Set`, `isPlateauedOver_example35Set`), Theorem 3.7 (`thm36Set`, `hasFractionalRevivalAt_thm36Set`, `hasProperFractionalRevivalAt_thm36Set`), `p ^ r₀ = 2` counterexample (`counterexample_thm36_two`), and Example 3.8 (`example37S1`, `hasProperFractionalRevivalAt_example37S1`, `quantumWalk_example37S1_pi_div_three`, `not_hasFractionalRevivalAt_example37S1_neg_half`). |
| `CubelikeFourier.lean` | Bridge to `BooleanFunction.walshHadamardTransform` and `IsBentFunction`, finite-field trace Fourier/Parseval identities, Equation (4.1) (`addCayleyAdjEig_boolSupportSet_field`, `addCayleyAdjEig_boolSupportSet_vec`), character surjectivity (`addChar_vec_surjective`, `dft_sign_vecAddChar`), and complement bentness (`IsBentFieldBool.one_add`, `IsBentVecBool.one_add`). |
| `BentBooleanSpectrum.lean` | Lemma 4.4 (`IsBentFieldBool.*`, `IsBentVecBool.*`, `IsSemiBentFieldBool.*`, `IsSemiBentVecBool.*`), `Fin 4 → ZMod 2` / field semi-bent support counterexamples (`counterexample_lem44_semiBent_support`, `counterexample_lem44_semiBent_support_field`), `0`-plateaued and classical `r`-plateaued bridges (`isBentVecBool_iff_isRPlateauedVecBool_zero`, `isPlateauedOver_sign_of_isRPlateauedVecBool`), and general bent/semi-bent existence for all `k ≥ 1` (`exists_isBentVecBool`, `exists_isBentFieldBool`, `exists_isSemiBentVecBool`, `exists_isSemiBentFieldBool`). |
| `CubelikeGraphs.lean` | Theorem 4.1 (`cubelikeSplitSet`, `thm41_hasProperFractionalRevivalAt`, `thm41_hasProperFractionalRevivalAt_of_zero_mem`, `thm41_hasProperFractionalRevival`, `thm41_hasProperFractionalRevivalAt_field`, `thm41_hasProperFractionalRevival_field`) and connected 7-dimensional witness (`thm41_connected_witness`). |
| `BentCubelikeConstructions.lean` | Corollary 4.5 (`cor45Set`, `cor45_bent_hasProperFractionalRevivalAt`, `cor45_bent_hasFractionalRevivalAt`, `cor45_semiBent_hasProperFractionalRevivalAt`, `cor45_semiBent_periodic_of_apply_zero_eq_one`), Example 4.2 (`quadBent4`, `example42Set`, `connected_addCayley_example42Set`, `eigenvalues_addCayley_example42Set`, `example42_hasProperFractionalRevivalAt`, `not_hasFractionalRevivalAt_example42_cos_sin`), and counterexamples (`counterexample_cor45_bent_one_at_zero`, `counterexample_cor45_semiBent_time`). |

## Verification

All modules compile cleanly and pass scoped `lake build`,
`lake exe runLinter --no-build`, scoped `lake exe module-system`, and
`lake exe axioms --module Papers.arxiv_2208_05107`, confirming that every theorem depends
solely on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
