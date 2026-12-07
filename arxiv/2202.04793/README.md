# Low Ambiguity Zone: Theoretical Bounds and Doppler-Resilient Sequence Design in Integrated Sensing and Communication Systems (`arXiv:2202.04793v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer to the compiled LaTeX source `JSAC1570751880_final.tex` (`arXiv:2202.04793v1`, prior to `\end{document}`).

### 1. Construction 2 Proof: Divisibility and Zone Formula (`JSAC1570751880_final.tex:781-786`)

#### Compiled source text (`arXiv:2202.04793v1`)
Following Construction 2 ($b_i = i \lfloor N/M \rfloor$, $s_i(t) = \omega_N^{a t^2 + b_i t}$), the proof writes $r = \gcd(2a, N)$ and asserts:
- peak points $(\tau, \nu)$ of cross-ambiguity between $\mathbf{s}_i$ and $\mathbf{s}_j$ satisfy $\nu \equiv 2a\tau - b_i + b_j \pmod N$, and
- "no peak points exist in the area of $\left(-\frac{\min_{i \neq j}\{b_i - b_j\}}{r}, \frac{\min_{i \neq j}\{b_i - b_j\}}{r}\right) \times (-r, r)$. If $M \mid N$, the area of $\Pi$ is $\frac{4N}{M}$ and this completes the proof."

#### Note
1. **Sign/absolute-value notation**: Since $i, j$ range symmetrically over $0 \le i \neq j < M$, $\min_{i \neq j}\{b_i - b_j\} = -(M - 1)\lfloor N/M \rfloor \le 0$ rather than $\lfloor N/M \rfloor = \min_{i \neq j}|b_i - b_j|$.
2. **Zone formula when $M \mid N$ and $r \nmid (N / M)$**: Replacing the numerator by $\lfloor N/M \rfloor$ gives the rectangle $(-(N/M)/r, (N/M)/r) \times (-r, r)$, which need not be a ZAZ when $r = \gcd(2a, N)$ does not divide $N / M$.
3. **Zone formula when $M \nmid N$**: Even when $r \mid \lfloor N / M \rfloor$, the proof's rectangle $(-\lfloor N/M \rfloor / r, \lfloor N/M \rfloor / r) \times (-r, r)$ need not be a ZAZ if $M \nmid N$.

#### Compiling Lean counterexamples (`Papers/arxiv_2202_04793/Examples.lean`)
- `erratum_construction2_div_counterexample` ($N = 12$, $M = 2$, $a = 2$, where $M \mid N$): here $r = \gcd(4, 12) = 4$ and $\lfloor N/M \rfloor / r = 6 / 4 = 3/2$. The integer shift $(\tau, \nu) = (1, -2)$ satisfies $|\tau| = 1 < 3/2$ and $|\nu| = 2 < 4$, yet
  $$\|AF_{s_0, s_1}(1, -2)\| = 12 \neq 0.$$
- `erratum_construction2_nondiv_counterexample` ($N = 15$, $M = 2$, $a = 1$, where $M \nmid N$): here $\lfloor N/M \rfloor = 7$ and $r = \gcd(2, 15) = 1 \mid 7$, so the proof's zone is $(-7, 7) \times (-1, 1)$. The shift $(\tau, \nu) = (4, 0) \in (-7, 7) \times (-1, 1)$ satisfies
  $$\|AF_{s_0, s_1}(4, 0)\| = 15 \neq 0.$$
- `erratum_construction2_nondiv_r_gt_one_counterexample` ($N = 26$, $M = 4$, $a = 4$, where $M \nmid N$, $r = \gcd(8, 26) = 2 > 1$, and $r \mid \lfloor N/M \rfloor = 6$): the proof's zone is $(-3, 3) \times (-2, 2)$, yet the shift $(\tau, \nu) = (1, 0) \in (-3, 3) \times (-2, 2)$ satisfies
  $$\|AF_{s_0, s_3}(1, 0)\| = 26 \neq 0.$$

#### Repaired Lean theorems (`Papers/arxiv_2202_04793/CubicQuadratic.lean`)
- **Sharp ZAZ for all $M \mid N$**: `isZeroAmbiguityZone_quadraticPhaseZazFamily_of_dvd` and `quadraticPhaseZazFamily_achieves_zaz_bound` prove that with $d = \gcd(2a, N/M)$ (which divides both $r$ and $N/M$), the open rectangle $(-(N/M)/d, (N/M)/d) \times (-d, d)$ is a genuine ZAZ of area $4(N/M)$, attaining Theorem 1's bound $M Z_x Z_y \le N$ with equality (matching $d = r$ when $r M \mid N$ in `isZeroAmbiguityZone_quadraticPhaseZazFamily`, and giving `(-3, 3) × (-2, 2)` of area $24$ for $N = 12, M = 2, a = 2$).
- **Unconditional ZAZ for all $1 \le M \le N$**: `isZeroAmbiguityZone_quadraticPhaseZazFamily_general` proves that `rectZone 1 (N / M)` $= (-1, 1) \times (-\lfloor N/M \rfloor, \lfloor N/M \rfloor)$ is always a ZAZ of area $4 \lfloor N/M \rfloor$ without any divisibility requirement.

### 2. Construction 4 Proof: Zero-Doppler Cross-Ambiguity Condition (`JSAC1570751880_final.tex:857-873`)

#### Compiled source text (`arXiv:2202.04793v1`)
In the proof of Construction 4, Eq. (71) (`line 869`) writes:
$$|AF_{\mathbf{t}_i, \mathbf{t}_j}(\tau, 0)| = 0, \quad \text{for } i \neq j,$$
without restricting the delay $\tau$, and deduces $Z_x \ge 1$. (In addition, Eq. (70) on `line 861` omits the outer modulus bars around the sum and writes $\omega_N^{f\tau}$ instead of $\omega_N^{-f\tau}$, which does not alter the modulus.)

#### Note
For general orthogonal unimodular families $\mathcal{O}$, orthogonality $R_{O_i, O_j}(0) = 0$ guarantees vanishing at $(\tau, \nu) = (0, 0)$, not at all $\tau$. Indeed, Eq. (70) reduces $AF_{\mathbf{t}_i, \mathbf{t}_j}(\tau, 0)$ to $k \sum_{f=0}^{N-1} O_i(f) O_j^*(f) \omega_N^{-f\tau}$, which does not generally vanish for $\tau \not\equiv 0 \pmod{N}$; this is also visible in Example 4 (Fig. 8, `SCSZAZ.eps.png`), which shows cross-ambiguity peaks at $(\pm 2, 0)$, and already fails for $M = N$ base families as required in Construction 4.

#### Compiling Lean counterexamples (`Papers/arxiv_2202_04793/Examples.lean`)
- `erratum_construction4_square_counterexample`: with $M = N = 2$, $k = 2$ (total period $4$) and the $2 \times 2$ Walsh–Hadamard orthogonal unimodular base family $O_0 = [1, 1]$, $O_1 = [1, -1]$ (`walsh2BaseFamily`, satisfying every hypothesis of Construction 4 including $M = N$), at $\tau = 1$ we have
  $$\|AF_{t_0, t_1}(1, 0)\| = 4 \neq 0.$$
- `erratum_construction4_zero_doppler_counterexample`: in Example 4 ($k = 2$, $M = 2$, base length $N = 4$, total period $8$, $O_0 = [1, 1, 1, 1]$, $O_1 = [1, -1, 1, -1]$), at $\tau = 2$ we have
  $$\|AF_{t_0, t_1}(2, 0)\| = 8 \neq 0.$$

#### Repaired Lean theorems (`Papers/arxiv_2202_04793/SpectralConstructions.lean`)
- `norm_periodicCrossAmbiguity_combTimeFamily` gives the complete Eq. (70) magnitude formula,
- `periodicCrossAmbiguity_combTimeFamily_zero_zero_of_ne` establishes the sharp $\tau = 0$ hypothesis $AF_{\mathbf{t}_i, \mathbf{t}_j}(0, 0) = 0$ ($i \neq j$), and
- `isZeroAmbiguityZone_combTimeFamily` and `combTimeFamily_achieves_scs_zaz_bound` prove Construction 4's ZAZ $(-1, 1) \times (-k, k)$ and Theorem 2 optimality from the $\tau = 0$ orthogonality condition alone.

## Source & Attribution

- **Title**: *Low Ambiguity Zone: Theoretical Bounds and Doppler-Resilient Sequence Design in Integrated Sensing and Communication Systems*
- **Author(s)**: Zhifan Ye, Zhengchun Zhou, Pingzhi Fan, Zilong Liu, Xianfu Lei, Xiaohu Tang
- **Copyright**: Copyright © 2022 Zhifan Ye, Zhengchun Zhou, Pingzhi Fan, Zilong Liu, Xianfu Lei, Xiaohu Tang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.04793 (`arXiv:2202.04793v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of the compiled LaTeX preprint `JSAC1570751880_final.tex` (`arXiv:2202.04793v1`), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms.

All definitions, lemmas, theorems, corollaries, remarks, constructions, and examples in Sections II–VII and Appendices A–D are formalized directly inside `namespace Papers.arxiv_2202_04793`:

- **Foundations & Fourier duals**: discrete aperiodic and periodic ambiguity functions, periodic correlations, LAZ/ZAZ/ZAAZ/LCZ/ZCZ zones, Lemma 1 (zero-delay sidelobe vanishing), Parseval energy identities (Appendix A), and unitary DFT duality (`ZMod.unitaryDFT`).
- **Exponential sums**: trace additive characters over finite fields, the Weil polynomial bound (Lemma 2 via Bombieri–Weil curve estimates), and odd-modulus quadratic Gauss sums (Lemma 3, Appendix C).
- **Theoretical bounds**: triangular Gram matrix identities, periodic and aperiodic unimodular LAZ/ZAZ lower bounds (Theorems 1 and 4), the global $\sqrt{N}$ and 2D Sarwate bounds (Corollary 1, Appendix B), Remark 1 direct proof of Ding et al.'s bound, reductions to Welch, Sarwate, Tang–Fan–Matsufuji, Tsai, and Liu correlation bounds (Section III, Remarks 2–3), and spectrally-constrained LAZ/ZAZ and global ambiguity bounds (Theorems 2 and 3).
- **Optimal constructions**: Alltop/generic cubic sequences (Construction 1, Theorems 5–6), quadratic phase ZAAZ/ZAZ families (Theorems 7–8, Construction 2), cyclic difference-set SCS sequences (Construction 3, Lemma 4, Appendix D, Theorem 9), and comb-spectrum SCS families (Construction 4), together with explicit optimality proofs matching Corollary 1 and Theorems 1–3.
- **Numerical examples & statement discrepancies**: Section VII Examples 1–5 (including verified aperiodic LAZ bounds on $(-4, 4) \times (-4, 4)$ and the peak at $(1, -2)$ for the length-128 binary sequence of Example 5) and compiling Lean counterexamples for the proof notes recorded in `## Formalization Notes`.

## Module Map

| Module | Paper Sections & Content |
|:--- |:--- |
| `Papers.arxiv_2202_04793.AmbiguityZone` | Sec. II–IV-B, App. A: ambiguity functions, LAZ/ZAZ/LCZ/ZCZ predicates, Lemma 1, `ZMod.unitaryDFT` duality, SCS predicates, injectivity |
| `Papers.arxiv_2202_04793.ExponentialSums` | Sec. V-A–V-B, App. C: finite-field trace characters, Weil polynomial bound (Lemma 2), odd quadratic Gauss sums (Lemma 3) |
| `Papers.arxiv_2202_04793.ZoneGram` | Sec. IV: triangular zone weights, difference-grouping identities, Frobenius/Gram matrix identities |
| `Papers.arxiv_2202_04793.UnimodularBounds` | Sec. III, IV-A, IV-C, App. B: Theorems 1 & 4, Corollary 1, Remarks 1 & 3, Welch/Sarwate/Ding/Tang–Fan bounds |
| `Papers.arxiv_2202_04793.SpectralBounds` | Sec. III, IV-B: Theorem 2, Remark 2 (Tsai LCZ), Liu bound, Theorem 3 global SCS bounds |
| `Papers.arxiv_2202_04793.CubicQuadratic` | Sec. V-B–V-C: Construction 1, Theorems 5–8, Construction 2, sharp ZAZ bounds and optimality |
| `Papers.arxiv_2202_04793.SpectralConstructions` | Sec. VI, App. D: difference sets (`Finset.IsDifferenceSet`), Construction 3, Lemma 4, Theorem 9, Construction 4 |
| `Papers.arxiv_2202_04793.Examples` | Sec. VII-A–VII-B: Examples 1–5 and compiling counterexamples for `## Formalization Notes` |
