# Similarity Reductions of Peakon Equations: Integrable Cubic Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of L. E. Barnes, A. N. W. Hone, M. Senthilvelan, and S. Stalin,
*Similarity reductions of peakon equations: integrable cubic equations*, `arXiv:2205.14767v1`
(2022), published in *Journal of Physics A: Mathematical and Theoretical* 55 (2022), DOI:
https://doi.org/10.1088/1751-8121/ac9653.

## Source & Attribution

- **Title**: *Similarity reductions of peakon equations: integrable cubic equations*
- **Author(s)**: L. E. Barnes, A. N. W. Hone, M. Senthilvelan, S. Stalin
- **Copyright**: Copyright © 2022 L. E. Barnes, A. N. W. Hone, M. Senthilvelan, S. Stalin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.14767 (`arXiv:2205.14767v1`); DOI: https://doi.org/10.1088/1751-8121/ac9653; arXiv nlin.SI (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Carriers

Every mathematical definition, proposition, lemma, theorem, corollary, remark, and analytical
example in `arXiv:2205.14767v1` is formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2205_14767`, with zero custom
axioms or external megatheorems (Figures 1–7 in the source are illustrative numerical plots of the
explicit analytic profiles formalized in Examples 2.3, 2.7, 3.3, and 3.10):

- **Genuine Analytic and Special-Function Carriers**:
  * Peakon partial differential equations, reciprocal conservation laws, and similarity ODEs are
    formalized on real and complex functions using Fréchet/Gateaux derivatives (`deriv` and
    `HasDerivAt`) and inverse-function smoothness (`ContDiffAt.to_localInverse`).
  * Periodic travelling wave solutions (Section 2.2 and Section 3.2) are formalized on genuine
    complex period lattices (`PeriodPair`) using the Weierstrass elliptic function `℘[L]`, its
    derivative `℘'[L]`, the Weierstrass zeta function `PeriodPair.weierstrassZeta`, and the
    Weierstrass sigma function `PeriodPair.weierstrassSigma`.
  * Separable scaling similarity solutions of Novikov's equation at $\alpha = 0$ (Section 3.3,
    Theorem 3.11) are formalized using the order-zero Bessel functions `Real.besselJ 0` and
    `Real.besselY 0` and the modified Bessel functions `Real.besselI 0` and `Real.besselK 0`,
    together with interval integrals (`intervalIntegral`).
  * Movable-singularity expansions in Remark 2.5 (`MCHSimilarityBacklund.lean`) are formalized
    over $\mathbb{R}$ (`ContDiffAt ℝ 3` and punctured real neighborhoods of $Z_0 \in \mathbb{R}
    \setminus \{0\}$), consistent with the real PDE similarity setup (the source remark states
    $Z_0 \in \mathbb{C}$).

## Section-to-Module Mapping

| Source Section (`arXiv:2205.14767v1`) | Lean Module | Mathematical Content Covered |
| :--- | :--- | :--- |
| **Section 1**: Introduction (`\label{mch}`–`\label{pV}`) | `Papers/arxiv_2205_14767/PeakonHierarchy.lean` | 1D Helmholtz momentum operator $m = (1 - D_x^2) u$, $N$-peakon superposition waveform $u(x,t) = \sum_{j=1}^N p_j(t) e^{-|x - q_j(t)|}$, modified Camassa–Holm (mCH), Camassa–Holm (CH), Novikov, Degasperis–Procesi (DP), and $b$-family PDEs in expanded and momentum conservation forms, ramp solution $u(x,t) = x / ((b + 1) t)$, separable scaling ansätze, and general Painlevé III and Painlevé V ODEs. |
| **Section 2.1**: Miura map between negative flows (`\label{chbar}`–`\label{MiuraT}`, Proposition 2.1 `\label{miura}`) | `Papers/arxiv_2205_14767/PeakonHierarchy.lean` | CH square-root momentum conservation law, first negative KdV flow in conservation and Schrödinger-potential forms, mCH reciprocal transformation to the first negative mKdV flow $\partial_X(v^{-1}(v_{XT} + 1)) = 4 v v_T$, and the bidirectional Miura correspondence $p = \tfrac{1}{2}v^{-1}(v_{XT} + 1) - v_T$ and $v = -\tfrac{1}{2}p^{-1}(p_X - 1)$ (Proposition 2.1). |
| **Sections 2.2 & 3.2 (foundations)**: Real rectangular elliptic lattices | `Papers/arxiv_2205_14767/RealEllipticLattice.lean` | Conjugation symmetry for Weierstrass invariants $g_2, g_3 \in \mathbb{R}$, canonical rectangular bases `IsRectangularBasis` for three distinct real roots, `exampleCubicLattice` ($g_2 = 4, g_3 = -1$) with polynomial barrier half-period bounds ($1 < \omega_1$), horizontal slice bounds on $\mathbb{R} + \omega_3$, and real log-norm differentiation/smoothness. |
| **Section 2.2 (part 1)**: Travelling waves of the mCH equation (`\label{travwaves}`–`\label{zmch}`, Theorem 2.2 `\label{mchtrav}`) | `Papers/arxiv_2205_14767/MCHTravellingWaves.lean` | Travelling wave first and second integrals of the mCH equation, hodograph reduction $\mathrm{d}Z = \tfrac{1}{2}M\,\mathrm{d}z$ to the second-order second-degree ODE for $F(Z)$ and autonomous cubic ODE for $\tilde{v}(Z)$, Lamé Riccati and Schrödinger equations, explicit Weierstrass $\wp/\zeta/\sigma$ parametric travelling waves (Theorem 2.2), and complex quasi-periodicity. |
| **Section 2.2 (part 2)**: Real spacetime mCH travelling waves & Example 2.3 | `Papers/arxiv_2205_14767/MCHTravellingSpacetime.lean` | Branch-cut-free real parametric coordinate `mchTravRealCoordZ`, spacetime `travellingWaveAnsatz` PDE bridges, real-slice local-inverse Theorem 2.2, global smooth bounded periodic Theorem 2.2 along $\mathbb{R} + \omega_3$, and unconditional global non-constant periodic solution for $g_2 = 4, g_3 = -1, W = 1$ (Example 2.3). |
| **Section 2.3 (part 1)**: mCH scaling similarity & Painlevé III correspondence (`\label{simred}`–`\label{PFdef}`, Lemma 2.4 `\label{corr}`) | `Papers/arxiv_2205_14767/MCHSimilarity.lean` | Scaling similarity reduction $u(x,t) = t^{-1/2}U(z)$, $z = x + \alpha \log t$ to the third-order mCH similarity ODE, hodograph reduction $\mathrm{d}Z = M\,\mathrm{d}z$ to the non-autonomous second-order second-degree ODE for $F(Z)$, and one-to-one correspondence with Painlevé III at $(2, a, 0, -1)$ with $a = 2\alpha + 1$ (Lemma 2.4). |
| **Section 2.3 (part 2)**: Bäcklund maps & movable singularities (`\label{Vred}`, Remark 2.5) | `Papers/arxiv_2205_14767/MCHSimilarityBacklund.lean` | Painlevé III Bäcklund transformations $P_\pm$, reduced KdV field $\bar{V}$, movable simple-zero and double-pole Laurent expansions (Remark 2.5), and the tau-function characterization `IsMCHKdVTau`. |
| **Section 2.3 (part 3)**: Parametric tau-function similarity theorem (Theorem 2.6 `\label{mchmain}`) | `Papers/arxiv_2205_14767/MCHSimilarityParametric.lean` | Tau-function coordinate $z(Z) = 2\log\sigma_a(Z) - 2\log\sigma_{a-2}(Z) + c_0$, second-derivative identity $\tilde{v}'(Z) = (\log(\sigma_a/\sigma_{a-2}))''$, parametric ODE satisfaction (Theorem 2.6), and local-inverse smooth spacetime mCH solutions. |
| **Section 2.3 (part 4)**: Algebraic similarity solution & asymptotics (Example 2.7 `\label{Uzex}`) | `Papers/arxiv_2205_14767/MCHSimilarityAlgebraic.lean` | Explicit algebraic Painlevé III seed $P(Z) = (Z/2)^{1/3}$ ($a = 0, \alpha = -1/2$), tau functions $\sigma_0, \sigma_{-2}$, cusp at $\zeta = 1/\sqrt{6}$, smooth spacetime profiles, asymptotic branches $U \sim \tfrac{1}{6}e^z$ and $U \sim \sqrt{z/3}$, and the Example 2.7 factor-of-$2$ source erratum counterexample and repair. |
| **Section 3.1**: Negative Kaup–Kupershmidt and Sawada–Kotera flows (`\label{dpbar}`–`\label{vqform}`, Remark 3.1) | `Papers/arxiv_2205_14767/PeakonHierarchy.lean` | DP cube-root momentum conservation law, third-order Kaup–Kupershmidt and Sawada–Kotera Lax operator factorizations and Miura maps $V = -\tfrac{1}{2}v_X - \tfrac{1}{4}v^2$ and $\hat{V} = v_X - v^2$, negative KK and SK flows, Novikov conservation density $q = m^{2/3}$ and flux variable $r = u m^{1/3}$, potential formulation, and the two Riccati solutions $v_\pm = -\tfrac{1}{2}(\log q)_X \pm q^{-1}$ (Remark 3.1). |
| **Section 3.2 (part 1)**: Complex Novikov travelling waves & DP bridge (`\label{negkktrav}`–`\label{Vplusminus}`, Theorem 3.2, Remark 3.4) | `Papers/arxiv_2205_14767/NovikovTravellingWaves.lean` | Negative KK and Novikov travelling wave reductions, hodograph transformation $\mathrm{d}Z = Q\,\mathrm{d}z$, Weierstrass $\wp$ solution for $R(Z)$ and partial-fraction decomposition of $1/Q(Z)$ at poles $\pm W_\pm$, complex Weierstrass $\sigma/\zeta$ parametric Theorem 3.2, quasi-periodicity, and the Miura bridge to Degasperis–Procesi travelling waves (Remark 3.4). |
| **Section 3.2 (part 2)**: Real spacetime Novikov travelling waves & periodic Theorem 3.2 | `Papers/arxiv_2205_14767/NovikovTravellingSpacetime.lean` | Novikov and Degasperis–Procesi real spacetime PDE bridges, branch-cut-free real coordinate `novikovTravRealCoordZ`, real-slice local-inverse Theorem 3.2, and global $C^\infty$ bounded periodic Theorem 3.2 along $\mathbb{R} + \omega_3$ on canonical rectangular lattices. |
| **Section 3.2 (part 3)**: Periodic Novikov travelling-wave Example 3.3 | `Papers/arxiv_2205_14767/NovikovTravellingExample.lean` | Unconditional parameter construction on `exampleCubicLattice` ($g_2 = 4, g_3 = -1$, $\wp(W) = 1$, $\wp'(W) = -1$, $\tilde{c} = 1/8$, $c = \sqrt{23}/(8\sqrt{2})$), complex-conjugate poles $\wp(W_\pm) = 1 \pm \sqrt{2}\mathrm{i}$, and global smooth bounded non-constant periodic spacetime Novikov solution. |
| **Section 3.3 (part 1)**: Novikov scaling similarity reduction & Painlevé V/III Bäcklund maps (`\label{vnsimred}`–`\label{shifta}`, Remark 3.5 `\label{simpot}`, Lemma 3.6 `\label{Rpv}`, Proposition 3.7 `\label{PRprop}`, Corollary 3.8 `\label{PodeBTs}`) | `Papers/arxiv_2205_14767/NovikovSimilarity.lean` | Scaling similarity reduction of Novikov's equation and negative SK system, first integral $\alpha Q(Z) = Z/3 - R(Z)^2$, potential formulation (Remark 3.5), second-order ODE for $R(Z)$ and Möbius equivalence with Painlevé V at $(\tfrac{1}{2}\alpha^2, -\tfrac{1}{2}\alpha^2, 1, 0)$ (Lemma 3.6), bidirectional correspondence with the negative KK Painlevé III ODE at $a = -\tfrac{3}{2} \pm 3\alpha$ (Proposition 3.7), and Bäcklund transformations $P_{-a} = -P_a$ and $P_{a+3}$ (Corollary 3.8). |
| **Section 3.3 (part 2)**: Reduced KK/SK fields, tau functions & parametric scaling similarity theorem (`\label{Vhatsk}`–`\label{zvntaus}`, Theorem 3.9 `\label{vnscalparam}`) | `Papers/arxiv_2205_14767/NovikovParametric.lean` | Reduced modified variables $v_\pm(Z)$, compact Painlevé III representations and discrete symmetries of the reduced KK and SK fields $V_a, \hat{V}_a$, tau-function movable-zero/double-pole identities, parametric scaling similarity solutions for all $\alpha \neq 0$ (Theorem 3.9), and local-inverse smooth spacetime solutions. |
| **Section 3.3 (part 3)**: Algebraic Painlevé III scaling similarity solution & asymptotics (`\label{Uzparamvn}`–`\label{Ubetter}`, Example 3.10 `\label{vnsimexa}`) | `Papers/arxiv_2205_14767/NovikovAlgebraic.lean` | Algebraic seed $P_0(Z) = (Z/3)^{1/4}$ ($a = 0, \alpha = 1/2$), shifted partner $P_3$, reduced KK fields $V_0, V_3$ and tau functions $\tau_0, \tau_3$, global smooth coordinate inversion $z : (1/2, \infty) \xrightarrow{\sim} \mathbb{R}$ yielding a global $C^\infty$ spacetime Novikov solution on $\mathbb{R} \times (0, \infty)$, exponential asymptotics as $\eta \to (1/2)^+$, and coordinate reversion with refined $o(z^{-1})$ asymptotics as $z \to +\infty$ (Example 3.10). |
| **Section 3.3 (part 4)**: Separable $\alpha = 0$ Bessel & modified Bessel quadratures (`\label{QODE}`–`\label{Ualzero}`, Theorem 3.11 `\label{alzero}`) | `Papers/arxiv_2205_14767/NovikovSeparable.lean` | Singular $\alpha = 0$ branch $R = \pm\sqrt{Z/3}$, second-order $Q$-ODE, Riccati, linear $Q$-ODE, and Schrödinger reductions, transformation $\eta = 4(Z/3)^{3/4}$ to order-$0$ Bessel ($J_0, Y_0$) and modified Bessel ($I_0, K_0$) equations, projective scale-invariant quadrature for $Q(Z)$, parametric separable solutions (Theorem 3.11), and smooth Bessel and modified Bessel spacetime Novikov solutions. |

## Formalization Notes

See [Formalization Notes](#formalization-notes) (documents an omitted factor of $2$ on the left-hand and middle terms of an unnumbered tau-ratio derivative display equation in Example 2.7, together with a formal counterexample at $Z = 2$ and the repaired identity).

### 1. Omitted Factor of $2$ in the Tau-Function Ratio Derivative in Example 2.7

* **Source location**: `arXiv:2205.14767v1`, Section 2.3, Example 2.7, unnumbered
  display equation between equations (2.74) and (2.75)
  (`cubicpeakonreduction.tex`, lines 1245–1248, line 1246).
* **Statement in `arXiv:2205.14767v1`**: For the algebraic Painlevé III tau functions (2.74),
  $$\sigma_0 = \zeta^{-5/24}\exp\big(-\tfrac{9}{8}\zeta^4\big), \qquad
    \sigma_{-2} = \zeta^{7/24}\exp\big(-\tfrac{9}{8}\zeta^4 - \tfrac{3}{2}\zeta^2\big),$$
  with $\zeta = (Z/2)^{1/3} > 0$, the unnumbered display equation writes
  $$\tilde{v} = \frac{\mathrm{d}}{\mathrm{d}Z}\log\left(\frac{\sigma_0}{\sigma_{-2}}\right)
    = \frac{1}{6}\zeta^{-2}\frac{\mathrm{d}}{\mathrm{d}\zeta}\log\left(\frac{\sigma_0}{\sigma_{-2}}\right)
    = -\frac{1}{6}\zeta^{-3} + \zeta^{-1}.$$
* **Discrepancy**: Equation (2.69) gives the tau-function representation of the
  reduced mKdV field with a factor of $2$:
  $$\tilde{v}(Z) = 2\frac{\mathrm{d}}{\mathrm{d}Z}\log\left(\frac{\sigma_a(Z)}{\sigma_{a-2}(Z)}\right).$$
  In the display equation of Example 2.7, the prefactor of $2$ is omitted from the logarithmic
  derivative expressions on the left-hand side and middle, while the right-hand side
  $\tilde{v} = -\frac{1}{6}\zeta^{-3} + \zeta^{-1}$ retains the factor of $2$ and is used
  consistently in all subsequent calculations in Example 2.7 (including equations (2.75)–(2.76)).
  Indeed, for $\zeta > 0$, $\log(\sigma_0/\sigma_{-2}) = -\frac{1}{2}\log\zeta + \frac{3}{2}\zeta^2$
  and $\frac{\mathrm{d}\zeta}{\mathrm{d}Z} = \frac{1}{6}\zeta^{-2}$, so the unscaled derivative
  equals $-\frac{1}{12}\zeta^{-3} + \frac{1}{2}\zeta^{-1}$ rather than
  $-\frac{1}{6}\zeta^{-3} + \zeta^{-1}$.
* **Counterexample in Lean**: `Papers.arxiv_2205_14767.mchSimAlg_tauRatio_unscaled_deriv_ne_at_two`
  in `Papers/arxiv_2205_14767/MCHSimilarityAlgebraic.lean` evaluates at $\zeta = 1 > 0$, $Z = 2\zeta^3 = 2 > 0$
  (away from the cusp $\zeta = 1/\sqrt{6}$), establishing that
  $$\left.\frac{\mathrm{d}}{\mathrm{d}Z}\log\left(\frac{\sigma_0((Z/2)^{1/3})}{\sigma_{-2}((Z/2)^{1/3})}\right)\right|_{Z = 2}
    = \frac{5}{12} \neq \frac{5}{6} = -\frac{1}{6\cdot 1^3} + \frac{1}{1} = \tilde{v}(1).$$
* **Repaired statement in Lean**: `Papers.arxiv_2205_14767.mchSimAlg_tauRatio_two_mul_deriv_eq`
  and `Papers.arxiv_2205_14767.mchSimAlg_tauRatio_two_mul_deriv_eq_vtilde0` in
  `Papers/arxiv_2205_14767/MCHSimilarityAlgebraic.lean` prove that for every $\zeta > 0$, restoring the
  factor of $2$ from equation (2.69) yields the exact identity
  $$2\left.\frac{\mathrm{d}}{\mathrm{d}Z}\log\left(\frac{\sigma_0((Z/2)^{1/3})}{\sigma_{-2}((Z/2)^{1/3})}\right)\right|_{Z = 2\zeta^3}
    = -\frac{1}{6\zeta^3} + \frac{1}{\zeta} = \tilde{v}(\zeta).$$
