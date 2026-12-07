# Near-Field Rainbow: Wideband Beam Training for XL-MIMO

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, beam-split theorems, and near-field rainbow beam training algorithm from `arXiv:2205.03543v1`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Subcarrier wavelength expression in Section II-A (`NF_BT_single.tex`, line 393 vs. lines 353, 378, and 1238–1242)**:
   - **Compiled source**: Section II-A (`NF_BT_single.tex`, line 353) defines the central wavelength as $\lambda_c = c / f_c$, and line 378 defines the subcarrier wavenumber as $k_m = 2\pi f_m / c$. However, line 393 writes $\lambda_m = f_m / c$ in the free-space path gain $\beta_m = \sqrt{G_t F(\vartheta_0)} \frac{\lambda_m}{4\pi r_0}$ (lines 391 and 408). Later, Section IV-B (lines 1238–1242) states that $\|\hat{g}_{m,t}\|^2 = \frac{1}{P_t N_t} \frac{\|y_{m,t}\|^2}{\|\beta_m\|^2} = C \|f_m y_{m,t}\|^2$ for a constant $C$ independent of $f_m$.
   - **Note**: With the literal expression $\lambda_m^{\mathrm{lit}} = f_m / c$ from line 393, $|\beta_m^{\mathrm{lit}}|^2$ is proportional to $f_m^2$ rather than $f_m^{-2}$, so $\frac{\|y_{m,t}\|^2}{P_t N_t |\beta_m^{\mathrm{lit}}|^2}$ scales as $f_m^{-4} \|f_m y_{m,t}\|^2$ and does not admit a frequency-independent proportionality constant $C$ across distinct subcarrier frequencies $f_1 \neq f_2$.
   - **Formalization & verification**: `Papers/arxiv_2205_03543/ChannelModel.lean` and `Papers/arxiv_2205_03543/BeamTraining.lean` use the physical wavelength $\lambda_m = c / f_m$ (`wavelength c fm`), under which `mlGainCompensation_eq` establishes $\|\hat{g}_{m,t}\|^2 = C \|f_m y_{m,t}\|^2$ with $C = \frac{16\pi^2 r_0^2}{P_t N_t G_t F_0 c^2}$. Both the counterexample under $\lambda_m^{\mathrm{lit}} = f_m / c$ (`errata_literal_wavelength_counterexample`) and the amended identity (`errata_physical_wavelength_repair`) are proved in `Papers/arxiv_2205_03543/Errata.lean`.

## Source & Attribution

- **Title**: *Near-Field Rainbow: Wideband Beam Training for XL-MIMO*
- **Author(s)**: Mingyao Cui, Linglong Dai, Zhaocheng Wang, Shidong Zhou, Ning Ge
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2205.03543 (`arXiv:2205.03543v1`); arXiv cs.IT (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

All analytical definitions, lemmas, and algorithmic guarantees in `NF_BT_single.tex` (`arXiv:2205.03543v1`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2205_03543` (empirical Monte Carlo simulation plots in Section V are outside the analytical theorem scope, while the Section V-B achievable-rate identity and benchmark parameter computation $p = 18, \theta' = -36$ are verified):

- **`Papers/arxiv_2205_03543/ChannelModel.lean`** (Section II-A & Appendix A):
  - Symmetric $(2N + 1)$-element uniform linear array (ULA) index set $\{-N, \dots, 0, \dots, N\}$, OFDM subcarrier frequencies $f_m$, wavenumbers $k_m = 2\pi f_m / c$, half-wavelength spacing $d = \lambda_c / 2$, Rayleigh distance $\mathrm{RD} = 2D^2 / \lambda_c$, spherical-wavefront distances $r_0^{(n)} = \sqrt{r_0^2 + n^2 d^2 - 2 r_0 \theta_0 n d}$, distance-ring coordinates $\alpha = (1 - \theta^2)/(2r)$ and inverse recovery $r = (1 - \theta^2)/(2\alpha)$, and Fresnel-approximated array response vectors $\mathbf{b}_m(\theta, \alpha)$.
  - Two-variable near-field array gain function $G(x, y) = \frac{1}{N_t}\left|\sum_{n=-N}^{N} e^{j(ndx - n^2 d^2 y)}\right|$ with normalization $G(0, 0) = 1$, global upper bound $G(x, y) \le 1$, and two-dimensional periodicity $G(x - 2p\pi/d, y - 2q\pi/d^2) = G(x, y)$ (Appendix A).
- **`Papers/arxiv_2205_03543/BeamSplit.lean`** (Section II-B & Section III):
  - Phase-shifter (PS) beamfocusing vector $\mathbf{w}_{\mathrm{PS}} = \mathbf{b}_c^*(\theta_0, \alpha_0)$, array gain formula $|\mathbf{w}_{\mathrm{PS}}^T \mathbf{b}_m(\theta, \alpha)| = G(k_m\theta - k_c\theta_0, k_m\alpha - k_c\alpha_0)$, and **Lemma 1** (`lemma1_ps_beam_split`) proving that the PS beam at frequency $f_m$ attains peak array gain $1$ at $\theta_m = \theta_0 / \eta_m$, $\alpha_m = \alpha_0 / \eta_m$, and $r_m = r_0(\eta_m - \theta_0^2 / \eta_m)/(1 - \theta_0^2)$.
  - Time-delay (TD) beamfocusing vector $\mathbf{w}_m(\theta', \alpha')$, array gain $G(k_m(\theta - \theta'), k_m(\alpha - \alpha'))$, elimination of beam split when $(\theta', \alpha') = (\theta_0, \alpha_0)$, far-field Dirichlet kernel closed form $G(x, 0) = \left|\frac{\sin(\frac{N_t}{2}dx)}{N_t\sin(\frac{1}{2}dx)}\right|$, and **Lemma 2** (`lemma2_nearField_controllable_beam_split`) proving controllable near-field beam split $\theta_m = \theta' + 2p/\eta_m$, $\alpha_m = \alpha' + 2q/(d\eta_m)$ with $(p, q) \neq (0, 0)$ whenever $\theta' \notin [-1, 1]$ or $\alpha' < 0$.
- **`Papers/arxiv_2205_03543/BeamTraining.lean`** (Section IV & Section V-B):
  - Exhaustive near-field codebook $(\theta_u, \alpha_s)$ with overhead $T_1 = U S$, and **Algorithm 1** (`rainbowOrder`, `rainbowDelayAngle`) choosing $p = \lceil \max\{f_L(\theta_{\max} - \theta_c), f_H(\theta_c - \theta_{\min})\}/B \rceil$ and $\theta' = \theta_c - 2p$.
  - Proofs that $p \ge 1$ and $\theta' < -1$ (`rainbowOrder_pos`, `rainbowDelayAngle_lt_neg_one`), $\theta(f_c) = \theta_c$ (`rainbowBeamAngle_at_center`), $f \mapsto \theta(f)$ is strictly decreasing on $(0, \infty)$ (`rainbowBeamAngle_strictAntiOn`), the signal band $[f_L, f_H]$ covers $[\theta_{\min}, \theta_{\max}]$ (`rainbow_band_bounds_iff`, `rainbow_covers_angular_range`), all subcarriers satisfy $f_m \in (f_L, f_H)$ (`subcarrierFreq_mem_Ioo`), ML path-loss compensation $\|\hat{g}_{m,t}\|^2 = C \|f_m y_{m,t}\|^2$ (`mlGainCompensation_eq`), pilot overhead comparison $T_2 = S \le T_1 = U S$ (`rainbowOverhead_le_exhaustive`, `rainbowOverhead_lt_exhaustive`), the wideband average rate identity (`averageAchievableRate_eq`), and the Section V-B benchmark values $p = 18, \theta' = -36$ (`benchmark_rainbowOrder_eq`).
- **`Papers/arxiv_2205_03543/Errata.lean`**:
  - Formal counterexample and repair for the subcarrier wavelength expression in `NF_BT_single.tex` (line 393); see `## Formalization Notes`.
