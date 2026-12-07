# Antenna Combiner for Periodic Broadcast V2V Communication Under Relaxed Worst-Case Propagation (`arXiv:2208.00851v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

See `## Formalization Notes`. (None.)

## Source & Attribution

- **Title**: *Antenna Combiner for Periodic Broadcast V2V Communication Under Relaxed Worst-Case Propagation*
- **Author(s)**: Chouaib Bencheikh Lehocine, Erik G. Ström, Fredrik Brännström
- **Copyright**: Copyright © 2022 Chouaib Bencheikh Lehocine, Erik G. Ström, Fredrik Brännström (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.00851 (`arXiv:2208.00851v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All analytical results in Sections II–VI and Appendices A–B of `arXiv:2208.00851v1`, together with the highway propagation geometry of Section III and physical-parameter scenarios of Section VII, are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) strictly inside `namespace Papers.arxiv_2208_00851`. Empirical Smarteq patch-antenna lookup data plotted numerically in Section VII are replaced by an explicit $2\pi$-periodic analytical non-isotropic far-field witness (`sampleAntenna`) in `Examples.lean`.

## Module Map

| Source Section / Appendix | Content | Lean Module |
|---|---|---|
| Section II (`eq:SNRk`, `eq:S:GplusJ`, `eq:J`, `eq:optim`, `eq:optimality:condition`) | Multi-antenna packet SNR, orthogonal phase cancellation, and minimax theorem for $L \le K$ | [`Papers/arxiv_2208_00851/MultiAntenna.lean`](Papers/arxiv_2208_00851/MultiAntenna.lean) |
| Sections II, IV & Appendix A (`def:Xstar`, `def:Astar`, `lem:appen:f1`, `lem:appen:f2`) | Phase sets $\mathcal{X}, \mathcal{X}^\star, \mathcal{A}^\star$, Dirichlet quotient $f_1$, derivative $f_2$, periodicity & $\pi/2$-symmetry | [`Papers/arxiv_2208_00851/PhaseSets.lean`](Papers/arxiv_2208_00851/PhaseSets.lean) |
| Appendix B (`eq:appen:J`, `eq:appen:L`, Claims 1–5, `eq:appen:L:Bounds`) | Unified affine trigonometric sum and loss analysis via rational monotonicity, endpoint limits, and lower-bound attainment | [`Papers/arxiv_2208_00851/AffineLoss.lean`](Papers/arxiv_2208_00851/AffineLoss.lean) |
| Sections III–IV (`eq:omega:full`, `eq:a:omega:taylor`, `lemma:loss`, lobe monotonicity, moderate-loss bound, `eq:design:rule`, `eq:alpha:star`) | LOS channel phase shift $\Omega(t)$, isotropic loss $L_\Omega$, lobe-by-lobe monotonicity, moderate-loss asymptotics, safe-radius design rule | [`Papers/arxiv_2208_00851/ChannelPhase.lean`](Papers/arxiv_2208_00851/ChannelPhase.lean) |
| Section V (`eq:PL:generic:w:sahdowing`, `eq:Euler:PL`, `eq:apl`, `lemma:PL`, `eq:rulePL:ruleOmega`, midpoint ratio, Section V-D combined $\Omega$ + PL) | Power-law pathloss with Gaussian shadowing MGF, pathloss loss $L_{\mathrm{PL}}$, combined $\Omega$ + PL sum-SNR identity, and robustness $L_\Omega \le L_{\mathrm{PL}}$ | [`Papers/arxiv_2208_00851/Pathloss.lean`](Papers/arxiv_2208_00851/Pathloss.lean) |
| Section VI (`eq:Sphi`, `eq:Sphi:inf`, `eq:phi:min`, `eq:phi:var:gain`, `eq:J:phi:app`) | Non-isotropic antenna sum-SNR under AOA variation, periodic gain lower bound, affine cross-term negativity, and design-rule optimality | [`Papers/arxiv_2208_00851/AOAVariation.lean`](Papers/arxiv_2208_00851/AOAVariation.lean) |
| Sections II–VII (concrete scenarios) | Joint intended-domain witnesses (WINNER+B1, Gaussian shadowing, $K = 10$ even, $K = 5$ odd, highway LOS, $2\pi$-periodic antennas) | [`Papers/arxiv_2208_00851/Examples.lean`](Papers/arxiv_2208_00851/Examples.lean) |
