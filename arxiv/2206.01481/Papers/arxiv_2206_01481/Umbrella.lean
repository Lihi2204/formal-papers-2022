module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleh Omel'chenko, "Periodic orbits in the
   Ott-Antonsen manifold", arXiv:2206.01481 (v1), https://arxiv.org/abs/2206.01481, DOI:
   https://doi.org/10.1088/1361-6544/aca94c. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_01481.OttAntonsenModels
public import Papers.arxiv_2206_01481.MoebiusClassification
public import Papers.arxiv_2206_01481.MoebiusInterpolation
public import Papers.arxiv_2206_01481.RiccatiPoincare
public import Papers.arxiv_2206_01481.TravellingChimera
public import Papers.arxiv_2206_01481.StabilityAndSplay

/-!
# Periodic Orbits in the Ott–Antonsen Manifold (`arXiv:2206.01481v1`)

Top-level module re-exporting all six formalization modules for Oleh Omel'chenko's
*Periodic orbits in the Ott-Antonsen manifold* (`arXiv:2206.01481v1`, *Nonlinearity* 36, 845
(2023)):

* `OttAntonsenModels`: Kuramoto phase dynamics, order parameter, externally driven phase
  oscillator and theta-neuron Ott–Antonsen ODEs, general complex Riccati equation, and closed/open
  unit-disc invariance (`Proposition:D`, Remark 3.2).
* `MoebiusClassification`: `GL (Fin 2) ℂ` Möbius transformations on `OnePoint ℂ`, four-way
  trace-squared classification (parabolic, elliptic, hyperbolic, loxodromic), fixed-point and
  multiplier criteria, and disc-contraction classification.
* `MoebiusInterpolation`: three-point Möbius determinant interpolation formulas, proportionality
  and non-degeneracy, quadratic/affine fixed-point formulas, and the three-point mean
  approximation estimate (`Remark:Minus` / Remark 4.1).
* `RiccatiPoincare`: linear $2\times 2$ complex propagator via Dyson series, Poincaré return map
  as a Möbius transformation on `OnePoint ℂ`, existence and uniqueness of periodic unit-disc
  solutions (`Proposition:Sln`, `Remark:Minus`, `Proposition:Sln_`), and applications to driven
  oscillators and theta neurons.
* `TravellingChimera`: nonlocal Ott–Antonsen integro-differential equation, travelling-wave
  ansatz and Riccati reduction, solution operator $\mathcal{U}(w,\zeta)$, self-consistency
  equation (`Eq:SC`), translation/rotation invariance (`Remark:Invariance`), pinning conditions,
  trigonometric coupling, three-mode symmetry reduction, and the reduced algebraic system.
* `StabilityAndSplay`: linearized stability eigenvalue problem around travelling waves,
  conjugation symmetry, rotational Goldstone zero-mode, splay-state dispersion relation
  (`Eq:Splay`), and concrete intended-domain witnesses.
-/

namespace Papers.arxiv_2206_01481

end Papers.arxiv_2206_01481
