# Galilean and Carrollian Hodge Star Operators

Lean 4 formalization of Marián Fecko, *Galilean and Carrollian Hodge star operators*, `arXiv:2206.09788v1` (*Reports on Mathematical Physics*, Vol. 93, No. 1 (2024), 1–19).

## Formalization Notes

### 1. Sign in Appendix A.3, Eq. `\eqref{*GalOmega4}` (`arXiv:2206.09788v1`, `main.tex:1663–1664`)

- **Source location**: `arXiv:2206.09788v1`, Appendix A.3 (*Explicit formulas for $1+3$*), `\eqref{*GalOmega4}` (`main.tex:1663–1664`).
- **Note**: In the `(1 + 3)`-dimensional Galilei Hodge star table, `\eqref{*GalOmega4}` prints
  $$*(f\,dt \wedge dV) = -f,$$
  whereas the paper's general rank-1 formula `\eqref{*Galkabp=n+1}` / `\eqref{*Galkabp=n+1_2}` (Section 3.1 and Appendix A.2.2) defines the top-degree Galilei Hodge star by $*(e^0 \wedge \hat{\omega}) = +1$ (so that $*_G *_G = +\mathrm{id}$ on $0$- and $4$-forms, as noted in Section 3.2), which gives
  $$*(f\,dt \wedge dV) = +f.$$
  (The minus sign in `\eqref{*GalOmega4}` mirrors the Minkowski and Carrollian top-degree formulas `\eqref{*MinkOmega4}` and `\eqref{*CarOmega4}`, where $*(f\,dt \wedge dV) = -f$ does hold.)
- **Counterexample**: [`galileanHodgeStar_deg4_source_sign_counterexample`](Papers/arxiv_2206_09788/Electrodynamics.lean) instantiates `flatGalilean4` on $\mathbb{R}^{1,3}$ with $f = 1$ and $\alpha = dt \wedge dV = \omega$ at $x = 0$, proving $(*_G \omega)_0 \neq -1$.
- **Formalized statement**: [`galileanHodgeStar_deg4`](Papers/arxiv_2206_09788/ElectrodynamicsTables.lean) proves the sharp result $(*_G(f\,dt \wedge dV))_x = +f$ for every $(1 + 3)$-dimensional Galilean manifold $(M, \xi, h, o)$ and adapted coframe.

## Source & Attribution

- **Title**: *Galilean and Carrollian Hodge star operators*
- **Author(s)**: Marián Fecko
- **Copyright**: Copyright © 2022 Marián Fecko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.09788 (`arXiv:2206.09788v1`); DOI: https://doi.org/10.1016/S0034-4877(24)00007-7; Reports on Mathematical Physics, Vol. 93, No. 1 (2024), 1–19
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, constructions, explicit `(1 + n)`-decomposed formulas, nilpotency and kernel properties, pullback naturality and invariance theorems, explicit `(1 + 3)`-dimensional tables, and Galilean/Carrollian Maxwell equation derivations of `arXiv:2206.09788v1` (including the sharp `+f` top-degree Galilean formula repairing a typographical `-f` sign in Appendix A.3, `\eqref{*GalOmega4}`; see `## Formalization Notes`). All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

## Module Overview

- [`Papers/arxiv_2206_09788.lean`](Papers/arxiv_2206_09788/): public umbrella module re-exporting all seventeen component modules.
- [`Manifolds.lean`](Papers/arxiv_2206_09788/Manifolds.lean) (Appendix A.1): oriented `(1 + n)`-dimensional Galilean manifolds `(M, ξ, h, o)`, right-handed adapted frames `(e₀, e₁, …, eₙ)`, homogeneous Galilei and Carroll transformation groups (`det A = 1`), frame-invariant global volume form `ω`, and derived rank-1 tensor `k = ξ ⊗ ξ`, recalling canonical infrastructure from `PaperLib.Geometry.Manifold.{FrameVolume,GalileanStructure,CarrollianStructure}`.
- [`CarrollianManifolds.lean`](Papers/arxiv_2206_09788/CarrollianManifolds.lean) (Appendix A.1): oriented `(1 + n)`-dimensional Carrollian manifolds `(M, ξ̃, h̃, o)`, right-handed adapted frames, frame-invariant global volume form `ω` and top-degree polyvector `ω̃`, and derived rank-1 tensor `k̃ = ξ̃ ⊗ ξ̃`.
- [`HodgeConstructions.lean`](Papers/arxiv_2206_09788/HodgeConstructions.lean) (Section 2, Appendix A.2): frame-independent pointwise Hodge index-raising (`*_{H, Ω}`) and index-lowering (`*_{h̃, Ω̃}`) operators on finite-dimensional real vector spaces, plus pointwise Minkowski cometric and Hodge star.
- [`HodgeLift.lean`](Papers/arxiv_2206_09788/HodgeLift.lean) (Section 2, Appendix A.2): smooth manifold lifts `SmoothForm.hodgeRaise` and `SmoothForm.hodgeLower` of the pointwise Hodge raising and lowering operators.
- [`HodgeStars.lean`](Papers/arxiv_2206_09788/HodgeStars.lean) (Section 2, Appendix A.2): the four canonical Galilean and Carrollian Hodge star operators (`hodgeStarHParam`, `hodgeStarH`, `hodgeStarKParam`, `hodgeStarK`, and the composite canonical operators `GalileanManifold.hodgeStar` and `CarrollianManifold.hodgeStar`).
- [`DecompositionProperties.lean`](Papers/arxiv_2206_09788/DecompositionProperties.lean) (Section 3.1): Levi-Civita sign identities (`leviCivitaSign`), unique `(1 + n)`-decomposition `α = e⁰ ∧ ŝ + r̂` (`spatial_decomposition`, `spatial_decomposition_unique`), spatial Euclidean Hodge star `spatialHodgeStarAt` (`*̂`), and main involution `spatialMainInvolution` (`η̂`).
- [`HodgeProperties.lean`](Papers/arxiv_2206_09788/HodgeProperties.lean) (Section 3.1): spatial Hodge star basis action (`spatialHodgeStarAt_spatialBasisWedge`) and Euclidean involution `*̂ *̂ = (-1)^{p q}` (`spatialHodgeStarAt_spatialHodgeStarAt`).
- [`GalileanHodgeFormulae.lean`](Papers/arxiv_2206_09788/GalileanHodgeFormulae.lean) (Section 3.1, Appendix A.2): diagonal mixed-tensor reductions and explicit `(1 + n)`-decomposed formulas for the `h`-based and composite Galilean Hodge star operators (`*_G(e⁰ ∧ ŝ + r̂) = e⁰ ∧ *̂ r̂` for `p < n + 1`, `*_G(e⁰ ∧ ω̂) = 1` for `p = n + 1`).
- [`FourHodgeFormulae.lean`](Papers/arxiv_2206_09788/FourHodgeFormulae.lean) (Section 3.1, Appendix A.2): explicit `(1 + n)`-decomposed formulas for the `h̃`-based Carrollian Hodge star (`*_C(e⁰ ∧ ŝ + r̂) = *̂ η̂ ŝ` for `p > 0`) and the Minkowski/Lorentzian involution `* * = (-1)^{n + p (n + 1 - p)} id`.
- [`RankOneHodgeFormulae.lean`](Papers/arxiv_2206_09788/RankOneHodgeFormulae.lean) (Section 3.1, Appendix A.2): explicit `(1 + n)`-decomposed formulas for the rank-1 `k`-based Galilean and `k̃`-based Carrollian Hodge star operators (`*_G(e⁰ ∧ ω̂) = 1`, `*_C(1) = e⁰ ∧ ω̂`, and coincidence/vanishing regimes).
- [`NilpotencyAndKernels.lean`](Papers/arxiv_2206_09788/NilpotencyAndKernels.lean) (Section 3.2): nilpotency `** = 0` for `0 < p < n + 1` (`hodgeStar_comp_hodgeStar_eq_zero`), extremal degree squares (`**_G = id`, `**_C = (-1)^n • id`), non-injectivity and global non-zero witnesses for all `0 < p < n + 1`, and kernel characterizations.
- [`PullbackInvariance.lean`](Papers/arxiv_2206_09788/PullbackInvariance.lean) (Section 3.3): pointwise naturality of Hodge raising and lowering operators, smooth pullback naturality, and pullback of Galilean and Carrollian manifold structures along orientation-preserving diffeomorphisms (recalling `PaperLib.Geometry.Manifold.{GalileanPullback,CarrollianPullback}`).
- [`SymmetryInvariance.lean`](Papers/arxiv_2206_09788/SymmetryInvariance.lean) (Section 3.3): pullback naturality `f* ∘ *_{h,ξ} = *_{f*h,f*ξ} ∘ f*`, commutation `f* ∘ * = * ∘ f*` for structure-preserving diffeomorphisms, local frame invariance under `galileiGroup` and `carrollGroup`, and closedness invariance `d(*F) = 0`.
- [`FlatSpacetimeInvariance.lean`](Papers/arxiv_2206_09788/FlatSpacetimeInvariance.lean) (Section 3.3): concrete flat `(1 + n)`-dimensional Minkowski, Galilei, and Carroll spacetimes and invariance under translations, spatial rotations `SO(n)`, and Lorentz/Galilei/Carroll boosts.
- [`Forms3Plus1.lean`](Papers/arxiv_2206_09788/Forms3Plus1.lean) (Appendix A.3): explicit `(1 + 3)`-dimensional basis forms `a · dr`, `a · dS`, `dV` and 3D Euclidean Hodge star identities.
- [`ElectrodynamicsTables.lean`](Papers/arxiv_2206_09788/ElectrodynamicsTables.lean) (Section 4, Appendix A.3): complete degree-by-degree Minkowski, Galilei, and Carroll Hodge star tables in `(1 + 3)` dimensions.
- [`Electrodynamics.lean`](Papers/arxiv_2206_09788/Electrodynamics.lean) (Section 4, Appendix A.3): electromagnetic `2`-form Hodge star actions, exact equivalences between `dF = 0, d*F = 0` and the 3D vector-calculus Maxwell equations for `(E, B)`, boost field transformations, and smooth separating solution witnesses.
