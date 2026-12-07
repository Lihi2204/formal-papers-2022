# Galilean and Carrollian Hodge Star Operators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marián Fecko, *Galilean and Carrollian Hodge star operators*, `arXiv:2206.09788v1` (*Reports on Mathematical Physics*, Vol. 93, No. 1 (2024), 1–19).

## Formalization Notes

### 1. Sign in Appendix A.3, Eq. (140) (`arXiv:2206.09788v1`, `main.tex:1662–1664`)

- **Source location**: `arXiv:2206.09788v1`, Appendix A.3 (*Explicit formulas for $1+3$*), Eq. (140) (`main.tex:1662–1664`).
- **Note**: In the `(1 + 3)`-dimensional Galilei Hodge star table, Eq. (140) prints
  $$*(f\,dt \wedge dV) = -f,$$
  whereas the paper's general rank-1 formula Eq. (21) / Eq. (108) (Section 3.1, `main.tex:413–414`, and Appendix A.2.2, `main.tex:1427–1431, 1472–1473`) defines the top-degree Galilei Hodge star by $*(e^0 \wedge \hat{\omega}) = +1$ irrespective of any scaling parameter (so that $*_G *_G = +\mathrm{id}$ on $0$- and $4$-forms, Section 3.2 footnote 2, `main.tex:446–451`), which gives
  $$*(f\,dt \wedge dV) = +f.$$
  (The minus sign in Eq. (140) mirrors the Minkowski and Carrollian top-degree formulas Eq. (135) at `main.tex:1642–1644` and Eq. (145) at `main.tex:1683–1685`, where $*(f\,dt \wedge dV) = -f$ holds.)
- **Counterexample**: [`galileanHodgeStar_deg4_source_sign_counterexample`](Papers/arxiv_2206_09788/Electrodynamics.lean) instantiates `flatGalilean4` on $\mathbb{R}^{1,3}$ with $f = 1$ and $\alpha = dt \wedge dV = \omega$ at $x = 0$, proving $(*_G \omega)_0 \neq -1$.
- **Formalized statement**: [`galileanHodgeStar_deg4`](Papers/arxiv_2206_09788/ElectrodynamicsTables.lean) proves the sharp result $(*_G(f\,dt \wedge dV))_x = +f$ for every $(1 + 3)$-dimensional oriented Galilean manifold $(M, \xi, h, o)$ and adapted coframe.

### 2. Orientation Preservation in Pullback Naturality (Section 3.3, Eq. (30) and Eq. (36)–(41), `main.tex:516–595`)

- **Source location**: `arXiv:2206.09788v1`, Section 3.3 (*Behaviour with respect to pull-back*), Eq. (30) (`main.tex:522–527`) and Eq. (36)–(41) (`main.tex:563–595`).
- **Note**: In Section 3.3, the source states pullback compatibility $f^*\omega_{h,\xi} = \omega_{f^*h,f^*\xi}$ (Eq. (36)) and naturality $f^* \circ *_{h,\xi} = *_{f^*h,f^*\xi} \circ f^*$ (Eq. (37), Eq. (41)) for a diffeomorphism $f : M \to M$, implicitly assuming $f$ preserves orientation (otherwise $f^*\omega$ and $f^* \circ *$ flip sign under orientation-reversing diffeomorphisms such as spatial reflections).
- **Formalized statements**: [`GalileanManifold.mpullback_hodgeStar`](Papers/arxiv_2206_09788/SymmetryInvariance.lean), [`CarrollianManifold.mpullback_hodgeStar`](Papers/arxiv_2206_09788/SymmetryInvariance.lean), and the structure pullback theorems in [`PullbackInvariance.lean`](Papers/arxiv_2206_09788/PullbackInvariance.lean) state the orientation-preservation hypothesis explicitly via `IsOrPresBetween` / `IsOrPres` (and `IsGalileanStructurePreserving` bundles `IsOrPres`), while [`SmoothForm.mpullback_hodgeRaise`](Papers/arxiv_2206_09788/PullbackInvariance.lean) and [`SmoothForm.mpullback_hodgeLower`](Papers/arxiv_2206_09788/PullbackInvariance.lean) prove general naturality without orientation assumptions when the volume form or top-degree polyvector itself is pulled back.

### 3. Nonemptiness and Hausdorff Hypotheses for Global Kernel Witnesses (Section 3.2, Eq. (26)–(27), `main.tex:468–483`)

- **Source location**: `arXiv:2206.09788v1`, Section 3.2 (*Basic properties*), `main.tex:468–483`.
- **Note**: In proving that $*_G$ and $*_C$ fail to be injective on global smooth $p$-forms for intermediate degrees $0 < p < 1 + n$, nonemptiness of $M$ is necessary (on the empty manifold every $p$-form is zero and every linear map is injective) and Hausdorffness (`T2Space M`) is the standard differential-geometric standing assumption ensuring the existence of global smooth bump functions supported in coordinate charts.
- **Formalized statements**: [`GalileanManifold.exists_ne_zero_hodgeStar_eq_zero`](Papers/arxiv_2206_09788/NilpotencyAndKernels.lean), [`GalileanManifold.not_injective_hodgeStar`](Papers/arxiv_2206_09788/NilpotencyAndKernels.lean), [`CarrollianManifold.exists_ne_zero_hodgeStar_eq_zero`](Papers/arxiv_2206_09788/NilpotencyAndKernels.lean), and [`CarrollianManifold.not_injective_hodgeStar`](Papers/arxiv_2206_09788/NilpotencyAndKernels.lean) record `[Nonempty M] [T2Space M]` explicitly (while degree-1 Galilean non-injectivity [`GalileanManifold.not_injective_hodgeStar_one`](Papers/arxiv_2206_09788/NilpotencyAndKernels.lean) uses only `[Nonempty M]` and `1 ≤ n`).

## Source & Attribution

- **Title**: *Galilean and Carrollian Hodge star operators*
- **Author(s)**: Marián Fecko
- **Copyright**: Copyright © 2022 Marián Fecko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.09788 (`arXiv:2206.09788v1`); DOI: https://doi.org/10.1016/S0034-4877(24)00007-7; Reports on Mathematical Physics, Vol. 93, No. 1 (2024), 1–19
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, constructions, explicit `(1 + n)`-decomposed formulas, nilpotency and kernel properties, pullback naturality and invariance theorems, explicit `(1 + 3)`-dimensional tables, and Galilean/Carrollian Maxwell equation derivations of `arXiv:2206.09788v1` (including the sharp `+f` top-degree Galilean formula repairing a typographical `-f` sign in Appendix A.3, Eq. (140), and explicit orientation-preservation and nonempty-Hausdorff hypotheses; see `## Formalization Notes`). All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

## Module Overview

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
