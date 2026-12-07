# Mesh Neural Networks for SE(3)-Equivariant Hemodynamics Estimation on the Artery Wall

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Local Gauge Transformation Direction in `appendix/proof.tex:10`

- **Location**: `appendix/proof.tex`, lines 10 and 16 (Proposition 2 and Proof in Appendix A,
  `arXiv:2212.05023v2`).
- **Compiled source text**:
  Line 10, Sentence 1 states: *"For vertex $p \in \mathcal{V}$, let $w_{\mathcal{M}, p} \in
  \mathrm{SO}(3)$ be the rotation that maps the z-axis of (the ambient space) $\mathbb{R}^3$ to
  the normal vector of vertex $p$ and maps the x and y axes of $\mathbb{R}^3$ to the x and y
  axes on the tangent plane of vertex $p$, expressed in the choice of gauge."*
  Line 10, Sentence 2 then calls this *"a basis transformation that maps from the global basis
  to a local basis at point $p$,"* defines $\tilde{F}_{\mathcal{M}} =
  \rho^{\mathrm{out}}(w_{\mathcal{M}})^{-1} \circ F_{\mathcal{M}} \circ
  \rho^{\mathrm{in}}(w_{\mathcal{M}})$, and Line 16 uses $w_{g\mathcal{M}, p} =
  w_{\mathcal{M}, p} r^{-1}$.
- **Note**:
  A rotation $w_{\mathcal{M}, p} \in \mathrm{SO}(3)$ satisfying Sentence 1 ($w_{\mathcal{M}, p}
  e_3 = n_p$) is the **local-to-global** frame map rather than the global-to-local coordinate
  change. Under rigid rotation $r \in \mathrm{SO}(3)$, transforming the local tangent axes and
  vertex normal $n_{g\mathcal{M}, p} = r n_{\mathcal{M}, p}$ gives $w_{g\mathcal{M}, p} = r
  w_{\mathcal{M}, p}$, not $w_{\mathcal{M}, p} r^{-1}$. Conversely, the formula
  $w_{g\mathcal{M}, p} = w_{\mathcal{M}, p} r^{-1}$ in Line 16 holds for the **global-to-local**
  inverse mapping $w_{\mathcal{M}, p} n_p = e_3$ (matching Sentence 2), since
  $(w_{\mathcal{M}, p} r^{-1})(r n_p) = w_{\mathcal{M}, p}(n_p) = e_3$.

  If one enforces the literal Sentence-1 condition $w_{\mathcal{M}, p} e_3 = n_p$ together with
  the rotated local-to-global gauge $w_{g\mathcal{M}, p} = r w_{\mathcal{M}, p}$ in the paper's
  wrapping formula $\tilde{F}_{\mathcal{M}} = \rho^{\mathrm{out}}(w_{\mathcal{M}})^{-1} \circ
  F_{\mathcal{M}} \circ \rho^{\mathrm{in}}(w_{\mathcal{M}})$, then $\tilde{F}_{\mathcal{M}}$
  need not be $\mathrm{SE}(3)$-equivariant even when $F_{\mathcal{M}}$ is pose-independent and
  $\mathrm{SO}(2)$-equivariant.
- **Formal counterexample**:
  `Papers.arxiv_2212_05023.erratum_reversed_gauge_not_equivariant` in
  `Papers/arxiv_2212_05023/Equivariance.lean` constructs an explicit single-vertex mesh `M`
  with unit normal `e₁ = (1, 0, 0)`, an $\mathrm{SO}(2)$-equivariant pointwise scaling operator
  `D(v) = (v₀, v₁, 2v₂)` realized as a `MeshNet`, the local-to-global rotation
  `w₀(e₃) = e₁`, the `90°` z-axis rotation `r₀`, the rotated Sentence-1 gauge `w'_rev = r₀ w₀`,
  and input vector `f = e₁`, showing that the wrapped outputs differ in coordinate `1` (`2 ≠ 1`).
- **Resolution in this formalization**:
  Following Sentence 2 and Line 16 of `appendix/proof.tex`, `MeshGauge.map_normal` defines
  `w.toLocal p` as the global-to-local transformation satisfying `so3Act (w.toLocal p)
  (M.normal p) = e3` and `rotateGauge g w` as `w.toLocal p * (se3RotHom g)⁻¹`. Under this
  convention, `proposition_se3_equivariance_rotatedGauge`, `remark_gauge_independence`,
  `meshNet_se3_equivariance_arbitraryGauge`, and `corollary_gemGCN_se3_equivariant` hold as
  stated.

## Source & Attribution

- **Title**: *Mesh Neural Networks for SE(3)-Equivariant Hemodynamics Estimation on the Artery Wall*
- **Author(s)**: Julian Suk, Pim de Haan, Phillip Lippe, Christoph Brune, Jelmer M. Wolterink
- **Copyright**: Copyright © 2022 Julian Suk, Pim de Haan, Phillip Lippe, Christoph Brune, Jelmer M. Wolterink (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.05023 (`arXiv:2212.05023v2`); DOI: https://doi.org/10.1016/j.compbiomed.2024.108328; arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This formalization covers all compiled mathematical definitions, constructions, propositions,
remarks, corollaries, quantitative evaluation metrics, and proofs from `arXiv:2212.05023v2`
(`content/datasets.tex`, `content/method.tex`, and `appendix/proof.tex`) strictly inside
`namespace Papers.arxiv_2212_05023` and purely under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no external axiomatized theorems or open-conjecture
hypotheses.

**Out-of-scope empirical procedures**: The paper's synthetic coronary artery shape-generation
heuristics (NURBS centerlines, SimVascular lofting, atlas-angle sampling in
`content/datasets.tex` and `appendix/bifurcating.tex`), numerical Navier–Stokes finite-element
CFD runs, stochastic Adam training schedules, and empirical benchmark accuracy tables/plots
(`content/experiments.tex`, `tables/*.tex`, `plots/*.tex`) are experimental data-generation
and simulation workflows rather than deductive mathematical statements and are not formalized
as theorems; only their underlying mathematical objects and invariance properties (incompressible
Navier–Stokes formulation, wall shear stress equivariance, and evaluation metrics) are formalized.

**Source convention note**: `appendix/proof.tex:10` contains an orientation wording discrepancy
between Sentence 1 (defining `w_{M,p}` as mapping `e₃ ↦ n_p`) and Sentence 2 / Line 16
(using `w_{M,p}` as the global-to-local map `n_p ↦ e₃` with `w_{gM,p} = w_{M,p} r⁻¹`).
All proofs follow the global-to-local convention, while
`Papers.arxiv_2212_05023.erratum_reversed_gauge_not_equivariant` gives an explicit compiling
counterexample to the literal Sentence-1 direction; see `## Formalization Notes`.

## Module Map

| Module | Contents | Source sections |
|:--- |:--- |:--- |
| [GroupsAndFeatures.lean](Papers/arxiv_2212_05023/GroupsAndFeatures.lean) | `SO(2)`, `SO(3)`, `SE(3)`, representations, WSS equivariance, Navier–Stokes (`IsIncompressibleNavierStokes`, Poiseuille witness) | `content/datasets.tex`, `content/method.tex`, `appendix/proof.tex` |
| [MeshAndGauges.lean](Papers/arxiv_2212_05023/MeshAndGauges.lean) | `SurfaceMesh3D`, `ballNbr`, `latentGraph`, `MeshGauge`, `MeshTransport`, `NonAntipodalConnected`, `normalRotTransport` | `content/method.tex`, `appendix/proof.tex` |
| [ConvAndBaselines.lean](Papers/arxiv_2212_05023/ConvAndBaselines.lean) | `convMsg`, Definition 1 (`IsIsotropicOn`/`IsAnisotropicOn`), `IsoGCN`, `AttGCN`, `PointNet++`, `GEMKernel`, `gemConvMsg` | `content/method.tex` (`sec:method`, `subsec:baselines`) |
| [PoolingAndNet.lean](Papers/arxiv_2212_05023/PoolingAndNet.lean) | `normReLU`, `scalarBatchNorm`, `ClusterPartition`, `nearestCoarsePartition`, `poolSignal`, `unpoolSignal`, `MeshNet`, gauge equivariance & rotated-gauge `SE(3)` invariance | `content/method.tex` (`sec:architecture`, `subsec:pooling`), `appendix/proof.tex` |
| [Equivariance.lean](Papers/arxiv_2212_05023/Equivariance.lean) | Outer-product features `featMatSum`/`featMatAvg`, 27D-to-21D compression, intrinsic `surfaceGeodesicDist`, `proposition_se3_equivariance_rotatedGauge`, `remark_gauge_independence`, `corollary_gemGCN_se3_equivariant`, metrics (`nmae`, `approxError`, `maxError`, `meanError`), `tetraMesh` & `cylinderMesh` witnesses, formalization note counterexample | `content/method.tex` (`subsec:features`, `subsec:output`, `prop:equivariance`, Quantitative evaluation), `appendix/proof.tex` |

## Key Formalized Results

- **Incompressible Navier–Stokes & wall shear stress equivariance**: `IsIncompressibleNavierStokes`
  imposes the no-slip condition strictly on the rigid arterial wall `Γ_wall ⊆ frontier Ω`
  (leaving inflow/outflow segments free, witnessed by nontrivial 3D Poiseuille pipe flow in
  `poiseuille_isIncompressibleNavierStokes`), while `wallShearStress_orthogonal` and
  `wallShearStress_se3_equivariant` prove that `τ(x) = μ (J_u(x) n(x))|_{⊥ n(x)}` is
  tangential and transforms `SE(3)`-equivariantly under rigid motions (`GroupsAndFeatures.lean`).
- **Chain-connected Householder parallel transport**: `normalRotTransport` constructs concrete
  `MeshTransport V NonAntipodalConnected` via Householder reflection chains, accommodating
  cylindrical meshes with diametrically opposite vertex normals (`MeshAndGauges.lean`).
- **Anisotropy & baseline characterizations**: `not_convLayerIsAnisotropic_iso`,
  `attConvMsg_anisotropic_of_diff`, `pointNetPPMessage_translation`, and
  `pointNetPP_not_rotation_invariant` establish the isotropic/anisotropic separation and
  translation invariance vs. non-rotation invariance of the baseline architectures
  (`ConvAndBaselines.lean`).
- **Multi-scale GEM-GCN equivariance**: `MeshNet.eval_gaugeAction` and `MeshNet.eval_se3`
  establish arbitrary vertex-wise `SO(2)` gauge equivariance and rotated-gauge `SE(3)`
  invariance for inductive networks combining GEM convolutions, `normReLU`, residual blocks,
  copy-and-concatenate channels, and 1-NN cluster pooling/unpooling (`PoolingAndNet.lean`).
- **End-to-end `SE(3)` equivariance & gauge independence**:
  `proposition_se3_equivariance_rotatedGauge`, `remark_gauge_independence`,
  `meshNet_se3_equivariance_arbitraryGauge`, `corollary_gemGCN_se3_equivariant`,
  `corollary_gemGCN_avg_se3_equivariant`, and `corollary_gemGCN_extended_se3_equivariant`
  (using intrinsic polyhedral geodesic distance `surfaceGeodesicDist` proved `SE(3)`-invariant
  in `surfaceGeodesicDist_se3`) prove Proposition 2, Remark 1, and Corollary 1 of
  `appendix/proof.tex` and Proposition 1 (`prop:equivariance`) for arbitrary independent mesh
  gauges (`Equivariance.lean`).
- **Metric invariance & non-vacuity**: `approxError_se3`, `meanError_se3`, `maxError_se3`, and
  `nmae_se3` prove `SE(3)` invariance of all evaluation metrics; `tetraMesh_equivariance_witness`
  verifies all multi-scale U-Net equivariance hypotheses jointly on a regular tetrahedron mesh,
  and `cylinderMesh_extended_equivariance_witness` verifies extended-feature equivariance on a
  symmetric cylindrical mesh with antipodal normals (`Equivariance.lean`).
