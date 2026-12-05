# Boundary Stabilization and Observation of a Multi-dimensional Unstable Heat Equation

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the dynamic boundary stabilization and observer design theory for multi-dimensional unstable heat equations.

## Formalization Notes

During formalization of Yusen Meng and Hongyinping Feng, *"Boundary Stabilization and Observation of a Multi-dimensional Unstable Heat Equation"* (`unstable_heat.tex`, `arXiv:2203.12847v1`), two discrepancies were identified in intermediate operator formulas inside the proof of Theorem 3.2 (Section 3). Neither discrepancy affects the validity of Theorem 3.2 or any other theorem in the paper.

### 1. Sign of the $(2,1)$ Entry of $\mathcal{A}_{\mathbb{S}}$ in Eq. (3.24)

- **Source location**: `unstable_heat.tex` (`arXiv:2203.12847v1`), Section 3, Eq. (3.24), lines 768–773.
- **Note**: Using $\mathbb{S}(f, g)^{\top} = (f + S g, g)^{\top}$ (Eq. (3.21)) and $\mathbb{S}^{-1}(f, g)^{\top} = (f - S g, g)^{\top}$ (Eq. (3.22)) together with $\mathcal{A}$ from Eq. (3.20) (whose $(2,1)$ block is $-B_v K$), the second coordinate of $\mathbb{S} \mathcal{A} \mathbb{S}^{-1}(f, g)^{\top}$ is
  $$-B_v K(f - S g) + (-B_v K S - \alpha I) g = -B_v K f - \alpha g,$$
  whereas Eq. (3.24) writes $+B_v K$ in the $(2,1)$ entry of $\mathcal{A}_{\mathbb{S}}$.
- **Counterexample and formalization**: `Papers.arxiv_2203_12847.counterexample_decoupled_sign_2_1_24` in `Papers/arxiv_2203_12847/ErrataCounterexamples.lean` evaluates $\mathbb{S}\mathcal{A}\mathbb{S}^{-1}(\phi_0, 0)$ on `multiDimDegenerateSystem` ($\mu = 3$, $N = 2$, $\alpha = 1/2$, $L_2 = I_2$), obtaining second component $-B_v K \phi_0 = -e_0 \neq +e_0$. The repaired conjugation identity with $-B_v K$ is proved in `MixedLaplacianControlSystem.stateFeedback_similarity` (`Papers/arxiv_2203_12847/StateFeedback.lean`) and `repaired_decoupled_sign_2_1_24`.

### 2. Domain and Codomain of $\mathcal{A}$ in Eq. (3.20)

- **Source location**: `unstable_heat.tex` (`arXiv:2203.12847v1`), Section 3, Eq. (3.20), lines 743–748.
- **Note**: Eq. (3.20) writes $D(\mathcal{A}) = D(A) \times L^2(\Gamma_1)$ and top row $(A + \mu) w + B v$. Because $B v = -\tilde{A}\Upsilon v \in H^{-1}_{\Gamma_0}(\Omega) = V'$ rather than $L^2(\Omega)$ for $v \neq 0$, and $S v = -\varphi_v$ satisfies $\partial_\nu \varphi_v|_{\Gamma_1} = v$, the domain satisfying $D(\mathcal{A}_{\mathbb{S}}) = \mathbb{S} D(\mathcal{A}) = D(A) \times L^2(\Gamma_1)$ is the boundary-coupled domain
  $$D(\mathcal{A}) = \mathbb{S}^{-1}(D(A) \times U) = \{(w, v) \in V \times U : w + S v \in D(A)\},$$
  on which $(\tilde{A} + \mu) w + B v = A(w + S v) + \mu(w + S v) + \alpha S v \in H$.
- **Counterexample and formalization**: `Papers.arxiv_2203_12847.domain_mismatch_2_1_22_of_sylvester_not_mem_domain` (`Papers/arxiv_2203_12847/ErrataCounterexamples.lean`) shows that whenever $S v \notin D(A)$, $(-S v, v) \in D(\mathcal{A}) \setminus (D(A) \times U)$ and $(0, v) \in (D(A) \times U) \setminus D(\mathcal{A})$. The coupled domain action is formalized in `MixedLaplacianControlSystem.closedLoopPlantAction` and `MixedLaplacianControlSystem.stateFeedback_similarity` (`Papers/arxiv_2203_12847/StateFeedback.lean`).

## Source & Attribution

- **Title**: *Boundary Stabilization and Observation of a Multi-dimensional Unstable Heat Equation*
- **Author(s)**: Yusen Meng, Hongyinping Feng
- **Copyright**: Copyright © 2022 Yusen Meng, Hongyinping Feng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.12847 (`arXiv:2203.12847v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all compiled definitions, assumptions, lemmas, and theorems in `unstable_heat.tex` (`arXiv:2203.12847v1`, Sections 1–5 and Appendix Lemmas 7.1–7.2), proved under standard Lean axioms:

- **Gelfand-triple boundary control setting (`MixedLaplacianControlSystem`)**: The mixed Dirichlet–Neumann Laplacian $A$ on $H = L^2(\Omega)$ with orthonormal eigenpairs $\{(\phi_k, \lambda_k)\}_{k \ge 0}$ ($0 > \lambda_0 \ge \lambda_1 \ge \cdots \to -\infty$) induces the fractional Hilbert scales $D(A) = \mathbb{H}^1 \hookrightarrow V = \mathbb{H}^{1/2} \hookrightarrow H \hookrightarrow V' = \mathbb{H}^{-1/2}$, self-adjoint extension $\tilde{A} \in \mathcal{L}(V, V')$, Neumann map $\Upsilon \in \mathcal{L}(U, V)$, boundary input $B = -\tilde{A}\Upsilon \in \mathcal{L}(U, V')$, and trace $B^* \in \mathcal{L}(V, U)$ linked by Green's identity $\langle \Upsilon g, z \rangle_V = \langle g, B^* z \rangle_U$ and Cauchy-data unique continuation for eigenfunctions (Feng and Guo, 2015, Theorem 2.4). Elliptic PDE trace/regularity theorems on general $C^2$ domains $\Omega \subset \mathbb{R}^n$ enter through these explicit Gelfand-triple fields rather than being re-derived from PDE trace theory, and are instantiated on an explicit multi-dimensional degenerate-eigenvalue system in `MultiDimBoxWitness.lean`.
- **Finite-dimensional spectral truncation and controllability**: Appendix Lemma 7.1 (boundary Gram matrix invertibility from linear independence), Appendix Lemma 7.2 (block-diagonal controllability via the Popov–Belevitch–Hautus test), Lemma 2.1 (resolvent-boundary inner product identity), and Lemma 2.2 (controllability of $(\Lambda_N, F_N)$, Kleinman Hurwitz feedback gain existence, and exponential stability of $A + \mu I + \sum_{i=0}^{N-1} (P_{\phi_i}\theta) K_i$).
- **Full state feedback via actuator dynamics compensation**: Lemma 3.1 (solution of the Sylvester equation $(\tilde{A} + \mu) S + \alpha S = B$ and $S B_v c = -\sum_{i=0}^{N-1} c_i P_{\phi_i}(-\alpha-\mu)$), upper-triangular shear decoupling $\mathbb{S}\mathcal{A}\mathbb{S}^{-1} = \mathcal{A}_{\mathbb{S}}$, and Theorem 3.2 (exponential stability of the closed-loop $C_0$-semigroup on $H \times U$).
- **Adjoint decoupling and dynamic observer design**: Section 4 adjoint identities for $B_v^*$, $K^*$, and $S^*$, lower-triangular shear decoupling $\mathbb{T}\mathcal{A}^*\mathbb{T}^{-1} = \mathcal{A}^*_{\mathbb{T}}$, Lemma 4.1 (exponential stability of $\mathcal{A}^*$), and Theorem 5.1 (Eqs. (5.7)–(5.8), observer well-posedness and exponential convergence of estimation errors).

## Module Map

| Module | Paper Section | Summary |
|:--- |:--- |:--- |
| `Papers/arxiv_2203_12847.lean` | All | Root export module re-exporting all formalization components. |
| `Papers/arxiv_2203_12847/ControlAlgebra.lean` | Appendix (Lemmas 7.1–7.2), Sections 2–4 | Gram matrix positive definiteness/invertibility, block-diagonal controllability, Hurwitz stabilization of controllable pairs, and shear equivalences. |
| `Papers/arxiv_2203_12847/BlockSemigroups.lean` | Sections 2–5 | Lower and upper $2 \times 2$ block-triangular $C_0$-semigroups via Duhamel's formula, generators, growth bounds, and exponential decay of Cauchy solutions. |
| `Papers/arxiv_2203_12847/BoundaryControlSystem.lean` | Sections 1–2, Appendix (Lemma 7.1) | `MixedLaplacianControlSystem`, Assumption 1.1, Appendix Lemma 7.1, and Lemma 2.1. |
| `Papers/arxiv_2203_12847/SpectralTruncation.lean` | Section 2 (Lemma 2.2) | Unstable spectral truncation $(\Lambda_N, F_N)$, controllability, Kleinman Hurwitz feedback gain $K$, and exponential stability of $A + \mu I + \sum_{i=0}^{N-1} (P_{\phi_i}\theta) K_i$ (Lemma 2.2). |
| `Papers/arxiv_2203_12847/StateFeedback.lean` | Section 3 | Actuator input $B_v$, Sylvester operator $S$ (Lemma 3.1), shear decoupling $\mathbb{S}$, and closed-loop exponential stabilization (Theorem 3.2). |
| `Papers/arxiv_2203_12847/ObserverDesign.lean` | Sections 4–5 | Adjoints $B_v^*, K^*, S^*$, shear decoupling $\mathbb{T}$, exponential stability of $\mathcal{A}^*$ (Lemma 4.1), and observer convergence (Theorem 5.1). |
| `Papers/arxiv_2203_12847/MultiDimBoxWitness.lean` | Sections 1, 3, 5 | Explicit non-degenerate witness on $\ell^2(\mathbb{N}, \mathbb{R})$ with repeated leading eigenvalue $\lambda_0 = \lambda_1 = -5/2$, $\mu = 3$, and $N = 2$. |
| `Papers/arxiv_2203_12847/ErrataCounterexamples.lean` | Section 3 (Eqs. (3.20), (3.24)) | Compiling Lean counterexamples and repaired operator formulas for Section 3 equations. |
