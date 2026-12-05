# Control Barrier Functions-based Semi-Definite Programs (CBF-SDPs) (`arXiv:2208.12252`)

## Formalization Notes

The entry below records a verified mathematical discrepancy in the compiled text of `main.tex` (`arXiv:2208.12252`, `v1`, 25 August 2022) encountered during formalization, along with a compiling Lean counterexample satisfying all standing assumptions of Section 1 and the amended formulation.

### 1. Implicit Symmetry of $H$ in the Normalized QP, Dual Function, and LMI Blocks

- **Source location**: `main.tex` (`arXiv:2208.12252`, `v1`), Subsection 1.1 (eq. (8) and eq. (14)), Subsubsection 1.2.1 (eqs. (21)–(22)), and Subsubsection 1.2.2 (eqs. (28)–(30)).
- **Note**: Eq. (8) defines
  $$H \coloneqq \frac{\partial \boldsymbol{w}}{\partial \boldsymbol{x}_A} \boldsymbol{G}(\boldsymbol{x}_A, \boldsymbol{x}_R),$$
  which is not symmetric in general when $\boldsymbol{G}(\boldsymbol{x}_A, \boldsymbol{x}_R)$ depends on $\boldsymbol{x}_A$. However, substituting $\tilde{\boldsymbol{\theta}} = \hat{\boldsymbol{\theta}} + \eta \boldsymbol{z}$ into $\tilde{\boldsymbol{\theta}}^\top H \tilde{\boldsymbol{\theta}}$ yields $\eta \boldsymbol{z}^\top (H + H^\top) \hat{\boldsymbol{\theta}}$ rather than $2\eta \hat{\boldsymbol{\theta}}^\top H^\top \boldsymbol{z} = (2\eta H \hat{\boldsymbol{\theta}})^\top \boldsymbol{z}$ as written in eq. (14) ($\tilde{\boldsymbol{f}} \coloneqq \eta \boldsymbol{f} + 2\eta H \hat{\boldsymbol{\theta}}$). Likewise, the Lagrange dual formula $(\tilde{H} + \lambda I)^\dagger$ (eq. (21)), the block linear matrix inequality (eq. (22)), and the homogenized constraint matrix $Q$ (eq. (29)) require the upper-left block $\tilde{H}$ to be symmetric.
- **Standing-assumption counterexample in Lean**: `Papers.arxiv_2208_12252.unsymmetrized_cbfMatH_counterexample` (`Papers/arxiv_2208_12252/SProcedureSDP.lean`) constructs smooth ($C^\infty$) planar dynamics with $h(\boldsymbol{x}) = \|\boldsymbol{x}\|^2 - 1$ (`planarDiskBarrier 1`), repulsive drift $\boldsymbol{f}(\boldsymbol{x}_A, \boldsymbol{x}_R) = \boldsymbol{x}_A - \boldsymbol{x}_R$, basis matrix $\boldsymbol{G}(\boldsymbol{x}_A, \boldsymbol{x}_R) = \begin{bsmallmatrix} 0 & 1 \\ x_{A,0} & 0 \end{bsmallmatrix}$, safe state $\boldsymbol{x}_A = \boldsymbol{x}_R = (2, 1)$ ($\boldsymbol{x}_A \in \mathcal{S}$) with nonvanishing relative-degree-two actuation $\boldsymbol{d} = (4, 2) \ne \boldsymbol{0}$, gains $\alpha = 2, \beta = 1$, uncertainty radius $\eta = 1 > 0$, $\hat{\boldsymbol{\theta}} = (-1, -2)$, and $\boldsymbol{u}_R = (0, -31/4)$, proving simultaneously:
  1. `cbfMatH G h xA xR` is not symmetric (`¬ H_cbf.IsSymm`, having $(0,1)$-entry $2$ and $(1,0)$-entry $0$), and the raw block matrix $Q_{\mathrm{raw}}$ using $\eta^2 H$ is also asymmetric;
  2. $\boldsymbol{u}_R$ is feasible for `IsRobustQPFeasible` (over all $\|\tilde{\boldsymbol{\theta}} - \hat{\boldsymbol{\theta}}\| \le 1$) and for `IsFinalSDPFeasible`;
  3. $\boldsymbol{u}_R$ violates the literal unsymmetrized normalized inequality using $\tilde{\boldsymbol{f}}_{\mathrm{raw}} = \eta \boldsymbol{f} + 2\eta H \hat{\boldsymbol{\theta}}$ at $\boldsymbol{z} = (1, 0)$ (where the raw quadratic expression evaluates to $-16 < -31/2$).
- **Formalized statement**: Defining `symmPart H := (1 / 2 : ℝ) • (H + Hᵀ)` and using `normMatH η H := (η ^ 2) • symmPart H` and `normVecF η H f θHat := η • f + (2 * η) • (symmPart H).toEuclideanLin θHat` in `Papers/arxiv_2208_12252/WeakDualitySDP.lean` restores exact symmetry of `normMatH`, `cbfLmiMatrix`, and `sProcMatQ`, yields unconditional equivalence `isRobustQPFeasible_iff_isNormalizedQPFeasible` and `isRobustQPFeasible_iff_exists_isFinalSDPFeasible` for arbitrary $H$ (with `0 ≤ η`), and coincides verbatim with the source coefficients whenever `H.IsSymm` (`normMatH_of_isSymm`, `normVecF_of_isSymm`).

## Source & Attribution

- **Title**: *Control Barrier Functions-based Semi-Definite Programs (CBF-SDPs): Robust Safe Control For Dynamic Systems with Relative Degree Two Safety Indices*
- **Author(s)**: Jaskaran Singh Grover, Changliu Liu, Katia Sycara
- **Copyright**: Copyright © 2022 Jaskaran Singh Grover, Changliu Liu, Katia Sycara (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.12252 (`arXiv:2208.12252`, `v1`, submitted 25 August 2022); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

This formalization covers all compiled mathematical definitions, derivations, and theorems in `main.tex` (Section 1, Subsection 1.1, Subsubsection 1.2.1, and Subsubsection 1.2.2; `%`-commented draft sections are excluded). All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using genuine `EuclideanSpace ℝ (Fin 2)` state/control carriers, `EuclideanSpace ℝ (Fin p)` parameter vectors, Fréchet gradients/Jacobians, extended-real (`EReal`) dual infima, Moore–Penrose pseudoinverses, and positive-semidefinite block LMIs.

The symmetry discrepancy for $H$ in `arXiv:2208.12252` (`v1`) — where `H = (∂w/∂x_A) G(x_A, x_R)` is not symmetric in general while the normalized/SDP coefficients and LMIs assume symmetry — is amended via `symmPart H` and documented in `## Formalization Notes` with a smooth planar counterexample (`unsymmetrized_cbfMatH_counterexample`). The formalization also supplies the intended $\geq 0$ sign omitted typographically on the consequent of Lemma 1 (`main.tex`, line 363).

## Module Structure

| Source Section | Lean Module | Mathematical Content |
|:--- |:--- |:--- |
| Section 1 & Subsection 1.1 (eq. (1), eq. (2), eq. (8)) | [`BarrierDynamics.lean`](Papers/arxiv_2208_12252/BarrierDynamics.lean) | Parameter-affine human dynamics $\dot{\boldsymbol{x}}_A = \boldsymbol{G}\boldsymbol{\theta} + \boldsymbol{f}$, velocity-controlled robot $\dot{\boldsymbol{x}}_R = \boldsymbol{u}_R$, safe set $\mathcal{S} = \{\boldsymbol{x} \mid h(\boldsymbol{x}) \ge 0\}$, first and second barrier derivatives $\dot{h}, \ddot{h}$, CBF coefficients $(C, \boldsymbol{d}, H, \boldsymbol{f}, g)$, $C^2$/$C^1$ smoothness bridges, and second-order forward invariance on $[0, \infty)$. |
| Subsection 1.1 & Subsubsection 1.2.1 (eq. (10), eq. (11), eq. (13), eq. (20), eq. (22), eq. (24)) | [`WeakDualitySDP.lean`](Papers/arxiv_2208_12252/WeakDualitySDP.lean) | Nominal, semi-infinite robust, and unit-ball normalized CBF-QPs (using $\mathrm{symmPart}(H)$), existence and uniqueness of optimal robust controls via Hilbert projection, inner QCQP Weierstrass attainment, three-branch `EReal` Lagrange dual formula, generalized Schur complement LMI equivalence, convexity of the pre-final and final SDP feasible sets, weak-duality SDP soundness, and epigraph reformulation. |
| Subsubsection 1.2.2 (eq. (25), Lemma 1, eq. (32)) | [`SProcedureSDP.lean`](Papers/arxiv_2208_12252/SProcedureSDP.lean) | Homogenized unit-ball and CBF constraint matrices $P, Q$, homogeneous $\mathcal{S}$-lemma, lossless $\mathcal{S}$-procedure SDP equivalence, strong duality of the inner QCQP, exact QP/SDP optimality and uniqueness equivalence, closed-loop safe control synthesis under online/antitone uncertainty bounds, smooth planar counterexample, active optimal planar witness, and dynamic closed-loop antitone-uncertainty trajectory witness. |
| Umbrella export | [`../arxiv_2208_12252.lean`](Papers/arxiv_2208_12252/) | Public re-export of all three modules under `namespace Papers.arxiv_2208_12252`. |
