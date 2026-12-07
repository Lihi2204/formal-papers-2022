# Set-based Robust Optimization of Uncertain Multiobjective Problems via Epigraphical Reformulations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Gabriele Eichfelder** and **Ernest Quintana**, *"Set-based Robust Optimization of Uncertain Multiobjective Problems via Epigraphical Reformulations"*, `arXiv:2212.14018` (`arXiv:2212.14018v1`, submitted 2022-12-28).

## Formalization Notes

Source: Gabriele Eichfelder and Ernest Quintana, *"Set-based Robust Optimization of Uncertain Multiobjective Problems via Epigraphical Reformulations"*, `arXiv:2212.14018` (`arXiv:2212.14018v1`, 2022-12-28; `epi-reformulation_RMOP.tex`).

### 1. Singleton Feasible Set $|\Omega| = 1$ in the Quantitative Formula $p = |\Omega| - 1$

- **Compiled locations**:
  - Theorem 2.4(iii) (, item , `epi-reformulation_RMOP.tex:411–415`, recalling Theorem 4.4 of Eichfelder, Quintana, and Rocktäschel, *SIAM J. Optim.* 32(2), 1184–1209, 2022).
  - Theorem 4.17(i) (`epi-reformulation_RMOP.tex:1162–1170`).
- **Note**:
  Throughout `epi-reformulation_RMOP.tex`, $\mathbb{N} = \{1, 2, \dots\}$ denotes the positive integers (see Theorem 2.4(i) at line 402 and $s \in \mathbb{N} \cup \{0\}$ in Lemma 4.15 at line 1112), and the multiobjective replacement problems $(\mathcal{VP}_p)$ and $(\mathcal{MP}_p)$ are indexed by $p \in \mathbb{N}$. Both Theorem 2.4(iii) and Theorem 4.17(i) assume $|\Omega| < +\infty$ (under Assumption A / Assumption B, $\Omega \subseteq \mathbb{R}^n$ is nonempty and closed), conclude that there exists $p \in \mathbb{N}$ such that $\mathrm{wargmin}_x(\mathcal{VP}_p) = \mathrm{wargmin}^l(\mathcal{SP})$ (respectively $\mathrm{wargmin}_x(\mathcal{MP}_p) = \mathrm{wargmin}(\mathcal{UP})$), and add that in case (i) one can choose $p = |\Omega| - 1$.
  When $\Omega = \{x_0\}$ is a singleton, all standing assumptions of Assumption A and Assumption B as well as $|\Omega| = 1 < +\infty$ hold, but exact integer subtraction gives $|\Omega| - 1 = 1 - 1 = 0 \notin \mathbb{N}$. Moreover, if the product formulation $(\mathcal{MP}_p)$ (or $(\mathcal{VP}_p)$) is evaluated at $p = 0$, the criterion index set $\{1, \dots, 0\} \times [m]$ is empty, so every feasible point vacuously strictly dominates itself and $\mathrm{wargmin}_x(\mathcal{MP}_0) = \emptyset \neq \{x_0\} = \mathrm{wargmin}(\mathcal{UP})$. (For $|\Omega| = 1$, $p = 1$ suffices trivially because $\Omega$ has no second point to dominate $x_0$.)
- **Formalized counterexample**:
  `Papers.arxiv_2212_14018.singleton_omega_wfdvp_counterexample_at_zero` (`Papers/arxiv_2212_14018/Exactness.lean`) instantiates $n = 1$, $k = 1$, $m = 2$, $\Omega = \{0\}$, $\mathcal{U} = \{0\}$, $f(x, u) = (1, 1)$, $lb = 0$, and $C = C^2$, proving `MainAssumption`, $|\Omega| = 1$, $\mathrm{wargmin}(\mathcal{UP}) = \{0\}$, and $\mathrm{wargmin}_x(\mathcal{MP}_{|\Omega| - 1}) = \emptyset \neq \mathrm{wargmin}(\mathcal{UP})$ alongside $\mathrm{wargmin}_x(\mathcal{MP}_{\max(1, |\Omega| - 1)}) = \mathrm{wargmin}(\mathcal{UP})$. See also `SetOptimization.exists_singleton_vpWargminProj_zero_ne_one_eq_wargminLower` (`PaperLib/Optimization/SetOptimization/Vectorization.lean`) for `(VP_p)`.
- **Formalization**:
  - Qualitative `(wFDVP)` existence for all finite $\Omega$ (including $|\Omega| = 1$): `Papers.arxiv_2212_14018.satisfiesWFDVP_of_finite_omega`.
  - Quantitative exactness for all finite $\Omega$ at $p = \max(1, |\Omega| - 1) \in \mathbb{N}$: `Papers.arxiv_2212_14018.mpWargminProj_max_one_ncard_sub_one_eq_robustWargmin` and `Papers.arxiv_2212_14018.preliminary_euclidVpWargminProj_exact_of_finite_omega`.
  - Verbatim quantitative exactness at $p = |\Omega| - 1 \in \mathbb{N}$ whenever $|\Omega| \ge 2$: `Papers.arxiv_2212_14018.mpWargminProj_ncard_sub_one_eq_robustWargmin` and `Papers.arxiv_2212_14018.preliminary_euclidVpWargminProj_exact_of_ncard_ge_two`.

## Source & Attribution

- **Title**: *Set-based Robust Optimization of Uncertain Multiobjective Problems via Epigraphical Reformulations*
- **Author(s)**: Gabriele Eichfelder, Ernest Quintana
- **Copyright**: Copyright © 2022 Gabriele Eichfelder, Ernest Quintana (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.14018 (`arXiv:2212.14018`, `arXiv:2212.14018v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, remark, example, lemma, proposition, and theorem in `epi-reformulation_RMOP.tex` — including the cited set-optimization vectorization theorems from Eichfelder, Quintana, and Rocktäschel (2022), *SIAM J. Optim.* 32(2), 1184–1209 — is formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved conjecture or preprint hypotheses.

A minor boundary-index note for singleton feasible sets $|\Omega| = 1$ in the quantitative formula $p = |\Omega| - 1$ of Theorems 2.4(iii) and 4.17(i) is documented in `## Formalization Notes`.

## Mathematical Overview

Given a decision set $\Omega \subseteq \mathbb{R}^n$, a compact uncertainty set $\mathcal{U} \subseteq \mathbb{R}^k$, and a vector-valued objective $f : \mathbb{R}^n \times \mathbb{R}^k \to \mathbb{R}^m$ continuous on $\Omega \times \mathcal{U}$, set-based minmax robust multiobjective optimization seeks feasible points $\bar{x} \in \Omega$ whose uncertainty image $F_{\mathcal{U}}(\bar{x}) = f(\bar{x}, \mathcal{U})$ is weakly minimal with respect to the strict upper set relation $\prec^u$ induced by $\mathbb{R}^m_+$.

1. **Equivalence of strict upper and lower set relations (`SetRelationEquivalence.lean`)**: Using the oriented Tammer–Weidner functional $\psi_A(y) = \inf_{a \in A} \max_{i \in [m]} (y_i - a_i)$ and conic intervals $[y^1, y^2]_C = (\{y^1\} + C) \cap (\{y^2\} - \mathbb{R}^m_+)$ for a regular solid salient cone $C \subseteq (\mathrm{int}\,\mathbb{R}^m_+) \cup \{0\}$, Theorem 3.5 establishes that for nonempty compact sets $A \subseteq (lb, ub(A))_C$ and $B \subseteq (lb, ub(B))_C$,
   $$A \prec^u B \iff \mathrm{cl}(A - \mathbb{R}^m_+)^c \cap [lb, ub(A)]_C \prec^l \mathrm{cl}(B - \mathbb{R}^m_+)^c \cap [lb, ub(B)]_C,$$
   while Example 3.6 constructs closed planar Euclidean disks of radii $1$ and $2$ with $C = \mathbb{R}^2_+$ showing that omitting the interior cone condition $C \subseteq (\mathrm{int}\,\mathbb{R}^m_+) \cup \{0\}$ breaks strict lower dominance $\prec^l$ (leaving only $\preceq^l$).
2. **Epigraphical reformulation and $\varepsilon$-approximation (`EpigraphicalApproximation.lean`)**: Defining the compact-valued epigraphical mapping $F(x) = \mathrm{cl}(F_{\mathcal{U}}(x) - \mathbb{R}^m_+)^c \cap [lb, ub(x)]_C$ with $ub_j(x) = \max_{u \in \mathcal{U}} f_j(x, u) + 1$ (Proposition 4.4), the robust problem $(\mathcal{UP})$ has the same weakly efficient solutions as the lower set optimization problem $(\mathcal{SP})$ for $F$ (Proposition 4.5). Rewriting $y \in \mathrm{cl}(F_{\mathcal{U}}(x) - \mathbb{R}^m_+)^c$ as the semi-infinite constraint $\forall u \in \mathcal{U},\, \min_{j \in [m]} (f_j(x, u) - y_j) \le 0$ (Lemma 4.6) yields a hierarchy of semi-infinite multiobjective problems $(\mathcal{MP}_p)$ ($p \ge 1$) whose decision-space projections match the vectorization problems $(\mathcal{VP}_p)$ (Lemma 4.7), monotonically inner-approximate $\mathrm{wargmin}(\mathcal{UP})$, characterize $\mathrm{wargmin}(\mathcal{UP}) = \bigcap_{\varepsilon > 0} \bigcup_{p \ge 1} \varepsilon\text{-}\mathrm{wargmin}_x(\mathcal{MP}_p)$ (Theorem 4.8 and Remark 4.9), and satisfy sufficient vectorization on compact $\Omega$ (Theorem 4.10).
3. **Polyhedral cones $C^\alpha$ and exact finite-dimensional vectorization (`PolyhedralCone.lean`, `Exactness.lean`)**: Introducing Definition 4.11 (`(wFDVP)`) and the parameterized polyhedral cones $C^\alpha = \{y \in \mathbb{R}^m \mid \forall j,\, \sum_{r \neq j} y_r \le \alpha y_j\}$ ($\alpha > m - 1$; Proposition 4.12), proper lower boundedness of $(\mathcal{UP})$ is shown equivalent to lower boundedness with respect to some $C^\alpha$ (Proposition 4.13). Via a Banach contraction argument on $(m - 1)$-dimensional coordinate slices (Lemma 4.14), every finite cut set $A(S) = \bigcap_{z \in S} (\{z\} - \mathrm{int}\,\mathbb{R}^m_+)^c \cap [lb, ub]_{C^\alpha}$ with $|S| = s$ satisfies $|\mathrm{Min}(A(S), \mathbb{R}^m_+)| \le m^s$ (Lemma 4.15 and Remark 4.16). Combining this bound with the vectorization exactness criterion yields finite-dimensional exactness `(wFDVP)` of $(\mathcal{MP}_p)$ when (i) $|\Omega| < \infty$, (ii) $|\mathcal{U}| < \infty$ with $C = C^\alpha$ ($p = m^{|\mathcal{U}|}$), or (iii) $\mathcal{U} = \mathcal{U}_1 \times \dots \times \mathcal{U}_m$ has objective-wise product structure with $C = C^\alpha$ ($p = m$) (Theorem 4.17).

## Module Map

### Paper Modules (`Papers/arxiv_2212_14018/`)

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2212_14018.lean` | Top-level umbrella re-exporting all modules for `arXiv:2212.14018`. |
| `Papers/arxiv_2212_14018/Defs.lean` | Section 2–4 problem data: `BasicSetup`, `MainAssumption`, `uncertaintyImage`, `IsRobustWeaklyEfficient`, `robustWargmin`, `isRobustWeaklyEfficient_fin_one_iff` (Remark 2.7), `coneIcc`, `coneIoo`, `exists_properCone_isRegular_iff` (Section 3 cone regularity), `IsProperlyLowerBounded` (Definition 4.1), `epiSetMap`, `(MP_p)` (`mpFeasibleSet`, `mpObj`, `mpEpsWargminProj`, `mpWargminProj`), `SatisfiesWFDVP` (Definition 4.11), and `polyhedralCone`. |
| `Papers/arxiv_2212_14018/SetRelationEquivalence.lean` | Section 3: `euclidSetUpperLe_iff_euclidSetLowerLe_compl`, `psiSet`, Lemma 3.1, Lemma 3.2, Lemma 3.3, Proposition 3.4, Theorem 3.5 (`euclidSetUpperLt_iff_euclidSetLowerLt_coneIcc`), and Example 3.6 (`exampleDiskA`, `exampleDiskB`, `euclidSetLowerLe_exampleDisk`, `not_euclidSetLowerLt_exampleDisk`). |
| `Papers/arxiv_2212_14018/PolyhedralCone.lean` | Section 4.2 cone & cardinality theory: Remark 4.2, Proposition 4.12 (`polyhedralCone_*`), Proposition 4.13 (`isProperlyLowerBounded_iff_exists_polyhedralCone`), Lemma 4.14 (`exists_isStronglyEfficient_coordSliceFeasible`), and Lemma 4.15 (`finite_and_ncard_euclidParetoMinimalSet_localCutSet_le`). |
| `Papers/arxiv_2212_14018/EpigraphicalApproximation.lean` | Section 2.2 Euclidean vectorization preliminaries (Theorems 2.4 & 2.5), single-objective epigraphical equivalence (`m = 1`), Proposition 4.4, Proposition 4.5, Lemma 4.6, Lemma 4.7, Theorem 4.8, Remark 4.9, and Theorem 4.10. |
| `Papers/arxiv_2212_14018/Exactness.lean` | Section 4.2 exactness: Remark 4.16, block coordinate decomposition & `IsProductObjectiveStructure`, Theorem 4.17 (`satisfiesWFDVP_of_finite_omega`, `mpWargminProj_pow_ncard_eq_robustWargmin`, `mpWargminProj_dim_eq_robustWargmin`, `satisfiesWFDVP_of_exactness_conditions`), `biObjectiveSquare_joint_nonvacuity`, and `singleton_omega_wfdvp_counterexample_at_zero`. |

### Shared Foundations (`PaperLib/`)

- `PaperLib.Optimization.Conic.ProperCone`: Convex proper cones (`ProperCone`), `ProperCone.nonnegOrthant`, `IsSalient`, `IsSolid`, and `IsRegular`.
- `PaperLib.Optimization.Multiobjective.Basic`: Pareto dominance and efficiency (`IsWeaklyEfficient`, `IsEfficient`, `IsEpsWeaklyEfficient`, `IsStronglyEfficient`).
- `PaperLib.Optimization.SetOptimization.Defs`: Lower and upper set optimization preorders (`SetLowerLe`, `SetLowerLt`, `SetUpperLe`, `SetUpperLt`), solution sets (`wargminLower`, `wargminUpper`), Pareto minimal sets, and `EuclideanSpace ℝ ι` bridges.
- `PaperLib.Optimization.SetOptimization.Vectorization`: General multiobjective vectorization `(VP_p)` for lower set optimization following Eichfelder, Quintana, and Rocktäschel (2022), including monotonicity, $\varepsilon$-approximation, finite-cardinality exactness, and sufficient vectorization.
