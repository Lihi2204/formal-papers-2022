# Classification in a Rotational Flow of Two-Dimensional Algebras

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Classification in a rotational flow of two-dimensional algebras* (`arXiv:2204.13910v3`, `2024-01-18`), built on the shared two-dimensional algebra library in `PaperLib.Algebra.TwoDimAlgebra` and proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Classification in a rotational flow of two-dimensional algebras*
- **Author(s)**: U. A. Rozikov, M. V. Velasco, B. A. Narkuziev
- **Copyright**: Copyright © 2022 U. A. Rozikov, M. V. Velasco, B. A. Narkuziev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.13910 (`arXiv:2204.13910v3`, `2024-01-18`); arXiv math.AC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All main theorems and propositions (Theorems 1–4 and Proposition 1), together with the flow/Kolmogorov-Chapman structure, Lebesgue-nullity of the commutative locus, associativity criteria, and counterexamples in `RVN_Class_flow.tex` (`arXiv:2204.13910v3`, `2024-01-18`), are formalized and checked under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms and zero `sorry`. Bekbaev's fifteen-class classification of nontrivial two-dimensional real algebras (Theorem 1 in the paper) is proved from first principles in `PaperLib.Algebra.TwoDimAlgebra.ClassificationReal` and applied directly in `Comparison.lean`. (The auxiliary Definition 3 / Remark 4 on general periodicity and Definition 4 / Remark 6 on evolution algebras are not formalized as separate predicates, though `2π`-periodicity of `rotCubicMatrix` and the non-existence of evolution algebras in the flow follow from the formalized trigonometric and associativity results.)

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2204_13910` (`Papers/arxiv-2204.13910.lean`) | Top-level re-export of the paper's four modules. |
| `Papers.arxiv_2204_13910.Defs` | Cubic matrices (`CubicMatrix`), basis expansion, `assocMul` / `typeCMul`, algebras `Q.Alg`, equivalence to `TwoDimAlgebra.StructMatrix.Alg`, flows of algebras, time homogeneity, and `RotationalFlow` definitions (`rotFlow`, `rotCubicMatrix`, `matA1`, `matA0Pos`, `matACosPos`, `matACosNeg`, `matA2`, and sign variants). |
| `Papers.arxiv_2204_13910.FlowStructure` | Associativity of `assocMul` and `typeCMul`, verification that `rotFlow` is a time-homogeneous flow of type `C`, Lebesgue-nullity of the commutative locus `{(s, t) | 0 ≤ s ≤ t}`, the basis-change isomorphism polynomial system `SolvesIsoSystem`, Case 1 reductions, and Proposition 1 (`matA0Pos.Alg ≄ matA1.Alg`). |
| `Papers.arxiv_2204_13910.Classification` | Theorem 2 (`matACosPos`/`matACosNeg` equivalence and non-isomorphism theorems), Case 2, Theorem 3 (`t ≥ 0` five-regime time classification matching `Fig1.jpg` and two-parameter flow corollary), uncountable pairwise non-isomorphic algebras in the flow, associativity criteria, and `cos t` vs `|cos t|` counterexamples. |
| `Papers.arxiv_2204_13910.Comparison` | Bekbaev's real classification (`bekbaev_classification`, Remark 1 non-isomorphism across normalized parameters), complete `t ≥ 0` associativity characterization, and Theorem 4 identifying `matA1`, `matA0Pos`, `matA2`, `matACosPos`, and `matACosNeg` (and every time regime of `(rotCubicMatrix t).Alg`) with their canonical classes in `CanonicalFormReal ℝ`. |

All declarations in `Papers/arxiv-2204.13910/` live inside `namespace Papers.arxiv_2204_13910`.

## Statement Notes

In Theorem 3 and the follow-on time-regime formulas of Theorem 4, using literal `cos t` instead of `|cos t|` fails whenever `cos t < 0` (such as on odd `π`-intervals and on `(π/2 + πk, π + πk)`). The formalized time-partition theorems use `|cos t| ∈ (0, 1)` (giving `-sin t / (2 cos t)` on `(π/2 + πk, π + πk)`), while also proving the literal parameter-domain Theorem 4 statements for `sin t, cos t ∈ (0, 1)` and explicit counterexamples at `t = 5π/4` and `t = 2π/3`. See [Formalization Notes](#formalization-notes) for details.

## Formalization Notes

All references below are to `RVN_Class_flow.tex` (`arXiv:2204.13910v3`, `2024-01-18`).

### 1. Theorem 3 (Section 2): `cos t` vs `|cos t|` when `cos t < 0`

In Theorem 3 (`RVN_Class_flow.tex`, Section 2), the paper writes
$$A^{[t]} \cong \begin{cases} A_{\cos t}^+, & t \in \bigcup_{k \in I} (\pi k, \frac{\pi}{2} + \pi k), \\ A_{\cos t}^-, & t \in \bigcup_{k \in I} ((\frac{\pi}{2} + \pi k, \pi + \pi k) \setminus \{\frac{3\pi}{4} + \pi k\}), \end{cases}$$
together with the condition "$\cos t \in (0; 1)$". Under literal $\cos t$:

- On every odd-index interval $(\pi k, \frac{\pi}{2} + \pi k)$ ($k$ odd) of the fourth branch, $\cos t \in (-1, 0)$, so $\cos t \notin (0, 1)$ and $A^{[t]} \cong A_{|\cos t|}^+ \not\cong A_{\cos t}^+$. Concretely, `Papers.arxiv_2204_13910.RotationalFlow.not_algEquiv_rotCubicMatrix_five_pi_div_four_matACosPos_cos` proves that $t = 5\pi/4 \in (\pi, 3\pi/2)$ has $\cos(5\pi/4) \notin (0, 1)$ and `(rotCubicMatrix (5π/4)).Alg` is not associative/commutative whereas `matACosPos (cos (5π/4)) = matANeg2` is commutative, so they are not isomorphic.
- Throughout the fifth branch $\bigcup_{k \in I} ((\frac{\pi}{2} + \pi k, \pi + \pi k) \setminus \{\frac{3\pi}{4} + \pi k\})$, literal $\cos t$ is negative for even $k$ (for instance at $t = 2\pi/3 \in (\pi/2, \pi) \setminus \{3\pi/4\}$, where $\cos(2\pi/3) = -1/2 \notin (0, 1)$) and alternates sign with $k$; at $t = 2\pi/3$, `Papers.arxiv_2204_13910.RotationalFlow.not_algEquiv_rotCubicMatrix_two_pi_div_three_matACosNeg_cos` proves that `(rotCubicMatrix (2π/3)).Alg ≃ (matACosNeg (1/2)).Alg` is not isomorphic to `(matACosNeg (cos (2π/3))).Alg ≃ (matACosPos (1/2)).Alg` by Theorem 2(4).

**Repair formalized**: Interpreting the parameter in Theorem 3 as $|\cos t| \in (0, 1)$ (as justified by Theorem 2(1), $A_{\cos t}^+ \cong A_{-\cos t}^-$, and periodicity modulo $\pi$) yields a valid exhaustive classification for all $t \ge 0$, proved in `RotationalFlow.rotCubicMatrix_algEquiv_matACosPos_of_Ioo`, `RotationalFlow.rotCubicMatrix_algEquiv_matACosNeg_of_Ioo`, and `RotationalFlow.rotCubicMatrix_time_classification`.

### 2. Theorem 4 (Section 3): sign on the negative-cosine time branch

Theorem 4 (`RVN_Class_flow.tex`, Section 3) writes $A_{\cos t}^+ \cong \mathcal{A}_2(\frac{1}{2}, 0, -\frac{\sin t}{2\cos t})$ and $A_{\cos t}^- \cong \mathcal{A}_3(\frac{1}{2}, 0, \frac{\sin t}{2\cos t})$, and its proof explicitly specifies $\sin t, \cos t \in (0; 1)$. Under $\sin t, \cos t \in (0, 1)$ (formalized in `RotationalFlow.matACosPos_cos_algEquiv_canonicalFormReal_a2` and `RotationalFlow.matACosNeg_cos_algEquiv_canonicalFormReal_a3`), and more generally in parameter $c \in (0, 1)$ with $\sqrt{1 - c^2}$ (`matACosPos_algEquiv_canonicalFormReal_a2`, `matACosNeg_algEquiv_canonicalFormReal_a3`), both statements hold verbatim.

However, when tracing the fifth time regime $t \in (\frac{\pi}{2} + \pi k, \pi + \pi k) \setminus \{\frac{3\pi}{4} + \pi k\}$ of Theorem 3, $\sin t$ and $\cos t$ have opposite signs, so substituting $|\cos t|$ gives
$$A^{[t]} \cong A_{|\cos t|}^- \cong \mathcal{A}_3\left(\frac{1}{2}, 0, \frac{\sqrt{1 - |\cos t|^2}}{2|\cos t|}\right) = \mathcal{A}_3\left(\frac{1}{2}, 0, -\frac{\sin t}{2\cos t}\right),$$
rather than $+\frac{\sin t}{2\cos t}$. At $t = 2\pi/3 \in (\pi/2, \pi) \setminus \{3\pi/4\}$, `RotationalFlow.not_algEquiv_rotCubicMatrix_two_pi_div_three_a3_sin_div_cos` proves that `(rotCubicMatrix (2π/3)).Alg` is isomorphic to `CanonicalFormReal.a3 (1/2) 0 (-sin(2π/3)/(2 cos(2π/3)))` (`= a3 (1/2) 0 (√3/2)`) and not to `CanonicalFormReal.a3 (1/2) 0 (sin(2π/3)/(2 cos(2π/3)))` (`= a3 (1/2) 0 (-√3/2)`). This is reflected in the combined time classification `RotationalFlow.rotCubicMatrix_canonicalFormReal_classification`.
