# Operator Inequalities via the Triangle Inequality (`arXiv:2204.07622v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shigeru Furuichi, Mohammad Sababheh, and Hamid Reza Moradi, *"Operator
inequalities via the triangle inequality"*, `arXiv:2204.07622v1` (2022-04-15).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing
Shigeru Furuichi, Mohammad Sababheh, and Hamid Reza Moradi, *"Operator inequalities via the
triangle inequality"*, `arXiv:2204.07622v1` (2022-04-15), against
`main.tex`. Each item includes a compiling Lean 4 counterexample on
standard Hilbert-space carriers and the corresponding amended statement in
`namespace Papers.arxiv_2204_07622`.

---

### 1. Range of $\angle_{x,y}$ and Item `(ii)` of Corollaries 2.4 and 2.5

- **Source location (`arXiv:2204.07622v1`)**: `main.tex`, Section 1
  (lines 100–101), Corollary 2.4 (item `(ii)`, lines 270–272), and Corollary 2.5
  (unlabeled corollary after Proposition 2.2, item `(ii)`, lines 362–364).
- **Note**:
  1. Section 1 (lines 100–101) defines the angle between $x, y \in \mathcal{H}$ by
     $$\angle_{x,y} = \cos^{-1}\!\left(\frac{|\langle x, y \rangle|}{\|x\|\,\|y\|}\right)$$
     and remarks that $0 \le \angle_{x,y} \le \pi$. Because $|\langle x, y \rangle| / (\|x\|\,\|y\|)$
     is nonnegative, $\arccos$ maps it into $[0, \pi / 2]$ (`innerAngle_le_pi_div_two`). As a
     consequence, the hypothesis $\frac{\pi}{2} \le \theta_1 < \theta_x < \theta_2 \le \pi$ for all
     unit vectors $x \in \mathcal{H}$ in item `(ii)` of Corollary 2.4 and item `(ii)` of
     Corollary 2.5 cannot hold on any nontrivial complex Hilbert space.
  2. If one instead defines the angle via the real part
     $\tilde{\angle}_{x,y} = \arccos(\mathrm{Re}\,\langle x, y \rangle / (\|x\|\,\|y\|))$
     (`realInnerAngle` / `polarRealInnerAngle`), then $\tilde{\angle}_{x,y}$ genuinely ranges over
     $[0, \pi]$ (`realInnerAngle_mem_Icc`) and the interval $(\pi / 2, \pi]$ becomes inhabited.
     However, the upper bound
     $$w(A) \le \frac{\mu(\theta_2)}{2}\left\||A|^{2v} + |A^*|^{2(1-v)}\right\|$$
     of Corollary 2.4(ii) does not hold under $\tilde{\angle}_{x,y}$ on complex Hilbert spaces,
     because $\tilde{\angle}_{x,x}$ depends only on $\mathrm{Re}\,\langle A x, x \rangle$ and does
     not bound $\mathrm{Im}\,\langle A x, x \rangle$. Specifically, for $A = (-1 + i) I$ on
     $\mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`) and $v = \frac{1}{2}$, every unit vector $x$ has
     $\tilde{\theta}_x = \frac{3\pi}{4} \in (\frac{2\pi}{3}, \frac{5\pi}{6}) \subset [\frac{\pi}{2}, \pi]$,
     while $\frac{\mu(5\pi/6)}{2}\||A| + |A^*|\| = \mu(5\pi/6)\sqrt{2} < \sqrt{2} = w(A)$.
     Meanwhile, in Corollary 2.5(ii), $\cos \theta_1 \le 0$ for $\theta_1 \in [\pi/2, \pi]$,
     making $\cos(\theta_1)\||A|^{2v}\sharp|A^*|^{2(1-v)}\| \le w(A)$ a nonpositive lower bound,
     whereas replacing $\cos(\theta_1)$ by $|\cos(\theta_1)|$ yields a strictly positive lower bound
     whenever $\theta_1 > \pi / 2$.
- **Lean vacuity and counterexample declarations** (`Papers/arxiv_2204_07622/OperatorInequalities.lean`):
  - `Papers.arxiv_2204_07622.not_exists_unit_pi_div_two_le_lt_polarInnerAngle`
  - `Papers.arxiv_2204_07622.exists_realInnerAngle_pi_div_two_pi_numericalRadius_gt`
- **Literal and repaired Lean theorems** (`Papers/arxiv_2204_07622/OperatorInequalities.lean`):
  - Literal `polarInnerAngle` statements:
    `Papers.arxiv_2204_07622.numericalRadius_le_mu_div_two_norm_add_of_Icc_pi_div_two_pi` and
    `Papers.arxiv_2204_07622.cos_mul_norm_operatorGeomMean_le_numericalRadius_of_Icc_pi_div_two_pi`.
  - Non-vacuous `polarRealInnerAngle` repairs on $[\pi / 2, \pi]$:
    `Papers.arxiv_2204_07622.norm_realPart_le_mu_div_two_norm_add_of_realInnerAngle` (bounding
    the real-part operator norm $\|\mathrm{Re}\,A\|$) and
    `Papers.arxiv_2204_07622.abs_cos_mul_norm_operatorGeomMean_le_numericalRadius_of_realInnerAngle`
    (with $|\cos \theta_1|$, inhabited on $\ell^2(\mathbb{Z}, \mathbb{C})$ by
    `Papers.arxiv_2204_07622.exists_infiniteDim_joint_witness_corollaries`).

---

### 2. Supremum of $\gamma_t(\theta)$ and Complex Inner-Product Identity in Remark 2.3

- **Source location (`arXiv:2204.07622v1`)**: `main.tex`, Section 2.2,
  Remark 2.3 (line 334) and prose preceding Corollary 2.5 (line 357).
- **Note**:
  1. Line 334 (and line 357) states $\max_t \gamma_t(\theta) = \cos \theta$ for $\theta \in [0, \pi]$.
     At $t = \frac{1}{2}$, $\gamma_{1/2}(\theta) = |\cos \theta| \ge 0$, so for
     $\theta \in (\pi / 2, \pi]$ where $\cos \theta < 0$, the maximum over $t \in (0, 1)$ is
     $|\cos \theta|$ rather than $\cos \theta$. In particular, at $\theta = \pi \in [0, \pi]$,
     $\gamma_t(\pi) = 1$ for all $t$, whereas $\cos \pi = -1$.
  2. Line 334 justifies the maximum via $\langle x, y \rangle = \|x\|\,\|y\| \cos \theta$ for
     $\theta = \angle_{x,y}$. On a complex Hilbert space $\mathcal{H}$,
     $\|x\|\,\|y\| \cos \angle_{x,y} = |\langle x, y \rangle|$ is real and nonnegative, whereas
     $\langle x, y \rangle \in \mathbb{C}$ may be negative or non-real (for instance,
     $x = e_0, y = -e_0 \in \mathbb{C}^2$ satisfy $\langle x, y \rangle = -1 \ne 1 = \|x\|\,\|y\| \cos \angle_{x,y}$).
- **Lean counterexample declarations** (`Papers/arxiv_2204_07622/ScalarInequalities.lean`):
  - `Papers.arxiv_2204_07622.gamma_sup_ne_cos_at_pi`
  - `Papers.arxiv_2204_07622.exists_complex_inner_ne_norm_mul_cos_innerAngle`
- **Repaired Lean theorems** (`Papers/arxiv_2204_07622/ScalarInequalities.lean`):
  - `Papers.arxiv_2204_07622.isGreatest_gamma_Ioo` (proving $\max_{t \in (0, 1)} \gamma_t(\theta) = |\cos \theta|$ for all $\theta \in \mathbb{R}$) and
    `Papers.arxiv_2204_07622.isGreatest_gamma_Ioo_eq_cos` (recovering $\cos \theta$ on $[0, \pi / 2]$).
  - `Papers.arxiv_2204_07622.cos_innerAngle_mul_norm`,
    `Papers.arxiv_2204_07622.abs_cos_innerAngle_mul_norm`, and
    `Papers.arxiv_2204_07622.cos_realInnerAngle_mul_norm`.

## Source & Attribution

- **Title**: *Operator inequalities via the triangle inequality*
- **Author(s)**: Shigeru Furuichi, Mohammad Sababheh, Hamid Reza Moradi
- **Copyright**: Copyright © 2022 Shigeru Furuichi, Mohammad Sababheh, Hamid Reza Moradi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.07622 (`arXiv:2204.07622v1`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every compiled theorem, proposition, lemma, corollary, and formalizable remark in `arXiv:2204.07622v1`
is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
zero `sorry`s and zero custom axioms or external `megatheorem` assumptions. All paper-specific
definitions and theorems are placed in `namespace Papers.arxiv_2204_07622` and exported by
`Papers/arxiv_2204_07622.lean`.

Key mathematical modeling choices:

- **Arbitrary complex Hilbert spaces**: Operator results are proved for bounded linear operators
  `A : H →L[ℂ] H` on arbitrary (not necessarily finite-dimensional) complex Hilbert spaces
  `[NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]`, using the canonical polar
  decomposition `A = A.polarFactor ∘L A.modulus` as well as arbitrary partial-isometry polar
  factorizations `A = U ∘L A.modulus`, continuous functional calculus real powers `CFC.rpow`, and
  the numerical radius `A.numericalRadius`.
- **Kubo–Ando positive-operator geometric mean**: Section 1 recalls the weighted geometric mean
  $A \sharp_t B = A^{1/2}(A^{-1/2} B A^{-1/2})^t A^{1/2}$ on positive definite operators, while
  Section 2.2 applies $|A|^{2v} \sharp |A^*|^{2(1-v)}$ to general bounded operators $A$ (for which
  $|A|$ need not be invertible). To avoid totalized-inverse degeneracy on singular positive
  operators, `OperatorGeometricMean.lean` defines `operatorWeightedGeomMean` and `operatorGeomMean`
  via the strong-operator monotone limit of $(A + (n+1)^{-1} I) \sharp_t (B + (n+1)^{-1} I)$ as
  $n \to \infty$, proving agreement with the $A^{1/2}(A^{-1/2} B A^{-1/2})^t A^{1/2}$ sandwich
  formula when $A$ is strictly positive (`operatorWeightedGeomMean_eq_rpow_sandwich`) and proving
  the quadratic-form Cauchy–Schwarz bound $\mathrm{Re}\,\langle (A \sharp B) x, x \rangle \le
  \sqrt{\mathrm{Re}\,\langle A x, x \rangle\,\mathrm{Re}\,\langle B x, x \rangle}$ for all
  $0 \le A, B$ (`re_inner_operatorGeomMean_le_sqrt`).
- **Explicit domain guards**: Where closed-form formulas divide by $2 r_t = 2 \min(t, 1-t)$ or
  evaluate $\cot \theta \log((1 + \sin \theta)/(1 - \sin \theta))$, hypotheses such as
  $t \in (0, 1)$ (`reverse_triangle_sub_div_two_mul_minWeight_le`, `gamma_nonneg_and_le_abs_cos`)
  and $\sin \theta \ne 0 \land \cos \theta \ne 0$ (`mu_eq_abs_sin_cot_sq_log`, `mu_eq_cos_cot_log`)
  make nonzero denominators explicit, alongside the cleared-denominator inequality on the full
  closed interval $t \in [0, 1]$ (`norm_convex_combo_le_sub_two_mul_minWeight`) and direct integral
  evaluations of $\mu(\theta)$ at multiples of $\pi / 2$ (`mu_zero`, `mu_pi_div_two`, `mu_pi`,
  `mu_int_mul_pi`).

## Module Structure & Source Correspondence

| Module | Source Coverage (`arXiv:2204.07622v1`) | Principal Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2204_07622/ScalarInequalities.lean` | Section 1 (Eq. (1.2)–(1.4), angle definition) and Section 2.1–2.2 scalar results (Theorem 2.1, Corollary 2.1, Eq. (2.1), Remark 2.1, Lemma 2.1, Eq. (2.2), Proposition 2.1, Corollary 2.2, Corollary 2.3, Theorem 2.3, Remark 2.3, Eq. (2.3), Proposition 2.2) | `minWeight`, `refined_jensen_le`, `hermite_hadamard_bounds`, `norm_half_add_le_integral_and_le_half_add_norm`, `norm_add_le_two_mul_integral_and_le_add_norm`, `innerAngle`, `realInnerAngle`, `mu`, `norm_inner_le_integral_mul_norm_and_le`, `mu_eq_cos_cot_log`, `two_mul_div_sq_add_one_le_log`, `strictAntiOn_mu_Icc_zero_pi_div_two`, `strictMonoOn_mu_Icc_pi_div_two_pi`, `half_le_mu_and_mu_le_one`, `reverse_triangle_sub_div_two_mul_minWeight_le`, `gamma`, `isGreatest_gamma_Ioo`, `reverse_cauchy_schwarz_gamma`, `antitoneOn_gamma_Icc_zero_pi_div_two`, `monotoneOn_gamma_Icc_pi_div_two_pi`, `hasDerivAt_gamma` |
| `Papers/arxiv_2204_07622/OperatorGeometricMean.lean` | Section 1 weighted geometric mean formula ($A \sharp_t B$) and Section 2.2 positive-operator geometric-mean quadratic-form inequality | `posDefWeightedGeomMean`, `posDefWeightedGeomMean_eq_rpow_sandwich`, `operatorWeightedGeomMean`, `operatorGeomMean`, `operatorWeightedGeomMean_eq_rpow_sandwich`, `operatorGeomMean_eq_geometricMean`, `operatorWeightedGeomMean_symm`, `operatorWeightedGeomMean_mono`, `two_smul_operatorGeomMean_le_add`, `re_inner_operatorGeomMean_le_sqrt`, `exists_non_isUnit_operatorGeomMean_self_ne_zero` |
| `Papers/arxiv_2204_07622/OperatorInequalities.lean` | Section 2.2 operator inequalities (Theorem 2.2, Corollary 2.4, Remark 2.2, Corollary 2.5), `[π / 2, π]` vacuity/repair analysis, and concrete Hilbert-space witnesses | `polarInnerAngle`, `polarRealInnerAngle`, `inner_apply_eq_inner_rpow_modulus`, `norm_inner_apply_le_mu_mul_sqrt_of_polar`, `norm_inner_apply_le_mu_mul_sqrt`, `numericalRadius_le_mu_div_two_norm_add_of_polar`, `numericalRadius_le_mu_div_two_norm_add`, `numericalRadius_eq_half_norm_of_polarInnerAngle_eq_pi_div_two`, `cos_mul_norm_operatorGeomMean_le_numericalRadius_of_polar`, `cos_mul_norm_operatorGeomMean_le_numericalRadius`, `cos_mul_norm_geometricMean_le_numericalRadius`, `norm_realPart_le_mu_div_two_norm_add_of_realInnerAngle`, `abs_cos_mul_norm_operatorGeomMean_le_numericalRadius_of_realInnerAngle`, `exists_infiniteDim_joint_witness_corollaries`, `exists_strict_mixed_schwarz_refinement` |

## Concrete Witnesses & Non-Vacuity

- **Infinite-dimensional $\ell^2(\mathbb{Z}, \mathbb{C})$ operator witness**
  (`shiftOp_witness_corollaries`, `exists_infiniteDim_joint_witness_corollaries`): constructs the
  invertible non-self-adjoint shifted bilateral shift $A = 3 I + S$ on `lp (fun _ : ℤ ↦ ℂ) 2` and
  verifies that every unit vector $x$ simultaneously satisfies $0 < \theta_x < \frac{5\pi}{12} \le \frac{\pi}{2}$
  for $A$ at $v = 0$ (`polarInnerAngle`) and $\frac{\pi}{2} \le \frac{7\pi}{12} < \tilde{\theta}_x < \pi$
  for $-A$ at $v = 0$ (`polarRealInnerAngle`), with strictly positive geometric-mean norms and
  cosine factors.
- **Singular positive-operator geometric mean witness**
  (`exists_non_isUnit_operatorGeomMean_self_ne_zero`): verifies that a rank-one orthogonal
  projection $P$ on `EuclideanSpace ℂ (Fin 2)` satisfies $0 \le P$, $\neg \mathrm{IsUnit}\,P$,
  $P \ne 0$, and $P \sharp P = P$.
- **Strict mixed Schwarz refinement witness** (`exists_strict_mixed_schwarz_refinement`): exhibits
  vectors in `EuclideanSpace ℂ (Fin 2)` with $0 < |\langle A x, y \rangle|$ where the factor
  $\mu(\theta) < 1$ strictly sharpens Kato's mixed Schwarz bound.
