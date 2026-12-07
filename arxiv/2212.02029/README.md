# Formalization of *The LG Fibration* (`arXiv:2212.02029`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Daniel Livschitz and Weiqing Gu, *The LG Fibration* (`arXiv:2212.02029`, `main.tex`), verified against standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry` or external axioms.

## Source & Attribution

- **Title**: *The LG Fibration*
- **Author(s)**: Daniel Livschitz, Weiqing Gu
- **Copyright**: Copyright © 2022 Daniel Livschitz, Weiqing Gu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.02029 (`arXiv:2212.02029v1`); arXiv math.DG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (including [Formalization Notes](#formalization-notes)) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

This formalization covers all definitions, algebraic identities, constructions, worked examples, and mathematical claims across Sections 2–6 of `main.tex` (with Section 1 introduction and Section 7 conclusion consisting of motivating prose and future outlook). Several local statement discrepancies in the preprint are explicitly disproved by verified counterexamples and proved in sharply repaired form (see [Formalization Notes](#formalization-notes)):

- **Reusable Canonical Infrastructure**:
  - [`PaperLib/Algebra/Multicomplex/Rotation.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/Multicomplex/Rotation.lean): standard basis coordinates, Euclidean inner product and norm, the `L¹` Banach algebra `Multicomplex.WithL1Norm`, Euler formula for `NormedSpace.exp`, simple rotation products `Multicomplex.rotProd`, partial factorization theorem, and bijectivity on `Multicomplex.fundamentalDomain`.
  - [`PaperLib/Geometry/Sphere/Polyspherical.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Sphere/Polyspherical.lean): inductive spherical joins (`Geometry.Sphere.polysphericalJoin`), Vilenkin–Klimyk polyspherical coordinates (`Geometry.Sphere.polysphericalCoord`, `polysphericalSphere`), and full-angle box surjectivity.
- **Paper Modules (`Papers.arxiv_2212_02029`)**:
  - [`HopfAndBackground.lean`](Papers/arxiv_2212_02029/HopfAndBackground.lean) (Section 2): literal Hopf map vs. repaired `hopfFibration : S³ → S²` with surjectivity and `S¹` fibers; quaternion conjugation matching `exp (θ • crossProductMatrix u)`; polyspherical bridges; bicomplex units `{1, i, j, ij}` and rotation product `bicomplexRot`.
  - [`LGDefs.lean`](Papers/arxiv_2212_02029/LGDefs.lean) (Shared Definitions): `realModPi`, `s1Sign`, `simpleRotGroup` and canonical `rotAngleOf`, recursive orientations `spPlusVec`/`spFullVec`, dyadic partition `thetaSet1Based`, contraction `contractionGen`, general LG projection `projAngles`/`projGen`, composite `lgGen`, singular locus `singularLocus`, partial torus `partialTorusParam`/`partialTorus`/`torusMap`, and difference function `diffFn`.
  - [`LowDimLG.lean`](Papers/arxiv_2212_02029/LowDimLG.lean) (Section 3): `S_p^3` parametrization and surjectivity, contraction `f3` (`θ₃ = π` boundary case and polar non-uniqueness), `proj3` vs. the literal `arctan (y / x)` formula, half torus `halfTorus` and bijection `h3`/`h3Inv` (`1 ≤ a₂`), limit `mu3`, and the low-dimensional commutative diagram for `lg3`.
  - [`HighDimRotAndContraction.lean`](Papers/arxiv_2212_02029/HighDimRotAndContraction.lean) (Sections 4.1–4.2): simple rotation group `S^{2^n - 1}_{G_n}`, inductive partial-factorization equality, high-dimensional `S^{2^n - 1}_p` surjectivity, worked `S⁷ → S⁷_{G_3}` example, dyadic partition correctness (`thetaSet1Based_biUnion_eq_Icc`), and surjectivity of `contractionGen`.
  - [`GeneralLGAndBijectivity.lean`](Papers/arxiv_2212_02029/GeneralLGAndBijectivity.lean) (Sections 4.3–4.4): basis-sum representation and surjectivity of `projGen` for `1 ≤ n`, `n = 2, 3` examples, proof that `singularLocus n` (`B_n`) has Haar/volume measure zero (`measure_singularLocus_eq_zero`), explicit inverse `projGenInv`, bijection onto `regularImage n` (`projGen_bijOn_regularImage`), pole omission `e_n ∉ projGen n '' (singularLocus n)ᶜ` for `n ≥ 2`, and singular-fiber grouping counterexample and repair.
  - [`PartialTorusAndDiagram.lean`](Papers/arxiv_2212_02029/PartialTorusAndDiagram.lean) (Section 4.5): recursive partial torus `partialTorus`, `n ≥ 3` non-injectivity witness (`a = ![1, 2, 2]`) and general theorem (`torusMap_not_injective_of_three_le`), sharp radii repair `TorusRadiiValid` with explicit inverse `torusMapInv` and bijection `torusMap_bijOn_partialTorus`, limit `tendsto_partialTorusParam_zero`, limit map `muGen`, and full commutative diagram `lgGen_commutative_diagram`.
  - [`DifferenceAndGraphs.lean`](Papers/arxiv_2212_02029/DifferenceAndGraphs.lean) (Sections 5–6): multicomplex inner product `∏ cos(α_k - β_k)`, exact `n = 2` difference formula and vanishing equivalence, general-`n` vanishing criteria with `n = 3` sharpness witness, parametric curve `lgParamCurve` continuity (`continuous_lgParamCurve`), exact non-differentiability locus `{0, π}` yielding `1` vs. `2` corner points (`lgParamCurve_nonDiff_image_odd_ncard`, `lgParamCurve_nonDiff_image_even_ncard`), and `XY` rose-curve outer petal counts `a` (odd `a`) vs. `2 * a` (even `a`) (`roseTips_odd_ncard`, `roseTips_even_ncard`).

All mathematical diagrams and geometric visualizations in the source (`Torus.png` at `main.tex:416`, commutative diagrams at `main.tex:215-230, 1008-1023`, and parametric/rose curves at `main.tex:1151-1209`) were inspected alongside the compiled TeX and correspond directly to the formalized maps, corner counts, and petal counts above.

## Verification

Root umbrella module [`Papers/arxiv-2212.02029.lean`](Papers/arxiv_2212_02029/) exports all seven paper modules:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2212_02029'
lake exe axioms --module 'Papers.arxiv_2212_02029'
```

## Formalization Notes

This document records statement discrepancies identified while formalizing Daniel Livschitz and Weiqing Gu, *The LG Fibration* (`arXiv:2212.02029`, `main.tex`), together with Lean 4 counterexamples verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and sharp repairs used in the formalization.

---

### 1. Hopf Fibration Formula Sign and Polyspherical Mismatch (`main.tex:64-75`, Section 2.1)

- **Source statement**: Definition *Hopf Fibration* writes
  $$H(a,b,c,d) = \bigl(a^2+b^2-c^2-d^2,\; 2(ad-bc),\; 2(ac-bd)\bigr)$$
  and asserts that in polyspherical coordinates $(a,b,c,d) = (\cos\theta_1\cos\theta_3, \sin\theta_1\cos\theta_3, \cos\theta_2\sin\theta_3, \sin\theta_2\sin\theta_3)$ it evaluates to
  $$\bigl(\cos(2\theta_3),\; -\sin(2\theta_3)\sin(\theta_1-\theta_2),\; -\sin(2\theta_3)\cos(\theta_1+\theta_2)\bigr).$$
- **Discrepancy**: The `-bd` sign in the third coordinate produces the squared-norm defect $\|H(x)\|^2 = \|x\|^4 - 16abcd$ (`Papers.arxiv_2212_02029.hopfFibrationPaper_norm_sq`). Consequently, $x = \frac{1}{2}(1,1,1,1) \in S^3$ satisfies $H(x) = (0,0,0) \notin S^2$ (`Papers.arxiv_2212_02029.hopfFibrationPaper_not_mem_sphere_witness`), and at $(\theta_1,\theta_2,\theta_3) = (0,0,\pi/4)$ the Cartesian formula yields $(0,0,1)$ whereas the stated polyspherical right-hand side (`hopfPaperPolysphericalRHS`) yields $(0,0,-1)$ (`Papers.arxiv_2212_02029.hopfFibrationPaper_polyspherical_ne_witness`).
- **Repair**: Changing the third coordinate to $2(ac + bd)$ defines `hopfFibrationVec` / `hopfFibration : S³ → S²`, which satisfies $\|H(x)\|^2 = \|x\|^4$ (`norm_sq_hopfFibrationVec`), evaluates in polyspherical coordinates to $(\cos(2\theta_3), -\sin(2\theta_3)\sin(\theta_1-\theta_2), \sin(2\theta_3)\cos(\theta_1-\theta_2))$ (`hopfFibration_polyspherical`), maps $S^3$ surjectively onto $S^2$ (`surjective_hopfFibration`), and admits exact $S^1$ fibers (`hopfFibration_circle_fiber`).

---

### 2. Motivating `arctan(y / x)` Projection Sign (`main.tex:342`, Section 3.2)

- **Source statement**: The motivating formula for $\mathbf{P}(x + iy + jz + ijw)$ uses the angle $\tan^{-1}(y/x)$ inside the modular sign factor $e^{i(\alpha - (\alpha \bmod \pi))}\sqrt{z^2+w^2}$ (`proj3PaperArctan`).
- **Discrepancy**: Because the principal branch $\arctan(y/x) \in (-\pi/2, \pi/2)$ takes negative values in the second quadrant and positive values in the third quadrant, `proj3PaperArctan` flips the sign of the third coordinate relative to Definition 3.3 (`proj3`, `main.tex:374-387`) whenever $\theta \in (\pi/2,\pi) \cup (\pi, 3\pi/2)$ and $\psi \in (0,\pi)\setminus\{\pi/2\}$ (`Papers.arxiv_2212_02029.proj3PaperArctan_ne_proj3`). At $(\theta,\psi) = (3\pi/4, \pi/4)$, `proj3PaperArctan` returns $-\sqrt{2}/2$ in the third coordinate while `proj3` returns $+\sqrt{2}/2$ (`Papers.arxiv_2212_02029.proj3PaperArctan_ne_witness`).
- **Repair**: Definition 3.3 itself uses the fundamental-domain angle $\theta \in [0, 2\pi)$ rather than $\arctan(y/x)$, which is faithfully formalized as `proj3` (`proj3_bicomplexRot`, `surjective_proj3`).

---

### 3. Fiber Grouping Identity on the Singular Locus $\mathbb{B}_n$ (`main.tex:892`, Section 4.4)

- **Source statement**: For $1 < m \le n$ and $\theta_m = \pi/2$, the paper states
  $$\mathbf{P}\Bigl(\prod_{k=1}^{m-1} e^{i_k \theta_k} \cdot e^{i_m \pi/2} \cdot \prod_{\ell=m+1}^n e^{i_\ell \theta_\ell}\Bigr) = \mathbf{P}\Bigl(e^{i_m \pi/2} \cdot \prod_{\ell=m+1}^n e^{i_\ell \theta_\ell}\Bigr).$$
- **Discrepancy**: Dropping the first factor $e^{i_1 \theta_1}$ changes the modular sign factor $(-1)^{\lfloor \theta_1/\pi \rfloor}$ to $+1$. For every $n \ge 2$, $1 < m \le n$, $\theta_m = \pi/2$, and $\theta_1 \in [\pi, 2\pi)$, the two sides are negatives of each other (`Papers.arxiv_2212_02029.projGroupingPaper_neg_of_pi_le`), witnessed concretely at $n = 2, m = 2, (\theta_1,\theta_2) = (3\pi/2, \pi/2)$ where the left-hand side is $-e_2$ and the right-hand side (`projGroupingPaperRHS`) is $+e_2$ (`Papers.arxiv_2212_02029.projGroupingPaper_ne_witness`).
- **Repair**: Retaining $e^{i_1\theta_1}$ while zeroing intermediate angles $\theta_k = 0$ for $1 < k < m$ gives a valid grouping identity on the fundamental domain (`Papers.arxiv_2212_02029.projGen_singular_grouping_repaired`).

---

### 4. Non-Uniqueness of $\mathbb{T}^n_{2^{1-n}}$ and Non-Injectivity of $h$ for $n \ge 3$ (`main.tex:963-974`, Section 4.5)

- **Source statement**: Under the general standing hypothesis $a_k \ge 1$ ($1 < k \le n$), Section 4.5 states that every element in $\mathbb{T}^n_{2^{1-n}}$ has a unique angle representation for $\theta_1 \in [0, 2\pi)$, $\theta_k \in [0,\pi)$, and that $h : \mathbb{S}^{2^n-1}_{\mathbb{G}_n} \to \mathbb{T}^n_{2^{1-n}}$ (`torusMap`) is globally bijective.
- **Discrepancy**: While true for $n = 2$ with any $a_2 \ge 1$ (`h3_bijOn`), uniqueness and injectivity fail for every $n \ge 3$ whenever any middle radius satisfies $a_2 > 1$ (in 0-based indexing $1 < a_1$ and $1 \le a_2$; `Papers.arxiv_2212_02029.torusMap_not_injective_of_three_le`). Concretely, for $n = 3$ and $a = (1, 2, 2)$, the two distinct fundamental-domain tuples $\theta = (0, \arccos(-7/8), \arccos(2/3))$ and $\varphi = (0, \arccos(1/4), \arccos(-2/3))$ both map to $(3, 0, \sqrt{15}/3, \sqrt{5}/3)$ (`Papers.arxiv_2212_02029.partialTorus_three_not_injOn_witness`).
- **Repair**: Adding the sharp hypothesis `Papers.arxiv_2212_02029.TorusRadiiValid n a`—requiring middle radii $a_k = 1$ for $1 < k < n$ (1-based) and $a_n \ge 1$ (which holds automatically for $n = 2, a_2 \ge 1$ and for constant radii $a_k = 1$ in all dimensions)—makes `torusMap n a` injective with explicit left/right inverse `torusMapInv` (`torusMapInv_torusMap`, `torusMap_torusMapInv`, `torusMap_injective_of_valid`, `torusMap_bijOn_partialTorus`) and yields the general commutative diagram (`lgGen_commutative_diagram`).

---

### 5. Additional Precision Notes on Domains, Codomains, and Higher-Dimensional Criteria

- **Exact regular image of $\mathbf{P}$ (`main.tex:877`, Section 4.4)**: On $\mathbb{S}^{2^n-1}_{\mathbb{G}_n} \setminus \mathbb{B}_n$ (where $\theta_m \neq \pi/2$ for $1 < m \le n$), `projGen n` maps bijectively onto `regularImage n = {y ∈ S^n | y_0 ≠ 0 ∨ y_1 ≠ 0}` (`projGen_bijOn_regularImage`, `projGen_image_compl_singularLocus`). For $n \ge 2$, this regular image strictly omits the poles $\pm e_n \in S^n$ (`Papers.arxiv_2212_02029.not_mem_projGen_compl_singularLocus_last`), whereas for $n = 1$, $\mathbb{B}_1 = \emptyset$ and `projGen 1` is globally bijective (`bijective_projGen_one`).
- **Parametric domain of the contraction $f$ (`main.tex:250, 691`, Sections 3.1 and 4.2)**: Because `spFullVec n` collapses collapsed coordinates at polar strata (such as $\theta_3 = 0$ on $S^3$), `f3` and `contractionGen` are well-defined on the polyspherical parameter box `spFullBox n` rather than factoring uniquely through ambient Euclidean coordinates (`Papers.arxiv_2212_02029.f3_polar_nonunique_witness`).
- **Difference-function vanishing for $n \ge 3$ (`main.tex:1102, 1109`, Section 5)**: In dimension $n = 2$, $\sin(\alpha_2)\sin(\beta_2) = 0$ or $\cos(\alpha_1 - \beta_1) = (-1)^{\lfloor \alpha_1/\pi \rfloor + \lfloor \beta_1/\pi \rfloor}$ characterizes $D = 0$ (`diffFn_two_eq_zero_iff`). For $n \ge 3$, matching the first-angle condition alone no longer forces $D = 0$ unless intermediate angles $1 < k < n$ also agree (`diffFn_three_cos_sub_eq_s1Sign_mul_ne_zero_witness` vs. `diffFn_eq_zero_of_cos_sub_eq_s1Sign_mul`). Similarly, `tendsto_partialTorusParam_zero` holds on the stated domain `θ ∈ Multicomplex.fundamentalDomain n` (`main.tex:978`, since `partialTorusParam` uses a single $s_1(\theta_1)$ sign for $k \ge 2$) and unconditionally on `simpleRotGroup n` (`tendsto_torusMap_zero`).
- **Minor display typos corrected locally in source**: `main.tex:920` omits the index $n$ on $a_k + \cos(\theta_k)$ in the heuristic tuple display before writing the exact formula with $a_n + \cos(\theta_n)$ at `main.tex:925-935`, and `main.tex:1068` prints $e_2$ in the $e_1$ term of $\mathbf{P}(w_2)$ before using the correct $e_1$ coordinate in the inner product at `main.tex:1079`. Both downstream calculations in the paper already match the corrected expressions.
