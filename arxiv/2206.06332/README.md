# On the Algebraic Foundation of the Mandelbulb (`arXiv:2206.06332v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vanessa Boily and Dominic Rochon, *On the Algebraic Foundation of the Mandelbulb* (`arXiv:2206.06332v3`; *Fractals*, Vol. 31, No. 5, 2023), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

All theorem and lemma statements in `Article_Final_05.tex` (`arXiv:2206.06332v3`, *On the Algebraic Foundation of the Mandelbulb* by Vanessa Boily and Dominic Rochon) are valid and formally proved under standard Lean axioms. Two intermediate algebraic steps inside proofs in Section 4 contain minor inaccuracies that do not affect the truth of the stated theorems; both are recorded below with compiling counterexamples in `Papers/arxiv_2206_06332/VariationsAndErrata.lean`.

### 1. Intermediate Binomial Inequality in the Proof of Lemma 4 (Section 4.2, line 875)

- **Source location**: `Article_Final_05.tex` (`arXiv:2206.06332v3`), Section 4.2, proof of Lemma 4, lines 873–877.
- **Note**: For $m \ge 2$, the proof estimates the binomial expansion of $(2^{1/(m-1)} + \delta)^m - 2^{1/(m-1)}$ by writing
  $$2^{m/(m-1)} + \binom{m}{1}2\delta - 2^{1/(m-1)} \ge 2^{1/(m-1)}(2^m - 1) + 2m\delta.$$
  Since $2^{m/(m-1)} = 2^{1 + 1/(m-1)} = 2 \cdot 2^{1/(m-1)}$, the difference of the first and last terms is $2^{1/(m-1)}(2 - 1) = 2^{1/(m-1)}$ rather than $2^{1/(m-1)}(2^m - 1)$. For $m = 2$, the actual difference is $2^2 - 2^1 = 2$, whereas $2^1(2^2 - 1) = 6$.
- **Resolution & Counterexample**: Because $2^{1/(m-1)} > 1$ for every $m \ge 2$, the true difference $2^{1/(m-1)}$ already satisfies the concluding lower bound $2^{1/(m-1)} + 2m\delta$, and Lemma 4 holds unconditionally for all $m \ge 2$. In `Papers/arxiv_2206_06332/SphericalMandelbrot.lean` (`norm_iterate_sphericalMultibrotMap_add_ge`), Lemma 4 is proved directly via Bernoulli's inequality. The failure of the intermediate inequality at $m = 2$ is formalized in `Papers.arxiv_2206_06332.mlemma_intermediate_step_counterexample`.

### 2. Inductive Spherical Representation Invariant in the Proof of Theorem 15 (Section 4.3, lines 1103–1168)

- **Source location**: `Article_Final_05.tex` (`arXiv:2206.06332v3`), Section 4.3, proof of Theorem 15, lines 1103–1168.
- **Note**: For $q = ak + bi + cj$ with $(b, c) \neq (0, 0)$, the proof inducts on the claim that every iterate $Q_q^{(n)}(0)$ admits a spherical representation
  $$Q_q^{(n)}(0) = \rho_n\left[k\cos\phi_n + \sin\phi_n\left(\frac{bi + cj}{\sqrt{b^2 + c^2}}\right)\right]$$
  with $\rho_n \ge 0$, $\phi_n \in [0, \pi]$, and fixed azimuthal angle $\theta$ satisfying $(\cos\theta, \sin\theta) = (b, c)/\sqrt{b^2 + c^2}$. In the canonical spherical representation ($\phi_n \in [0, \pi]$, so $\sin\phi_n \ge 0$), whenever the $(i, j)$-coefficient $\rho_m^2 \sin(2\phi_m) + \rho_1 \sin\phi_1$ becomes negative, the azimuthal angle $\theta$ shifts by $\pi$ rather than remaining invariant. Specifically, for $q = i - k$ ($a = -1, b = 1, c = 0$, so $\sqrt{b^2 + c^2} = 1$), we have $\theta(q) = 0$, while $Q_q^{(2)}(0) = -i - k$ has $\theta(Q_q^{(2)}(0)) = \pi$ and admits no representation $\rho_2(k\cos\phi_2 + \sin\phi_2\,i)$ with $\rho_2 \ge 0$ and $\phi_2 \in [0, \pi]$.
- **Resolution & Counterexample**: Theorem 15 itself is completely valid: the coordinate-swap linear isometry $\Phi(a + bi + cj) = ak + bi + cj$ (`swapOneK`) conjugates the quadratic map $p \mapsto p^2 + c$ on $\mathbb{H}(1, i, j)$ directly to $q \mapsto q \times_s^{(2,1)} q + \Phi(c)$ on $\mathrm{Im}\,\mathbb{H}$. In `Papers/arxiv_2206_06332/VariationsAndErrata.lean` (`iterate_sphericalVarMap_two_one_eq`, `mem_sphericalVarMandelbrotSet_two_one_iff`, and `quatSlice_one_ij_image_eq_sphericalVarMandelbrotSet_two_one`), Theorem 15 is proved directly in Cartesian coordinates without requiring $\theta$-invariance. The counterexample at $q = i - k$, $n = 2$ is formalized in `Papers.arxiv_2206_06332.spher21_proof_invariant_counterexample`.

## Source & Attribution

- **Title**: On the Algebraic Foundation of the Mandelbulb
- **Authors**: Vanessa Boily, Dominic Rochon
- **Copyright**: Copyright © 2022 Vanessa Boily and Dominic Rochon (retained under the Creative Commons Attribution 4.0 International License)
- **Source**: https://arxiv.org/abs/2206.06332 (`arXiv:2206.06332v3`), DOI: https://doi.org/10.1142/S0218348X23500627, published in *Fractals*, Vol. 31, No. 5 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/ (legal text: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source paper is licensed without warranties of any kind; see Section 5 of the CC BY 4.0 legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2206_06332.lean`, `Papers/arxiv_2206_06332/*.lean`, and `README.md`) is an AI-generated adapted work translating the definitions, theorem statements, and proofs of the preprint into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, lemmas, theorems, and algebraic counterexamples in Sections 1–4 of `Article_Final_05.tex` (`arXiv:2206.06332v3`) under standard Lean axioms:

- **Section 1 (Quaternions, rotations, and spherical coordinates)**: polar representation and uniqueness of polar angle $\phi \in [0,\pi]$ for quaternions with nonzero vector part, the quaternionic De Moivre formula (Theorem 1), conjugation rotation by unit quaternions (Theorem 2), and the unique spherical coordinate system $(\rho, \theta, \phi) \in [0,\infty) \times [0,2\pi) \times [0,\pi]$ on $\mathrm{Im}\,\mathbb{H}$.
- **Section 2 (Spherical product of pure quaternions)**: definition of $\times_s$ on $\mathrm{Im}\,\mathbb{H}$, proof that $(\mathrm{Im}\,\mathbb{H}, \times_s)$ is a commutative unital magma with two-sided identity $k$, classification of invertible elements as $c k$ for $c \in \mathbb{R}^*$ with unique inverse $c^{-1} k$, and the explicit witness $(j \times_s q_1) \times_s q_1 = -j \neq -k = j \times_s (q_1 \times_s q_1)$ for $q_1 = \frac{\sqrt{2}}{2} j - \frac{\sqrt{2}}{2} k$ showing non-associativity.
- **Section 3 (Quaternionic Mandelbrot set and 3D slices)**: definitions of $\mathcal{M}_{\mathbb{H}}$, 3D subspaces $\mathbb{H}(\mathbf{i}_k, \mathbf{i}_l, \mathbf{i}_m)$, and slices $\mathcal{H}(\mathbf{i}_k, \mathbf{i}_l, \mathbf{i}_m)$; reduction $q \in \mathcal{M}_{\mathbb{H}} \iff q_0 + \rho i \in \mathcal{M}$ (Theorem 5); axial rotation symmetry of $\mathcal{H}(1,i,j)$, $\mathcal{H}(1,i,k)$, and $\mathcal{H}(1,j,k)$ around the real axis (Theorem 6); and closed-ball containment of the Metasphere $\mathcal{H}(i,j,k)$ (Theorem 7) with sharp attained outer radius $R = \max \{x \ge 0 \mid x i \in \mathcal{M}\} \in [1, 2]$.
- **Section 4 (Spherical Mandelbrot set, generalized Mandelbulb, and parameter variations)**: spherical powers $sp_n$, spherical polynomials, $\mathcal{M}_{\mathrm{Im}\,\mathbb{H}}$ and $\mathcal{M}_{\mathrm{Im}\,\mathbb{H}}^m$ ($m \ge 2$), escape-rate lower bounds (Lemmas 1–4), bounding spheres of radii $2$ and $2^{1/(m-1)}$ (Theorems 9 and 11), escape-time characterizations (Theorems 10 and 12), two-parameter variations $\times_s^{(a,b)}$ and $\mathcal{M}_{\mathrm{Im}\,\mathbb{H}}^{(a,b)}$ (including the Goldenbulb $\mathcal{M}_{\mathrm{Im}\,\mathbb{H}}^{(\varphi, 2)}$), dynamical equivalence of the $z = 0$ slice of $\mathcal{M}_{\mathrm{Im}\,\mathbb{H}}^{(1,2)}$ with $\mathcal{M}$ (Theorem 13), the quaternionic conjugation formula for $\times_s^{(1,2)}$ (Theorem 14), and dynamical equivalence between $\mathcal{M}_{\mathrm{Im}\,\mathbb{H}}^{(2,1)}$ and $\mathcal{H}(1,i,j)$ (Theorem 15).

Numerical escape-time visualizations rendered in Python and Mandelbulb 3D (Figures 1–11) are illustrative plots rather than mathematical theorem statements and lie outside the formal scope; two minor intermediate proof discrepancies in the source (whose theorem statements remain valid) are documented in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2206_06332.lean` — root umbrella importing all formalization modules.
- `Papers/arxiv_2206_06332/Preliminaries.lean` — Section 1 (`PureQuat`, basis units, Theorem 1, Theorem 2, `arctan2Nonneg`, `sphericalRho`/`Theta`/`Phi`, `fromSpherical`, reconstruction and uniqueness).
- `Papers/arxiv_2206_06332/SphericalProduct.lean` — Section 2 (`sphericalMul`, commutative unital magma structure with identity `pureK`, invertibility classification, and non-associativity proof).
- `Papers/arxiv_2206_06332/QuaternionicMandelbrot.lean` — Section 3 (`quatMandelbrotSet`, `quatSubspace`, `quatSlice`, Theorem 5, Theorem 6, and sharp closed-ball containment of $\mathcal{H}(i,j,k)$).
- `Papers/arxiv_2206_06332/SphericalMandelbrot.lean` — Sections 4.1–4.2 (`sphericalPow`, `SphericalPolynomial`, `sphericalMandelbrotSet`, `sphericalMultibrotSet`, norm identities, escape bounds, bounding spheres, and escape-time characterizations).
- `Papers/arxiv_2206_06332/VariationsAndErrata.lean` — Section 4.3 (`sphericalVarSq`, `sphericalVarMandelbrotSet`, `goldenbulbSet`, $z = 0$ slice equivalence for $\mathcal{M}_{\mathrm{Im}\,\mathbb{H}}^{(1,2)}$, Theorem 14, Theorem 15, non-vacuity witnesses, and formalization notes counterexamples).
