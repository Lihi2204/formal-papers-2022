# Bent Functions and Strongly Regular Graphs (`arXiv:2212.11325v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following compiled-source discrepancies in Valentino Smaldore, *Bent functions and strongly regular graphs* (`arXiv:2212.11325v2`, `main.tex`) were identified during formalization, verified via compiling counterexamples on canonical carriers, and paired with sharp amended statements.

1. **Coset connected components vs. vertex count in Section 3 (`main.tex` line 86)**:
   - *Compiled statement*: After fixing the vertex set $V(G_f) = \mathbb{Z}_2^n$ on line 85, line 86 writes that $G_f$ has "$2^{n - \dim \langle \Omega_f \rangle}$ vertices which are the cosets of $\langle \Omega_f \rangle$ in $\mathbb{Z}_2^n$".
   - *Discrepancy & counterexample*: On $\mathbb{Z}_2^1$ with $f(x) = x_0$, $|V(G_f)| = |\mathbb{Z}_2^1| = 2 \neq 1 = 2^{1 - \dim \langle \Omega_f \rangle}$, whereas $G_f$ has $1$ connected component (`boolCayleyGraph_card_verts_ne_coset_count_fin1` in `CayleySpectrum.lean`).
   - *Repair*: As in Bernasconi & Codenotti (`[srg1]`, p. 347), the cosets of $\langle \Omega_f \rangle$ in $\mathbb{Z}_2^n$ are the *connected components* of $G_f$, of cardinality $2^{n - \dim \langle \Omega_f \rangle}$ (`connectedComponentEquivQuotient` and `card_connectedComponent_boolCayleyGraph` in `CayleySpectrum.lean`).

2. **Connected non-completeness guard, eigenvalue multiplicity sign, and vertex-count identity for strongly regular graphs (`main.tex` lines 115–122)**:
   - *Compiled statement*: For a strongly regular graph $\mathrm{srg}(v, k, \lambda, \mu)$, lines 115–119 state that $G$ has three distinct eigenvalues $k, \theta_1, \theta_2$ of multiplicities $1, m_1, m_2$ with numerator $2k - (v - 1)(\lambda - \mu)$ in $m_1, m_2$, and line 122 writes $v = 1 + m_1 \theta_1 + m_2 \theta_2$.
   - *Discrepancy & counterexamples*:
     - Disconnected SRGs ($\mu = 0$), such as the matching graph $\mathrm{srg}(4, 1, 0, 0)$ of $f(x) = x_0 x_1$ on $\mathbb{Z}_2^2$, have principal eigenvalue $k = 1$ of multiplicity $\ge 2 \neq 1$ (`disconnected_srg_fin2_multiplicity_counterexample` in `StronglyRegular.lean`), and complete graphs ($k + 1 = v$) have only two distinct eigenvalues.
     - On the connected non-complete 5-cycle $C_5$ (`SimpleGraph.cycleGraph 5`, $\mathrm{srg}(5, 2, 0, 1)$), $m_1 = m_2 = 2$, whereas the printed numerator $2k - (v - 1)(\lambda - \mu) = 8$ gives $m_1 = 2 - 4 / \sqrt{5} \neq 2$ (`cycleGraph_five_multiplicity_minus_sign_counterexample`), and $1 + m_1 \theta_1 + m_2 \theta_2 = 1 - k = -1 \neq 5$ since $\mathrm{tr}(A) = k + m_1 \theta_1 + m_2 \theta_2 = 0$ (`cycleGraph_five_vertex_trace_formula_counterexample` in `StronglyRegular.lean`).
   - *Repair*: As in Brouwer & Van Maldeghem (`[brvan]`, Theorem 1.1.1), under $0 < \mu$ and $k + 1 < v$ (`srg_spectrum_summary` and `srg_params_from_spectrum`), the multiplicity numerators carry $+$, namely $2k + (v - 1)(\lambda - \mu)$, while line 122 separates into $v = 1 + m_1 + m_2$ (total multiplicity) and $k + m_1 \theta_1 + m_2 \theta_2 = 0$ (zero trace).

3. **Looplessness ($f(0) = 0$) and imprimitive Cayley graphs in the bent–SRG correspondence (`main.tex` lines 82, 144–158, and 229–231)**:
   - *Compiled statement*: Line 82 drops $0 \notin \Omega_f$ to allow loops in Section 3, after which lines 144–158 and 229–231 state that $G_f$ is a strongly regular graph with $\lambda = \mu$ (and has the two parameter sets of Proposition 4.7) if and only if $f$ is bent, and similarly for $\mathrm{Cay}(\mathbb{Z}_2^n, \bigtriangleup_{i \in I} \Omega_i)$ of an $(n,m)$-bent function $F$.
   - *Discrepancy & counterexamples*: Strongly regular graphs in Section 4 (`main.tex` line 106, following `[brvan]` and Bernasconi–Codenotti–VanderKam `[srg2]`) are loopless simple graphs.
     - When $f(0) = 1$, e.g. $f(x) = x_0 x_1 + x_2 x_3 + 1$ on $\mathbb{Z}_2^4$ (or $F'(x) = F(x) + (1, 0)$ for a $(4,2)$-bent function at $I = \{0\}$), $f$ is bent ($Nl(f) = 6$), but its loopless Cayley graph has degree $|\Omega_f \setminus \{0\}| = 9$ and is $\mathrm{srg}(16, 9, 4, 6)$ with $\lambda = 4 \neq 6 = \mu$ (`bent_loop_counterexample_fin4` in `StronglyRegular.lean` and `not_isSRGWith_vecBentFourTwoShifted_singleton_zero` in `VectorialBent.lean`).
     - Conversely, in `[srg2]` Theorem 3 (`main.tex` lines 148–150), even with $f(0) = 0$ on $\mathbb{Z}_2^4$, the disconnected matching indicator $f = \mathbf{1}_{\{e_0\}}$ has loopless Cayley graph $8 K_2$, which satisfies $\mathrm{srg}(16, 1, 0, 0)$ ($\lambda = \mu = 0$) despite not being bent (`imprimitive_matching_counterexample_fin4` in `StronglyRegular.lean`; similarly for $k = 0$ and $k = 2^n - 1$ when $n \ge 3$).
   - *Repair*: Requiring $f(0) = 0$ (and $F(0) = 0$ in Section 5) makes `boolCayleyGraph f` loopless with adjacency matrix `boolCayleyMatrix R f`, under which Result 4.5, Proposition 4.7, and Proposition 5.4 hold verbatim (`isSRG_boolCayleyGraph_of_isBent`, `bent_boolCayleyGraph_srg_dichotomy`, `vectorialBent_cayley_symmDiff_isSRG`); for Result 4.6 (`[srg2]` Theorem 3), `StronglyRegular.lean` proves both the full classification across all degrees (`srg_eq_boolCayleyGraph_classification`: $f$ is bent or $k \in \{0, 1, 2^n - 1\}$) and the sharp equivalences for non-trivial degrees $1 < k < 2^n - 1$ (`isBent_iff_nontrivial_srg_boolCayleyGraph`) and `SimpleGraph.IsPrimitiveSRG` (`isBent_iff_isPrimitiveSRG_boolCayleyGraph` for $n \ge 3$).

4. **Parameter entries for $n = 2$ and $n = 4$ in Example 4.8 (`main.tex` lines 168, 173, and 188) and dimension subscript in Section 5 (`main.tex` line 195)**:
   - *Compiled statement*: Line 168 lists $\mathrm{srg}(4, 3, 1, 1)$ for $K_4$ ($n = 2$), line 173 lists $\mathrm{srg}(16, 10, 2, 2)$ for the second $n = 4$ branch, line 188 writes $VO^{\mp}(2n, 2)$ for the affine polar complements on $2^n$ vertices, and line 195 writes $v \in \mathbb{Z}_2^n \setminus \{0\}$ in $nl(F) = \min_v Nl(F \cdot v)$ for $F : \mathbb{Z}_2^n \to \mathbb{Z}_2^m$.
   - *Discrepancy & counterexamples*: In $K_4$ (`⊤ : SimpleGraph (Fin 2 → ZMod 2)`), every adjacent pair has $\lambda = 2 \neq 1$ common neighbors (`not_isSRGWith_complete_fin2_four_three_one_one`), and no graph can satisfy $\mathrm{srg}(16, 10, 2, 2)$ since $10(10 - 2 - 1) = 70 \neq 10 = 2(16 - 10 - 1)$ (`not_isSRGWith_sixteen_ten_two_two` in `BentParameters.lean`). Evaluating Proposition 4.7 at $n = 2$ and $n = 4$ yields $\mathrm{srg}(4, 3, 2, 2)$ (`example_n2_elliptic_srg`) and $\mathrm{srg}(16, 6, 2, 2)$ (`example_n4_hyperbolic_srg`) respectively, matching $(VO^{\mp}(2m, 2))^c$ in ambient dimension $n = 2m$. In Section 5, linear combinations $F \cdot v$ of the $m$ components $f_1, \dots, f_m$ range over nonzero vectors $v \in \mathbb{Z}_2^m \setminus \{0\}$ (`1 ≤ m`, `vecComponentNonlinearity` in `VectorialBent.lean`).

## Source & Attribution

- **Title**: *Bent functions and strongly regular graphs*
- **Author(s)**: Valentino Smaldore
- **Copyright**: Copyright © 2022 Valentino Smaldore (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.11325 (`arXiv:2212.11325v2`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes Valentino Smaldore, *Bent functions and strongly regular graphs* (`arXiv:2212.11325v2`) in Lean 4 inside `namespace Papers.arxiv_2212_11325`. All definitions, intermediate lemmas, cited spectral and graph-theoretic results, propositions, corollaries, and concrete parameter families in Sections 2–5 are proved under standard Lean axioms, with zero external megatheorems and zero unproved hypotheses.

## Canonical Carriers

Canonical shared carriers from `Mathlib` and `PaperLib` are used throughout:

- Boolean cube $(\mathbb{Z}_2)^n$ (`Fin n → ZMod 2`), `dotProduct`, and Hamming distance `hammingDist` (`Mathlib.InformationTheory.Hamming`).
- Normalized Walsh–Fourier analysis and bentness `BooleanFunction.zmodWalshTransform`, `BooleanFunction.zmodAutoCorr`, and `BooleanFunction.IsZModBent` (`PaperLib.Analysis.BooleanFunction.Autocorrelation`).
- Simple graphs, additive Cayley graphs `SimpleGraph.addCayley`, and strongly regular graphs `SimpleGraph.IsSRGWith` (`Mathlib.Combinatorics.SimpleGraph.Cayley`, `Mathlib.Combinatorics.SimpleGraph.StronglyRegular`).
- Spectral strongly regular graph theory `SimpleGraph.HasThreeEigenvalues`, `SimpleGraph.srgDiscriminant`, `SimpleGraph.srgEigPos`, `SimpleGraph.srgEigNeg`, `SimpleGraph.eigenvalueMultiplicity`, and `SimpleGraph.IsPrimitiveSRG` (`PaperLib.Combinatorics.SpectralGraph.StronglyRegular`, `PaperLib.Combinatorics.DivisibleDesignGraph.HoffmanCoclique`).
- Set symmetric difference `symmDiff` (`Mathlib.Order.SymmDiff`), Boolean ring structure `AsBoolRing (Set X)` (`Mathlib.Algebra.Ring.BooleanRing`), set cardinality `Set.ncard` (`Mathlib.Data.Set.Card`), and Boolean additive groups `AddGroup.IsBooleanAddGroup` (`PaperLib.Topology.Algebra.Group.ExtremallyDisconnected`).

## Module Map

- `Papers/arxiv_2212_11325/Defs.lean`: Section 2 and Section 3 definitions — Boolean support $\Omega_f$, linear and affine Boolean functions, nonlinearity $Nl(f)$, bent functions (`IsBent`) and equivalence with `BooleanFunction.IsZModBent`, abstract Fourier transform $f^*$ and Walsh spectrum, group Cayley subsets, Boolean Cayley graphs `boolCayleyGraph` (`SimpleGraph.addCayley`), loop-allowing `(0,1)` Cayley matrices `boolCayleyMatrix`, and character eigenvalues $\lambda_w$.
- `Papers/arxiv_2212_11325/CayleySpectrum.lean`: Section 2 binary-expansion tuple indexing and Section 3 spectral characterizations — character orthogonality and Fourier expansion, Hadamard diagonalization, eigenvector theorem (`\cite[Theorem 1]{srg1}`), largest eigenvalue $\lambda_0 = |\Omega_f|$ with frequency and `charpoly` root multiplicity $2^{n - \dim \langle \Omega_f \rangle}$, coset connected components, matrix rank equal to the number of nonzero Walsh coefficients, and symmetry of the Walsh spectrum (`\cite[Proposition 2]{srg1}`).
- `Papers/arxiv_2212_11325/StronglyRegular.lean`: Section 4 strongly regular graph identities and bent characterizations — fundamental parameter relation $k(k - \lambda - 1) = \mu(v - k - 1)$, three-eigenvalue spectrum and parameter recovery, $\lambda = \mu \iff \theta_1 = -\theta_2$, forward bent-to-SRG theorem (`\cite[Lemma 12]{srg1}`), and converse characterization of non-trivial SRG Cayley graphs (`\cite[Theorem 3]{srg2}`).
- `Papers/arxiv_2212_11325/BentParameters.lean`: Section 4 parameter dichotomy and concrete families — exclusive SRG parameter dichotomy for bent Cayley graphs, hyperbolic and elliptic quadric bent families on $\mathbb{Z}_2^{2m}$, affine polar graph complements $(VO^{\mp}(2m, 2))^c = G_Q$, and explicit instantiations for $n = 2, 4, 6, 8, 10$.
- `Papers/arxiv_2212_11325/SymmetricDifference.lean`: Section 5 set-theoretic and Boolean-group foundations — equivalent formulas for binary symmetric difference, `AddGroup.IsBooleanAddGroup` structure and XOR indicator isomorphism `AsBoolRing (Set X) ≃+ (X → ZMod 2)` on `AsBoolRing (Set X)`, set-collection $n$-ary symmetric difference $\bigtriangleup \mathcal{M}$, and finite indexed symmetric difference $\bigtriangleup_{i \in I} \Omega_i$.
- `Papers/arxiv_2212_11325/VectorialBent.lean`: Section 5 vectorial bent functions — affine vectorial maps $\mathcal{A}_{n,m}$, directional and Hamming nonlinearities $nl(F) \le Nl(F)$, $(n,m)$-bent equivalence with nonzero linear combinations, SRG property of $\mathrm{Cay}(\mathbb{Z}_2^n, \bigtriangleup_{i \in I} \Omega_i)$, and an explicit $(4,2)$-bent realization.
- `Papers/arxiv_2212_11325.lean`: top-level umbrella module exporting the formalization.

Statement discrepancies noted during formalization (with verified counterexamples and adjusted formulations) are recorded in `## Formalization Notes`.
