# Toeplitz Algebras on Generalized Bergman Spaces Converging to Odd Spheres

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Tirthankar Bhattacharyya and Sushil
Singla, *Sequences of operator algebras converging to odd spheres in the quantum Gromov-Hausdorff
distance* (`arXiv:2211.04321v2`, 2023-01-08).

All results in this formalization are proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms, and zero custom
axioms. Two typographical and domain discrepancies in the compiled `v2` preprint (`main.tex:126`
and `main.tex:178`) are refuted by explicit standard-Lean-axiom counterexample theorems and sharply
repaired throughout the formalization, alongside a counterexample confirming the necessity of the
$\mathrm{Lip}(\mathscr{K}(\mathcal{H}_n))$ restriction in `v2` (`main.tex:131`); see
[Formalization Notes](#formalization-notes).

---

## Source & Attribution

- **Title**: *Sequences of operator algebras converging to odd spheres in the quantum
  Gromov-Hausdorff distance*
- **Author(s)**: Tirthankar Bhattacharyya, Sushil Singla
- **Copyright**: Copyright © 2022 Tirthankar Bhattacharyya, Sushil Singla (retained under CC BY 4.0).
- **Source**: [`https://arxiv.org/abs/2211.04321`](https://arxiv.org/abs/2211.04321) (`arXiv:2211.04321v2`,
  `math.OA`, submitted 2022-11-08, updated 2023-01-08; tracked LaTeX source in `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  ([`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/),
  legal code:
  [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see `https://creativecommons.org/licenses/by/4.0/legalcode`).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the `arXiv:2211.04321v2` source preprint.
  Mathematical definitions, statements, and proofs have been translated and formalized in Lean 4,
  with explicit counterexamples and sharp repairs applied to compiled discrepancies documented under
  [Formalization Notes](#formalization-notes).
- **Non-Endorsement**: No endorsement by or affiliation with the original authors or copyright
  holders is implied.

---

## Scope

- **Pinned version**: `arXiv:2211.04321v2` (`2023-01-08`, `main.tex`).
- **Source discrepancies (disproved & sharply repaired)**:
  1. `main.tex:126`: Real-matrix-entry restriction in $\mathrm{Lip}(\mathscr{K}(\mathcal{H}_n))$
     refuted by [`Papers.arxiv_2211_04321.erratum1_disproof_realEntry_not_dense`](Papers/arxiv_2211_04321/ToeplitzCQMS.lean)
     (with non-vacuity [`Papers.arxiv_2211_04321.erratum1_nonvacuity`](Papers/arxiv_2211_04321/ToeplitzCQMS.lean));
     repaired by complex matrix entries in `basisDecayLip` and `toeplitzLipSeminorm`.
  2. `main.tex:131` (Section 2, Theorem 2): The `v2` manuscript already writes
     $\mathrm{Lip}(\mathscr{K}(\mathcal{H}_n))$ (correcting `v1`, which wrote
     $\mathscr{K}(\mathcal{H}_n)$);
     [`Papers.arxiv_2211_04321.erratum2_disproof_compact_not_in_lipschitz`](Papers/arxiv_2211_04321/ToeplitzCQMS.lean)
     confirms why the decay restriction `basisDecayLip ... K < ⊤` cannot be dropped, and
     `theorem2_2_toeplitzCQMS` / `theorem2_2_toeplitzCQMS_nat` use complex-valued Lipschitz
     symbols for the $C^*$-algebra domain (with the self-adjoint characterization proved alongside).
  3. `main.tex:178` (Remark 4.3): Printed continuous-weight factor $(1 - |z|)^{n - \alpha}$
     refuted by
     [`Papers.arxiv_2211_04321.erratum3_disproof_remark4_3_density`](Papers/arxiv_2211_04321/Convergence.lean) (with
     non-vacuity [`Papers.arxiv_2211_04321.erratum3_nonvacuity`](Papers/arxiv_2211_04321/Convergence.lean)); repaired by
     $(1 - \|z\|^2)^{\alpha - d}$ (`bergmanRealWeight`, `weightedBergmanMeasure`).

---

## Formalization Notes

Two compiled typographical and domain discrepancies in `main.tex` (`arXiv:2211.04321v2`,
2023-01-08) are refuted by public `0`-`sorry`, standard-Lean-axiom (`propext`, `Classical.choice`,
`Quot.sound`) counterexample theorems and sharply repaired across all downstream proofs, alongside
a counterexample confirming the necessity of the `v2` compact-domain decay restriction in Section 2,
Theorem 2:

### 1. Real-Matrix-Entry Restriction on $\mathrm{Lip}(\mathscr{K}(\mathcal{H}_n))$ (`main.tex:126`, Section 2)

- **Compiled statement** (`main.tex:126`, `arXiv:2211.04321v2`): defines the compact Lipschitz
  domain $\mathrm{Lip}(\mathscr{K}(\mathcal{H}_n))$ by requiring both $T^* = T$ and real matrix
  entries $\langle T e_i \mid e_j \rangle_{\mathcal{H}_n} \in \mathbb{R}$ for all $i, j \ge 1$,
  and forms the compact quantum metric space on
  $\mathrm{Lip}(\mathscr{K}(\mathcal{H}_n)) \oplus \mathbb{R} I$ (and subsequently on
  $\mathcal{T}_n$).
- **Mathematical issue**: a self-adjoint operator $T^* = T$ on a complex Hilbert space need not
  have real off-diagonal matrix entries in an orthonormal basis $(e_j)$ (only
  $\langle T e_i, e_j \rangle = \overline{\langle T e_j, e_i \rangle}$ and real diagonal entries
  hold). Consequently, the real-entry subspace is not norm-dense in the self-adjoint part of
  $\mathscr{K}(\mathcal{H}_n)$ (nor is its $\mathbb{C}$-linear span with $\mathbb{C} I$
  norm-dense in $\mathscr{K}(\mathcal{H}_n) + \mathbb{C} I$ or $\mathcal{T}_n$), violating the
  norm-density requirement of a Lip-norm (`IsLipNorm`).
- **Lean disproof & non-vacuity**:
  - [`Papers.arxiv_2211_04321.erratum1_disproof_realEntry_not_dense`](Papers/arxiv_2211_04321/ToeplitzCQMS.lean):
    for every $d \ge 1$, $\alpha \ge d$, and $p \in \mathbb{R}$, exhibits the rank-2 self-adjoint
    compact operator
    $T_0 = i |e_1\rangle\langle e_0| - i |e_0\rangle\langle e_1| \in \mathscr{K}(\mathcal{H}_\alpha) \subseteq \mathcal{T}_\alpha$
    with $\pi_\alpha(T_0) = 0$ and `toeplitzLipSeminorm hd hdα p T₀ < ⊤`, proves
    $\langle T_0 e_0, e_1 \rangle = -i \notin \mathbb{R}$, proves operator-norm distance $\ge 1$
    from every operator $S$ having real matrix entries, and proves operator-norm distance $\ge 1$
    from every operator $S_1 + i S_2 + c I$ built from self-adjoint real-entry operators $S_1, S_2$
    and scalar $c \in \mathbb{C}$.
  - [`Papers.arxiv_2211_04321.erratum1_nonvacuity`](Papers/arxiv_2211_04321/ToeplitzCQMS.lean): witnesses the standing
    hypotheses ($d = n = 1$, $p = 3 > 1$).
- **Sharp repair**: drop the real-matrix-entry restriction in `basisDecayLip`
  ([`BasisDecayLip.lean`](Papers/arxiv_2211_04321/BasisDecayLip.lean)) and `toeplitzLipSeminorm`
  ([`ToeplitzCQMS.lean`](Papers/arxiv_2211_04321/ToeplitzCQMS.lean)), taking the complex matrix-entry supremum
  $\sup_{i, j} (i + j + 2)^p \lvert \langle T e_i, e_j \rangle \rvert$. Finite-rank projections on
  $(e_j)$ are norm-dense, restoring `Dense (lipschitzSubmodule)` and `IsLipNorm` for every
  downstream theorem ([`SplitExactCQMS.lean`](Papers/arxiv_2211_04321/SplitExactCQMS.lean),
  [`ToeplitzCQMS.lean`](Papers/arxiv_2211_04321/ToeplitzCQMS.lean), [`Convergence.lean`](Papers/arxiv_2211_04321/Convergence.lean)).

### 2. Compact-Domain Decay Restriction in Section 2, Theorem 2 (`main.tex:131`)

- **Compiled statement** (`main.tex:131`, Section 2, Theorem 2, `arXiv:2211.04321v2`): writes
  $$\mathrm{Lip}(\mathcal{T}_n) = \mathrm{Lip}(\mathscr{K}(\mathcal{H}_n)) \oplus \{T_{\sigma(f)} : f \text{ real valued Lipschitz function on } S^{2d-1}\}$$
  and defines $L_n(T_f + K) = \tilde{L}_n(K) + L(f|_{S^{2d-1}})$ on $\mathrm{Lip}(\mathcal{T}_n)$.
- **Mathematical note**: In `arXiv:2211.04321v2` (`main.tex:131`), the compact summand is
  already restricted to $\mathrm{Lip}(\mathscr{K}(\mathcal{H}_n))$ (fixing the `v1` misprint that
  wrote $\mathscr{K}(\mathcal{H}_n)$). Indeed, $L_n$ takes finite values on $T_{\sigma(f)} + K$
  only when $\tilde{L}_n(K) < \infty$, which fails for generic compact self-adjoint operators
  $K \in \mathscr{K}(\mathcal{H}_n)$ whose matrix entries decay too slowly (a Section 1,
  Definition 1 Lip-norm must take finite values on its Lipschitz domain). Moreover, for the
  complex $C^*$-algebra domain `lipschitzSubmodule`, one takes complex-valued Lipschitz boundary
  symbols $f \in \mathrm{Lip}(S^{2d-1}, \mathbb{C})$, restricting to self-adjoint elements when
  passing to the order-unit space.
- **Lean necessity check & non-vacuity**:
  - [`Papers.arxiv_2211_04321.erratum2_disproof_compact_not_in_lipschitz`](Papers/arxiv_2211_04321/ToeplitzCQMS.lean):
    confirms why `v2` must restrict to $\mathrm{Lip}(\mathscr{K}(\mathcal{H}_n))$: for every
    $d \ge 1$, $\alpha \ge d$, and $p > 1$, the compact self-adjoint diagonal operator
    $D e_m = (m + 1)^{-1} e_m$ in $\mathscr{K}(\mathcal{H}_\alpha) \cap \ker \pi_\alpha$ has
    `basisDecayLip ... D = ⊤`, `toeplitzLipSeminorm hd hdα p D = ⊤`, and
    $D \notin (\mathrm{toeplitzLipSeminorm}\,hd\,hd\alpha\,p).\mathrm{lipschitzSubmodule}$.
  - Non-vacuity of the standing hypotheses ($d = n = 1$, $p = 3 > 1$) is witnessed by
    [`Papers.arxiv_2211_04321.erratum1_nonvacuity`](Papers/arxiv_2211_04321/ToeplitzCQMS.lean).
- **Formalization**: uses $\mathrm{Lip}(\mathscr{K}(\mathcal{H}_\alpha))$ (operators with
  `basisDecayLip ... K < ⊤`) and complex Lipschitz symbols on $S^{2d-1}$ for the $C^*$-algebra
  domain (with the self-adjoint intersection for the order-unit space). Formalized in
  [`Papers.arxiv_2211_04321.mem_lipschitzSubmodule_toeplitzLipSeminorm_iff`](Papers/arxiv_2211_04321/ToeplitzCQMS.lean),
  [`Papers.arxiv_2211_04321.mem_selfAdjoint_lipschitz_toeplitzLipSeminorm_iff`](Papers/arxiv_2211_04321/ToeplitzCQMS.lean),
  [`Papers.arxiv_2211_04321.theorem2_2_toeplitzCQMS`](Papers/arxiv_2211_04321/ToeplitzCQMS.lean), and
  [`Papers.arxiv_2211_04321.theorem2_2_toeplitzCQMS_nat`](Papers/arxiv_2211_04321/ToeplitzCQMS.lean).

### 3. Continuous-Weight Bergman Measure Density Misprint (`main.tex:178`, Remark 4.3)

- **Compiled statement** (`main.tex:178`, Remark 4.3, `arXiv:2211.04321v2`): displays the
  continuous-weight measure for $\alpha \in [d, \infty)$ as
  $$dV_\alpha = \frac{\Gamma(\alpha + 1)}{\Gamma(\alpha - d + 1)\pi^d}(1 - |z|)^{n - \alpha}\,dV.$$
- **Mathematical issue**: the printed factor $(1 - |z|)^{n - \alpha}$ omits the square on $|z|$ and
  prints the undefined index/inverted exponent $n - \alpha$ in place of $\alpha - d$. For
  $\alpha > n$ it is not even normalized (and for $n = 2, \alpha = 2, d = 1$ the literal formula
  integrates to $2 \neq 1$, failing to define a probability measure consistent with Section 2).
- **Lean disproof & non-vacuity**:
  - [`Papers.arxiv_2211_04321.erratum3_disproof_remark4_3_density`](Papers/arxiv_2211_04321/Convergence.lean): for
    $d = 1$, $n = 2$, $\alpha = 2$, evaluates the literal displayed density
    $c_2 (1 - \|z\|)^{2 - 2}\,dV$ on `unitBall 1` to total mass $2 \neq 1$, while
    `weightedBergmanMeasure 1 2 (unitBall 1) = 1`.
  - [`Papers.arxiv_2211_04321.erratum3_nonvacuity`](Papers/arxiv_2211_04321/Convergence.lean): witnesses the standing
    parameter hypotheses ($d = 1$, $n = 2$, $\alpha = 2$).
- **Sharp repair**: define the weight function on `unitBall d` by
  $c_\alpha (1 - \lVert z \rVert^2)^{\alpha - d}$ (`bergmanRealWeight` and `bergmanDensity` in
  [`BergmanMeasure.lean`](Papers/arxiv_2211_04321/BergmanMeasure.lean)). This agrees with $dV_n$ at integer
  $\alpha = n \ge d$, yields a probability measure (`isProbabilityMeasure_weightedBergmanMeasure`),
  and supports all exact sequence, CQMS, and convergence net results
  (`remark4_3_realWeight_toeplitzCQMS_tendsto`).

---

## Source-to-Lean Correspondence

| Paper Location | Mathematical Content | Lean Declarations | Module |
| --- | --- | --- | --- |
| §1 (Definition 1) | Lip-norms, CQMS, $\mathrm{dist}_q$, bridges | `IsLipNorm`, `quantumGromovHausdorffDist`, `quantumGromovHausdorffDist_le_of_splitting` | `PaperLib/.../QuantumGromovHausdorff.lean` |
| §2 | Weighted Bergman probability measure $dV_\alpha$ | `unitBall`, `unitSphere`, `weightedBergmanMeasure`, `integral_norm_monomial_sq_weightedBergmanMeasure` | [`BergmanMeasure.lean`](Papers/arxiv_2211_04321/BergmanMeasure.lean) |
| §2 | Generalized Bergman space $\mathcal{H}_\alpha$, ONB, kernel | `weightedBergmanSpace`, `bergmanHilbertBasis`, `weightedBergmanKernel`, `weightedBergmanKernelVec` | [`BergmanSpace.lean`](Papers/arxiv_2211_04321/BergmanSpace.lean) |
| §2 (`main.tex:115--122`) | Toeplitz operators, $\mathcal{T}_\alpha$, unitary $U_\alpha$ | `toeplitzOp`, `toeplitzAlgebra`, `isCompactOperator_commutator_coordSymbol`, `bergmanUnitary` | [`ToeplitzOperators.lean`](Papers/arxiv_2211_04321/ToeplitzOperators.lean) |
| §2, Theorem 1 | $U_\alpha^* T_{\varphi,d} U_\alpha - T_{\varphi,\alpha} \in \mathscr{K}$, irreducibility, $\mathscr{K} \subseteq \mathcal{T}_\alpha$ | `isCompactOperator_bergmanUnitaryConj_sub`, `isIrreducible_toeplitzAlgebra`, `mem_toeplitzAlgebra_of_isCompactOperator` | [`ToeplitzIrreducibility.lean`](Papers/arxiv_2211_04321/ToeplitzIrreducibility.lean) |
| §2, Theorem 1, eq. (1) | Boundary restriction, radial extension, Calkin symbol | `restrictToUnitSphere`, `sphereRadialExtend`, `toeplitzBallCalkinHom` | [`ToeplitzCalkinSymbol.lean`](Papers/arxiv_2211_04321/ToeplitzCalkinSymbol.lean) |
| §2, Theorem 1, eq. (1) | $\mathcal{T}_\alpha = \{T_\varphi + K\}$, $\mathcal{T}_\alpha/\mathscr{K} \simeq_* C(S^{2d-1})$, $\sigma_{\mathrm{rad}}$ | `toeplitzQuotientHom`, `toeplitzQuotientEquiv`, `mem_toeplitzAlgebra_iff`, `toeplitzExactSequence_nat`, `toeplitzRadialSplitting` | [`ToeplitzExactSequence.lean`](Papers/arxiv_2211_04321/ToeplitzExactSequence.lean) |
| §2 (`main.tex:125--130`) | Matrix-entry decay Lip-seminorm $\tilde{L}_p$, Schur bound | `basisDecayLip`, `norm_le_basisDecayLip_mul_tsum`, `isCompactOperator_of_basisDecayLip_lt_top` | [`BasisDecayLip.lean`](Papers/arxiv_2211_04321/BasisDecayLip.lean) |
| §2, Remark 4.2 (`main.tex:176`) | Precompactness, split-exact CQMS, $\mathcal{B}_n \to \mathcal{A}$ in $\mathrm{dist}_q$ | `totallyBounded_basisDecayLip_ball`, `splitExactLipSeminorm`, `isLipNorm_splitExactLipSeminorm`, `remark4_2_splitExact_cqms_tendsto_qgh`, `remark4_2_nonvacuity` | [`SplitExactCQMS.lean`](Papers/arxiv_2211_04321/SplitExactCQMS.lean), [`Convergence.lean`](Papers/arxiv_2211_04321/Convergence.lean) |
| §2, Theorem 2 | Repaired CQMS on $\mathcal{T}_\alpha$ & $\mathcal{T}_n$, §2 disproofs | `toeplitzLipSeminorm`, `theorem2_2_toeplitzCQMS`, `theorem2_2_toeplitzCQMS_nat`, `erratum1_disproof_realEntry_not_dense`, `erratum2_disproof_compact_not_in_lipschitz` | [`ToeplitzCQMS.lean`](Papers/arxiv_2211_04321/ToeplitzCQMS.lean) |
| §3, Lemma 2 | Zeta tail $\gamma_n = \zeta(n+2)-1$ and splitting bound | `tsum_add_two_rpow_inv_eq_riemannZeta_sub_one`, `lemma3_2_splitting_error_le`, `lemma3_2_splitting_error_le_nat` | [`Convergence.lean`](Papers/arxiv_2211_04321/Convergence.lean) |
| §3, Theorem 1 | $(\mathcal{T}_n, L_n) \to (C(S^{2d-1}), L)$ in $\mathrm{dist}_q$ | `quantumGromovHausdorffDist_toeplitz_le`, `theorem3_1_toeplitzCQMS_tendsto_qgh`, `theorem3_1_toeplitzCQMS_tendsto_qgh_eps` | [`Convergence.lean`](Papers/arxiv_2211_04321/Convergence.lean) |
| Remark 4.1 (`main.tex:174`) | UCP liftings, complete & order-$k$ matricial $\mathrm{dist}_{\mathrm{cq}}$ convergence | `toeplitzQuotientHomUCP`, `toeplitzRadialSplittingUCP`, `remark4_1_matrix_level_ucp_pullback_error`, `remark4_1_toeplitzCQMS_tendsto_complete_and_matricial` | [`Convergence.lean`](Papers/arxiv_2211_04321/Convergence.lean) |
| Remark 4.3 (`main.tex:178`) | Continuous-weight net $(\mathcal{T}_\alpha, L_\alpha)_{\alpha \ge d}$ & density disproof | `remark4_3_realWeight_toeplitzCQMS_tendsto`, `erratum3_disproof_remark4_3_density` | [`Convergence.lean`](Papers/arxiv_2211_04321/Convergence.lean) |

---

## Module Architecture

- **Root export**: [`Papers/arxiv-2211.04321.lean`](Papers/arxiv_2211_04321/)
- **Paper modules (`Papers/arxiv-2211.04321/`)**:
  1. [`BergmanMeasure.lean`](Papers/arxiv_2211_04321/BergmanMeasure.lean) — normalized weighted Bergman probability measures
     $dV_\alpha$ on $B^{2d}$, monomial $L^2$ norms, and orthogonality.
  2. [`BergmanSpace.lean`](Papers/arxiv_2211_04321/BergmanSpace.lean) — closedness, completeness, continuous point
     evaluation, orthonormal monomial Hilbert basis, and reproducing kernel of $\mathcal{H}_\alpha$.
  3. [`ToeplitzOperators.lean`](Papers/arxiv_2211_04321/ToeplitzOperators.lean) — Bergman projection $P_\alpha$, Toeplitz
     operators $T_{\varphi, \alpha}$, shift formulas, Toeplitz algebra $\mathcal{T}_\alpha$, compact
     coordinate commutators, and canonical unitary $U_\alpha : \mathcal{H}_\alpha \simeq \mathcal{H}_d$.
  4. [`ToeplitzIrreducibility.lean`](Papers/arxiv_2211_04321/ToeplitzIrreducibility.lean) — spectral order on
     $\mathcal{T}_\alpha$, compactness of $U_\alpha^* T_{\varphi, d} U_\alpha - T_{\varphi, \alpha}$,
     irreducibility of $\mathcal{T}_\alpha$, and $\mathscr{K}(\mathcal{H}_\alpha) \subseteq \mathcal{T}_\alpha$.
  5. [`ToeplitzCalkinSymbol.lean`](Papers/arxiv_2211_04321/ToeplitzCalkinSymbol.lean) — boundary restriction
     $C(\overline{B}^{2d}) \to_* C(S^{2d-1})$, radial extension $\sigma_{\mathrm{rad}}$, and
     Calkin symbol $*$-homomorphism.
  6. [`ToeplitzExactSequence.lean`](Papers/arxiv_2211_04321/ToeplitzExactSequence.lean) — essential-norm boundary lower
     bound, short exact sequence $0 \to \mathscr{K}(\mathcal{H}_\alpha) \to \mathcal{T}_\alpha \to C(S^{2d-1}) \to 0$,
     quotient isomorphism, and unital positive radial splitting.
  7. [`BasisDecayLip.lean`](Papers/arxiv_2211_04321/BasisDecayLip.lean) — weighted matrix-entry decay Lip-seminorms,
     weighted Schur bounds, and finite-rank approximation.
  8. [`SplitExactCQMS.lean`](Papers/arxiv_2211_04321/SplitExactCQMS.lean) — Arzelà–Ascoli / finite-rank total
     boundedness, split-exact CQMS construction, and Remark 4.2 convergence.
  9. [`ToeplitzCQMS.lean`](Papers/arxiv_2211_04321/ToeplitzCQMS.lean) — CQMS structure on $\mathcal{T}_\alpha$ and
     $\mathcal{T}_n$ (§2, Theorem 2) plus Section 2 counterexample disproofs.
  10. [`Convergence.lean`](Papers/arxiv_2211_04321/Convergence.lean) — zeta-tail estimates, §3 Lemma 2, §3 Theorem 1,
      Remark 4.1 (UCP lifting and complete/matricial convergence), Remark 4.3 (continuous-weight
      net convergence), and Remark 4.3 density counterexample disproof.
- **Reusable library additions (`PaperLib/`)**:
  - [`PaperLib/Analysis/OperatorSpace/CommutativeCompletelyPositive.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/OperatorSpace/CommutativeCompletelyPositive.lean)
    (Paulsen Theorems 3.9 & 3.11)
  - [`PaperLib/Analysis/OperatorAlgebras/NoncommutativeGeometry/QuantumGromovHausdorff.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/OperatorAlgebras/NoncommutativeGeometry/QuantumGromovHausdorff.lean)
    (Rieffel's quantum Gromov–Hausdorff distance and bridge splitting estimates)
  - [`PaperLib/Analysis/OperatorAlgebras/NoncommutativeGeometry/MatricialQuantumMetric.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/OperatorAlgebras/NoncommutativeGeometry/MatricialQuantumMetric.lean)
    (Kerr's order-$k$ matricial and complete quantum Gromov–Hausdorff distances)
