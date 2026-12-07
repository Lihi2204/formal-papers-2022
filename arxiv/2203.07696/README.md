# Formalization of `arXiv:2203.07696v4`: Pólya's Conjecture for Euclidean Balls

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
of N. Filonov, M. Levitin, I. Polterovich, and D. A. Sher, *Pólya's conjecture for Euclidean
balls* (`arXiv:2203.07696v4`, `polya_balls_journal_arXiv_v4.tex`).

## Formalization Notes

Every deviation from a literal statement in
`polya_balls_journal_arXiv_v4.tex` (`arXiv:2203.07696v4`) is
documented below with its exact source location, mathematical counterexample, compiling Lean
counterexample, and sharp amended theorem.

---

### 1. Missing $\lambda \ge 0$ guard in spectral Bessel-zero counting formulas

* **Source location**: `polya_balls_journal_arXiv_v4.tex` (`arXiv:2203.07696v4`):
  - Section 2, (2.1) (line 447), (2.2) (line 451), planar display
    (line 459), and (2.3) (line 472);
  - Section 9, sector counting formulas (lines 1666–1667).
* **Mathematical counterexample**: In Section 1 (line 235), the frequency counting functions are
  defined as $\mathcal{N}^{\mathrm{D}}_\Omega(\lambda) = \#\{n \ge 1: \lambda_n(\Omega) \le
  \lambda^2\}$ and $\mathcal{N}^{\mathrm{N}}_\Omega(\lambda) = \#\{k \ge 0: \mu_k(\Omega) \le
  \lambda^2\}$, which are even functions of $\lambda \in \mathbb{R}$. Because $j_{\nu, k} > 0$ and
  $j'_{\nu, k} \ge 0$, every Bessel-zero set $\{k \in \mathbb{N} : j_{\nu, k} \le \lambda\}$ or
  $\{k \in \mathbb{N} : j'_{\nu, k} \le \lambda\}$ is empty for $\lambda < 0$, whereas
  $\mathcal{N}^{\mathrm{D}}_{\mathbb{D}}(-4) = \mathcal{N}^{\mathrm{D}}_{\mathbb{D}}(4) > 0$,
  $\mathcal{N}^{\mathrm{N}}_{\mathbb{D}}(-1) \ge 1$,
  $\mathcal{N}^{\mathrm{D}}_{S_\pi}(-4) > 0$, and
  $\mathcal{N}^{\mathrm{N}}_{S_\pi}(-1) \ge 1$.
* **Compiling Lean counterexamples** (in `namespace Papers.arxiv_2203_07696`):
  - `Papers.arxiv_2203_07696.dirichletFreqCounting_unitDiskOpen_neg_four_pos`
    (`BallDirichlet.lean`): `0 < dirichletFreqCounting unitDiskOpen (-4)`.
  - `Papers.arxiv_2203_07696.neumannFreqCounting_unitDiskOpen_neg_one_pos` and
    `Papers.arxiv_2203_07696.ncard_paperBesselDerivZero_neg_one_eq_zero` (`DiskNeumann.lean`):
    `0 < neumannFreqCounting unitDiskOpen (-1)` while
    `{k : ℕ | 1 ≤ k ∧ paperBesselDerivZero 0 k ≤ -1}.ncard = 0`.
  - `Papers.arxiv_2203_07696.dirichletFreqCounting_sectorOpen_pi_neg_four_pos`
    (`SectorDirichlet.lean`): `0 < dirichletFreqCounting (sectorOpen Real.pi) (-4)`.
  - `Papers.arxiv_2203_07696.neumannFreqCounting_sectorOpen_pi_neg_one_pos` and
    `Papers.arxiv_2203_07696.sum_ncard_paperBesselDerivZero_sector_pi_neg_one_eq_zero`
    (`SectorNeumann.lean`): `0 < neumannFreqCounting (sectorOpen Real.pi) (-1)` while the literal
    sum evaluates to `0`.
* **Sharp amended theorems**:
  - Guarded (`0 ≤ lam`) versions: `dirichletFreqCounting_unitBallOpen_eq_finsum`,
    `dirichletFreqCounting_unitBallOpen_eq_sum`, `dirichletFreqCounting_unitDiskOpen_eq`,
    `neumannFreqCounting_unitDiskOpen_eq`, `dirichletFreqCounting_sectorOpen_eq`,
    `neumannFreqCounting_sectorOpen_eq`.
  - Even (`|lam|`) versions valid for all $\lambda \in \mathbb{R}$:
    `dirichletFreqCounting_unitBallOpen_eq_finsum_abs`, `neumannFreqCounting_unitDiskOpen_eq_abs`,
    `dirichletFreqCounting_sectorOpen_eq_abs`, `neumannFreqCounting_sectorOpen_eq_abs`.

---

### 2. Double-bound summation index $m$ in planar disk formulas

* **Source location**: `polya_balls_journal_arXiv_v4.tex` (`arXiv:2203.07696v4`), Section 2,
  planar Dirichlet display (line 459) and Neumann display (2.3) (line 472).
* **Mathematical counterexample**: Both planar displays write
  $2 \sum_{m = 1}^{\lfloor \lambda \rfloor} \#\{(m, k) \in \mathbb{N}^2 : j_{m, k} \le \lambda\}$
  (and similarly with $j'_{m, k}$), binding $m$ both in the outer summation and inside the inner
  set comprehension over pairs $(m, k) \in \mathbb{N}^2$ instead of $\#\{k \in \mathbb{N}:
  j_{m, k} \le \lambda\}$. At $\lambda = 4$, the outer sum has $\lfloor 4 \rfloor = 4$ identical
  copies of the pair-set cardinality, strictly exceeding the actual eigenvalue count.
* **Compiling Lean counterexamples**:
  - `Papers.arxiv_2203_07696.double_m_dirichlet_sum_gt_dirichletFreqCounting` (`BallDirichlet.lean`).
  - `Papers.arxiv_2203_07696.double_m_neumann_sum_gt_neumannFreqCounting` (`DiskNeumann.lean`).
* **Sharp amended theorems**:
  - `Papers.arxiv_2203_07696.dirichletFreqCounting_unitDiskOpen_eq` (`BallDirichlet.lean`) and
    `Papers.arxiv_2203_07696.neumannFreqCounting_unitDiskOpen_eq` (`DiskNeumann.lean`), using the intended
    inner set $\{k \in \mathbb{N} : 1 \le k \land j_{m, k} \le \lambda\}$ (respectively
    $j'_{m, k} \le \lambda$).

---

### 3. Degenerate $(\nu, \lambda) = (0, 0)$ edge case in Remark 3.2

* **Source location**: `polya_balls_journal_arXiv_v4.tex` (`arXiv:2203.07696v4`), Section 3,
  Remark 3.2 after Proposition 3.1 (line 585).
* **Mathematical counterexample**: The remark asserts that for all $\nu \ge 0$ and
  $\lambda \in [0, \nu]$, both (3.2) and (3.3) reduce to the
  identity $0 = \lfloor s^\aleph \rfloor = 0$. While this holds for (3.2) for all
  $\nu \ge 0$ and for (3.3) whenever $\nu > 0$, at the degenerate corner
  $\nu = 0$, $\lambda = 0 \in [0, 0]$ the paper's convention $j'_{0, 1} = 0$ yields
  $\#\{k \in \mathbb{N} : j'_{0, k} \le 0\} = 1 \ne 0 = \lfloor A^{\mathrm{N}}_0(0) \rfloor$.
  (The inequality $1 \ge 0$ in (3.3) remains valid.)
* **Compiling Lean counterexamples**:
  - `Papers.arxiv_2203_07696.ncard_paperBesselDerivZero_zero_zero` and
    `Papers.arxiv_2203_07696.ncard_paperBesselDerivZero_zero_zero_ne_floor` (`PhaseBounds.lean`).
* **Sharp amended theorems**:
  - `Papers.arxiv_2203_07696.ncard_paperBesselZero_eq_zero_of_le` ($\nu \ge 0$, $\lambda \le \nu$),
    `Papers.arxiv_2203_07696.ncard_paperBesselDerivZero_eq_zero_of_le_of_pos` ($\nu > 0$, $\lambda \le \nu$),
    `Papers.arxiv_2203_07696.floor_dirichletPhaseBound_eq_zero_of_le`, and
    `Papers.arxiv_2203_07696.floor_neumannPhaseBound_eq_zero_of_le` (`PhaseBounds.lean`).

---

### 4. Boundary equality and display typos in Section 7 dimension reduction

* **Source location**: `polya_balls_journal_arXiv_v4.tex` (`arXiv:2203.07696v4`), Section 7,
  lines 1390, 1448, and 1496–1508 ((7.8)–(7.9)).
* **Mathematical counterexample & typos**:
  1. Line 1390 prints `m - d - 4` instead of `m + d - 4` in the upper limit of the second binomial
     sum, immediately evaluated to the intended $\binom{m + d - 3}{d - 2}$.
  2. Line 1448 prints $\Pi_{d - 1}(m)$ instead of $\Pi_{d - 2}(m)$ in the definition of $\beta_j$
     for $j \le d - 2$; line 1455 uses the intended $\Pi_{d - 2}(m)$.
  3. Lines 1496–1508 assert strict inequality
     $\tilde{\mathcal{P}}^{\mathrm{D}}_{n + d / 2 - 1}(\lambda) < 2 \int_{n + d / 2 - 1}^\lambda
     G_\lambda(z)\,dz$ for every $n \in \{0, \dots, \lfloor \lambda - d / 2 + 1 \rfloor\}$ under
     $\lambda \ge d / 2 - 1$. Whenever $r = \lambda$ (in particular at the boundary
     $\lambda = d / 2 - 1$ for $d \ge 4$, or at the top summand $n = \lambda - d / 2 + 1$ when
     $\lambda - d / 2 + 1 \in \mathbb{N}$), both sides vanish identically ($0 = 0$). Strictness
     of the overall bound $P^{\mathrm{D}}_d(\lambda) < W_d(\lambda)$ holds because for
     $\lambda \le d / 2 - 1$ we have $P^{\mathrm{D}}_d(\lambda) = 0 < W_d(\lambda)$, while for
     $\lambda > d / 2 - 1$ the $n = 0$ term satisfies $d / 2 - 1 < \lambda$ and is strictly less
     than its integral.
* **Compiling Lean witnesses & sharp amended theorems** (`LatticeCounts.lean`):
  - Boundary vanishing witness: `Papers.arxiv_2203_07696.shiftedDirichletSubcount_of_le` (giving
    `shiftedDirichletSubcount r r = 0`, matching `∫ z in r..r, latticePhase r z = 0`).
  - Sharp strict subcount bound for $0 \le r < \lambda$:
    `Papers.arxiv_2203_07696.shiftedDirichletSubcount_lt_two_mul_integral`.
  - Sharp non-strict subcount bound for $0 \le r \le \lambda$:
    `Papers.arxiv_2203_07696.shiftedDirichletSubcount_le_two_mul_integral`.
  - Strict Theorem 4.2 for all $d \ge 3$, $\lambda > 0$:
    `Papers.arxiv_2203_07696.dirichletLatticeCount_lt_unitBallWeylTerm_of_three_le` and
    `Papers.arxiv_2203_07696.dirichletLatticeCount_lt_unitBallWeylTerm`.

## Source & Attribution

- **Title**: *Pólya’s conjecture for Euclidean balls*
- **Author(s)**: Nikolay Filonov, Michael Levitin, Iosif Polterovich, David A. Sher
- **Copyright**: Copyright © 2023 Nikolay Filonov, Michael Levitin, Iosif Polterovich, David A. Sher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.07696 (`arXiv:2203.07696v4`); DOI: https://doi.org/10.1007/s00222-023-01198-1; Inventiones Mathematicae 233 (2023), 139–221
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture

All paper-specific declarations live inside `namespace Papers.arxiv_2203_07696` under
`Papers/arxiv_2203_07696/`, building on reusable mathematical leaf modules under `PaperLib/`:

### Reusable `PaperLib` Modules

1. **`PaperLib.Analysis.SpecialFunctions.BesselPhaseBounds.{Phase,Dirichlet,DirichletBounds,Neumann,NeumannBounds}`**:
   Real-order Olver turning-point phase $\xi_\nu(x)$, positive derivative zeros $j'_{\nu, k}$,
   Liouville–Olver Prüfer phase comparisons, and uniform zero-counting enclosures for real orders
   $\nu \ge 0$.
2. **`PaperLib.Analysis.SpecialFunctions.FourierBessel.{Orthogonality,GreenKernel,Completeness,HilbertBasis}`**:
   Real-order Fourier–Bessel and Dini–Bessel orthogonal radial modes, Green kernels, completeness,
   and orthonormal Hilbert bases on $L^2((0, 1), r\,dr)$ for all $\nu \ge 0$.
3. **`PaperLib.Analysis.Spectral.DirichletMaxMin.{Scaling,Polya}`**:
   Strict/non-strict variational Dirichlet and Neumann counting functions, Rellich compactness
   from Neumann eigenbases, Euclidean isometry and scaling laws, Dirichlet–Neumann bracketing,
   congruent open tilings `PDE.IsCongruentOpenTiling`, and canonical
   `PDE.SatisfiesPolyaDirichlet` / `TauCeti.PDE.SatisfiesPolyaNeumann` /
   `PDE.PolyaDirichletConjecture` predicates.

### Paper Modules (`Papers/arxiv-2203.07696/`)

| Module | Sections | Key Formalized Results |
|:--- |:--- |:--- |
| `Defs.lean` | §§1–4 | Euclidean balls, Weyl constants $C_d, W_d(\lambda)$, $\Lambda_0, \Lambda_1$, 1-indexed $j_{\nu, k}, j'_{\nu, k}$, $\kappa_{d, m}$, $G_\lambda$, $P^{\mathrm{D}}_d(\lambda)$, $P^{\mathrm{N}}_2(\lambda)$ |
| `FreqCounting.lean` | §1 | Frequency counting functions $\mathcal{N}^{\mathrm{D}}_\Omega(\lambda), \mathcal{N}^{\mathrm{N}}_\Omega(\lambda)$, scaling/isometry laws, equivalence with `SatisfiesPolyaDirichlet` / `SatisfiesPolyaNeumann` |
| `PhaseBounds.lean` | §§3–4 | Proposition `prop:mainbound`, Remarks 3.2–3.3, Lemma `lem:altproof`, Lemmas `lem:Gdiff`, `lem:Gint`, `lem:Ginv`, Corollary `cor:GintW` |
| `ConvexDirichlet.lean` | §5 | Theorem `thm:countDdisk`, Lemma `lem:Dcount`, Remarks `rem:equality`, `rem:Lk` |
| `ConvexNeumann.lean` | §6 | Theorem `thm:countNdisk`, Lemma `lem:62`, Remark `rem:M0` |
| `RationalCert.lean` | §8 | Degree-12/14 rational cosine bounds, rational interval-stepping lemmas, verified 13-step Table 1 certificate on $[3, 14]$ |
| `LatticeCounts.lean` | §§4, 6, 7, 8 | Theorems `thm:count1`, `thm:count2`, `thm:count3`, `thm:count4`, `thm:dreduction`, Lemma `lem:prodint`, Propositions `prop:NlambdaNbound`, `prop:R2` |
| `BallDirichlet.lean` | §§2–3 | Ball Dirichlet separation of variables (`eq:NDball`, `eq:NDballfinite`), Dirichlet half of Theorem `thm:sher`, Section 2 discrepancy counterexamples |
| `DiskNeumann.lean` | §§1–3 | Disk Rellich compactness, Neumann separation of variables (`eq:NNdisk`), Neumann half of Theorem `thm:sher`, Lemma `lem:Lambda0`, Section 2 discrepancy counterexamples |
| `BallAndConePolya.lean` | §1 | Remark `rem:polyaev`, Theorems `thm:polyaballD`, `thm:polyadiskN`, `thm:polyadiskN2`, disk Neumann corollary, arbitrary balls/disks, Theorem `thm:tiling`, Corollary `cor:polyacone` |
| `SectorGeometry.lean` | §§1, 9 | Open circular sectors $S_\alpha$, polar measure preservation, smooth polar calculus, angular sine/cosine and polar Hilbert bases, congruent sector tilings |
| `SectorAnalytic.lean` | §9 | Rescaled sector phase profile $g_{\lambda, \alpha}$, Dirichlet and low/high-frequency Neumann sector Bessel-zero sum bounds on $\alpha \in [\pi, 2\pi]$ |
| `SectorDirichlet.lean` | §§1, 9 | Sector Dirichlet eigenbasis, counting formula, strict Dirichlet Pólya bound for all $\alpha \in (0, 2\pi]$, slit-disk bracketing, discrepancy counterexample |
| `SectorNeumann.lean` | §§1, 9 | Sector Rellich compactness, Neumann eigenbasis, counting formula, strict Neumann Pólya bound for all $\alpha \in (0, 2\pi]$, slit-disk bracketing, discrepancy counterexample |
| `SectorPolya.lean` | §§1, 9 | Theorem `thm:polyasector`, Corollary `cor:polyasector` (direct disk tiling), slit-disk bracketing remark (line 412) |

## Verification Status

* **Kernel & static verification**: Zero `sorry`, zero `admit`, zero custom axioms, zero
  `native_decide`; builds cleanly under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`) and passes static hygiene checks.
* **Statement notes**: Documented with compiling counterexamples and sharp amended statements in
  `## Formalization Notes`.
