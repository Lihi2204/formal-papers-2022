# Complex Matter Field Universal Models with Optimal Scaling for Combinatorial Optimization (`arXiv:2201.10595`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all mathematical definitions, spin/phase Hamiltonians,
gain-dissipative dynamical dissipation identities, combinatorial optimization mappings, amplitude
local-minimum escape theorems, and multi-oscillator scaling laws in **Natalia G. Berloff**,
*"Complex matter field universal models with optimal scaling for solving combinatorial optimization
problems"* (`arXiv:2201.10595v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry` declarations and zero megatheorem axioms.

Empirical Monte-Carlo / BFGS histogram statistics (Figure 2, `main.tex:104–109, 158`) are
computational simulation benchmarks and carry no separate formal theorem obligation; the analytical
landscape and gradient-descent local-minimum escape mechanism illustrated in Figure 3
(`main.tex:146–156`) is proved analytically in `Papers.arxiv_2201_10595.ModularQueens`.

## Source & Attribution

- **Title**: *Complex matter field universal models with optimal scaling for solving combinatorial optimization problems*
- **Author(s)**: Natalia G. Berloff
- **Copyright**: Copyright © 2022 Natalia G. Berloff (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.10595 (`arXiv:2201.10595v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview & Main Formalized Results

- **`Papers/arxiv_2201_10595/Defs.lean`** (`main.tex:61–94, 164–165`):
  - Complex oscillator representation `complexOscillator a θ = a exp(i θ)`, optical-optimizer
    Hamiltonian `generalComplexHamiltonian` (`Eq. (1)`), classical Ising
    Hamiltonian `isingHamiltonian`, and classical XY Hamiltonian `xyHamiltonian`, proving exact
    reductions `generalComplexHamiltonian_eq_isingHamiltonian` (`θ_i ∈ {0, π}`, `a_i = 1`) and
    `generalComplexHamiltonian_eq_xyHamiltonian` (`a_i = 1`).
  - Gain-dissipative Coherent Ising Machine (`cimVectorField`, `cimVectorFieldAt`, `Eq. (2)`),
    polariton / degenerate laser (`polaritonVectorField`, `polaritonVectorFieldAt`, `Eq. (3)`),
    and continuous Hopfield (`Eq. (4)`) dynamics with both constant parameters and time-dependent
    annealing schedules `γ(t), h(t), l(t)`, proving exact `HasDerivAt` Lyapunov energy dissipation
    (`hasDerivAt_cimPotential_along_flow`, `hasDerivAt_cimPotentialAt_along_flow`),
    polariton-to-CIM specializations (`polaritonVectorField_zero_selfInteraction`,
    `polaritonVectorFieldAt_zero_selfInteraction`), explicit Hopfield projections and Hamiltonians
    (`hopfieldSgn`, `hopfieldTanh`, `hopfieldTanhInv`, `hopfieldHamiltonian`,
    `hopfieldHamiltonianAt`, `hopfieldVectorField`, `hopfieldVectorFieldAt`), Eq. (4) Hopfield
    gradient-descent energy dissipation (`hasDerivAt_hopfieldHamiltonian_along_flow`,
    `hasDerivAt_hopfieldHamiltonian_tanh_along_flow`), and `hasDerivAt_hopfield_gradient_descent`.
  - CFH basis kernels `cfhPhaseKernel` (`φ_k`) and `cfhPairKernel` (`Φ_k`, `Eq. (5)`),
    proving the trigonometric quotient `sin²(k θ / 2) / sin²(θ / 2)`, discrete root locus, algebraic
    Ising universality via `Φ_2` and `π`-phase shifts (`isingHamiltonian_eq_cfhPairKernel_two`), and
    `NP`-completeness of CFH zero-energy ground-state existence (`cfhZeroEnergyColoringSet_npComplete`
    for `k ≥ 3`, building on `Cslib.Complexity.{KColoring_npComplete, TSP_npComplete,
    MaxCut_npComplete}`).
- **`Papers/arxiv_2201_10595/GraphColoring.lean`** (`main.tex:87–100`, `Eq. (5)`,
  Figure 1 top row):
  - Exact equivalence `graphColoring_ising_cfh_tfae` between `G.Colorable k`, zero-energy Ising
    coloring states (`k |V|` spins), zero-energy CFH states on the continuous unit torus (`|V|`
    oscillators), and discrete `k`-th root phase states.
  - Concrete non-vacuity and sharpness witness `petersenGraph_cfh_witness` on the `10`-vertex,
    `15`-edge Petersen graph of Figure 1(a–c): exhibits the Figure 1 `3`-phase ground state with
    `\widetilde{H_{GC}} = 0` (`10` oscillators vs. `30` Ising spins) and proves strictly positive
    CFH energy across the entire unit torus for `k = 2`.
- **`Papers/arxiv_2201_10595/TravellingSalesman.lean`** (`main.tex:117–129`, `Eqs. (6)–(7)`):
  - Ising TSP tour evaluation (`isingTSPHamiltonian_tourIsingSpins`), nonnegativity
    (`isingTSPHamiltonian_nonneg`), and penalty dominance `isingTSPHamiltonian_gt_tour_of_not_tour`
    (`A > N * \bar{w}`), plus bijective discrete-phase CFH TSP tour evaluation
    (`cfhTSPHamiltonian_bijective_tour_eq`).
  - Unconstrained constant-phase discrepancy witness (`cfhTSPHamiltonian_const_one_lt_tour` and
    `cfhTSP_triangle_counterexample_witness`) together with the repaired CFH TSP Hamiltonian
    `repairedCfhTSPHamiltonian` and its global-minimum exactness theorem
    `repairedCfhTSPHamiltonian_gt_tour_of_not_injective`.
- **`Papers/arxiv_2201_10595/ModularQueensKernels.lean`**:
  - Auxiliary fifth-root orthogonality and Parseval identities, cosine-harmonic expansions and
    phase derivatives for `cfhPairKernel 5`, and tight rational enclosures for `cos(2π/5)`,
    `sin(2π/5)`, and `sin(4π/5)` supporting `ModularQueens.lean`.
- **`Papers/arxiv_2201_10595/ModularQueens.lean`** (`main.tex:131–163`, `Eqs. (8)–(9)`, Figures 1
  & 3):
  - Ising (`exists_isingModularQueensHamiltonian_eq_zero_iff`) and continuous unit-torus CFH
    (`cfhModularQueens_unit_zero_iff`) modular `N`-queens equivalences and Pólya's `gcd(N, 6) = 1`
    solvability criterion, plus the Figure 1(a,c) `N = 5` solution `fig1FiveQueens_cfh_zero`.
  - Analytical proofs of the Figure 3 amplitude-annealing local-minimum escape:
    closed-form slice formula `fig3QueensSlice_closed_form`, positive-energy strict local minimum
    `IsLocalMin` at unit amplitude `a₅ = 1, θ₅ = 9π/5` (`fig3QueensSlice_unit_spurious_localMin`),
    strictly positive phase derivative `d\widetilde{H_Q}/dθ₅ > 0` across `(4π/5, 9π/5)` for
    annealed `a₅ ∈ (0, 1/10]` (`fig3QueensSlice_annealed_deriv_pos`) and uniform-row
    five-amplitude schedules (`fig3QueensSliceFull_uniform_annealed_deriv_pos`), and strictly
    positive phase derivative across `[6π/5, 3π/2]` for all three simultaneous five-amplitude
    Figure 3 schedules `fig3BlueAmps`, `fig3OrangeAmps`, `fig3GreenAmps`
    (`fig3QueensSliceFull_fig3_annealed_deriv_pos`).
  - Multi-oscillator base-`p` phase scaling (`phase_encoding_clog_iff_and_scaling`) and non-power
    floor witness (`not_exists_injective_phase_encoding_floor_log`).

### Shared `PaperLib` & Upstream Reuse

- `PaperLib.Combinatorics.SimpleGraph.PhaseColoring`: smooth bivariate and trigonometric Fejér
  kernels (bridged to `TauCeti.fejerKernel`), continuous unit-torus graph `k`-colorability
  characterization, and Lucas's one-hot Ising graph coloring penalty.
- `PaperLib.Combinatorics.Grid.ModularQueens`: toroidal `n`-queens placements and Pólya's `1918`
  characterization `(∃ c, IsModularQueensPlacement c) ↔ Nat.Coprime n 6`.
- `CslibFrontier.Computability.Complexity.Problems.{Coloring, TSP, MaxCut}`: upstream `NP`-completeness
  theorems for `KColoring`, `TSP`, and `MaxCut`.

## Formalization Notes

1. **Discrete zero locus of $\phi_k$ at multiples of $k$ (`main.tex:88`, `arXiv:2201.10595`)**:
   In `main.tex:88`, the discrete root property of the phase kernel $\phi_k(\theta) =
   \|\sum_{m=0}^{k-1} e^{i m \theta}\|^2$ is written as $\phi_k(i 2 j \pi / k) = 0$ for integer
   $j \neq 0$. At real discrete phase angles $2\pi j / k$ ($j \in \mathbb{Z}$, $k \ge 1$), non-zero
   integer multiples $j = m k$ instead yield $\phi_k(2\pi m) = k^2 > 0$; in particular, at $j = k \neq 0$
   (`Papers.arxiv_2201_10595.cfhPhaseKernel_discrete_roots`), $\phi_k(2\pi k / k) = k^2$, while
   $\phi_k(2\pi j / k) = 0$ holds if and only if $k \nmid j$.
2. **Pairwise phase-distinctness penalty in the TSP CFH objective (`Eq. (7)`, `main.tex:127`,
   `arXiv:2201.10595`)**: On bijective discrete-phase assignments $\sigma : V \simeq \mathrm{Fin}\,N$
   ($N \ge 2$), the literal objective $\widetilde{H_{TS}}(\psi) = \sum_{u, v \neq u} W_{uv}
   \Phi_N(\psi_u, \psi_v e^{2\pi i / N})$ evaluates identically to $N^2$ times the cyclic tour cost
   (`Papers.arxiv_2201_10595.cfhTSPHamiltonian_bijective_tour_eq`). Over unconstrained discrete
   phases $V \to \mu_N$, however, Eq. (7) omits a pairwise phase-distinctness penalty, so the
   constant state $\psi \equiv 1$ gives $\Phi_N(1, e^{2\pi i / N}) = 0$ and $\widetilde{H_{TS}}(1) = 0$,
   strictly below every tour energy when $W_{uv} > 0$
   (`Papers.arxiv_2201_10595.cfhTSPHamiltonian_const_one_lt_tour` and `3`-city witness
   `Papers.arxiv_2201_10595.cfhTSP_triangle_counterexample_witness`). Adding the pairwise
   distinctness penalty $A \sum_{u \neq v} \Phi_N(\psi_u, \psi_v)$ (analogous to the first sum of
   Eq. (9) for modular $N$-queens) in `Papers.arxiv_2201_10595.repairedCfhTSPHamiltonian` leaves
   all bijective tour energies unchanged and guarantees for $N \bar{w} < 2 A$ that every global
   minimizer over unconstrained discrete phases is an optimal Hamiltonian tour
   (`Papers.arxiv_2201_10595.repairedCfhTSPHamiltonian_gt_tour_of_not_injective`).
3. **Ceiling $\lceil \log_p N \rceil$ in multi-oscillator base-$p$ phase encoding (`main.tex:160`,
   `arXiv:2201.10595`)**: When each oscillator resolves $p \ge 2$ discrete phases, `main.tex:160`
   writes the oscillator count per $N$-state variable as $\lfloor \log_p N \rfloor$. When $N$ is not
   an exact power of $p$ ($p^{\lfloor \log_p N \rfloor} < N$, e.g. $p = 3, N = 5$), $\lfloor \log_p N \rfloor$
   oscillators provide fewer than $N$ joint phase states and admit no injective state encoding
   (`Papers.arxiv_2201_10595.not_exists_injective_phase_encoding_floor_log` and
   `Papers.arxiv_2201_10595.phase_encoding_floor_log_counterexample_three_five`). Using the
   ceiling `Nat.clog p N` ($\lceil \log_p N \rceil$, which agrees with $\lfloor \log_p N \rfloor$ on
   exact powers of $p$) gives the exact necessary and sufficient oscillator count per variable and
   satisfies $N \lceil \log_p N \rceil < N^2$ for all $p \ge 2$ and $N \ge 3$
   (`Papers.arxiv_2201_10595.phase_encoding_clog_iff_and_scaling`).
