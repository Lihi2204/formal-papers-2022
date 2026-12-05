module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia G. Berloff, "Complex matter field
   universal models with optimal scaling for solving combinatorial optimization problems",
   arXiv:2201.10595, https://arxiv.org/abs/2201.10595. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10595.Defs
public import Papers.arxiv_2201_10595.GraphColoring
public import Papers.arxiv_2201_10595.ModularQueens
public import Papers.arxiv_2201_10595.TravellingSalesman

/-!
# Complex Matter Field Universal Models with Optimal Scaling (`arXiv:2201.10595`)

Public root umbrella module for the Lean 4 formalization of Natalia G. Berloff, *"Complex matter
field universal models with optimal scaling for solving combinatorial optimization problems"*
(`arXiv:2201.10595`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero megatheorem axioms:

- `Papers.arxiv_2201_10595.Defs`: complex-oscillator representation, optical-optimizer
  Hamiltonian `H_G` (`Eq. (1)`) and exact specializations to classical Ising (`H_I`) and XY
  (`H_{XY}`), gain-dissipative CIM/polariton/Hopfield dynamical vector fields (`Eqs. (2)–(4)`) with
  `HasDerivAt` Lyapunov energy dissipation, Fejér/CFH basis kernels `φ_k` and `Φ_k` (`Eq. (5)`),
  algebraic Ising universality via `Φ_2` and `π`-phase shifts, and `NP`-completeness bridges to
  `Cslib.Complexity.{KColoring, TSP, MaxCut}`.
- `Papers.arxiv_2201_10595.GraphColoring`: `1`-to-`1` complex oscillator scaling (`|V|` vs.
  `k |V|` Ising spins), continuous unit-torus and discrete-phase exactness of `\widetilde{H_{GC}}`
  (`Eq. (5)`), and concrete Figure 1 Petersen-graph `3`-coloring / `2`-non-colorability witness.
- `Papers.arxiv_2201_10595.TravellingSalesman`: Ising TSP (`Eq. (6)`), CFH TSP (`Eq. (7)`) on
  bijective discrete-phase tours, Case-1 unconstrained synchronous-collapse counterexample on
  `K_3`, and sharp pairwise distinctness-penalty repair.
- `Papers.arxiv_2201_10595.ModularQueens`: Ising (`Eq. (8)`) and CFH (`Eq. (9)`) modular
  `N`-queens exactness on `N` oscillators + Pólya's `gcd(N, 6) = 1` characterization, Figure 1 & 3
  `N = 5` witness, closed-form and derivative proofs of Figure 3 amplitude-annealing escape from
  spurious unit-amplitude local minima, and sharp `⌈log_p N⌉` multi-oscillator base-`p` scaling.
-/

public section

namespace Papers.arxiv_2201_10595

end Papers.arxiv_2201_10595
