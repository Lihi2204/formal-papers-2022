# `arxiv-2201.08308`: The Energy-Delay Pareto Front in Cache-enabled Integrated Access and Backhaul mmWave HetNets

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of `arXiv:2201.08308v1` in namespace
`Papers.arxiv_2201_08308`.

## Formalization Notes

The notes below record one statement discrepancy in the compiled LaTeX source
`EDPareto.tex` of Wen Shang and Vasilis Friderikos,
*The Energy-Delay Pareto Front in Cache-enabled Integrated Access and Backhaul mmWave HetNets*
(`arXiv:2201.08308v1`, 20 January 2022), together with editorial and notational notes where routine
domain conventions are made explicit in Lean 4.

---

### 1. Note

#### Constraint (14d): Implicit Summation over Base Stations in User QoS Rate Bound

1. **Source location**: `EDPareto.tex` (`arXiv:2201.08308v1`),
   Section III, Constraint (14d) (line 213) and accompanying
   explanation (line 223), read together with the single-base-station association rule in
   Section II-B (line 80):
   - Line 80: *"With $a_{ij}(i\in\mathcal{U},j\in\mathcal{B}),$ we refer to the association
     relationship between UEs and BSs, and each UE is associated with only one BS."*
   - Line 213: `$r_{ij}a_{ij} \ge \gamma_i$`
   - Line 223: *"Constraint (14d) is a QoS requirement, where $\gamma_i$ refers to data
     rate requirement of the $i^{th}$ user."*

2. **Explanation**:
   Constraint (14d) writes $r_{ij} a_{ij} \ge \gamma_i$ (omitting the access superscript $a$ on
   $r_{ij}^a$ and leaving quantification over $j \in \mathcal{B}$ unstated). Under the standing
   two-tier heterogeneous-network model ($B \ge 1$ small cell base stations plus one macro base
   station, so $|\mathcal{B}| = B + 1 \ge 2$) and binary single-base-station association
   ($a_{ij} \in \{0, 1\}$ with $\sum_{j \in \mathcal{B}} a_{ij} = 1$), each user $i \in \mathcal{U}$
   is served by a unique base station $j^*(i)$ and satisfies $a_{ij} = 0$ for every other base
   station $j \ne j^*(i)$. Consequently, if $r_{ij}^a a_{ij} \ge \gamma_i$ is read universally over
   all pairs $(i, j) \in \mathcal{U} \times \mathcal{B}$, evaluating at any non-serving base station
   $j \ne j^*(i)$ gives $r_{ij}^a a_{ij} = 0 < \gamma_i$ whenever user $i$ has a positive data-rate
   requirement $\gamma_i > 0$, making the constraint infeasible for every bandwidth split
   $\eta \in \mathbb{R}$. Consistent with line 223, the intended per-user QoS constraint sums over
   $j \in \mathcal{B}$ to bound user $i$'s achieved access rate,
   $\sum_{j \in \mathcal{B}} r_{ij}^a a_{ij} \ge \gamma_i$ (equivalently,
   $a_{ij} = 1 \implies r_{ij}^a \ge \gamma_i$, or $r_{ij}^a a_{ij} \ge \gamma_i a_{ij}$ for all
   $i, j$).

3. **Lean counterexamples on genuine carriers (`Papers/arxiv_2201_08308/QoSConstraints.lean`)**:
   - `Papers.arxiv_2201_08308.not_isLiteralAccessQoS_of_singleAssociation`: proves for every
     two-tier network with $B > 0$, `IsSingleAssociation a`, and $\exists i, \gamma_i > 0$ that
     `¬ IsLiteralAccessQoS a p sinr W γ η` holds for all $\eta \in \mathbb{R}$.
   - `Papers.arxiv_2201_08308.erratum14d_literal_infeasible`: instantiates the disproof on a
     concrete 2D Euclidean two-tier HetNet in `EuclideanSpace ℝ (Fin 2)` (`erratum14dBsPos`,
     `erratum14dUePos`) satisfying coverage radii $R_M = 400\,\mathrm{m}$ and
     $R_S = 40\,\mathrm{m}$, geometric nearest-SBS / MBS association `geomAssoc`, Zipf content
     popularity `zipfProb 2 1`, positive `accessSINR` and `backhaulSNR` from Table I physical
     parameters, and $\gamma_0 > 0$.

4. **Amended formulation and equivalences (`Papers/arxiv_2201_08308/QoSConstraints.lean`)**:
   - `Papers.arxiv_2201_08308.IsAccessQoS`: formalizes
     $\forall i \in \mathcal{U},\; \gamma_i \le \sum_{j \in \mathcal{B}} r_{ij}^a a_{ij}$.
   - `Papers.arxiv_2201_08308.isAccessQoS_iff_forall_eq_one` and
     `Papers.arxiv_2201_08308.isAccessQoS_iff_mul_le`: prove equivalence under
     `IsSingleAssociation a` with $\forall i, j,\; a_{ij} = 1 \to \gamma_i \le r_{ij}^a$ and
     $\forall i, j,\; \gamma_i a_{ij} \le r_{ij}^a a_{ij}$.
   - `Papers.arxiv_2201_08308.isAccessQoS_iff_etaMinQoS_le`,
     `Papers.arxiv_2201_08308.erratum14d_repaired_feasible`, and
     `Papers.arxiv_2201_08308.erratum14d_feasibleSet_mem`: establish the closed-form lower bound
     $\eta \ge \eta_{\min}$ and joint mixed-integer feasibility on the same 2D Euclidean HetNet.

---

### 2. Editorial and Notational Notes (No Repair Hypothesis Added)

- **Index-set and cardinality symbols ($\mathcal{J}$ vs. $\mathcal{B}$, $J$ vs. $B$, $M$ vs. $K$)**:
  Section II-A (line 66) denotes the base-station set by $\mathcal{B} = \{0, 1, \dots, B\}$ and
  Section II-B (line 76) denotes the catalog by $\mathcal{K} = \{1, \dots, K\}$, whereas
  Section II-D (lines 96, 110, 120–125) and Eq. (10) (line 169) write $\mathcal{J}$ for
  $\mathcal{B}$ and $J$ for the number $B$ of wireless-backhauled SBSs, and Table I (line 249)
  writes $M = 200$ for the catalog size $K$. Similarly, simulation prose on line 233 mentions
  $10^7$ bits per file (`proseFileBits`) while Table I on line 247 lists $Q = 10^6$ bits
  (`table1FileBits`). All optimization theorems are parameterized over general $(B, U, K, N, Q)$.
- **1-meter reference propagation factor (`EDPareto.tex` line 99)**:
  Line 99 writes $\beta = \frac{c}{(4\pi f_c)^2}$ rather than the dimensionless 1-meter Friis
  factor $\left(\frac{c}{4\pi f_c}\right)^2$. `NetworkChannel.lean` provides both `refLossPrinted`
  and `friisRefLoss`, while `accessSINR` and `backhaulSNR` accept any positive reference factor
  $\beta > 0$.
- **Wireless backhaul delay term at the fiber-backhauled MBS (`EDPareto.tex` lines 179, 186)**:
  Equations (11)–(12) print $(1 - x_{jm}) \frac{Q}{r_{j0}^b}$ across all $j \in \mathcal{B}$,
  whereas Eq. (4) (line 121) defines the wireless backhaul rate $r_{j0}^b$ only for SBSs $j \ne 0$
  (matching $\sum_{j \in \mathcal{B} \setminus \{0\}}$ in Eqs. (6) and (9), as MBS $j = 0$ is
  fiber-connected to the core data center storing all catalog files, lines 66 and 76).
  `EnergyDelay.lean` defines `requestDelay` with wireless backhaul delay active for $j \ne 0$ and
  proves in `requestDelay_eq_printed_of_mbs_full_cache` that it coincides with the two-term formula
  for all $j \in \mathcal{B}$ whenever $x_{0m} = 1$ at the core-connected MBS.
- **Zero-traffic backhaul links and active-bandwidth endpoints (`EDPareto.tex` lines 120, 209,
  216)**:
  When an SBS $j \ne 0$ caches the entire catalog ($N \ge K$, as in Table I at $N = 200$) or has no
  associated users, its wireless backhaul traffic load vanishes. `IsBackhaulQoS` guards
  $r_{j0}^b \ge \tau_j$ by positive backhaul load, and `isBackhaulQoS_iff_affine` proves exact
  equivalence with the cleared-denominator affine inequality across both positive-load and
  zero-load regimes. Likewise, `IsBandwidthActive` excludes zero bandwidth on active links
  ($\eta > 0$ when user associations exist; $\eta < 1$ when positive cache-miss backhaul load
  exists), which holds automatically whenever $\gamma_i > 0$ and $\tau_j > 0$
  (`isBandwidthActive_of_pos_qos`).
- **Weighted-sum scalarization vs. full discrete Pareto set (`EDPareto.tex` line 220)**:
  For every $\alpha \in (0, 1)$ and $\delta_e, \delta_d > 0$, any minimizer of the weighted-sum
  objective (13) on either the mixed-integer `feasibleSet` or `relaxedFeasibleSet` is both Pareto
  efficient (`isEfficient_of_isMinOn_scalarizedObj`) and Geoffrion properly efficient
  (`isGeoffrionProperlyEfficient_of_isMinOn_scalarizedObj`), and on the convex continuous
  relaxation `relaxedFeasibleSet` ($N < K$), `isGeoffrionProperlyEfficient_relaxed_iff_exists_alpha`
  proves that $\alpha \in (0, 1)$ scalarization recovers the exact set of Geoffrion properly
  efficient solutions.

## Source & Attribution

- **Title**: *The Energy-Delay Pareto Front in Cache-enabled Integrated Access and Backhaul mmWave HetNets*
- **Authors**: Wen Shang and Vasilis Friderikos (Department of Engineering, King's College London, London WC2R 2LS, U.K.)
- **Copyright**: Copyright © 2022 Wen Shang and Vasilis Friderikos, retained under the Creative Commons Attribution 4.0 International license.
- **Source**: https://arxiv.org/abs/2201.08308 — formalized version `arXiv:2201.08308v1` (20 January 2022; LaTeX source `EDPareto.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of the CC BY 4.0 license (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2201_08308.lean` and `Papers/arxiv_2201_08308/*.lean`, together with this `README.md`, are an AI-generated formalization adapted from `arXiv:2201.08308v1` by translating its mathematical models, optimization formulations, and analytical properties into machine-checked Lean 4 definitions and theorems. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

All formalized declarations are proved in **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms, zero imported megatheorems, and zero
unproven conjecture assumptions.

- **Formalized scope (Sections I–V)**:
  - Two-tier macro/small-cell 2D Euclidean spatial topology (`EuclideanSpace ℝ (Fin 2)`), finite
    Zipf content popularity (`TauCeti.Probability.finiteZipfMeasure`), deterministic nearest-SBS /
    MBS-fallback user association (`geomAssoc`), out-of-band IAB mmWave bandwidth splitting,
    Nakagami-$m$ / normalized Gamma small-scale fading (`TauCeti.Probability.nakagamiMeasure`),
    interference, access SINR, backhaul SNR, traffic loads, and achievable Shannon data rates
    (Section II-A–II-D, Equations 1–4).
  - Content caching energy, fractional power control, access and wireless backhaul transmission
    energy, exact reduction to the closed-form energy identity (Equation 10 from Equations 3–9),
    per-request and aggregated delivery delay (Equations 11–12), joint convexity in $(\eta, x)$,
    and rotated second-order cone (`ProperCone.rotatedSecondOrderCone ℝ`) epigraph reformulations
    underlying CVX/MOSEK conic solvers (Section II-E and Section III).
  - Mixed-integer and continuous-relaxation feasible sets (Constraints 14a–14e), disproof of the
    literal universal $(i, j)$ reading of Constraint (14d) paired with three equivalent per-user QoS
    formulations and closed-form interval bounds $[\eta_{\min}, \eta_{\max}(x)]$, cleared-denominator
    affine equivalence of Constraint (14e), closed-form optimal bandwidth partitioning $\eta^*(x)$,
    mixed-integer global minimum attainment, Pareto and Geoffrion proper efficiency of weighted-sum
    optima (`PaperLib.Optimization.Multiobjective`), and exact Geoffrion scalarization
    completeness on the convex relaxation (Section III, Equation 13).
  - Table I decibel conversions and physical parameter bounds, strict energy–delay competitiveness
    along the Pareto front, monotone comparative statics in preference weight $\alpha \in [0, 1]$
    and caching duration $T$, equal-weight ($\alpha = 1 / 2$) dominance over delay-only and
    energy-only extremes, closed-form greedy Zipf top-$N$ delay-only global optimality, capacity
    saturation, a concrete HetNet witness for unweighted-sum degradation under large capacity when
    $\alpha < 1 / 2$, no-edge-caching baseline dominance, and end-to-end verification on a concrete
    3-BS / 3-UE / 4-file 2D Euclidean HetNet (Section IV and Section V).
- **Out-of-scope empirical plots**:
  - Numerical Monte Carlo curves generated in MATLAB2020 with CVX and MOSEK over unspecified random
    400m-by-400m spatial drops in Section IV (`Figures 3–5`) are empirical simulation experiments
    outside formal scope.

## Module Architecture

- [`Papers/arxiv_2201_08308.lean`](Papers/arxiv_2201_08308/): root umbrella module publicly
  re-exporting the entire formalization via `ComparativeStatics`.
- [`NetworkChannel.lean`](Papers/arxiv_2201_08308/NetworkChannel.lean): Section II-A–II-D network topology, Zipf
  popularity, 2D Euclidean association, out-of-band spectrum split, Nakagami/Gamma fading, SINR/SNR,
  link rates, and Section IV-1 Table I physical parameters.
- [`EnergyDelay.lean`](Papers/arxiv_2201_08308/EnergyDelay.lean): Section II-E caching and transmission energy, fractional
  power control, closed-form energy and delay identities (Equations 5–12), joint convexity, and
  rotated second-order cone epigraph characterizations.
- [`QoSConstraints.lean`](Papers/arxiv_2201_08308/QoSConstraints.lean): Section III Constraints (14a)–(14e), Constraint
  (14d) discrepancy counterexamples and per-user equivalences, affine backhaul QoS characterization,
  mixed-integer and convex-relaxed feasible sets, and greedy top-$N$ Zipf traffic-load optimality.
- [`ParetoOptimization.lean`](Papers/arxiv_2201_08308/ParetoOptimization.lean): Section III Equation (13) normalized
  weighted-sum scalarization, Pareto and Geoffrion proper efficiency, convex-relaxation
  completeness, closed-form bandwidth partitioning $\eta^*(x)$, and mixed-integer global attainment.
- [`ComparativeStatics.lean`](Papers/arxiv_2201_08308/ComparativeStatics.lean): Section IV analytical trade-offs,
  $\alpha$- and $T$-comparative statics, $\alpha = 1 / 2$ normalized-sum optimality, closed-form
  delay-only top-$N$ optimality, capacity saturation and degradation witness, no-edge-caching
  baseline comparison, and 3-BS / 3-UE / 4-file 2D Euclidean HetNet benchmark.

## Source Correspondence (`EDPareto.tex`)

| Paper Section / Item | Source Location | Lean Module | Key Declarations (`Papers.arxiv_2201_08308.*`) |
|:--- |:--- |:--- |:--- |
| Two-tier MBS/SBS topology & bit capacity | §II-A–II-B (L64–79) | `NetworkChannel.lean` | `sbsFinset`, `card_sbsFinset`, `sbsBitCapacity`, `sum_mul_le_sbsBitCapacity_iff` |
| Zipf file popularity distribution | §II-B (L76–78, L113) | `NetworkChannel.lean` | `zipfProb`, `zipfProb_eq_finiteZipfMeasure_real`, `sum_zipfProb`, `isProbDist_zipfProb`, `strictAnti_zipfProb`, `ueRequestProb` |
| Single-BS & 2D Euclidean nearest-SBS/MBS association | §II-B (L80) | `NetworkChannel.lean` | `IsSingleAssociation`, `inSbsCoverage`, `associatedBS`, `geomAssoc`, `isSingleAssociation_geomAssoc`, `geomAssoc_zero_eq_one_iff`, `dist_associatedBS_le_of_ne_zero` |
| Out-of-band mmWave IAB spectrum split | §II-C–II-D (L82–94, L125) | `NetworkChannel.lean` | `accessBandwidth`, `backhaulTotalBandwidth`, `sbsBackhaulBandwidth`, `accessBandwidth_add_backhaulTotalBandwidth`, `sum_sbsBackhaulBandwidth` |
| Nakagami-$m$ fading & normalized Gamma gain | §II-D (L99) | `NetworkChannel.lean` | `hasLaw_sq_gammaMeasure_of_nakagami`, `ae_pos_sq_of_hasLaw_nakagami`, `integral_sq_of_hasLaw_nakagami` |
| Access SINR & backhaul SNR | §II-D, Eqs. (1)–(2) (L95–105) | `NetworkChannel.lean` | `refLossPrinted`, `friisRefLoss`, `euclideanPathLoss`, `linkInterference`, `accessSINR`, `backhaulSNR` |
| Access & backhaul traffic loads and link rates | §II-D, Eqs. (3)–(4) (L107–126) | `NetworkChannel.lean` | `accessTrafficLoad`, `backhaulTrafficLoad`, `accessRate`, `backhaulRate` |
| Caching, transmission, & closed-form energy | §II-E-1, Eqs. (5)–(10) (L128–171) | `EnergyDelay.lean` | `cachingEnergy`, `fractionalPowerAlloc`, `accessTxEnergyBS`, `backhaulTxEnergy`, `wirelessTxEnergy`, `totalEnergy`, `totalEnergyClosedForm`, `totalEnergy_eq_totalEnergyClosedForm` |
| Per-request & closed-form aggregated delay | §II-E-2, Eqs. (11)–(12) (L174–188) | `EnergyDelay.lean` | `requestDelay`, `requestDelay_eq_printed_of_mbs_full_cache`, `aggregatedDelay`, `aggregatedDelayClosedForm`, `aggregatedDelay_eq_aggregatedDelayClosedForm` |
| Joint convexity & rotated second-order cone form | §III (L225) | `EnergyDelay.lean` | `quadOverLin`, `convexOn_quadOverLin`, `quadOverLin_le_iff_mem_rotatedSecondOrderCone`, `inv_le_iff_mem_rotatedSecondOrderCone`, `convexOn_totalEnergyClosedForm`, `convexOn_aggregatedDelayClosedForm` |
| Constraints (14a)–(14e) & feasible sets | §III, Constraints (14a)–(14e) (L198–224) | `QoSConstraints.lean` | `IsBinaryCache`, `IsRelaxedCache`, `IsCapacityFeasible`, `IsBandwidthFraction`, `IsBandwidthActive`, `IsLiteralAccessQoS`, `not_isLiteralAccessQoS_of_singleAssociation`, `IsAccessQoS`, `IsBackhaulQoS`, `isBackhaulQoS_iff_affine`, `feasibleSet`, `relaxedFeasibleSet`, `convex_relaxedFeasibleSet` |
| Weighted-sum scalarization, Pareto & Geoffrion efficiency, & attainment | §III, Eq. (13) (L194–225) | `ParetoOptimization.lean` | `energyDelayVec`, `scalarizedObj`, `isEfficient_of_isMinOn_scalarizedObj`, `isGeoffrionProperlyEfficient_of_isMinOn_scalarizedObj`, `isGeoffrionProperlyEfficient_relaxed_iff_exists_alpha`, `optEtaUnconstrained`, `optEtaForCache`, `exists_isMinOn_scalarizedObj_feasibleSet`, `exists_paretoOptimal_scalarizedObj` |
| Table I physical parameters & unit conversions | §IV-1, Table I (L232–274) | `NetworkChannel.lean` | `dbmToWatt`, `dbiToLinear`, `table1MbsRadius`–`table1NlosExp`, `table1_power_ordering` |
| Analytical trade-offs, baselines, & 2D HetNet benchmark | §I (L56), §IV-2–IV-4 (L276–379), §V (L380–382) | `ComparativeStatics.lean` | `delay_lt_of_energy_lt_of_pareto`, `energy_antitone_alpha`, `delay_monotone_alpha`, `normalizedEDSum_half_le_extremes`, `totalCachedFiles_antitone_cachingTime`, `isMinOn_delayOnly_topNCache`, `isMinOn_of_capacity_saturation`, `exists_capacity_increase_degrades_normalizedEDSum`, `scalarizedObj_min_le_noCache`, `benchmark_joint_pareto_and_relaxed_completeness` |
