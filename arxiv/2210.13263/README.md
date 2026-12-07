# Driver Locations Harvesting Attack on pRide (`arXiv:2210.13263`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Driver Locations Harvesting Attack on pRide*
- **Author(s)**: Shyam Murthy, Srinivas Vivek
- **Copyright**: Copyright © 2022 Shyam Murthy, Srinivas Vivek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.13263 (`arXiv:2210.13263v3`); DOI: https://doi.org/10.1007/978-3-031-23020-2_36
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the algebraic, geometric, number-theoretic, and cryptographic results of
Shyam Murthy and Srinivas Vivek, *Driver Locations Harvesting Attack on pRide*
(`arXiv:2210.13263`), in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

The paper analyzes the **enhanced pRide** privacy-preserving ride-hailing protocol of Huang et al.
(IEEE Trans. Vehicular Technology, 2021), in which the Service Provider (SP) homomorphically
blinds each driver's squared Euclidean distances to the four corners of her rectangular grid cell
using random positive integers `(e, r)` via `V = e · D + r`. We formalize:

1. **Spatial grid model & private comparison correctness** (`Defs.lean`): integer UTM squared
   Euclidean distance with an exact bridge to `EuclideanSpace ℝ (Fin 2)`, rectangular grid cells
   (`RectGrid`), the British Flag identity `D_ll + D_ru = D_lu + D_rl`, the strict enhancement
   inequality `D_maxdist ≤ D_diag`, uniform grid systems (`GridSystem`) with `SR = 1` adjacent
   cells, the affine blinding equations (Eq. (1)), correctness of `privateCompare`, and
   affine/somewhat-homomorphic encryption interfaces (`AffineHE`, `SHE`).
2. **Blinding-factor and distance recovery** (`DistanceRecovery.lean`): pairwise difference
   cancellation (Eq. (3)), algebraic difference simplification (Eq. (6)), universal divisibility
   by the offline grid common factor (Eq. (7)), the exact closed form
   `recoverE = e · gcd(reducedOffsetX, reducedOffsetY)`, exact recovery of `(e, r)` and all four
   corner distances under coprime reduced offsets, negative-`r` error detection, and a
   permutation-invariant British Flag sorted-difference recovery algorithm.
3. **Trilateration, equiprobable reflections, and rider-circle filtering**
   (`LocationRecovery.lean`): ordered trilateration uniqueness and integer reconstruction, the
   exact geometric classification of unordered corner-distance multisets in `ℝ²` (`D₂` orbit of
   size `≤ 4` for non-square rectangular grids vs. `D₄` orbit of size `≤ 8` for square grids),
   the `≤ 16` (and exact `16`) candidate count across `SR = 1` adjacent grids (and `≤ 4 |S|` for
   general search radii), guaranteed inclusion of the true driver location on the rider-circle
   (`Metric.sphere`), local uniqueness conditions, permutation-invariant end-to-end harvesting
   (`harvestLocations`), and the Section 3.3 perturbation-mitigation analysis.
4. **Asymptotic coprimality probability** (`CoprimeDensity.lean`): exact Möbius-inversion count of
   coprime `k`-tuples in `{1, …, N}^k`, convergence to `1 / ζ(k)` for `k ≥ 2` and `6 / π²` for
   `k = 2`, and numerical bounds `0.60 < 6 / π² < 0.61`.
5. **Cryptographic security refutation** (`SecurityBreak.lean`): instantiation in
   `Cslib.Crypto.Protocols.PerfectSecrecy` with arbitrary SP blinding `(e, r)` and corner
   permutation `σ` (proving failure of `CiphertextIndist` and `PerfectlySecret` via
   `sortedBlindedCorners`) and as a 3-party `Cslib.Crypto.Protocols.MPC.Protocol` over an arbitrary
   sound `SHE` scheme with Rider key generation `(pk, sk)`, SHE-encrypted Rider/Driver/SP
   messages, arbitrary SP blinding `(e, r)`, and arbitrary corner permutation `σ`, proving protocol
   correctness, a universal `≥ 1/2` semi-honest distinguishing advantage lower bound against every
   unbounded `CoalitionSimulator`, failure of `PerfectSemiHonestPrivateLe 1` and `Negligible`
   security (formalizing the invalidation of Theorem 4 of Huang et al.), and a joint
   intended-domain non-vacuity witness.

Empirical city-map simulations using SageMath, Python, and the Google Nearest Roads API
(Section 4, Table 1, `main.tex:675-785`) are outside the scope of deductive formalization.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2210_13263/Defs.lean) | `sqDist`, `toEuclidean`, `Corner`, `RectGrid`, `GridSystem`, `blind`, `BlindedComparison`, `permutedBlindComparison`, `privateCompare`, `AffineHE`, `SHE` |
| [DistanceRecovery.lean](Papers/arxiv_2210_13263/DistanceRecovery.lean) | Eq. (3)–(7), `commonFactor`, `recoverE`, `recoverR`, `recoverCornerDist`, `sortedBlindedCorners`, `recoverEFromSorted`, counterexamples |
| [LocationRecovery.lean](Papers/arxiv_2210_13263/LocationRecovery.lean) | `reconstructPoint`, `rectReflections`, `squareSymmetriesReal`, `gridCandidatesFromDists`, `candidatesInCells`, `filterByRiderCircle`, `harvestLocations` |
| [CoprimeDensity.lean](Papers/arxiv_2210_13263/CoprimeDensity.lean) | `coprimeTupleCount`, Möbius inversion, asymptotic density `1 / ζ(k)` and `6 / π² ∈ (0.60, 0.61)` |
| [SecurityBreak.lean](Papers/arxiv_2210_13263/SecurityBreak.lean) | `pRideBlindingEncScheme`, `pRideProtocol`, `pRideFunctionality`, `pRideAttackDistinguisher`, `≥ 1/2` advantage bound, `¬ Negligible`, non-vacuity witness |

## Source Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2210_13263.*`) |
| :--- | :--- |
| §2.1, `D_maxdist ≤ D_diag` (`main.tex:188-191, 386-390`) | `RectGrid.maxCornerSqDist_le_diagSq`, `RectGrid.maxCornerSqDist_lt_diagSq`, `RectGrid.enhanced_check_of_basic_check` |
| §2.1, Eq. (1) `pride:eqn_one` & Step 17 (`main.tex:408-427`) | `blind`, `blindComparison`, `permutedBlindComparison`, `privateCompare_blindComparison_iff`, `AffineHE.dec_blindCT`, `SHE.dec_sqDistCT` |
| §3.1, Eq. (3) & pairwise GCD (`main.tex:535-551`) | `diffP_blindComparison` .. `diffU_blindComparison`, `gcd_diffP_diffQ_eq`, `gcd_diffP_diffQ_eq_self_iff` |
| §3.1, Remark on `1 / ζ(n)` and `6 / π²` (`main.tex:552-555`) | `coprimeTupleCount_eq_sum_moebius`, `tendsto_coprime_density`, `tendsto_coprime_pair_density`, `six_div_pi_sq_bounds` |
| §3.1, Eq. (6)–(7) & common factors (`main.tex:561-579`) | `sqDist_sub_eq`, `commonFactor_dvd_sqDist_sub`, `recoverE_eq_mul_gcd`, `recoverE_eq_iff`, `e_dvd_recoverE` |
| §3.1, recovering `r`, `D_xy`, negative-`r` check (`main.tex:581-588`) | `recoverR_eq`, `recoverCornerDist_eq`, `recover_all_distances`, `recoverE_ne_of_recoverR_le_zero` |
| §3.1–3.2, random corner order (`main.tex:529, 592-594`) | `sortedBlindedCorners_perm`, `sortedBlindedCorners_britishFlag`, `recoverEFromSorted_eq_mul_gcd` |
| §3.2, trilateration & 4 equiprobable points (`main.tex:598-607`) | `trilaterateOrdered_unique`, `reconstructPoint_eq`, `cornerDistMultisetReal_eq_iff_of_ne_width_height`, `gridCandidatesFromDists_eq_rectReflections` |
| §3.2 & §4.1 Rem. 2, `SR = 1` (16 candidates) & general `SR` (`main.tex:606-607, 621, 724-728`) | `card_sr1_candidates_le_sixteen`, `card_sr1_candidates_eq_sixteen`, `card_candidatesInCells_le` |
| §3.2, rider-circle guarantee (`main.tex:618-627`) | `mem_filterByRiderCircle_self`, `toEuclidean_mem_sphere_of_mem_filterByRiderCircle`, `unique_reflection_on_riderCircle`, `mem_harvestLocations_self` |
| §3.3, perturbation mitigation (`main.tex:646-665`) | `perturbed_driver_recovered_within_radius` |
| §1.2 & §2.1–2.2, invalidation of pRide Theorem 4 (`main.tex:286-290, 441-467`) | `pRideBlindingEncScheme_not_perfectlySecret`, `pRideProtocol_correct`, `pRide_semiHonest_advantage_ge_half`, `pRide_not_perfectSemiHonestPrivateLe_one`, `pRide_advantage_not_negligible` |

## Formalization Notes

During formalization of `arXiv:2210.13263`, we noted three minor statement clarifications in the
source manuscript (`main.tex`), each witnessed by a public
counterexample theorem under standard Lean axioms:

1. **Extra factor `e` in literal Eq. (7) (`main.tex:573`)**: After defining
   `P = e · (D_ll - D_lu)` in Eq. (3) (`main.tex:538`) and Eq. (6) (`main.tex:569`), Eq. (7)
   (`main.tex:573`) writes `P' = (e · P) / (gcd(x₁ - x₂, y₁ - y₂) · gcd(2, x₁ + x₂, y₁ + y₂))`.
   Because `P` already includes the factor `e` (and the adversary does not know `e` before solving
   for it), the numerator is intended to be `P` rather than `e · P`. Under the literal numerator
   `e · P`, the GCD returns `e²` rather than `e` whenever `e > 1` and the reduced offsets are
   coprime; see the compiling witness `Papers.arxiv_2210_13263.literal_eq7_extra_e_counterexample`
   (where `e = 2` yields `4 ≠ 2`). All recovery theorems use the corrected numerator `P`.
2. **Coprimality hypothesis for exact recovery of `e` (`main.tex:576`)**: Line 576 states
   unqualifiedly that `GCD(P', Q', R', S', T', U')` gives the value of `e`, whereas Section 4.2
   (`main.tex:744-747`) notes that in unsuccessful experimental runs the retrieved value is a
   multiple of `e`. We establish the exact closed form
   `recoverE = e · gcd(reducedOffsetX g p, reducedOffsetY g p)` (`recoverE_eq_mul_gcd`), proving
   that exact recovery occurs if and only if the reduced grid-midline offsets are coprime
   (`recoverE_eq_iff`), together with the concrete witness
   `Papers.arxiv_2210_13263.gcd_prime_strict_multiple_counterexample` (where `e = 7` on
   `[0, 4] × [0, 6]` at `(0, 1)` yields `14 = 2e ≠ e`).
3. **Non-square rectangular grids (`D₂`, 4 points) vs. square grids (`D₄`, 8 points)
   (`main.tex:598-602, 621`)**: Section 3.2 states that unordered corner distances determine 4
   equiprobable points per grid (16 across the 4 `SR = 1` adjacent grids). Our classification
   theorems show that this holds precisely for non-square rectangular grids (`g.width ≠ g.height`,
   symmetry group `D₂`, `cornerDistMultisetReal_eq_iff_of_ne_width_height`), whereas on a square
   grid (`g.width = g.height`) the dihedral symmetry group `D₄` allows up to 8 points per grid
   (`cornerDistMultisetReal_eq_iff_of_eq_width_height`), witnessed concretely by
   `Papers.arxiv_2210_13263.square_grid_eight_solutions_counterexample` (8 integer points in
   `[0, 4] × [0, 4]` sharing the corner-distance multiset `{1, 9, 17, 25}`).
