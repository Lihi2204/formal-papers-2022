# Intrinsically Lipschitz Sections and Applications to Metric Groups (`arXiv:2205.02086`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Daniela Di Donato and Enrico Le Donne, *Intrinsically Lipschitz sections
and applications to metric groups* (`arXiv:2205.02086`, compiled source
`2023_10_02-DD_LD.tex`).

## Scope & Verification

All definitions, propositions, lemmas, theorems, corollaries, examples, and remarks in the compiled
paper are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_2205_02086`, exported through the umbrella module
`Papers/arxiv-2205.02086.lean`.

Five localized discrepancies in the source preprint are documented with compiling counterexamples
and sharp amended statements in `## Formalization Notes` and
`Papers/arxiv-2205.02086/ErrataCounterexamples.lean`. In addition, for Proposition 6
(`2023_10_02-DD_LD.tex:657–719`), the formalization proves the constant `k^2 + 2k` established
in the paper's proof (lines 687–704) and announced in the introductory remark (line 655), where
lines 667 and 712 omit the prime on `k'`.

## Module Overview

- `Papers/arxiv-2205.02086.lean`: Top-level umbrella importing all 13 submodules.
- `Papers/arxiv-2205.02086/Defs.lean`: Core definitions (`IsIntrinsicallyLipschitz`,
  `intrinsicCone`), uniform openness on compact fiber intersections (`remnewok`), cone
  characterization (`propo_ovvia`), Lipschitz quotient characterization (`tivial_Lip_quo`), and
  continuity / closed graph / Hausdorff codomain (`thm1` part `(i)`, `sec_cont`).
- `Papers/arxiv-2205.02086/RelativeAndExamples.lean`: Euclidean graph example (`baby_example`),
  relative intrinsic Lipschitz sections (`defwrtpsinew`, `equation3nov2021`,
  `linkintrinsicocneelip`), and the non-open graph counterexample (`rempiopen`).
- `Papers/arxiv-2205.02086/InfimaAndInducedDist.lean`: Geodesic infimum dichotomy
  (`propINFIMUM`) and the induced fiber distance (`defidf0`, Observations 1–2, `pseudodistance`,
  `equiBIlip`, `inclusionepalle`).
- `Papers/arxiv-2205.02086/Compactness.lean`: Equicontinuity and Ascoli–Arzelà compactness
  (`thm1` parts `(ii)`–`(iii)`, Section 3).
- `Papers/arxiv-2205.02086/AhlforsRegularity.lean`: Local Ahlfors regularity invariance across
  intrinsically Lipschitz graphs (`thm2`) and the two-sheet interval counterexample
  (`exaAhlfors1711`, Section 4).
- `Papers/arxiv-2205.02086/LevelSetsAndExtensions.lean`: Fiber-bi-Lipschitz level-set theorem and
  geodesic extension of partial intrinsically Lipschitz sections (`thm3` parts `(i)`–`(ii)`,
  Section 5).
- `Papers/arxiv-2205.02086/MetricGroups.lean`: Left-invariant metric groups, group splittings,
  semidirect products, Lipschitz property at the identity, and the non-homogeneous first Heisenberg
  group splitting non-example (Sections 6.0–6.2).
- `Papers/arxiv-2205.02086/LieCCProjections.lean`: Adapted bases and Lipschitz projections for
  Carnot–Carathéodory distances on Lie groups (`propLip.0`, `propLip.23`, Section 6.3).
- `Papers/arxiv-2205.02086/FSSCAndQuotient.lean`: FSSC intrinsic Lipschitz maps, quotient metrics,
  cone characterizations, and semidirect section duality (`propEQUIVprop`, repaired
  `propEQUIVprop.0`, `propNEWequivNATALE`, `propNEWequivNATALE.2`, `corol8.8`, `ideaCarnot`
  parts `(ii)`–`(iv)`, Sections 6.4–6.6).
- `Papers/arxiv-2205.02086/GroupAhlfors.lean`: Conjugation Haar modulus (`remHaar`), group
  Ahlfors regularity (`theoremAhlfors`), homogeneous Carnot splittings (`ideaCarnot` part `(i)`),
  and Ahlfors regularity of closed homogeneous subgroups (Section 6.7).
- `Papers/arxiv-2205.02086/CarnotApplications.lean`: Corollary `[FSSC]` (Section 6.7) together
  with non-degenerate Carnot witnesses on `Multiplicative (EuclideanSpace ℝ (Fin 2))` and the
  geodesic non-abelian step-`2` sub-Riemannian Heisenberg group
  `TauCeti.Nil.WithSubRiemannianMetric`.
- `Papers/arxiv-2205.02086/CarnotVittone.lean`: Smooth homogeneous norms on Carnot groups,
  Vittone's level-set and extension theorem (Section 6.8), and Euclidean Carnot witness.
- `Papers/arxiv-2205.02086/ErrataCounterexamples.lean`: Compiling counterexamples under standard
  Lean axioms for all five entries in `## Formalization Notes`.

## Formalization Notes

The notes below record verified mathematical discrepancies found while formalizing Daniela Di Donato
and Enrico Le Donne, *Intrinsically Lipschitz sections and applications to metric groups*
(`arXiv:2205.02086`, compiled source `2023_10_02-DD_LD.tex`).
Each entry below is paired with a compiling counterexample theorem under standard Lean axioms in
`Papers/arxiv-2205.02086/ErrataCounterexamples.lean` and a sharp amended statement proved in the
corresponding module.

---

### 1. Typo in the right-hand side of the relative intrinsic Lipschitz remark (Section 2.3)

- **Location**: `2023_10_02-DD_LD.tex:575` (`arXiv:2205.02086`), Remark immediately following
  Definition `defwrtpsinew`.
- **Source claim**: The displayed rephrasing writes
  `d(x, ψ(π(x))) ≤ L d(x̂, ψ(π(x̂)))` for all `x ∈ φ(Y)`.
- **Note**: Because `x̂ = φ(ŷ) = ψ(ŷ)` lies in the graph of `ψ`, `ψ(π(x̂)) = x̂` and the
  right-hand side vanishes identically, whereas the preceding definition (line 563) and
  subsequent equation (line 580) use `d(x̂, ψ(π(x)))`.
- **Counterexample**: `Papers.arxiv_2205_02086.erratum_defintrlipnuova_counterexample`
  (`ErrataCounterexamples.lean`) on `WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))`
  with `π = Prod.fst`, `ψ(y) = (y, 0)`, and `φ(y) = (y, y)` shows that the literal inequality
  fails for every `L : ℝ`.
- **Repair formalized**: `Papers.arxiv_2205_02086.IsIntrinsicallyLipschitzWrt` and
  `Papers.arxiv_2205_02086.isIntrinsicallyLipschitzWrt_iff_mem_range`
  (`RelativeAndExamples.lean`), following Definition `defwrtpsinew` with `d(x̂, ψ(π(x)))`.

---

### 2. Scaling exponent in Section 2.6, Observation 1 (`k` vs. `k^2`)

- **Location**: `2023_10_02-DD_LD.tex:742` (`arXiv:2205.02086`), Section 2.6, Observation 1.
- **Source claim**: For a `k`-Lipschitz quotient map `π : X → Y`, the fiber distance satisfies
  `d(g₁, F_{g₂}) ≤ k d(F_{g₁}, F_{g₂})`.
- **Note**: Combining the co-Lipschitz upper bound `d(g₁, π⁻¹(π(g₂))) ≤ k d(π(g₁), π(g₂))`
  with the Lipschitz lower bound `d(π(g₁), π(g₂)) ≤ k d(F_{g₁}, F_{g₂})` produces the factor
  `k^2`, which is sharp for `k > 1`.
- **Counterexample**: `Papers.arxiv_2205_02086.erratum_obs1_infDist_counterexample` and
  `Papers.arxiv_2205_02086.erratum_obs1_infDist_counterexample_metric`
  (`ErrataCounterexamples.lean`), together with the sharp `k = 2` witness
  `Papers.arxiv_2205_02086.isLipschitzQuotientWith_infDist_sq_sharp`
  (`InfimaAndInducedDist.lean`).
- **Repair formalized**: `Papers.arxiv_2205_02086.isLipschitzQuotientWith_infDist_le_sq_mul_setInfDist`
  (establishing the sharp factor `k^2`) and
  `Papers.arxiv_2205_02086.isLipschitzQuotientWith_one_infDist_eq_setInfDist` (exact equality
  for `1`-Lipschitz quotients / submetries) in `InfimaAndInducedDist.lean`.

---

### 3. Piecewise formula, `k_ρ` factor, and strengthened cone hypothesis in Theorem 1.3 part `(ii)` (Section 5)

- **Location**: `2023_10_02-DD_LD.tex:1015–1054` (`arXiv:2205.02086`), proof of Theorem 1.3
  part `(ii)` (equation `(int)` and lines 1048, 1052).
- **Source claim**: In constructing the auxiliary map `f_{x₀}`, equation `(int)` sets
  `f_{x₀}(x) = 2(τ(x) - τ(x₀)) - α δ_{τ₀}(x)` on the cone
  `|τ(x) - τ(x₀)| ≤ α δ_{τ₀}(x)` with `α = k L`, while line 1052 evaluates it as
  `2(τ(x̄₀) - τ(x₀) - α δ_{τ₀}(x̄₀)) ≤ 0`, and line 1048 bounds `|τ(x̄₀) - τ(x₀)|` by
  `k L δ_{τ₀}(x̄₀)` without the bi-Lipschitz equivalence factor `k_ρ` between `ρ` and `d`.
- **Note**: With `α = k L` and the literal formula in `(int)`, a point `x̄₀ ∈ φ(Y')` can satisfy
  `|τ(x̄₀) - τ(x₀)| = α δ_{τ₀}(x̄₀)` with `f_{x₀}(x̄₀) = +α δ_{τ₀}(x̄₀) > 0`; additionally, when
  `ρ` is `k_ρ`-bi-Lipschitz equivalent to `d` with `k_ρ > 1`, `|τ(x̄₀) - τ(x₀)|` can exceed
  `k L ρ(x₀, φ_{τ₀}(π(x̄₀)))`.
- **Counterexamples**:
  - `Papers.arxiv_2205_02086.erratum_thm3_int_counterexample` (`ErrataCounterexamples.lean`) on
    `ℝ × ℝ` (`ℓ_∞` metric) shows `2(τ(x̄₀) - τ(x₀)) - k L δ(x̄₀) = 1 > 0`.
  - `Papers.arxiv_2205_02086.erratum_thm3_missing_krho_counterexample` and
    `Papers.arxiv_2205_02086.erratum_thm3_missing_krho_single_k_counterexample`
    (`ErrataCounterexamples.lean`) show
    `k L ρ(x₀, φ_{τ₀}(π(x̄₀))) < |τ(x̄₀) - τ(x₀)|` for `ρ = (1/2) d`.
- **Repair formalized**: Using cone cutoff `β = 2 k k_ρ L` in `extensionAtom` preserves
  continuity across the cone boundary with slopes `1, 2, 3` and ensures `f_{x₀} ≤ 0` on `φ(Y')`.
  Consequently, the repaired formalization in
  `Papers.arxiv_2205_02086.exists_extension_levelSet_of_cone`,
  `Papers.arxiv_2205_02086.exists_extension_levelSet_of_equiv_dist`, and
  `Papers.arxiv_2205_02086.exists_extension_levelSet_of_dist` (`LevelSetsAndExtensions.lean`), as
  well as `Papers.arxiv_2205_02086.exists_extension_levelSet_of_cone_dep` (`CarnotVittone.lean`),
  differs from the literal statement of Theorem 1.3 part `(ii)` in three respects:
  1. Hypothesis `(2)` is strengthened from the cone `{|τ - τ₀| ≤ k L δ_{τ₀}}` to the wider cone
     `{|τ - τ₀| ≤ 2 k k_ρ L δ_{τ₀}}`.
  2. The output Lipschitz and fiber-bi-Lipschitz constant `K` is weakened from `2k(Lk + 2)` to
     `2k(k k_ρ L + 2)` (specializing to `2k(kL + 2)` when `ρ = dist` and `k_ρ = 1` in
     `exists_extension_levelSet_of_dist`).
  3. `exists_extension_levelSet_of_cone` additionally assumes `Continuous (ρ x₀)` for every
     `x₀ : X` (whereas `exists_extension_levelSet_of_equiv_dist` deduces continuity from the
     metric axioms on `ρ`).

---

### 4. Swapped roles of `N` and `H` in Corollary `propEQUIVprop.0` (Section 6.5)

- **Location**: `2023_10_02-DD_LD.tex:1790–1796` (`arXiv:2205.02086`), Corollary `propEQUIVprop.0`.
- **Source claim**: In a semidirect metric group `G = N ⋊ H` with `N` boundedly compact and
  `π_H` Lipschitz, the statement asserts that a section `ψ : N → G` of `π_N` is intrinsically
  Lipschitz if and only if `ψ` is bi-Lipschitz.
- **Note**: Proposition 12 (`2023_10_02-DD_LD.tex:1743–1757`) establishes that `π_H : G → H` (not
  `π_N : G → N`) is a Lipschitz quotient map. Applying Proposition 4 therefore characterizes
  intrinsically Lipschitz sections `φ : H → G` of `π_H`, whereas sections `ψ : N → G` of `π_N`
  need not even be Lipschitz.
- **Counterexample**: `Papers.arxiv_2205_02086.erratum_propEQUIVprop0_counterexample`
  (`ErrataCounterexamples.lean`) on `HeisenbergGroupN 1 = heisenbergOneNormal ⋊ heisenbergOneHoriz`
  exhibits a right-translated section `ψ(n) = n h₀` of `π_N` that is intrinsically `2`-Lipschitz
  while `π_H` is `1`-Lipschitz and `N` is proper, yet `ψ` is not Lipschitz.
- **Repair formalized**: `Papers.arxiv_2205_02086.exists_isIntrinsicallyLipschitz_splitProjRightSub_iff_biLipschitzWith`
  (`FSSCAndQuotient.lean`), characterizing sections of `π_H` (`splitProjRightSub`).

---

### 5. Converse constant in Corollary `corol8.8` (Section 6.6)

- **Location**: `2023_10_02-DD_LD.tex:1885–1900` (`arXiv:2205.02086`), Corollary `corol8.8`.
- **Source claim**: For `G = N ⋊ H` with `π_N` `k`-Lipschitz at `1` and fixed `L > 0`, the
  statement asserts equivalence between `(1)` `ψ` being FSSC intrinsically `L`-Lipschitz at `h₁`
  and `(2)` disjointness of the translated FSSC cone `C_H(1/L̂)` from `Γ_ψ` for every
  `L̂ ≥ (L + 1) k`.
- **Note**: While `(1) ⇒ (2)` holds with `L̂ ≥ (L + 1) k`, the converse `(2) ⇒ (1)` does not
  recover the exact constant `L` (only `L̂ + 1`).
- **Counterexample**: `Papers.arxiv_2205_02086.erratum_corol8_8_counterexample`
  (`ErrataCounterexamples.lean`) on `Multiplicative (EuclideanSpace ℝ (Fin 2))` with `k = 1`,
  `L = 1`, and linear map `ψ(x, 0) = (0, (3/2) x)` satisfies `(2)` for every
  `L̂ ≥ (1 + 1) · 1 = 2`, yet `ψ` is not FSSC `1`-Lipschitz at `1` (its sharp constant is `3/2`).
- **Repair formalized**: Forward bound
  `Papers.arxiv_2205_02086.disjoint_fsscCone_of_isFSSCIntrinsicallyLipschitzAt`, quantitative
  converse `Papers.arxiv_2205_02086.isFSSCIntrinsicallyLipschitzAt_of_disjoint_fsscCone`, and
  existential equivalence `Papers.arxiv_2205_02086.corol8_8_iff` in `FSSCAndQuotient.lean`.

## Source & Attribution

- **Title**: *Intrinsically Lipschitz sections and applications to metric groups*
- **Author(s)**: Daniela Di Donato, Enrico Le Donne
- **Copyright**: Copyright © 2022 Daniela Di Donato, Enrico Le Donne (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.02086v2 (`arXiv:2205.02086v2`); arXiv math.MG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
