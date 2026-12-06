module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhipeng Lu, Xianchang Meng, "Asymptotic
   estimate on the distance energy of lattices", arXiv:2211.12682,
   https://arxiv.org/abs/2211.12682, DOI: https://doi.org/10.55016/ojs/cdm.v20i2.76744. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2211_12682/README.md.
-/

public import PaperLib.Geometry.Euclidean.DistanceSet.Energy
public import PaperLib.NumberTheory.QuadraticForm.MeanSquare.MullerPillar
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Data.Fintype.Pi

import PaperLib.NumberTheory.QuadraticForm.ThreeSquares.GaussLegendre
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.SumFourSquares

/-!
# Distance Energy of Higher-Dimensional Square Grids

Formalization of Section 4 (*Distance energy of square grids in higher dimensions*) of Z. Lu and
X. Meng, *Asymptotic estimate on the distance energy of lattices* (`arXiv:2211.12682v1`).

For $m \ge 3$ and $N \in \mathbb{N}$, let $L = \lfloor N^{1/m} \rfloor$ and let
$P = [1, L]^m \subset \mathbb{R}^m$ be the $m$-dimensional integer square grid of parameter $N$.
Writing $r_m(n) = \#\{x \in \mathbb{Z}^m \mid \sum_{i=1}^m x_i^2 = n\}$, this module establishes:

1. Exact finite sandwich inequalities bounding the off-diagonal $L^2$ distance energy $E_2(P)$
   above and below by partial sums of $r_m(n)^2$, proved under standard Lean axioms.
2. W. Müller's mean-square asymptotics for representation numbers of primitive even
   positive-definite integral quadratic forms (`ModularForm.muller_gramReprCount_sq_sum_higher` and
   `ModularForm.muller_gramReprCount_sq_sum_binary`), together with the specialization to sums of
   $m$ squares $Q = 2 I_m$.
3. Tight asymptotic order $E_2(P) = \Theta(N^{2 + (2m - 2)/m})$ (and the corresponding all-pairs
   order $\widetilde{E}_2(P) = \Theta(N^{2 + (2m - 2)/m})$) for $P = [\lfloor N^{1/m} \rfloor]^m$
   in every dimension $m \ge 3$.
4. Tight distinct-distance count $\mathrm{dist}(P) = \Theta(N^{2/m})$ for $m \ge 3$ via the
   Gauss–Legendre three-square theorem (`m = 3`) and Lagrange's four-square theorem (`m ≥ 4`),
   proved under standard Lean axioms, and optimality of the Cauchy–Schwarz distinct-distance
   bound $(|P|^2 - |P|)^2 / E_2(P) \le |\mathrm{dist}(P)| \le C |P|^4 / E_2(P)$ on square grids.
5. Connection to the canonical $L^2$ distance-energy bound
   `EuclideanGeometry.ErdosDistanceEnergyBound`, its spatial conjecture
   `EuclideanGeometry.ErdosSpatialDistanceEnergyConjecture` (`m = 3`), the Cauchy–Schwarz reduction
   to `EuclideanGeometry.ErdosDistinctDistancesBound`, Lenz's orthogonal-circles refutation for
   $m \ge 4$ (`not_erdosDistanceEnergyBound_four_le`), and cardinality-form extremality of higher
   square grids, proved under standard Lean axioms (plus `muller_gramReprCount_sq_sum_higher` on
   the grid lower bound).

## Main declarations

* `Papers.arxiv_2211_12682.gridSideLength`, `Papers.arxiv_2211_12682.higherSquareGrid`,
  `Papers.arxiv_2211_12682.sumOfSquaresReprCount`: integer $m$-th root side length
  $\lfloor N^{1/m} \rfloor$, Euclidean square grid $[1, \lfloor N^{1/m} \rfloor]^m \subset
  \mathbb{R}^m$, and sum-of-$m$-squares representation count $r_m(n)$.
* `Papers.arxiv_2211_12682.higherSquareGrid_distanceEnergy_two_le`,
  `Papers.arxiv_2211_12682.higherSquareGrid_distanceEnergy_two_le_sq_mul`,
  `Papers.arxiv_2211_12682.higherSquareGrid_distanceEnergy_two_ge`: exact finite upper and lower
  sandwich bounds on $E_2([\lfloor N^{1/m} \rfloor]^m)$ in terms of $\sum r_m(n)^2$.
* `Papers.arxiv_2211_12682.muller_gramReprCount_sq_higher`,
  `Papers.arxiv_2211_12682.muller_gramReprCount_sq_binary`,
  `Papers.arxiv_2211_12682.mullerBinaryConst_and_factor_formulas`,
  `Papers.arxiv_2211_12682.sumOfSquaresReprCount_sq_sum_higher`: W. Müller's mean-square
  asymptotics in dimensions $m \ge 3$ and $m = 2$, binary constant formulas, and specialization to
  $r_m(n)$.
* `Papers.arxiv_2211_12682.exists_bounds_higherSquareGrid_distanceEnergy_two`,
  `Papers.arxiv_2211_12682.higherSquareGrid_distanceEnergy_two_isTheta`,
  `Papers.arxiv_2211_12682.higherSquareGrid_allPairsDistanceEnergy_two_isTheta`: tight asymptotic
  order $E_2([\lfloor N^{1/m} \rfloor]^m) = \Theta(N^{2 + (2m - 2)/m})$ for $m \ge 3$.
* `Papers.arxiv_2211_12682.higherSquareGrid_distinctDistances_card_ge_four_le`,
  `Papers.arxiv_2211_12682.higherSquareGrid_distinctDistances_card_ge_three`,
  `Papers.arxiv_2211_12682.higherSquareGrid_distinctDistances_isTheta`,
  `Papers.arxiv_2211_12682.higherSquareGrid_distinctDistances_optimal_energy_bound`,
  `Papers.arxiv_2211_12682.higherSquareGrid_distinctDistances_isTheta_card_pow_four_div_energy`:
  distinct-distance asymptotics on $[\lfloor N^{1/m} \rfloor]^m$ and optimality of the second-moment
  distinct-distance bound for $m \ge 3$.
* `Papers.arxiv_2211_12682.erdosDistinctDistancesBound_of_energyBound`,
  `Papers.arxiv_2211_12682.erdosSpatialDistinctDistancesBound_of_spatialEnergyConjecture`,
  `Papers.arxiv_2211_12682.not_erdosDistanceEnergyBound_four_le`,
  `Papers.arxiv_2211_12682.higherSquareGrid_distanceEnergy_two_card_bounds`,
  `Papers.arxiv_2211_12682.higherSquareGrid_three_extremal_of_spatialEnergyConjecture`:
  conditional Erdős distinct-distance reductions, Lenz's refutation for $m \ge 4$, unconditional
  cardinality-form bounds on $[\lfloor N^{1/m} \rfloor]^m$, and spatial extremality under
  Conjecture 4.4.

## Source correspondence

* `main.tex` (`arXiv:2211.12682v1`, Section 4, lines 195–227):
  * Grid carrier $P = [\sqrt[m]{N}]^m$ and representation count $r_m(n)$ (`main.tex:196`):
    `gridSideLength`, `gridSideLength_def`, `gridSideLength_zero_right`, `gridSideLength_one_left`,
    `pow_gridSideLength_le`, `lt_succ_gridSideLength_pow`, `gridSideLength_eq_iff`,
    `gridSideLength_pow`, `gridSideLength_mono`, `tendsto_gridSideLength_atTop`,
    `higherSquareGrid`, `higherSquareGrid_def`, `higherSquareGrid_eq_image`,
    `mem_higherSquareGrid_iff`, `card_higherSquareGrid`, `card_higherSquareGrid_le`,
    `card_higherSquareGrid_isEquivalent`, `sumOfSquaresReprCount`, `sumOfSquaresReprCount_def`,
    `intGramQuad_two_smul_one`, `sumOfSquaresReprCount_eq_ncard`, `sumOfSquaresReprCount_zero`,
    `finite_sumOfSquares_eq`.
  * Finite sandwich inequalities for $E_2(P)$ (`main.tex:197`):
    `higherSquareGrid_distPairCount_sqrt_le`, `higherSquareGrid_distPairCount_sqrt_ge`,
    `higherSquareGrid_distanceEnergy_two_eq_sum`, `higherSquareGrid_distanceEnergy_two_le`,
    `higherSquareGrid_distanceEnergy_two_le_sq_mul`, `higherSquareGrid_distanceEnergy_two_ge`.
  * Lemma 4.1 (`\label{lem-Muller}`, `main.tex:199-211`):
    `muller_gramReprCount_sq_higher`, `muller_gramReprCount_sq_binary`,
    `mullerBinaryConst_and_factor_formulas`, `sumOfSquaresReprCount_sq_sum_higher`,
    `sumOfSquaresReprCount_sq_sum_isEquivalent_higher`, `sumOfSquaresReprCount_sq_sum_two`.
  * Corollary 4.2 (`\label{cor-3 d}`, `main.tex:213-216`):
    `exists_bounds_higherSquareGrid_distanceEnergy_two`,
    `higherSquareGrid_distanceEnergy_two_isTheta`,
    `higherSquareGrid_allPairsDistanceEnergy_two_isTheta`,
    `higherSquareGrid_distanceEnergy_two_card_bounds`.
  * Distinct distances via Legendre (`m = 3`) and Lagrange (`m ≥ 4`) and Section 4's distinct-
    distance optimality corollary (`main.tex:217-222`):
    `higherSquareGrid_distinctDistances_card_le`,
    `higherSquareGrid_distinctDistances_card_ge_four_le`,
    `higherSquareGrid_distinctDistances_card_ge_three`,
    `higherSquareGrid_distinctDistances_card_ge`,
    `exists_bounds_higherSquareGrid_distinctDistances`,
    `higherSquareGrid_distinctDistances_isTheta`,
    `higherSquareGrid_distinctDistances_optimal_energy_bound`,
    `higherSquareGrid_distinctDistances_isTheta_card_pow_four_div_energy`.
  * Section 4's distance-energy conjecture and conditional reduction (`main.tex:224-227`):
    `erdosDistinctDistancesBound_of_energyBound`,
    `erdosSpatialDistinctDistancesBound_of_spatialEnergyConjecture`,
    `not_erdosDistanceEnergyBound_four_le`,
    `higherSquareGrid_three_extremal_of_spatialEnergyConjecture`.

## Formalization Notes

None.
-/

public section

open Asymptotics Filter Finset Matrix
open scoped Topology

namespace Papers.arxiv_2211_12682

/-! ### 1. Higher-Dimensional Square Grid and Sum-of-Squares Carriers -/

/-- The integer side length $\lfloor N^{1/m} \rfloor$ of the $m$-dimensional square grid of size
parameter $N$. -/
noncomputable def gridSideLength (m N : ℕ) : ℕ :=
  ⌊(N : ℝ) ^ (1 / (m : ℝ))⌋₊

/-- Defining formula for `gridSideLength`. -/
theorem gridSideLength_def (m N : ℕ) :
    gridSideLength m N = ⌊(N : ℝ) ^ (1 / (m : ℝ))⌋₊ := by rfl

@[simp]
theorem gridSideLength_zero_right {m : ℕ} (hm : 1 ≤ m) :
    gridSideLength m 0 = 0 := by
  have hm0 : (1 : ℝ) / (m : ℝ) ≠ 0 := by
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    positivity
  rw [gridSideLength_def, Nat.cast_zero, Real.zero_rpow hm0, Nat.floor_zero]

@[simp]
theorem gridSideLength_one_left (N : ℕ) :
    gridSideLength 1 N = N := by
  rw [gridSideLength_def, Nat.cast_one, div_one, Real.rpow_one, Nat.floor_natCast]

/-- For `1 ≤ m`, the `m`-th power of `gridSideLength m N` never exceeds `N`. -/
theorem pow_gridSideLength_le {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    gridSideLength m N ^ m ≤ N := by
  have hmR : (m : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    exact this.ne'
  have hfloor : (gridSideLength m N : ℝ) ≤ (N : ℝ) ^ (1 / (m : ℝ)) :=
    Nat.floor_le (by positivity)
  have hpow : (gridSideLength m N : ℝ) ^ m ≤ ((N : ℝ) ^ (1 / (m : ℝ))) ^ m :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hfloor m
  have hrhs : ((N : ℝ) ^ (1 / (m : ℝ))) ^ m = (N : ℝ) := by
    rw [← Real.rpow_natCast _ m, ← Real.rpow_mul (Nat.cast_nonneg N),
      one_div_mul_cancel hmR, Real.rpow_one]
  rw [hrhs] at hpow
  exact_mod_cast hpow

/-- For `1 ≤ m`, `N` is strictly smaller than `(gridSideLength m N + 1) ^ m`, so
`gridSideLength m N` is the exact integer `m`-th root of `N`. -/
theorem lt_succ_gridSideLength_pow {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    N < (gridSideLength m N + 1) ^ m := by
  have hm_ne : m ≠ 0 := by omega
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm_ne
  have hlt : (N : ℝ) ^ (1 / (m : ℝ)) < (gridSideLength m N : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hpow : ((N : ℝ) ^ (1 / (m : ℝ))) ^ m < ((gridSideLength m N : ℝ) + 1) ^ m :=
    pow_lt_pow_left₀ hlt (by positivity) hm_ne
  have hlhs : ((N : ℝ) ^ (1 / (m : ℝ))) ^ m = (N : ℝ) := by
    rw [← Real.rpow_natCast _ m, ← Real.rpow_mul (Nat.cast_nonneg N),
      one_div_mul_cancel hmR, Real.rpow_one]
  rw [hlhs] at hpow
  have hcast :
      ((gridSideLength m N : ℝ) + 1) ^ m = (((gridSideLength m N + 1) ^ m : ℕ) : ℝ) := by
    push_cast
    rfl
  rw [hcast] at hpow
  exact_mod_cast hpow

/-- Unique integer-root characterization of `gridSideLength m N` for `1 ≤ m`:
`gridSideLength m N = L` if and only if `L ^ m ≤ N < (L + 1) ^ m`. -/
theorem gridSideLength_eq_iff {m N L : ℕ} (hm : 1 ≤ m) :
    gridSideLength m N = L ↔ L ^ m ≤ N ∧ N < (L + 1) ^ m := by
  constructor
  · rintro rfl
    exact ⟨pow_gridSideLength_le hm N, lt_succ_gridSideLength_pow hm N⟩
  · rintro ⟨hle, hlt⟩
    have hlo := pow_gridSideLength_le hm N
    have hhi := lt_succ_gridSideLength_pow hm N
    rcases lt_trichotomy (gridSideLength m N) L with hML | hEq | hLM
    · have h1 : (gridSideLength m N + 1) ^ m ≤ L ^ m :=
        Nat.pow_le_pow_left (by omega) m
      omega
    · exact hEq
    · have h1 : (L + 1) ^ m ≤ gridSideLength m N ^ m :=
        Nat.pow_le_pow_left (by omega) m
      omega

@[simp]
theorem gridSideLength_pow {m : ℕ} (hm : 1 ≤ m) (L : ℕ) :
    gridSideLength m (L ^ m) = L :=
  (gridSideLength_eq_iff hm).mpr
    ⟨le_rfl, Nat.pow_lt_pow_left (Nat.lt_succ_self L) (by omega)⟩

/-- Monotonicity of `gridSideLength m` in the size parameter `N`. -/
theorem gridSideLength_mono (m : ℕ) : Monotone (gridSideLength m) := by
  intro a b hab
  rw [gridSideLength_def, gridSideLength_def]
  refine Nat.floor_mono ?_
  exact Real.rpow_le_rpow (Nat.cast_nonneg a) (by exact_mod_cast hab) (by positivity)

/-- For `1 ≤ m`, `gridSideLength m N → ∞` as `N → ∞`. -/
theorem tendsto_gridSideLength_atTop {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (gridSideLength m) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro L
  refine ⟨L ^ m, fun N hN ↦ ?_⟩
  calc
    L = gridSideLength m (L ^ m) := (gridSideLength_pow hm L).symm
    _ ≤ gridSideLength m N := gridSideLength_mono m hN

private noncomputable def natGridEmb (m : ℕ) : (Fin m → ℕ) ↪ EuclideanSpace ℝ (Fin m) where
  toFun x := WithLp.toLp 2 fun i ↦ (x i : ℝ)
  inj' a b hab := by
    ext i
    exact Nat.cast_injective (congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hab)

/-- The `m`-dimensional integer square grid
$P = [1, \lfloor N^{1/m} \rfloor]^m \subset \mathbb{R}^m$ of size parameter `N`, consisting of all
Euclidean points `(x₁, …, xₘ)` with integer coordinates `1 ≤ xᵢ ≤ gridSideLength m N`. -/
noncomputable def higherSquareGrid (m N : ℕ) : Finset (EuclideanSpace ℝ (Fin m)) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 1 (gridSideLength m N)).map (natGridEmb m)

/-- Defining formula for `higherSquareGrid`. -/
theorem higherSquareGrid_def (m N : ℕ) :
    higherSquareGrid m N =
      (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 1 (gridSideLength m N)).map
        ⟨fun x : Fin m → ℕ ↦ WithLp.toLp 2 fun i ↦ (x i : ℝ), fun a b hab ↦ by
          ext i
          exact Nat.cast_injective (congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hab)⟩ := by
  rfl

/-- Equivalence of `higherSquareGrid m N` with the `Finset.image` of the integer box
`[1, gridSideLength m N]^m` under `(x ↦ WithLp.toLp 2 (fun i ↦ (x i : ℝ)))`. -/
theorem higherSquareGrid_eq_image {m : ℕ} [DecidableEq (EuclideanSpace ℝ (Fin m))] (N : ℕ) :
    higherSquareGrid m N =
      (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 1 (gridSideLength m N)).image
        (fun x : Fin m → ℕ ↦ WithLp.toLp 2 fun i ↦ (x i : ℝ)) := by
  ext p
  simp only [higherSquareGrid, Finset.mem_map, Finset.mem_image, Fintype.mem_piFinset, mem_Icc,
    natGridEmb]
  rfl

@[simp, grind =]
theorem mem_higherSquareGrid_iff {m N : ℕ} {p : EuclideanSpace ℝ (Fin m)} :
    p ∈ higherSquareGrid m N ↔
      ∃ x : Fin m → ℕ, (∀ i, 1 ≤ x i ∧ x i ≤ gridSideLength m N) ∧
        p = WithLp.toLp 2 fun i ↦ (x i : ℝ) := by
  simp only [higherSquareGrid, Finset.mem_map, Fintype.mem_piFinset, mem_Icc, natGridEmb]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩

/-- The cardinality of `higherSquareGrid m N` equals `gridSideLength m N ^ m`. -/
@[simp]
theorem card_higherSquareGrid (m N : ℕ) :
    (higherSquareGrid m N).card = gridSideLength m N ^ m := by
  simp [higherSquareGrid, Fintype.card_piFinset]

/-- For `1 ≤ m`, the cardinality of `higherSquareGrid m N` never exceeds `N`. -/
theorem card_higherSquareGrid_le {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    (higherSquareGrid m N).card ≤ N := by
  rw [card_higherSquareGrid]
  exact pow_gridSideLength_le hm N

/-- For `1 ≤ m`, the cardinality of `higherSquareGrid m N` is asymptotically equivalent to `N` as
`N → ∞`. -/
theorem card_higherSquareGrid_isEquivalent {m : ℕ} (hm : 1 ≤ m) :
    (fun N : ℕ ↦ ((higherSquareGrid m N).card : ℝ)) ~[atTop] (fun N : ℕ ↦ (N : ℝ)) := by
  have hz : ∀ᶠ N : ℕ in atTop, (N : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact_mod_cast (by omega : N ≠ 0)
  rw [Asymptotics.isEquivalent_iff_tendsto_one hz]
  have hlower_lim :
      Tendsto (fun L : ℕ ↦ ((L : ℝ) / ((L : ℝ) + 1)) ^ m) atTop (𝓝 1) := by
    have h1 : Tendsto (fun L : ℕ ↦ 1 - 1 / ((L : ℝ) + 1)) atTop (𝓝 (1 - 0)) := by
      refine tendsto_const_nhds.sub ?_
      exact tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    rw [sub_zero] at h1
    have hpow := h1.pow m
    rw [one_pow] at hpow
    refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with L _
    congr 1
    have hpos : (L : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hpos]
    ring
  have hcomp :
      Tendsto (fun N : ℕ ↦ ((gridSideLength m N : ℝ) / ((gridSideLength m N : ℝ) + 1)) ^ m)
        atTop (𝓝 1) :=
    hlower_lim.comp (tendsto_gridSideLength_atTop hm)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hcomp tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    dsimp [Pi.div_apply]
    rw [card_higherSquareGrid, Nat.cast_pow, div_pow]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hsucc_lt : (N : ℝ) < ((gridSideLength m N : ℝ) + 1) ^ m := by
      have h := lt_succ_gridSideLength_pow hm N
      have hcast : (((gridSideLength m N + 1) ^ m : ℕ) : ℝ) =
          ((gridSideLength m N : ℝ) + 1) ^ m := by
        push_cast
        rfl
      rw [← hcast]
      exact_mod_cast h
    exact div_le_div_of_nonneg_left (pow_nonneg (Nat.cast_nonneg _) m) hN_pos hsucc_lt.le
  · filter_upwards [eventually_ge_atTop 1] with N hN
    dsimp [Pi.div_apply]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hle : ((higherSquareGrid m N).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast card_higherSquareGrid_le hm N
    exact (div_le_one hN_pos).mpr hle

/-- Representation count $r_m(n) = \#\{x \in \mathbb{Z}^m \mid \sum_{i=1}^m x_i^2 = n\}$, defined
via the canonical half-Gram representation count of `2 • (1 : Matrix (Fin m) (Fin m) ℤ)`. -/
noncomputable def sumOfSquaresReprCount (m n : ℕ) : ℕ :=
  ModularForm.gramReprCount ((2 : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ)) n

/-- Defining formula for `sumOfSquaresReprCount`. -/
theorem sumOfSquaresReprCount_def (m n : ℕ) :
    sumOfSquaresReprCount m n =
      ModularForm.gramReprCount ((2 : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ)) n := by rfl

/-- Evaluating `ModularForm.intGramQuad` on twice the `m × m` identity matrix yields the sum of
squares $\sum_{i=1}^m x_i^2$. -/
theorem intGramQuad_two_smul_one {m : ℕ} (x : Fin m → ℤ) :
    ModularForm.intGramQuad ((2 : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ)) x = ∑ i, x i ^ 2 := by
  rw [ModularForm.intGramQuad_def]
  have hsum :
      (∑ i : Fin m, ∑ j : Fin m, x i * ((2 : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ)) i j * x j) =
        2 * ∑ i : Fin m, x i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      ring
    · intro j _ hji
      simp [Matrix.one_apply_ne hji.symm]
    · simp
  rw [hsum, Int.mul_ediv_cancel_left _ (by decide)]

/-- Set-cardinality characterization of `sumOfSquaresReprCount m n`:
`sumOfSquaresReprCount m n = #{x : Fin m → ℤ | ∑ i, x i ^ 2 = n}`. -/
theorem sumOfSquaresReprCount_eq_ncard (m n : ℕ) :
    sumOfSquaresReprCount m n = {x : Fin m → ℤ | ∑ i, x i ^ 2 = (n : ℤ)}.ncard := by
  rw [sumOfSquaresReprCount_def, ModularForm.gramReprCount_def]
  simp only [intGramQuad_two_smul_one]

@[simp]
theorem sumOfSquaresReprCount_zero (m : ℕ) :
    sumOfSquaresReprCount m 0 = 1 :=
  ModularForm.gramReprCount_zero (ModularForm.isEvenPosDefGram_two_smul_one m)

/-- Every integer sum-of-squares shell `{x : Fin m → ℤ | ∑ i, x i ^ 2 = n}` is finite. -/
theorem finite_sumOfSquares_eq (m n : ℕ) :
    {x : Fin m → ℤ | ∑ i, x i ^ 2 = (n : ℤ)}.Finite := by
  simpa only [intGramQuad_two_smul_one] using
    (ModularForm.isEvenPosDefGram_two_smul_one m).finite_intGramQuad_eq n

/-! ### 2. Exact Finite Sandwich Inequalities for Higher-Dimensional Square Grids -/

private noncomputable def sqrtNatEmb : ℕ ↪ ℝ where
  toFun n := Real.sqrt (n : ℝ)
  inj' a b hab := by
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hab
    dsimp at hsq
    rw [Real.sq_sqrt (Nat.cast_nonneg a), Real.sq_sqrt (Nat.cast_nonneg b)] at hsq
    exact_mod_cast hsq

private theorem dist_sq_natGridEmb {m : ℕ} (a b : Fin m → ℕ) :
    dist (natGridEmb m a) (natGridEmb m b) ^ 2 =
      ((∑ i : Fin m, ((a i : ℤ) - (b i : ℤ)).natAbs ^ 2 : ℕ) : ℝ) := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hval : (natGridEmb m a - natGridEmb m b).ofLp i = (a i : ℝ) - (b i : ℝ) := rfl
  have hz : ((a i : ℤ) - (b i : ℤ)) ^ 2 = ((((a i : ℤ) - (b i : ℤ)).natAbs ^ 2 : ℕ) : ℤ) := by
    rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs]
  rw [hval]
  calc
    ((a i : ℝ) - (b i : ℝ)) ^ 2
      = ((((a i : ℤ) - (b i : ℤ)) ^ 2 : ℤ) : ℝ) := by push_cast; rfl
    _ = (((((a i : ℤ) - (b i : ℤ)).natAbs ^ 2 : ℕ) : ℤ) : ℝ) :=
        congrArg (Int.cast : ℤ → ℝ) hz
    _ = ((((a i : ℤ) - (b i : ℤ)).natAbs ^ 2 : ℕ) : ℝ) := Int.cast_natCast _

private theorem dist_natGridEmb {m : ℕ} (a b : Fin m → ℕ) :
    dist (natGridEmb m a) (natGridEmb m b) =
      Real.sqrt ((∑ i : Fin m, ((a i : ℤ) - (b i : ℤ)).natAbs ^ 2 : ℕ) : ℝ) := by
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_natGridEmb]

private theorem distinctDistances_higherSquareGrid_subset_sub_one (m N : ℕ) :
    (higherSquareGrid m N).distinctDistances ⊆
      (Finset.Icc 1 (m * (gridSideLength m N - 1) ^ 2)).map sqrtNatEmb := by
  intro r hr
  rw [Finset.mem_distinctDistances_iff] at hr
  rcases hr with ⟨p, hp, q, hq, hpq, rfl⟩
  simp only [higherSquareGrid, Finset.mem_map, Fintype.mem_piFinset, mem_Icc] at hp hq
  rcases hp with ⟨a, ha, rfl⟩
  rcases hq with ⟨b, hb, rfl⟩
  let n : ℕ := ∑ i : Fin m, ((a i : ℤ) - (b i : ℤ)).natAbs ^ 2
  have hn_pos : 1 ≤ n := by
    have hab : a ≠ b := fun h ↦ hpq (congrArg (natGridEmb m) h)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    have hi_pos : 1 ≤ ((a i : ℤ) - (b i : ℤ)).natAbs ^ 2 := by
      have hne : ((a i : ℤ) - (b i : ℤ)).natAbs ≠ 0 := by omega
      exact Nat.one_le_pow 2 _ (Nat.pos_of_ne_zero hne)
    exact le_trans hi_pos
      (Finset.single_le_sum (f := fun j ↦ ((a j : ℤ) - (b j : ℤ)).natAbs ^ 2)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  have hn_le : n ≤ m * (gridSideLength m N - 1) ^ 2 := by
    calc
      n = ∑ i : Fin m, ((a i : ℤ) - (b i : ℤ)).natAbs ^ 2 := rfl
      _ ≤ ∑ _ : Fin m, (gridSideLength m N - 1) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_left ?_ 2
            have ha_i := ha i
            have hb_i := hb i
            omega
      _ = m * (gridSideLength m N - 1) ^ 2 := by simp
  rw [Finset.mem_map]
  exact ⟨n, Finset.mem_Icc.mpr ⟨hn_pos, hn_le⟩, (dist_natGridEmb a b).symm⟩

private theorem distinctDistances_higherSquareGrid_subset_sq (m N : ℕ) :
    (higherSquareGrid m N).distinctDistances ⊆
      (Finset.Icc 1 (m * gridSideLength m N ^ 2)).map sqrtNatEmb := by
  refine (distinctDistances_higherSquareGrid_subset_sub_one m N).trans ?_
  refine Finset.map_subset_map.mpr (Finset.Icc_subset_Icc_right ?_)
  exact Nat.mul_le_mul_left m (Nat.pow_le_pow_left (Nat.sub_le _ 1) 2)

private theorem distPairCount_higherSquareGrid_sqrt_eq (m N : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (higherSquareGrid m N).distPairCount (Real.sqrt (n : ℝ)) =
      (((Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 1 (gridSideLength m N)) ×ˢ
          (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 1 (gridSideLength m N))).filter
        fun ab ↦ (∑ i : Fin m, ((ab.1 i : ℤ) - (ab.2 i : ℤ)) ^ 2) = (n : ℤ)).card := by
  classical
  let Box : Finset (Fin m → ℕ) :=
    Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 1 (gridSideLength m N)
  have himg : higherSquareGrid m N = Box.map (natGridEmb m) := rfl
  have h1 :
      (Box.map (natGridEmb m)).distPairCount (Real.sqrt (n : ℝ)) =
        ((Box.offDiag.filter fun ab ↦
            dist (natGridEmb m ab.1) (natGridEmb m ab.2) = Real.sqrt (n : ℝ))).card := by
    rw [Finset.distPairCount_eq_card_filter_offDiag]
    let g : (Fin m → ℕ) × (Fin m → ℕ) ↪ EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) :=
      ⟨fun ab ↦ (natGridEmb m ab.1, natGridEmb m ab.2), fun u v huv ↦
        Prod.ext ((natGridEmb m).injective (congrArg Prod.fst huv))
          ((natGridEmb m).injective (congrArg Prod.snd huv))⟩
    have hmap :
        ((Box.offDiag.filter fun ab ↦
            dist (natGridEmb m ab.1) (natGridEmb m ab.2) = Real.sqrt (n : ℝ)).map g) =
          (Box.map (natGridEmb m)).offDiag.filter fun pq ↦ dist pq.1 pq.2 = Real.sqrt (n : ℝ) := by
      ext ⟨p, q⟩
      simp only [Finset.mem_map, mem_filter, mem_offDiag, Prod.exists, g]
      constructor
      · rintro ⟨a, b, ⟨⟨ha, hb, hab⟩, hd⟩, heq⟩
        cases heq
        exact ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, fun h ↦ hab ((natGridEmb m).injective h)⟩, hd⟩
      · rintro ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hpq⟩, hd⟩
        exact ⟨a, b, ⟨⟨ha, hb, fun h ↦ hpq (congrArg (natGridEmb m) h)⟩, hd⟩, rfl⟩
    rw [← hmap, card_map]
  rw [himg, h1]
  congr 1
  ext ⟨a, b⟩
  simp only [mem_filter, mem_offDiag, mem_product]
  have hiff_dist :
      dist (natGridEmb m a) (natGridEmb m b) = Real.sqrt (n : ℝ) ↔
        (∑ i : Fin m, ((a i : ℤ) - (b i : ℤ)) ^ 2) = (n : ℤ) := by
    rw [dist_natGridEmb]
    have hinj := sqrtNatEmb.injective
    have hsqrt :
        Real.sqrt ((∑ i : Fin m, ((a i : ℤ) - (b i : ℤ)).natAbs ^ 2 : ℕ) : ℝ) =
            Real.sqrt (n : ℝ) ↔
          (∑ i : Fin m, ((a i : ℤ) - (b i : ℤ)).natAbs ^ 2) = n :=
      ⟨fun h ↦ hinj h, fun h ↦ congrArg sqrtNatEmb h⟩
    rw [hsqrt, ← Int.ofNat_inj]
    simp only [Nat.cast_sum, Nat.cast_pow, Int.natCast_natAbs, sq_abs]
  constructor
  · rintro ⟨⟨ha, hb, _⟩, hd⟩
    exact ⟨⟨ha, hb⟩, hiff_dist.mp hd⟩
  · rintro ⟨⟨ha, hb⟩, hsum⟩
    refine ⟨⟨ha, hb, fun hab ↦ ?_⟩, hiff_dist.mpr hsum⟩
    subst hab
    simp at hsum
    omega

/-- Upper bound on a single distance multiplicity in `higherSquareGrid m N`: for every `n ≥ 1`,
the number of ordered grid pairs at distance `√n` is at most
`|higherSquareGrid m N| * sumOfSquaresReprCount m n`. -/
theorem higherSquareGrid_distPairCount_sqrt_le (m N : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (higherSquareGrid m N).distPairCount (Real.sqrt (n : ℝ)) ≤
      (higherSquareGrid m N).card * sumOfSquaresReprCount m n := by
  classical
  rw [distPairCount_higherSquareGrid_sqrt_eq m N hn]
  let Box : Finset (Fin m → ℕ) :=
    Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 1 (gridSideLength m N)
  let Shell : Finset (Fin m → ℤ) := (finite_sumOfSquares_eq m n).toFinset
  have hShell_card : Shell.card = sumOfSquaresReprCount m n := by
    rw [sumOfSquaresReprCount_eq_ncard, Set.ncard_eq_toFinset_card _ (finite_sumOfSquares_eq m n)]
  have hBox_card : Box.card = (higherSquareGrid m N).card := by
    simp [Box, higherSquareGrid]
  rw [← hBox_card, ← hShell_card, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn
    (fun ab : (Fin m → ℕ) × (Fin m → ℕ) ↦ (ab.2, fun i ↦ (ab.1 i : ℤ) - (ab.2 i : ℤ))) ?_ ?_
  · intro ⟨a, b⟩ hab
    simp only [mem_coe, mem_filter, mem_product] at hab
    simp only [mem_coe, mem_product, Shell, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨hab.1.2, hab.2⟩
  · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
    have hb : b₁ = b₂ := congrArg Prod.fst heq
    subst hb
    have hdiff : (fun i ↦ (a₁ i : ℤ) - (b₁ i : ℤ)) = (fun i ↦ (a₂ i : ℤ) - (b₁ i : ℤ)) :=
      congrArg Prod.snd heq
    refine Prod.ext (funext fun i ↦ ?_) rfl
    have hi : (a₁ i : ℤ) - (b₁ i : ℤ) = (a₂ i : ℤ) - (b₁ i : ℤ) := congrFun hdiff i
    exact Int.ofNat.inj (sub_left_inj.mp hi)

/-- Lower bound on a single distance multiplicity in `higherSquareGrid m N`: for every `n` with
`1 ≤ n ≤ (gridSideLength m N / 2) ^ 2`, at least
`(gridSideLength m N / 2) ^ m * sumOfSquaresReprCount m n` ordered grid pairs lie at distance
`√n`. -/
theorem higherSquareGrid_distPairCount_sqrt_ge {m N n : ℕ} (hn1 : 1 ≤ n)
    (hn2 : n ≤ (gridSideLength m N / 2) ^ 2) :
    (gridSideLength m N / 2) ^ m * sumOfSquaresReprCount m n ≤
      (higherSquareGrid m N).distPairCount (Real.sqrt (n : ℝ)) := by
  classical
  rw [distPairCount_higherSquareGrid_sqrt_eq m N hn1]
  let L : ℕ := gridSideLength m N
  let M : ℕ := L / 2
  let HalfBox : Finset (Fin m → ℕ) := Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 1 M
  let Shell : Finset (Fin m → ℤ) := (finite_sumOfSquares_eq m n).toFinset
  have hHalf_card : HalfBox.card = M ^ m := by simp [HalfBox, Fintype.card_piFinset]
  have hShell_card : Shell.card = sumOfSquaresReprCount m n := by
    rw [sumOfSquaresReprCount_eq_ncard, Set.ncard_eq_toFinset_card _ (finite_sumOfSquares_eq m n)]
  rw [← hHalf_card, ← hShell_card, ← Finset.card_product]
  let φ : (Fin m → ℕ) × (Fin m → ℤ) → (Fin m → ℕ) × (Fin m → ℕ) :=
    fun tx ↦
      (fun i ↦ if 0 ≤ tx.2 i then tx.1 i + (tx.2 i).natAbs else tx.1 i,
       fun i ↦ if 0 ≤ tx.2 i then tx.1 i else tx.1 i + (tx.2 i).natAbs)
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro ⟨t, x⟩ htx
    simp only [mem_coe, mem_product, HalfBox, Fintype.mem_piFinset, mem_Icc, Shell,
      Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at htx
    rcases htx with ⟨ht, hx⟩
    have hx_bound : ∀ i : Fin m, (x i).natAbs ≤ M := by
      intro i
      have hsq_int : x i ^ 2 ≤ (n : ℤ) := by
        rw [← hx]
        exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
      have hsq_nat : (x i).natAbs ^ 2 ≤ n := by
        have hcast : (((x i).natAbs ^ 2 : ℕ) : ℤ) = x i ^ 2 := by
          rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs]
        exact Int.ofNat_le.mp (hcast.le.trans hsq_int)
      exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (hsq_nat.trans hn2)
    have hdiff : ∀ i : Fin m, ((φ (t, x)).1 i : ℤ) - ((φ (t, x)).2 i : ℤ) = x i := by
      intro i
      dsimp [φ]
      split_ifs with hxi <;> omega
    simp only [mem_coe, mem_filter, mem_product, Fintype.mem_piFinset, mem_Icc]
    refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
    · have hti := ht i
      have hxi := hx_bound i
      dsimp [φ, M, L] at hti hxi ⊢
      split_ifs <;> omega
    · have hti := ht i
      have hxi := hx_bound i
      dsimp [φ, M, L] at hti hxi ⊢
      split_ifs <;> omega
    · simp_rw [hdiff]
      exact hx
  · intro ⟨t₁, x₁⟩ _ ⟨t₂, x₂⟩ _ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    have hx_eq : x₁ = x₂ := by
      ext i
      have hi1 := congrFun h1 i
      have hi2 := congrFun h2 i
      dsimp [φ] at hi1 hi2
      have hd1 : ((if 0 ≤ x₁ i then t₁ i + (x₁ i).natAbs else t₁ i : ℕ) : ℤ) -
          ((if 0 ≤ x₁ i then t₁ i else t₁ i + (x₁ i).natAbs : ℕ) : ℤ) = x₁ i := by
        split_ifs <;> omega
      have hd2 : ((if 0 ≤ x₂ i then t₂ i + (x₂ i).natAbs else t₂ i : ℕ) : ℤ) -
          ((if 0 ≤ x₂ i then t₂ i else t₂ i + (x₂ i).natAbs : ℕ) : ℤ) = x₂ i := by
        split_ifs <;> omega
      rw [← hd1, ← hd2, hi1, hi2]
    subst hx_eq
    refine Prod.ext (funext fun i ↦ ?_) rfl
    have hi1 := congrFun h1 i
    have hi2 := congrFun h2 i
    dsimp [φ] at hi1 hi2
    split_ifs at hi1 hi2 <;> omega

/-- Exact shell decomposition of the $L^2$ distance energy of `higherSquareGrid m N` over integer
squared distances `1 ≤ n ≤ m * gridSideLength m N ^ 2`. -/
theorem higherSquareGrid_distanceEnergy_two_eq_sum (m N : ℕ) :
    (higherSquareGrid m N).distanceEnergy 2 =
      ∑ n ∈ Finset.Icc 1 (m * gridSideLength m N ^ 2),
        (higherSquareGrid m N).distPairCount (Real.sqrt (n : ℝ)) ^ 2 := by
  rw [Finset.distanceEnergy_def,
    Finset.sum_subset (distinctDistances_higherSquareGrid_subset_sq m N)]
  · rw [Finset.sum_map]
    rfl
  · intro r _ hr_not
    rw [Finset.distPairCount_eq_zero_of_notMem hr_not]
    simp

/-- Finite upper bound on the $L^2$ distance energy of `higherSquareGrid m N` in terms of
`(higherSquareGrid m N).card ^ 2` and `sumOfSquaresReprCount m n`. -/
theorem higherSquareGrid_distanceEnergy_two_le (m N : ℕ) :
    (higherSquareGrid m N).distanceEnergy 2 ≤
      (higherSquareGrid m N).card ^ 2 *
        ∑ n ∈ Finset.Icc 1 (m * gridSideLength m N ^ 2), sumOfSquaresReprCount m n ^ 2 := by
  rw [higherSquareGrid_distanceEnergy_two_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have h := higherSquareGrid_distPairCount_sqrt_le m N hn1
  calc
    (higherSquareGrid m N).distPairCount (Real.sqrt (n : ℝ)) ^ 2
      ≤ ((higherSquareGrid m N).card * sumOfSquaresReprCount m n) ^ 2 :=
        Nat.pow_le_pow_left h 2
    _ = (higherSquareGrid m N).card ^ 2 * sumOfSquaresReprCount m n ^ 2 := mul_pow _ _ 2

/-- Finite upper bound on the $L^2$ distance energy of `higherSquareGrid m N` with leading factor
`N ^ 2` for `1 ≤ m`. -/
theorem higherSquareGrid_distanceEnergy_two_le_sq_mul {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    (higherSquareGrid m N).distanceEnergy 2 ≤
      N ^ 2 * ∑ n ∈ Finset.Icc 1 (m * gridSideLength m N ^ 2), sumOfSquaresReprCount m n ^ 2 := by
  refine (higherSquareGrid_distanceEnergy_two_le m N).trans ?_
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (card_higherSquareGrid_le hm N) 2)

/-- Finite lower bound on the $L^2$ distance energy of `higherSquareGrid m N`: for `1 ≤ m`,
`((gridSideLength m N / 2) ^ (2 * m)) * ∑_{1 ≤ n ≤ (L / 2)^2} r_m(n)^2 ≤ E_2(P)`. -/
theorem higherSquareGrid_distanceEnergy_two_ge {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    (gridSideLength m N / 2) ^ (2 * m) *
        (∑ n ∈ Finset.Icc 1 ((gridSideLength m N / 2) ^ 2), sumOfSquaresReprCount m n ^ 2) ≤
      (higherSquareGrid m N).distanceEnergy 2 := by
  rw [higherSquareGrid_distanceEnergy_two_eq_sum, Finset.mul_sum]
  have hsub :
      Finset.Icc 1 ((gridSideLength m N / 2) ^ 2) ⊆
        Finset.Icc 1 (m * gridSideLength m N ^ 2) := by
    refine Finset.Icc_subset_Icc_right ?_
    calc
      (gridSideLength m N / 2) ^ 2 ≤ gridSideLength m N ^ 2 :=
        Nat.pow_le_pow_left (Nat.div_le_self _ 2) 2
      _ = 1 * gridSideLength m N ^ 2 := (one_mul _).symm
      _ ≤ m * gridSideLength m N ^ 2 := Nat.mul_le_mul_right _ hm
  refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub)
  refine Finset.sum_le_sum fun n hn ↦ ?_
  rw [Finset.mem_Icc] at hn
  have h := higherSquareGrid_distPairCount_sqrt_ge (m := m) hn.1 hn.2
  calc
    (gridSideLength m N / 2) ^ (2 * m) * sumOfSquaresReprCount m n ^ 2
      = ((gridSideLength m N / 2) ^ m * sumOfSquaresReprCount m n) ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm m 2]
    _ ≤ (higherSquareGrid m N).distPairCount (Real.sqrt (n : ℝ)) ^ 2 :=
        Nat.pow_le_pow_left h 2

/-! ### 3. W. Müller's Mean-Square Asymptotics -/

/-- W. Müller's mean-square theorem for primitive even positive-definite symmetric integer Gram
matrices in `m ≥ 3` variables: there exists `B > 0` such that
`∑_{1 ≤ n ≤ ⌊x⌋₊} r_Q(n)^2 = B x^(m - 1) + O(x^((m - 1)(4m - 5)/(4m - 3)))` as `x → ∞`. -/
theorem muller_gramReprCount_sq_higher {m : ℕ} (hm : 3 ≤ m)
    {Q : Matrix (Fin m) (Fin m) ℤ} (hQ : ModularForm.IsPrimitiveEvenPosDefGram Q) :
    ∃ B : ℝ, 0 < B ∧
      (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ModularForm.gramReprCount Q n : ℝ) ^ 2) -
          B * x ^ (m - 1))
        =O[atTop]
          (fun x : ℝ ↦ x ^ (((m : ℝ) - 1) * (4 * (m : ℝ) - 5) / (4 * (m : ℝ) - 3))) :=
  ModularForm.muller_gramReprCount_sq_sum_higher hm hQ

/-- W. Müller's binary mean-square theorem (`m = 2`) for primitive even positive-definite symmetric
integer Gram matrices `Q : Matrix (Fin 2) (Fin 2) ℤ`:
`∑_{1 ≤ n ≤ ⌊x⌋₊} r_Q(n)^2 = A_Q x log x + O(x)` with `A_Q = mullerBinaryConst |det Q|`. -/
theorem muller_gramReprCount_sq_binary {Q : Matrix (Fin 2) (Fin 2) ℤ}
    (hQ : ModularForm.IsPrimitiveEvenPosDefGram Q) :
    (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ModularForm.gramReprCount Q n : ℝ) ^ 2) -
        ModularForm.mullerBinaryConst Q.det.natAbs * x * Real.log x)
      =O[atTop] (fun x : ℝ ↦ x) :=
  ModularForm.muller_gramReprCount_sq_sum_binary hQ

/-- Explicit formula and multiplicative prime-power laws for W. Müller's binary mean-square constant
`A_Q = 12 (A(q) / q) ∏_{p ∣ q} (1 + 1 / p)⁻¹` (`q = det Q > 0`) and multiplicative factor `A(q)`. -/
theorem mullerBinaryConst_and_factor_formulas {Q : Matrix (Fin 2) (Fin 2) ℤ}
    (hQ : ModularForm.IsPrimitiveEvenPosDefGram Q) :
    0 < Q.det.natAbs ∧
      (Q.det.natAbs : ℤ) = Q.det ∧
      ModularForm.mullerBinaryConst Q.det.natAbs =
        12 * (ModularForm.mullerFactor Q.det.natAbs / (Q.det.natAbs : ℝ)) *
          ∏ p ∈ Q.det.natAbs.primeFactors, (1 + 1 / (p : ℝ))⁻¹ ∧
      ModularForm.mullerFactor.IsMultiplicative ∧
      (∀ p e : ℕ, p.Prime → p ≠ 2 → 1 ≤ e →
        ModularForm.mullerFactor (p ^ e) = 2 + (1 - 1 / (p : ℝ)) * ((e : ℝ) - 1)) ∧
      (∀ e : ℕ,
        ModularForm.mullerFactor (2 ^ e) =
          if e ≤ 1 then 1 else if e = 2 then 2 else (e : ℝ) - 1) := by
  have hdet_pos : 0 < Q.det := hQ.isEvenPosDefGram.det_pos
  refine ⟨Int.natAbs_pos.mpr hdet_pos.ne', Int.natAbs_of_nonneg hdet_pos.le,
    ModularForm.mullerBinaryConst_def Q.det.natAbs, ModularForm.isMultiplicative_mullerFactor,
    fun p e hp hp2 he ↦ ModularForm.mullerFactor_prime_pow_of_odd hp hp2 he,
    ModularForm.mullerFactor_two_pow⟩

/-- Mean-square asymptotic formula for the sum-of-`m`-squares representation count
`sumOfSquaresReprCount m n` in dimension `m ≥ 3`, specializing W. Müller's theorem to the primitive
even positive-definite matrix `Q = 2 I_m`. -/
theorem sumOfSquaresReprCount_sq_sum_higher {m : ℕ} (hm : 3 ≤ m) :
    ∃ B : ℝ, 0 < B ∧
      (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (sumOfSquaresReprCount m n : ℝ) ^ 2) -
          B * x ^ (m - 1))
        =O[atTop]
          (fun x : ℝ ↦ x ^ (((m : ℝ) - 1) * (4 * (m : ℝ) - 5) / (4 * (m : ℝ) - 3))) := by
  have : NeZero m := ⟨by omega⟩
  exact muller_gramReprCount_sq_higher hm ModularForm.isPrimitiveEvenPosDefGram_two_smul_one

/-- Leading-order asymptotic equivalence `∑_{1 ≤ n ≤ ⌊x⌋₊} r_m(n)^2 ~ B x^(m - 1)` for `m ≥ 3`. -/
theorem sumOfSquaresReprCount_sq_sum_isEquivalent_higher {m : ℕ} (hm : 3 ≤ m) :
    ∃ B : ℝ, 0 < B ∧
      (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (sumOfSquaresReprCount m n : ℝ) ^ 2)
        ~[atTop] (fun x : ℝ ↦ B * x ^ (m - 1)) := by
  have : NeZero m := ⟨by omega⟩
  exact ModularForm.muller_gramReprCount_sq_sum_isEquivalent_higher hm
    ModularForm.isPrimitiveEvenPosDefGram_two_smul_one

/-- Binary (`m = 2`) specialization of W. Müller's mean-square theorem to `Q = 2 I_2`
(`det (2 I_2) = 4`, `A_Q = 4`), recovering B. M. Wilson's asymptotic
`∑_{1 ≤ n ≤ ⌊x⌋₊} r_2(n)^2 = 4 x log x + O(x)`. -/
theorem sumOfSquaresReprCount_sq_sum_two :
    (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (sumOfSquaresReprCount 2 n : ℝ) ^ 2) -
        4 * x * Real.log x)
      =O[atTop] (fun x : ℝ ↦ x) := by
  have hO := muller_gramReprCount_sq_binary
    (ModularForm.isPrimitiveEvenPosDefGram_two_smul_one (m := 2))
  have hdet : ((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)).det.natAbs = 4 := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one]
    decide
  simpa only [sumOfSquaresReprCount_def, hdet, ModularForm.mullerBinaryConst_four] using hO

/-! ### 4. Asymptotic Order of the Distance Energy of Higher-Dimensional Square Grids -/

/-- Explicit upper and lower asymptotic constants for the $L^2$ distance energy of the
`m`-dimensional square grid `higherSquareGrid m N` (`m ≥ 3`): there exist `c > 0`, `C > 0`, and
`N₀` such that `c N^(2 + (2m - 2)/m) ≤ E_2(P) ≤ C N^(2 + (2m - 2)/m)` for all `N ≥ N₀`. -/
theorem exists_bounds_higherSquareGrid_distanceEnergy_two {m : ℕ} (hm : 3 ≤ m) :
    ∃ c > 0, ∃ C > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * (N : ℝ) ^ (2 + (2 * (m : ℝ) - 2) / (m : ℝ)) ≤
          ((higherSquareGrid m N).distanceEnergy 2 : ℝ) ∧
        ((higherSquareGrid m N).distanceEnergy 2 : ℝ) ≤
          C * (N : ℝ) ^ (2 + (2 * (m : ℝ) - 2) / (m : ℝ)) := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨B, hB, hlim⟩ :=
    ModularForm.tendsto_gramReprCount_sq_sum_div_higher hm
      ModularForm.isPrimitiveEvenPosDefGram_two_smul_one
  have hnhds : Set.Ioo (B / 2) (2 * B) ∈ 𝓝 B :=
    Ioo_mem_nhds (by linarith) (by linarith)
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (hlim.eventually hnhds)
  let K₀ : ℕ := max ⌈X₀⌉₊ 1
  have hK₀_pos : 1 ≤ K₀ := le_max_right _ _
  have hsum_sandwich : ∀ K : ℕ, K₀ ≤ K →
      (B / 2) * (K : ℝ) ^ (m - 1) ≤
          (∑ n ∈ Finset.Icc 1 K, (sumOfSquaresReprCount m n : ℝ) ^ 2) ∧
        (∑ n ∈ Finset.Icc 1 K, (sumOfSquaresReprCount m n : ℝ) ^ 2) ≤
          (2 * B) * (K : ℝ) ^ (m - 1) := by
    intro K hK
    have hKX : X₀ ≤ (K : ℝ) :=
      (Nat.le_ceil X₀).trans (by exact_mod_cast (le_max_left ⌈X₀⌉₊ 1).trans hK)
    have hK_pos : (0 : ℝ) < (K : ℝ) ^ (m - 1) := by
      have : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one
        (hK₀_pos.trans hK))
      positivity
    have hmem := hX₀ (K : ℝ) hKX
    simp only [Nat.floor_natCast, sumOfSquaresReprCount_def] at hmem ⊢
    exact ⟨(le_div_iff₀ hK_pos).mp hmem.1.le, (div_le_iff₀ hK_pos).mp hmem.2.le⟩
  let c : ℝ := (B / 2) * (1 / 3 : ℝ) ^ (4 * m - 2)
  let C : ℝ := 2 * B * (m : ℝ) ^ (m - 1)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hC_pos : 0 < C := by dsimp [C]; positivity
  let N₀ : ℕ := (4 * K₀) ^ m
  refine ⟨c, hc_pos, C, hC_pos, N₀, fun N hN ↦ ?_⟩
  let L : ℕ := gridSideLength m N
  have hL_ge : 4 * K₀ ≤ L := by
    calc
      4 * K₀ = gridSideLength m ((4 * K₀) ^ m) := (gridSideLength_pow (by omega) _).symm
      _ ≤ gridSideLength m N := gridSideLength_mono m hN
  have hL4 : 4 ≤ L := by omega
  have hN1 : 1 ≤ N := by
    have hN₀_pos : 1 ≤ N₀ := Nat.one_le_pow m (4 * K₀) (by omega)
    omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  constructor
  · let M : ℕ := L / 2
    have hM_ge : 2 * K₀ ≤ M := by dsimp [M]; omega
    have hM2_ge : K₀ ≤ M ^ 2 := by
      calc
        K₀ ≤ 2 * K₀ := by omega
        _ ≤ M := hM_ge
        _ = M * 1 := (mul_one M).symm
        _ ≤ M * M := Nat.mul_le_mul_left M (by omega)
        _ = M ^ 2 := (sq M).symm
    have hlo_sum := (hsum_sandwich (M ^ 2) hM2_ge).1
    have hge_nat := higherSquareGrid_distanceEnergy_two_ge (by omega : 1 ≤ m) N
    have hge_real :
        (M : ℝ) ^ (2 * m) *
            (∑ n ∈ Finset.Icc 1 (M ^ 2), (sumOfSquaresReprCount m n : ℝ) ^ 2) ≤
          ((higherSquareGrid m N).distanceEnergy 2 : ℝ) := by
      exact_mod_cast hge_nat
    have hM_pow :
        (M : ℝ) ^ (2 * m) * ((B / 2) * ((M ^ 2 : ℕ) : ℝ) ^ (m - 1)) =
          (B / 2) * (M : ℝ) ^ (4 * m - 2) := by
      rw [Nat.cast_pow, ← pow_mul]
      have hexp : 2 * m + 2 * (m - 1) = 4 * m - 2 := by omega
      calc
        (M : ℝ) ^ (2 * m) * ((B / 2) * (M : ℝ) ^ (2 * (m - 1)))
          = (B / 2) * ((M : ℝ) ^ (2 * m) * (M : ℝ) ^ (2 * (m - 1))) := by ring
        _ = (B / 2) * (M : ℝ) ^ (2 * m + 2 * (m - 1)) := by rw [← pow_add]
        _ = (B / 2) * (M : ℝ) ^ (4 * m - 2) := by rw [hexp]
    have hM_lower : (1 / 3 : ℝ) * (N : ℝ) ^ (1 / (m : ℝ)) ≤ (M : ℝ) := by
      have hroot_lt : (N : ℝ) ^ (1 / (m : ℝ)) < (L : ℝ) + 1 := Nat.lt_floor_add_one _
      have hL_le_3M : L + 1 ≤ 3 * M := by dsimp [M]; omega
      have hL_le_3M_real : (L : ℝ) + 1 ≤ 3 * (M : ℝ) := by exact_mod_cast hL_le_3M
      linarith
    have hpow_lower :
        c * (N : ℝ) ^ (2 + (2 * (m : ℝ) - 2) / (m : ℝ)) ≤
          (B / 2) * (M : ℝ) ^ (4 * m - 2) := by
      have h1 := pow_le_pow_left₀ (by positivity) hM_lower (4 * m - 2)
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / (m : ℝ))) (4 * m - 2),
        ← Real.rpow_mul hN_pos.le] at h1
      have hexp : 1 / (m : ℝ) * ((4 * m - 2 : ℕ) : ℝ) =
          2 + (2 * (m : ℝ) - 2) / (m : ℝ) := by
        have hsub : ((4 * m - 2 : ℕ) : ℝ) = 4 * (m : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega), Nat.cast_mul]
          norm_num
        rw [hsub]
        field_simp [hm_pos.ne']
        ring
      rw [hexp] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ B / 2)
      dsimp [c]
      linarith
    exact hpow_lower.trans
      (hM_pow.symm.le.trans (mul_le_mul_of_nonneg_left hlo_sum (by positivity) |>.trans hge_real))
  · have hKup_ge : K₀ ≤ m * L ^ 2 := by
      calc
        K₀ ≤ 4 * K₀ := by omega
        _ ≤ L := hL_ge
        _ = 1 * (L * 1) := by ring
        _ ≤ m * (L * L) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left L (by omega))
        _ = m * L ^ 2 := by rw [sq]
    have hhi_sum := (hsum_sandwich (m * L ^ 2) hKup_ge).2
    have hle_nat := higherSquareGrid_distanceEnergy_two_le_sq_mul (by omega : 1 ≤ m) N
    have hle_real :
        ((higherSquareGrid m N).distanceEnergy 2 : ℝ) ≤
          (N : ℝ) ^ 2 *
            ∑ n ∈ Finset.Icc 1 (m * L ^ 2), (sumOfSquaresReprCount m n : ℝ) ^ 2 := by
      exact_mod_cast hle_nat
    have hL_le : (L : ℝ) ≤ (N : ℝ) ^ (1 / (m : ℝ)) := Nat.floor_le (by positivity)
    have hKup_pow :
        (2 * B) * ((m * L ^ 2 : ℕ) : ℝ) ^ (m - 1) ≤
          C * (N : ℝ) ^ ((2 * (m : ℝ) - 2) / (m : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_pow, mul_pow, ← pow_mul]
      have hpowL :
          (L : ℝ) ^ (2 * (m - 1)) ≤ (N : ℝ) ^ ((2 * (m : ℝ) - 2) / (m : ℝ)) := by
        have hp := pow_le_pow_left₀ (Nat.cast_nonneg L) hL_le (2 * (m - 1))
        rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / (m : ℝ))) (2 * (m - 1)),
          ← Real.rpow_mul hN_pos.le] at hp
        have hexp : 1 / (m : ℝ) * ((2 * (m - 1) : ℕ) : ℝ) =
            (2 * (m : ℝ) - 2) / (m : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega), Nat.cast_one]
          field_simp [hm_pos.ne']
        rwa [hexp] at hp
      calc
        (2 * B) * ((m : ℝ) ^ (m - 1) * (L : ℝ) ^ (2 * (m - 1)))
          = C * (L : ℝ) ^ (2 * (m - 1)) := by dsimp [C]; ring
        _ ≤ C * (N : ℝ) ^ ((2 * (m : ℝ) - 2) / (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hpowL hC_pos.le
    calc
      ((higherSquareGrid m N).distanceEnergy 2 : ℝ)
        ≤ (N : ℝ) ^ 2 *
            ∑ n ∈ Finset.Icc 1 (m * L ^ 2), (sumOfSquaresReprCount m n : ℝ) ^ 2 := hle_real
      _ ≤ (N : ℝ) ^ 2 * (C * (N : ℝ) ^ ((2 * (m : ℝ) - 2) / (m : ℝ))) :=
          mul_le_mul_of_nonneg_left (hhi_sum.trans hKup_pow) (sq_nonneg _)
      _ = C * ((N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ ((2 * (m : ℝ) - 2) / (m : ℝ))) := by
          rw [Real.rpow_two]; ring
      _ = C * (N : ℝ) ^ (2 + (2 * (m : ℝ) - 2) / (m : ℝ)) := by
          rw [← Real.rpow_add hN_pos]

/-- Tight asymptotic order (`=Θ[atTop]`) of the off-diagonal $L^2$ distance energy of the
`m`-dimensional square grid `higherSquareGrid m N` for `m ≥ 3`:
`E_2([\lfloor N^{1/m} \rfloor]^m) = Θ(N^(2 + (2m - 2)/m))` as `N → ∞`. -/
theorem higherSquareGrid_distanceEnergy_two_isTheta {m : ℕ} (hm : 3 ≤ m) :
    (fun N : ℕ ↦ ((higherSquareGrid m N).distanceEnergy 2 : ℝ))
      =Θ[atTop] (fun N : ℕ ↦ (N : ℝ) ^ (2 + (2 * (m : ℝ) - 2) / (m : ℝ))) := by
  obtain ⟨c, hc, C, _, N₀, hbounds⟩ := exists_bounds_higherSquareGrid_distanceEnergy_two hm
  refine ⟨Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩, Asymptotics.isBigO_iff.mpr ⟨c⁻¹, ?_⟩⟩
  · filter_upwards [eventually_ge_atTop N₀] with N hN
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)]
    exact (hbounds N hN).2
  · filter_upwards [eventually_ge_atTop N₀] with N hN
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact (le_inv_mul_iff₀ hc).mpr (hbounds N hN).1

/-- Tight asymptotic order (`=Θ[atTop]`) of the all-pairs $L^2$ distance energy of
`higherSquareGrid m N` for `m ≥ 3`. -/
theorem higherSquareGrid_allPairsDistanceEnergy_two_isTheta {m : ℕ} (hm : 3 ≤ m) :
    (fun N : ℕ ↦ ((higherSquareGrid m N).allPairsDistanceEnergy 2 : ℝ))
      =Θ[atTop] (fun N : ℕ ↦ (N : ℝ) ^ (2 + (2 * (m : ℝ) - 2) / (m : ℝ))) := by
  obtain ⟨c, hc, C, _, N₀, hbounds⟩ := exists_bounds_higherSquareGrid_distanceEnergy_two hm
  let p : ℝ := 2 + (2 * (m : ℝ) - 2) / (m : ℝ)
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hp_ge2 : (2 : ℝ) ≤ p := by
    dsimp [p]
    have hdiv : 0 ≤ (2 * (m : ℝ) - 2) / (m : ℝ) :=
      div_nonneg (by linarith) (by linarith)
    linarith
  refine ⟨Asymptotics.isBigO_iff.mpr ⟨1 + C, ?_⟩, Asymptotics.isBigO_iff.mpr ⟨c⁻¹, ?_⟩⟩
  · filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hN
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _),
      Finset.allPairsDistanceEnergy_eq_pow_add_distanceEnergy (by decide : 1 ≤ 2), Nat.cast_add,
      Nat.cast_pow]
    have hcard_sq : ((higherSquareGrid m N).card : ℝ) ^ 2 ≤ (N : ℝ) ^ p := by
      have hc_le : ((higherSquareGrid m N).card : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast card_higherSquareGrid_le (by omega) N
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_right N₀ 1).trans hN
      calc
        ((higherSquareGrid m N).card : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hc_le 2
        _ = (N : ℝ) ^ (2 : ℝ) := (Real.rpow_two (N : ℝ)).symm
        _ ≤ (N : ℝ) ^ p := Real.rpow_le_rpow_of_exponent_le hN1 hp_ge2
    have hE := (hbounds N ((le_max_left N₀ 1).trans hN)).2
    linarith
  · filter_upwards [eventually_ge_atTop N₀] with N hN
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hle : ((higherSquareGrid m N).distanceEnergy 2 : ℝ) ≤
        ((higherSquareGrid m N).allPairsDistanceEnergy 2 : ℝ) := by
      exact_mod_cast Finset.distanceEnergy_le_allPairsDistanceEnergy (by decide : 1 ≤ 2) _
    exact ((le_inv_mul_iff₀ hc).mpr (hbounds N hN).1).trans
      (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc.le))

/-! ### 5. Distinct Distances of Square Grids and Optimality of the Energy Bound -/

/-- Every `m`-dimensional square grid `higherSquareGrid m N` determines at most
`m * (gridSideLength m N - 1) ^ 2` distinct pairwise distances. -/
theorem higherSquareGrid_distinctDistances_card_le (m N : ℕ) :
    (higherSquareGrid m N).distinctDistances.card ≤ m * (gridSideLength m N - 1) ^ 2 := by
  calc
    (higherSquareGrid m N).distinctDistances.card
      ≤ ((Finset.Icc 1 (m * (gridSideLength m N - 1) ^ 2)).map sqrtNatEmb).card :=
        Finset.card_le_card (distinctDistances_higherSquareGrid_subset_sub_one m N)
    _ = m * (gridSideLength m N - 1) ^ 2 := by simp

private theorem sqrt_mem_higherSquareGrid_distinctDistances {m N n : ℕ}
    (hn1 : 1 ≤ n) (hn2 : n ≤ (gridSideLength m N - 1) ^ 2)
    (hrep : ∃ u : Fin m → ℕ, (∑ i : Fin m, u i ^ 2) = n) :
    Real.sqrt (n : ℝ) ∈ (higherSquareGrid m N).distinctDistances := by
  rcases hrep with ⟨u, hu⟩
  let L : ℕ := gridSideLength m N
  have hL2 : 2 ≤ L := by
    have : 1 ≤ (L - 1) ^ 2 := hn1.trans hn2
    have hne : L - 1 ≠ 0 := fun h0 ↦ by simp [h0] at this
    omega
  have hu_le : ∀ i : Fin m, u i ≤ L - 1 := by
    intro i
    have hsq : u i ^ 2 ≤ (L - 1) ^ 2 := by
      refine le_trans ?_ hn2
      rw [← hu]
      exact Finset.single_le_sum (f := fun j ↦ u j ^ 2) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq
  let a : Fin m → ℕ := fun i ↦ 1 + u i
  let b : Fin m → ℕ := fun _ ↦ 1
  have ha_mem : natGridEmb m a ∈ higherSquareGrid m N := by
    rw [mem_higherSquareGrid_iff]
    refine ⟨a, fun i ↦ ?_, rfl⟩
    have := hu_le i
    dsimp [a, L] at this ⊢
    omega
  have hb_mem : natGridEmb m b ∈ higherSquareGrid m N := by
    rw [mem_higherSquareGrid_iff]
    exact ⟨b, fun _ ↦ ⟨le_rfl, by dsimp [b]; omega⟩, rfl⟩
  have hdist : dist (natGridEmb m a) (natGridEmb m b) = Real.sqrt (n : ℝ) := by
    rw [dist_natGridEmb]
    congr 2
    calc
      (∑ i : Fin m, ((a i : ℤ) - (b i : ℤ)).natAbs ^ 2)
        = ∑ i : Fin m, u i ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hdiff : (a i : ℤ) - (b i : ℤ) = (u i : ℤ) := by
              dsimp [a, b]
              omega
            rw [hdiff, Int.natAbs_natCast]
      _ = n := hu
  have hne : natGridEmb m a ≠ natGridEmb m b := by
    intro heq
    rw [heq, dist_self] at hdist
    have hpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn1)
    linarith
  exact Finset.mem_distinctDistances_iff.mpr ⟨_, ha_mem, _, hb_mem, hne, hdist⟩

/-- In dimension `m ≥ 4`, Lagrange's four-square theorem implies that every integer `n` in
`[1, (gridSideLength m N - 1) ^ 2]` occurs as a squared distance in `higherSquareGrid m N`, so
`(gridSideLength m N - 1) ^ 2 ≤ (higherSquareGrid m N).distinctDistances.card`. -/
theorem higherSquareGrid_distinctDistances_card_ge_four_le {m : ℕ} (hm : 4 ≤ m) (N : ℕ) :
    (gridSideLength m N - 1) ^ 2 ≤ (higherSquareGrid m N).distinctDistances.card := by
  have hsub :
      (Finset.Icc 1 ((gridSideLength m N - 1) ^ 2)).map sqrtNatEmb ⊆
        (higherSquareGrid m N).distinctDistances := by
    intro r hr
    rw [Finset.mem_map] at hr
    rcases hr with ⟨n, hn, rfl⟩
    rw [Finset.mem_Icc] at hn
    obtain ⟨u₀, u₁, u₂, u₃, hu4⟩ := Nat.sum_four_squares n
    refine sqrt_mem_higherSquareGrid_distinctDistances hn.1 hn.2 ?_
    let i₀ : Fin m := ⟨0, by omega⟩
    let i₁ : Fin m := ⟨1, by omega⟩
    let i₂ : Fin m := ⟨2, by omega⟩
    let i₃ : Fin m := ⟨3, by omega⟩
    let S : Finset (Fin m) := {i₀, i₁, i₂, i₃}
    let u : Fin m → ℕ := fun i ↦
      if i = i₀ then u₀ else if i = i₁ then u₁ else if i = i₂ then u₂ else if i = i₃ then u₃ else 0
    refine ⟨u, ?_⟩
    have hsumS : (∑ i : Fin m, u i ^ 2) = ∑ i ∈ S, u i ^ 2 := by
      refine (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_).symm
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [u, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2]
    rw [hsumS]
    have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    have h02 : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
    have h03 : i₀ ≠ i₃ := by simp [i₀, i₃, Fin.ext_iff]
    have h12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
    have h13 : i₁ ≠ i₃ := by simp [i₁, i₃, Fin.ext_iff]
    have h23 : i₂ ≠ i₃ := by simp [i₂, i₃, Fin.ext_iff]
    simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h01, h02, h03, h12,
      h13, h23, or_self, not_false_eq_true, Finset.sum_singleton]
    simp only [u, ↓reduceIte, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
    linarith
  calc
    (gridSideLength m N - 1) ^ 2
      = ((Finset.Icc 1 ((gridSideLength m N - 1) ^ 2)).map sqrtNatEmb).card := by simp
    _ ≤ (higherSquareGrid m N).distinctDistances.card := Finset.card_le_card hsub

/-- In dimension `m = 3`, the Gauss–Legendre three-square theorem guarantees that every integer of
the form `4 * j + 1 ≤ (gridSideLength 3 N - 1) ^ 2` occurs as a squared distance in
`higherSquareGrid 3 N`, yielding
`((gridSideLength 3 N - 1) ^ 2 + 3) / 4 ≤ (higherSquareGrid 3 N).distinctDistances.card`. -/
theorem higherSquareGrid_distinctDistances_card_ge_three (N : ℕ) :
    ((gridSideLength 3 N - 1) ^ 2 + 3) / 4 ≤
      (higherSquareGrid 3 N).distinctDistances.card := by
  let g : ℕ ↪ ℝ :=
    ⟨fun j ↦ Real.sqrt ((4 * j + 1 : ℕ) : ℝ), fun a b hab ↦ by
      have h := sqrtNatEmb.injective hab
      omega⟩
  let K : ℕ := ((gridSideLength 3 N - 1) ^ 2 + 3) / 4
  have hsub : (Finset.range K).map g ⊆ (higherSquareGrid 3 N).distinctDistances := by
    intro r hr
    rw [Finset.mem_map] at hr
    rcases hr with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    have hj_le : 4 * j + 1 ≤ (gridSideLength 3 N - 1) ^ 2 := by
      dsimp [K] at hj
      omega
    obtain ⟨a, b, c, habc⟩ := Nat.isSumThreeSquares_of_mod_four_eq_one (m := 4 * j + 1) (by omega)
    refine sqrt_mem_higherSquareGrid_distinctDistances (by omega) hj_le ⟨![a, b, c], ?_⟩
    rw [Fin.sum_univ_three]
    simpa using habc
  calc
    K = ((Finset.range K).map g).card := by simp
    _ ≤ (higherSquareGrid 3 N).distinctDistances.card := Finset.card_le_card hsub

/-- Unified distinct-distance lower bound for `higherSquareGrid m N` across all dimensions `m ≥ 3`:
`((gridSideLength m N - 1) ^ 2 + 3) / 4 ≤ (higherSquareGrid m N).distinctDistances.card`. -/
theorem higherSquareGrid_distinctDistances_card_ge {m : ℕ} (hm : 3 ≤ m) (N : ℕ) :
    ((gridSideLength m N - 1) ^ 2 + 3) / 4 ≤ (higherSquareGrid m N).distinctDistances.card := by
  rcases eq_or_lt_of_le hm with rfl | hm4
  · exact higherSquareGrid_distinctDistances_card_ge_three N
  · refine le_trans ?_ (higherSquareGrid_distinctDistances_card_ge_four_le hm4 N)
    omega

/-- Explicit constant sandwich for the number of distinct distances of `higherSquareGrid m N`
(`m ≥ 3`, proved under standard Lean axioms): for all `N ≥ 3 ^ m`,
`(1 / 16) * N^(2 / m) ≤ |dist(higherSquareGrid m N)| ≤ m * N^(2 / m)`. -/
theorem exists_bounds_higherSquareGrid_distinctDistances {m : ℕ} (hm : 3 ≤ m) :
    ∀ N : ℕ, 3 ^ m ≤ N →
      (1 / 16 : ℝ) * (N : ℝ) ^ (2 / (m : ℝ)) ≤
          ((higherSquareGrid m N).distinctDistances.card : ℝ) ∧
        ((higherSquareGrid m N).distinctDistances.card : ℝ) ≤
          (m : ℝ) * (N : ℝ) ^ (2 / (m : ℝ)) := by
  intro N hN
  let L : ℕ := gridSideLength m N
  have hL3 : 3 ≤ L := by
    calc
      3 = gridSideLength m (3 ^ m) := (gridSideLength_pow (by omega) 3).symm
      _ ≤ gridSideLength m N := gridSideLength_mono m hN
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  constructor
  · have hge_nat := higherSquareGrid_distinctDistances_card_ge hm N
    have h4 : (L - 1) ^ 2 ≤ 4 * (((L - 1) ^ 2 + 3) / 4) := by omega
    have h4_real : (((L - 1) ^ 2 : ℕ) : ℝ) / 4 ≤
        (((L - 1) ^ 2 + 3) / 4 : ℕ) := by
      have : (((L - 1) ^ 2 : ℕ) : ℝ) ≤ 4 * ((((L - 1) ^ 2 + 3) / 4 : ℕ) : ℝ) := by
        exact_mod_cast h4
      linarith
    have hroot : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / (m : ℝ)) ≤ ((L - 1 : ℕ) : ℝ) := by
      have hlt : (N : ℝ) ^ (1 / (m : ℝ)) < (L : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2L : L + 1 ≤ 2 * (L - 1) := by omega
      have h2L_real : (L : ℝ) + 1 ≤ 2 * ((L - 1 : ℕ) : ℝ) := by exact_mod_cast h2L
      linarith
    have hsq : (1 / 4 : ℝ) * (N : ℝ) ^ (2 / (m : ℝ)) ≤ (((L - 1) ^ 2 : ℕ) : ℝ) := by
      have hp := pow_le_pow_left₀ (by positivity) hroot 2
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / (m : ℝ))) 2,
        ← Real.rpow_mul (Nat.cast_nonneg N)] at hp
      have hexp : 1 / (m : ℝ) * ((2 : ℕ) : ℝ) = 2 / (m : ℝ) := by
        norm_num
        ring
      rw [hexp] at hp
      rw [Nat.cast_pow]
      linarith
    have hge_real : ((((L - 1) ^ 2 + 3) / 4 : ℕ) : ℝ) ≤
        ((higherSquareGrid m N).distinctDistances.card : ℝ) := by
      exact_mod_cast hge_nat
    linarith
  · have hle_nat : (higherSquareGrid m N).distinctDistances.card ≤ m * L ^ 2 :=
      (higherSquareGrid_distinctDistances_card_le m N).trans
        (Nat.mul_le_mul_left m (Nat.pow_le_pow_left (Nat.sub_le L 1) 2))
    have hle_real : ((higherSquareGrid m N).distinctDistances.card : ℝ) ≤
        (m : ℝ) * (L : ℝ) ^ 2 := by
      exact_mod_cast hle_nat
    have hL_le : (L : ℝ) ≤ (N : ℝ) ^ (1 / (m : ℝ)) := Nat.floor_le (by positivity)
    have hL2 : (L : ℝ) ^ 2 ≤ (N : ℝ) ^ (2 / (m : ℝ)) := by
      have hp := pow_le_pow_left₀ (Nat.cast_nonneg L) hL_le 2
      rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / (m : ℝ))) 2,
        ← Real.rpow_mul (Nat.cast_nonneg N)] at hp
      have hexp : 1 / (m : ℝ) * ((2 : ℕ) : ℝ) = 2 / (m : ℝ) := by
        norm_num
        ring
      rwa [hexp] at hp
    exact hle_real.trans (mul_le_mul_of_nonneg_left hL2 hm_pos.le)

/-- Tight asymptotic order (`=Θ[atTop]`) of the number of distinct distances determined by
`higherSquareGrid m N` in every dimension `m ≥ 3` (proved under standard Lean axioms):
`|dist([\lfloor N^{1/m} \rfloor]^m)| = Θ(N^(2 / m))` as `N → ∞`. -/
theorem higherSquareGrid_distinctDistances_isTheta {m : ℕ} (hm : 3 ≤ m) :
    (fun N : ℕ ↦ ((higherSquareGrid m N).distinctDistances.card : ℝ))
      =Θ[atTop] (fun N : ℕ ↦ (N : ℝ) ^ (2 / (m : ℝ))) := by
  have hb := exists_bounds_higherSquareGrid_distinctDistances hm
  refine ⟨Asymptotics.isBigO_iff.mpr ⟨(m : ℝ), ?_⟩, Asymptotics.isBigO_iff.mpr ⟨16, ?_⟩⟩
  · filter_upwards [eventually_ge_atTop (3 ^ m)] with N hN
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)]
    exact (hb N hN).2
  · filter_upwards [eventually_ge_atTop (3 ^ m)] with N hN
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have h1 := (hb N hN).1
    linarith

/-- Optimality of the Cauchy–Schwarz second-moment distinct-distance bound on `m`-dimensional
square grids (`m ≥ 3`): for all sufficiently large `N`, letting `P := higherSquareGrid m N`,
`(|P|^2 - |P|)^2 / E_2(P) ≤ |dist(P)| ≤ C * (|P|^4 / E_2(P))`. -/
theorem higherSquareGrid_distinctDistances_optimal_energy_bound {m : ℕ} (hm : 3 ≤ m) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (((higherSquareGrid m N).card : ℝ) ^ 2 - ((higherSquareGrid m N).card : ℝ)) ^ 2 /
          ((higherSquareGrid m N).distanceEnergy 2 : ℝ) ≤
        ((higherSquareGrid m N).distinctDistances.card : ℝ) ∧
      ((higherSquareGrid m N).distinctDistances.card : ℝ) ≤
        C * (((higherSquareGrid m N).card : ℝ) ^ 4 /
          ((higherSquareGrid m N).distanceEnergy 2 : ℝ)) := by
  obtain ⟨_, _, C_E, hCE_pos, N₁, hE_bounds⟩ :=
    exists_bounds_higherSquareGrid_distanceEnergy_two hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let C : ℝ := (m : ℝ) * C_E * (2 : ℝ) ^ (4 * m)
  have hC_pos : 0 < C := by dsimp [C]; positivity
  let N₀ : ℕ := max N₁ (3 ^ m)
  refine ⟨C, hC_pos, N₀, fun N hN ↦ ?_⟩
  let P := higherSquareGrid m N
  refine ⟨Finset.sq_sub_card_div_distanceEnergy_two_le P, ?_⟩
  have hN₁ : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN3 : 3 ^ m ≤ N := (le_max_right _ _).trans hN
  have hL3 : 3 ≤ gridSideLength m N := by
    calc
      3 = gridSideLength m (3 ^ m) := (gridSideLength_pow (by omega) 3).symm
      _ ≤ gridSideLength m N := gridSideLength_mono m hN3
  have hP_card2 : 2 ≤ P.card := by
    dsimp [P]
    rw [card_higherSquareGrid]
    calc
      2 ≤ 3 ^ 1 := by decide
      _ ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ gridSideLength m N ^ m := Nat.pow_le_pow_left hL3 m
  have hE_pos : (0 : ℝ) < (P.distanceEnergy 2 : ℝ) := by
    exact_mod_cast Finset.distanceEnergy_pos_of_two_le_card (k := 2) hP_card2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (this.trans hN3))
  have hd_le : (P.distinctDistances.card : ℝ) ≤ (m : ℝ) * (N : ℝ) ^ (2 / (m : ℝ)) :=
    (exists_bounds_higherSquareGrid_distinctDistances hm N hN3).2
  have hE_le : (P.distanceEnergy 2 : ℝ) ≤
      C_E * (N : ℝ) ^ (2 + (2 * (m : ℝ) - 2) / (m : ℝ)) :=
    (hE_bounds N hN₁).2
  have hprod_N :
      (P.distinctDistances.card : ℝ) * (P.distanceEnergy 2 : ℝ) ≤
        ((m : ℝ) * C_E) * (N : ℝ) ^ 4 := by
    have hmul := mul_le_mul hd_le hE_le hE_pos.le (by positivity)
    have hexp : 2 / (m : ℝ) + (2 + (2 * (m : ℝ) - 2) / (m : ℝ)) = 4 := by
      field_simp [hm_pos.ne']
      ring
    have hrhs :
        ((m : ℝ) * (N : ℝ) ^ (2 / (m : ℝ))) *
            (C_E * (N : ℝ) ^ (2 + (2 * (m : ℝ) - 2) / (m : ℝ))) =
          ((m : ℝ) * C_E) * (N : ℝ) ^ 4 := by
      let q : ℝ := 2 + (2 * (m : ℝ) - 2) / (m : ℝ)
      have hq : 2 / (m : ℝ) + q = 4 := hexp
      calc
        ((m : ℝ) * (N : ℝ) ^ (2 / (m : ℝ))) * (C_E * (N : ℝ) ^ q)
          = ((m : ℝ) * C_E) * ((N : ℝ) ^ (2 / (m : ℝ)) * (N : ℝ) ^ q) := by ring
        _ = ((m : ℝ) * C_E) * (N : ℝ) ^ (2 / (m : ℝ) + q) := by rw [← Real.rpow_add hN_pos]
        _ = ((m : ℝ) * C_E) * (N : ℝ) ^ (4 : ℝ) := by rw [hq]
        _ = ((m : ℝ) * C_E) * (N : ℝ) ^ 4 := by norm_cast
    exact hmul.trans hrhs.le
  have hN_le_P : (N : ℝ) ≤ (2 : ℝ) ^ m * (P.card : ℝ) := by
    have hlt := lt_succ_gridSideLength_pow (by omega : 1 ≤ m) N
    have h2L : gridSideLength m N + 1 ≤ 2 * gridSideLength m N := by omega
    have hpow : N ≤ (2 * gridSideLength m N) ^ m :=
      hlt.le.trans (Nat.pow_le_pow_left h2L m)
    rw [mul_pow, ← card_higherSquareGrid m N] at hpow
    exact_mod_cast hpow
  have hN4_le : (N : ℝ) ^ 4 ≤ (2 : ℝ) ^ (4 * m) * (P.card : ℝ) ^ 4 := by
    have hp := pow_le_pow_left₀ hN_pos.le hN_le_P 4
    rw [mul_pow, ← pow_mul, mul_comm m 4] at hp
    exact hp
  have hprod_P : (P.distinctDistances.card : ℝ) * (P.distanceEnergy 2 : ℝ) ≤
      C * (P.card : ℝ) ^ 4 := by
    calc
      (P.distinctDistances.card : ℝ) * (P.distanceEnergy 2 : ℝ)
        ≤ ((m : ℝ) * C_E) * (N : ℝ) ^ 4 := hprod_N
      _ ≤ ((m : ℝ) * C_E) * ((2 : ℝ) ^ (4 * m) * (P.card : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left hN4_le (by positivity)
      _ = C * (P.card : ℝ) ^ 4 := by dsimp [C]; ring
  rw [← mul_div_assoc, le_div_iff₀ hE_pos]
  exact hprod_P

/-- Asymptotic tightness (`=Θ[atTop]`) of the second-moment bound `|P|^4 / E_2(P)` for the
distinct-distance count of `higherSquareGrid m N` in every dimension `m ≥ 3`. -/
theorem higherSquareGrid_distinctDistances_isTheta_card_pow_four_div_energy {m : ℕ} (hm : 3 ≤ m) :
    (fun N : ℕ ↦ ((higherSquareGrid m N).distinctDistances.card : ℝ))
      =Θ[atTop]
        (fun N : ℕ ↦ ((higherSquareGrid m N).card : ℝ) ^ 4 /
          ((higherSquareGrid m N).distanceEnergy 2 : ℝ)) := by
  obtain ⟨C, _, N₀, hopt⟩ := higherSquareGrid_distinctDistances_optimal_energy_bound hm
  refine ⟨Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩, Asymptotics.isBigO_iff.mpr ⟨4, ?_⟩⟩
  · filter_upwards [eventually_ge_atTop N₀] with N hN
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (div_nonneg (by positivity) (Nat.cast_nonneg _))]
    exact (hopt N hN).2
  · filter_upwards [eventually_ge_atTop (max N₀ (3 ^ m))] with N hN
    let P := higherSquareGrid m N
    rw [Real.norm_of_nonneg (div_nonneg (by positivity) (Nat.cast_nonneg _)),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hL3 : 3 ≤ gridSideLength m N := by
      calc
        3 = gridSideLength m (3 ^ m) := (gridSideLength_pow (by omega) 3).symm
        _ ≤ gridSideLength m N := gridSideLength_mono m ((le_max_right _ _).trans hN)
    have hP2 : (2 : ℝ) ≤ (P.card : ℝ) := by
      have hnat : 2 ≤ P.card := by
        dsimp [P]
        rw [card_higherSquareGrid]
        calc
          2 ≤ 3 ^ 1 := by decide
          _ ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
          _ ≤ gridSideLength m N ^ m := Nat.pow_le_pow_left hL3 m
      exact_mod_cast hnat
    have hquart : (1 / 4 : ℝ) * (P.card : ℝ) ^ 4 ≤ ((P.card : ℝ) ^ 2 - (P.card : ℝ)) ^ 2 := by
      have hsub : (1 / 2 : ℝ) * (P.card : ℝ) ^ 2 ≤ (P.card : ℝ) ^ 2 - (P.card : ℝ) := by
        nlinarith
      nlinarith [sq_nonneg (P.card : ℝ)]
    have hdiv :
        (1 / 4 : ℝ) * ((P.card : ℝ) ^ 4 / (P.distanceEnergy 2 : ℝ)) ≤
          ((P.card : ℝ) ^ 2 - (P.card : ℝ)) ^ 2 / (P.distanceEnergy 2 : ℝ) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hquart (Nat.cast_nonneg _)
    have hcs := (hopt N ((le_max_left _ _).trans hN)).1
    linarith

/-! ### 6. Higher-Dimensional Distance-Energy Conjecture and Conditional Reduction -/

/-- Conditional Cauchy–Schwarz reduction: for any ambient dimension `m ≥ 1`, the $L^2$
distance-energy bound `EuclideanGeometry.ErdosDistanceEnergyBound m`
($E_2(P) \le C |P|^{2 + (2m - 2)/m}$) implies the Erdős distinct-distances bound
`EuclideanGeometry.ErdosDistinctDistancesBound m` ($|\mathrm{dist}(P)| \ge c |P|^{2/m}$). -/
theorem erdosDistinctDistancesBound_of_energyBound {m : ℕ} (hm : 1 ≤ m)
    (h : EuclideanGeometry.ErdosDistanceEnergyBound m) :
    EuclideanGeometry.ErdosDistinctDistancesBound m :=
  EuclideanGeometry.erdosDistinctDistancesBound_of_distanceEnergyBound hm h

/-- Spatial (`m = 3`) conditional reduction (Conjecture 4.4): the conjecture
`EuclideanGeometry.ErdosSpatialDistanceEnergyConjecture`
($E_2(P) \le C |P|^{10/3}$ for all finite $P \subset \mathbb{R}^3$) implies the spatial Erdős
distinct-distances bound $|\mathrm{dist}(P)| \ge c |P|^{2/3}$. -/
theorem erdosSpatialDistinctDistancesBound_of_spatialEnergyConjecture
    (h : EuclideanGeometry.ErdosSpatialDistanceEnergyConjecture) :
    EuclideanGeometry.ErdosDistinctDistancesBound 3 :=
  EuclideanGeometry.erdosDistinctDistancesBound_of_distanceEnergyBound (by decide)
    (EuclideanGeometry.erdosSpatialDistanceEnergyConjecture_def ▸ h)

/-- Lenz's orthogonal-circles refutation for `m ≥ 4`: the unrestricted $L^2$ distance-energy bound
`EuclideanGeometry.ErdosDistanceEnergyBound m` ($E_2(P) \le C |P|^{2 + (2m - 2)/m}$) fails in
every ambient dimension `m ≥ 4` because placing $n$ points on each of two orthogonal circles in
$\mathbb{R}^m$ yields $|P| = 2n$ with $E_2(P) \ge 4 n^4$, leaving `m = 3`
(`EuclideanGeometry.ErdosSpatialDistanceEnergyConjecture`) as the open spatial case. -/
theorem not_erdosDistanceEnergyBound_four_le {m : ℕ} (hm : 4 ≤ m) :
    ¬ EuclideanGeometry.ErdosDistanceEnergyBound m :=
  EuclideanGeometry.not_erdosDistanceEnergyBound_of_four_le hm

/-- Unconditional cardinality-form $L^2$ distance-energy sandwich on higher square grids: for
every `m ≥ 3`, `higherSquareGrid m N` satisfies
$c |P_N|^{2 + (2m - 2)/m} \le E_2(P_N) \le C |P_N|^{2 + (2m - 2)/m}$ for all sufficiently large
`N`, with positive constants `c, C > 0`. -/
theorem higherSquareGrid_distanceEnergy_two_card_bounds {m : ℕ} (hm : 3 ≤ m) :
    ∃ c > 0, ∃ C > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * ((higherSquareGrid m N).card : ℝ) ^ (2 + (2 * (m : ℝ) - 2) / (m : ℝ)) ≤
          ((higherSquareGrid m N).distanceEnergy 2 : ℝ) ∧
        ((higherSquareGrid m N).distanceEnergy 2 : ℝ) ≤
          C * ((higherSquareGrid m N).card : ℝ) ^ (2 + (2 * (m : ℝ) - 2) / (m : ℝ)) := by
  obtain ⟨c, hc, C₀, hC₀, N₀, hbounds⟩ := exists_bounds_higherSquareGrid_distanceEnergy_two hm
  let p : ℝ := 2 + (2 * (m : ℝ) - 2) / (m : ℝ)
  have hm1 : 1 ≤ m := by omega
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hp_pos : 0 ≤ p := by
    dsimp [p]
    have : 0 ≤ (2 * (m : ℝ) - 2) / (m : ℝ) := div_nonneg (by linarith) (by linarith)
    linarith
  let K : ℝ := ((2 ^ m : ℕ) : ℝ) ^ p
  have hK_pos : 0 < K := Real.rpow_pos_of_pos (by positivity) p
  refine ⟨c, hc, C₀ * K, mul_pos hC₀ hK_pos, max N₀ 1, fun N hN ↦ ⟨?_, ?_⟩⟩
  · have hN₀ : N₀ ≤ N := (le_max_left N₀ 1).trans hN
    have hcard_le : ((higherSquareGrid m N).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast card_higherSquareGrid_le hm1 N
    have hrpow : ((higherSquareGrid m N).card : ℝ) ^ p ≤ (N : ℝ) ^ p :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_le hp_pos
    exact (mul_le_mul_of_nonneg_left hrpow hc.le).trans (hbounds N hN₀).1
  · have hN₀ : N₀ ≤ N := (le_max_left N₀ 1).trans hN
    have hN1 : 1 ≤ N := (le_max_right N₀ 1).trans hN
    have hL1 : 1 ≤ gridSideLength m N := by
      calc 1 = gridSideLength m (1 ^ m) := (gridSideLength_pow hm1 1).symm
        _ ≤ gridSideLength m N := gridSideLength_mono m (by simpa using hN1)
    have hN_le_card : N ≤ 2 ^ m * (higherSquareGrid m N).card := by
      have hlt := lt_succ_gridSideLength_pow hm1 N
      have hsucc : (gridSideLength m N + 1) ^ m ≤ (2 * gridSideLength m N) ^ m :=
        Nat.pow_le_pow_left (by omega) m
      rw [Nat.mul_pow, ← card_higherSquareGrid] at hsucc
      exact hlt.le.trans hsucc
    have hNR_le : (N : ℝ) ≤ (2 ^ m : ℕ) * ((higherSquareGrid m N).card : ℝ) := by
      exact_mod_cast hN_le_card
    have hrpow : (N : ℝ) ^ p ≤ K * ((higherSquareGrid m N).card : ℝ) ^ p := by
      calc (N : ℝ) ^ p
          ≤ ((2 ^ m : ℕ) * ((higherSquareGrid m N).card : ℝ)) ^ p :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hNR_le hp_pos
        _ = K * ((higherSquareGrid m N).card : ℝ) ^ p :=
            Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    calc ((higherSquareGrid m N).distanceEnergy 2 : ℝ)
        ≤ C₀ * (N : ℝ) ^ p := (hbounds N hN₀).2
      _ ≤ C₀ * (K * ((higherSquareGrid m N).card : ℝ) ^ p) :=
          mul_le_mul_of_nonneg_left hrpow hC₀.le
      _ = C₀ * K * ((higherSquareGrid m N).card : ℝ) ^ p := (mul_assoc _ _ _).symm

/-- Spatial (`m = 3`) extremality of `higherSquareGrid 3 N` under Conjecture 4.4
(`EuclideanGeometry.ErdosSpatialDistanceEnergyConjecture`): there exist `c, C > 0` and `N₀` such
that every finite point set `P` in `ℝ³` satisfies
$E_2(P) \le C |P|^{2 + (2 \cdot 3 - 2) / 3}$, while every grid `higherSquareGrid 3 N` (`N ≥ N₀`)
achieves the matching lower bound $c |P_N|^{2 + (2 \cdot 3 - 2) / 3} \le E_2(P_N)$. -/
theorem higherSquareGrid_three_extremal_of_spatialEnergyConjecture
    (h : EuclideanGeometry.ErdosSpatialDistanceEnergyConjecture) :
    ∃ c > 0, ∃ C > 0, ∃ N₀ : ℕ,
      (∀ P : Finset (EuclideanSpace ℝ (Fin 3)),
        (P.distanceEnergy 2 : ℝ) ≤
          C * (P.card : ℝ) ^ (2 + (2 * (3 : ℝ) - 2) / (3 : ℝ))) ∧
      (∀ N ≥ N₀,
        c * ((higherSquareGrid 3 N).card : ℝ) ^ (2 + (2 * (3 : ℝ) - 2) / (3 : ℝ)) ≤
          ((higherSquareGrid 3 N).distanceEnergy 2 : ℝ)) := by
  rw [EuclideanGeometry.erdosSpatialDistanceEnergyConjecture_iff] at h
  obtain ⟨C, hC, hupper⟩ := h
  obtain ⟨c, hc, _, _, N₀, hgrid⟩ :=
    higherSquareGrid_distanceEnergy_two_card_bounds (m := 3) (by decide)
  exact ⟨c, hc, C, hC, N₀, hupper, fun N hN ↦ (hgrid N hN).1⟩

end Papers.arxiv_2211_12682
