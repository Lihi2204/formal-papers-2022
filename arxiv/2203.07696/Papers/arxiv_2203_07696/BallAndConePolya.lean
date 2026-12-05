/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Filonov, Michael Levitin, Iosif
   Polterovich, David A. Sher, "Pólya’s conjecture for Euclidean balls", arXiv:2203.07696 (v4),
   https://arxiv.org/abs/2203.07696, DOI: https://doi.org/10.1007/s00222-023-01198-1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07696.FreqCounting

import Papers.arxiv_2203_07696.BallDirichlet
import Papers.arxiv_2203_07696.DiskNeumann
import Papers.arxiv_2203_07696.LatticeCounts

/-!
# Pólya's Conjecture for Euclidean Balls, Planar Disks, Tilings, and Spherical Cones

Formalizes the non-sector main theorems, remarks, and corollaries of Section 1 of
N. Filonov, M. Levitin, I. Polterovich, and D. A. Sher, *Pólya's conjecture for Euclidean balls*
(`arXiv:2203.07696v4`):

1. **Eigenvalue reformulations of Pólya's conjecture**: equivalence of `SatisfiesPolyaDirichlet Ω`
   and `SatisfiesPolyaNeumann Ω` with the eigenvalue bounds
   $\mu_{n + 1}(\Omega) \le (C_d |\Omega|_d)^{-2 / d} n^{2 / d} \le \lambda_n(\Omega)$ for all
   $n \ge 1$.
2. **Dirichlet Pólya conjecture on unit balls**: strict positive-frequency inequality
   $\mathcal{N}^{\mathrm{D}}_{\mathbb{B}^d}(\lambda) < W_d(\lambda)$ for all $d \ge 2$ and
   $\lambda > 0$, unconditional `SatisfiesPolyaDirichlet (unitBallOpen d)`, and the resulting
   variational eigenvalue lower bounds.
3. **Neumann Pólya conjecture on the unit disk**: strict bounds
   $W_2(\lambda) < \mathcal{N}^{\mathrm{N}}_{\mathbb{D}}(\lambda)$ for $\lambda \ge \Lambda_1$,
   for $\lambda \in [3, 14]$, and across all $\lambda > 0$, together with
   `SatisfiesPolyaNeumann unitDiskOpen` and planar Neumann eigenvalue upper bounds.
4. **Scale and rigid-motion invariance for arbitrary Euclidean balls and planar disks**:
   decomposition `ballOpen_eq_mapOpen_scaleOpen`, unconditional `SatisfiesPolyaDirichlet` on all
   Euclidean balls ($d \ge 2$) and `SatisfiesPolyaNeumann` on all planar disks, and strict
   positive-frequency bounds for positive radii.
5. **Congruent open tilings**: frequency-counting bracketing inequalities and strict
   positive-frequency Dirichlet and Neumann Pólya inheritance across `IsCongruentOpenTiling`.
6. **Spherical cones over $\mathbb{S}^{d - 1}$**: orthogonal transformations `sphereHomeomorph` and
   `sphereMapOpen` on `Opens (Metric.sphere 0 1)`, spherical congruent tilings
   `IsSphericalCongruentTiling`, open spherical cones `sphericalConeOpen`, induced Euclidean ball
   tilings `IsSphericalCongruentTiling.isCongruentOpenTiling_sphericalConeOpen`, Dirichlet Pólya
   bounds on tiling spherical cones, and `[Nontrivial]` hemisphere and empty-base witnesses.

## Main declarations (`namespace Papers.arxiv_2203_07696`)

* `satisfiesPolyaDirichlet_iff_paperEigenvalue`, `satisfiesPolyaNeumann_iff_paperEigenvalue`.
* `dirichletFreqCounting_unitBallOpen_lt_unitBallWeylTerm`, `satisfiesPolyaDirichlet_unitBallOpen`,
  `weylEigenvalueBound_le_dirichletVariationalEigenvalue_unitBallOpen`,
  `unitBallWeylCoeff_rpow_mul_le_dirichletVariationalEigenvalue_unitBallOpen`.
* `unitBallWeylTerm_two_lt_neumannFreqCounting_unitDiskOpen_of_Lambda1_le`,
  `unitBallWeylTerm_two_lt_neumannFreqCounting_unitDiskOpen_of_mem_Icc`,
  `unitBallWeylTerm_two_lt_neumannFreqCounting_unitDiskOpen`,
  `sq_div_four_lt_neumannFreqCounting_unitDiskOpen`, `satisfiesPolyaNeumann_unitDiskOpen`,
  `neumannEigenvalue_unitDiskOpen_le_weylEigenvalueBound`,
  `neumannEigenvalue_unitDiskOpen_le_four_mul`.
* `ballOpen_eq_mapOpen_scaleOpen`, `satisfiesPolyaDirichlet_ballOpen`,
  `dirichletFreqCounting_ballOpen_lt`,
  `weylEigenvalueBound_le_dirichletVariationalEigenvalue_ballOpen`,
  `satisfiesPolyaNeumann_ballOpen_two`, `neumannFreqCounting_ballOpen_two_gt`,
  `neumannEigenvalue_ballOpen_two_le_weylEigenvalueBound`.
* `mul_dirichletFreqCounting_le_of_isCongruentOpenTiling`,
  `neumannFreqCounting_le_mul_of_isCongruentOpenTiling`,
  `strict_freqPolyaDirichlet_of_isCongruentOpenTiling`,
  `strict_freqPolyaNeumann_of_isCongruentOpenTiling`.
* `sphereHomeomorph`, `sphereMapOpen`, `IsSphericalCongruentTiling`, `sphericalConeOpen`,
  `volume_sphericalConeOpen`, `volume_real_sphericalConeOpen`,
  `IsSphericalCongruentTiling.isCongruentOpenTiling_sphericalConeOpen`,
  `satisfiesPolyaDirichlet_sphericalConeOpen`, `dirichletFreqCounting_sphericalConeOpen_lt`,
  `weylEigenvalueBound_le_dirichletVariationalEigenvalue_sphericalConeOpen`.
* `upperHemisphereOpen`, `isSphericalCongruentTiling_upperHemisphereOpen`,
  `satisfiesPolyaDirichlet_upperHemisphereCone`, `dirichletFreqCounting_upperHemisphereCone_lt`,
  `not_isSphericalCongruentTiling_bot`, `not_isSphericalCongruentTiling_upperHemisphereOpen_one`.

## Source correspondence

Corresponds to `polya_balls_journal_arXiv_v4.tex`, Section 1:
* `\label{rem:polyaev}`, `\label{eq:polyaev}` (lines 286–294):
  `satisfiesPolyaDirichlet_iff_paperEigenvalue`, `satisfiesPolyaNeumann_iff_paperEigenvalue`.
* `\label{thm:polyaballD}` (lines 313–319):
  `dirichletFreqCounting_unitBallOpen_lt_unitBallWeylTerm`, `satisfiesPolyaDirichlet_unitBallOpen`,
  `weylEigenvalueBound_le_dirichletVariationalEigenvalue_unitBallOpen`,
  `unitBallWeylCoeff_rpow_mul_le_dirichletVariationalEigenvalue_unitBallOpen`.
* `\label{thm:polyadiskN}` (lines 343–348):
  `unitBallWeylTerm_two_lt_neumannFreqCounting_unitDiskOpen_of_Lambda1_le`.
* `\label{thm:polyadiskN2}` (lines 352–354):
  `unitBallWeylTerm_two_lt_neumannFreqCounting_unitDiskOpen_of_mem_Icc`.
* Corollary (lines 366–368): `sq_div_four_lt_neumannFreqCounting_unitDiskOpen`,
  `unitBallWeylTerm_two_lt_neumannFreqCounting_unitDiskOpen`,
  `satisfiesPolyaNeumann_unitDiskOpen`, `neumannEigenvalue_unitDiskOpen_le_weylEigenvalueBound`,
  `neumannEigenvalue_unitDiskOpen_le_four_mul`.
* Remark (lines 370–371): `ballOpen_eq_mapOpen_scaleOpen`, `satisfiesPolyaDirichlet_ballOpen`,
  `dirichletFreqCounting_ballOpen_lt`,
  `weylEigenvalueBound_le_dirichletVariationalEigenvalue_ballOpen`,
  `satisfiesPolyaNeumann_ballOpen_two`, `neumannFreqCounting_ballOpen_two_gt`,
  `neumannEigenvalue_ballOpen_two_le_weylEigenvalueBound`.
* `\label{thm:tiling}` (lines 374–387) and strict remark (lines 389–390):
  `mul_dirichletFreqCounting_le_of_isCongruentOpenTiling`,
  `neumannFreqCounting_le_mul_of_isCongruentOpenTiling`,
  `strict_freqPolyaDirichlet_of_isCongruentOpenTiling`,
  `strict_freqPolyaNeumann_of_isCongruentOpenTiling`.
* `\label{cor:polyacone}` (lines 393–395): `sphereHomeomorph`, `sphereMapOpen`,
  `IsSphericalCongruentTiling`, `sphericalConeOpen`,
  `IsSphericalCongruentTiling.isCongruentOpenTiling_sphericalConeOpen`,
  `satisfiesPolyaDirichlet_sphericalConeOpen`, `dirichletFreqCounting_sphericalConeOpen_lt`,
  `weylEigenvalueBound_le_dirichletVariationalEigenvalue_sphericalConeOpen`,
  `upperHemisphereOpen`, `isSphericalCongruentTiling_upperHemisphereOpen`,
  `satisfiesPolyaDirichlet_upperHemisphereCone`, `dirichletFreqCounting_upperHemisphereCone_lt`,
  `not_isSphericalCongruentTiling_bot`, `not_isSphericalCongruentTiling_upperHemisphereOpen_one`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2203_07696

open Bornology MeasureTheory Metric PDE Set TauCeti TauCeti.PDE TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace Pointwise

private abbrev Eucl (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Sphere1 (d : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-! ### 1. Eigenvalue Reformulations of Pólya's Conjecture -/

section EigenvalueReformulation

private lemma div_rpow_two_div_eq_rpow_neg_mul {d : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (a / b) ^ ((2 : ℝ) / (d : ℝ)) =
      b ^ (-(2 : ℝ) / (d : ℝ)) * a ^ ((2 : ℝ) / (d : ℝ)) := by
  rw [Real.div_rpow ha hb.le, div_eq_mul_inv, ← Real.rpow_neg hb.le, neg_div, mul_comm]

/-- Equivalence between `SatisfiesPolyaDirichlet Ω` and the variational Dirichlet eigenvalue lower
bound $(C_d |\Omega|_d)^{-2 / d} n^{2 / d} \le \lambda_n(\Omega)$ for all $n \ge 1$ on nonempty
bounded open domains in $\mathbb{R}^d$ ($d \ge 1$). -/
theorem satisfiesPolyaDirichlet_iff_paperEigenvalue {d : ℕ} (hd : 1 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    SatisfiesPolyaDirichlet Ω ↔
      ∀ n : ℕ, 1 ≤ n →
        (weylConst d * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) ^
            (-(2 : ℝ) / (d : ℝ)) * (n : ℝ) ^ ((2 : ℝ) / (d : ℝ)) ≤
          dirichletVariationalEigenvalue Ω n := by
  have hV_pos : 0 < volume.real (Ω : Set (Eucl d)) :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne' hb.measure_lt_top.ne
  have hc_pos : 0 < weylConst d * volume.real (Ω : Set (Eucl d)) := mul_pos (weylConst_pos d) hV_pos
  rw [satisfiesPolyaDirichlet_iff_eigenvalue hd hne hb]
  refine forall_congr' fun n ↦ imp_congr_right fun _ ↦ ?_
  rw [← weylConst_def d, div_rpow_two_div_eq_rpow_neg_mul (Nat.cast_nonneg n) hc_pos]

/-- Equivalence between `SatisfiesPolyaNeumann Ω` and the variational Neumann eigenvalue upper
bound $\mu_n(\Omega) \le (C_d |\Omega|_d)^{-2 / d} n^{2 / d}$ for all $n \ge 1$ ($0$-indexed
$\mu_n(\Omega)$, corresponding to $1$-indexed $\mu_{n + 1}(\Omega)$) on nonempty bounded open
domains in $\mathbb{R}^d$ ($d \ge 1$) with compact Sobolev embedding
$W^{1, 2}(\Omega) \hookrightarrow L^2(\Omega)$. -/
theorem satisfiesPolyaNeumann_iff_paperEigenvalue {d : ℕ} (hd : 1 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hK : IsCompactOperator (W1p.valueL (mu := volume) (Omega := Ω) (p := 2))) :
    SatisfiesPolyaNeumann Ω ↔
      ∀ n : ℕ, 1 ≤ n →
        neumannEigenvalue Ω n ≤
          (weylConst d * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) ^
              (-(2 : ℝ) / (d : ℝ)) * (n : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
  have hV_pos : 0 < volume.real (Ω : Set (Eucl d)) :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne' hb.measure_lt_top.ne
  have hc_pos : 0 < weylConst d * volume.real (Ω : Set (Eucl d)) := mul_pos (weylConst_pos d) hV_pos
  rw [satisfiesPolyaNeumann_iff_eigenvalue hd hne hb hK]
  refine forall_congr' fun n ↦ imp_congr_right fun _ ↦ ?_
  rw [← weylConst_def d, div_rpow_two_div_eq_rpow_neg_mul (Nat.cast_nonneg n) hc_pos]

end EigenvalueReformulation

/-! ### 2. Dirichlet Pólya Conjecture on Unit Balls -/

section UnitBallDirichlet

/-- **Dirichlet Pólya inequality on the unit ball**: for every dimension $d \ge 2$ and positive
frequency $\lambda > 0$, $\mathcal{N}^{\mathrm{D}}_{\mathbb{B}^d}(\lambda) < W_d(\lambda)$. -/
theorem dirichletFreqCounting_unitBallOpen_lt_unitBallWeylTerm {d : ℕ} (hd : 2 ≤ d) {lam : ℝ}
    (hlam : 0 < lam) :
    (dirichletFreqCounting (unitBallOpen d) lam : ℝ) < unitBallWeylTerm d lam :=
  lt_of_le_of_lt
    (Nat.cast_le.mpr (dirichletFreqCounting_unitBallOpen_le_dirichletLatticeCount hd hlam.le))
    (dirichletLatticeCount_lt_unitBallWeylTerm hd hlam)

/-- The $d$-dimensional open unit ball $\mathbb{B}^d$ satisfies Pólya's conjecture for the
Dirichlet Laplacian in every dimension $d \ge 2$. -/
theorem satisfiesPolyaDirichlet_unitBallOpen {d : ℕ} (hd : 2 ≤ d) :
    SatisfiesPolyaDirichlet (unitBallOpen d) := by
  have hne : (unitBallOpen d : Set (Eucl d)).Nonempty := by
    rw [coe_unitBallOpen]; exact ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hb : IsBounded (unitBallOpen d : Set (Eucl d)) := by
    rw [coe_unitBallOpen]; exact Metric.isBounded_ball
  refine satisfiesPolyaDirichlet_of_strict_freqCounting (by omega) hne hb fun lam hlam ↦ ?_
  rw [← unitBallWeylTerm_eq_weylConst_mul_volume (by omega) lam]
  exact dirichletFreqCounting_unitBallOpen_lt_unitBallWeylTerm hd hlam

/-- Variational Dirichlet eigenvalue lower bound
$(C_d |\mathbb{B}^d|_d)^{-2 / d} n^{2 / d} \le \lambda_n(\mathbb{B}^d)$ for all $d \ge 2$ and
$n \ge 1$. -/
theorem weylEigenvalueBound_le_dirichletVariationalEigenvalue_unitBallOpen {d : ℕ} (hd : 2 ≤ d)
    {n : ℕ} (hn : 1 ≤ n) :
    (weylConst d * volume.real (unitBallOpen d : Set (EuclideanSpace ℝ (Fin d)))) ^
        (-(2 : ℝ) / (d : ℝ)) * (n : ℝ) ^ ((2 : ℝ) / (d : ℝ)) ≤
      dirichletVariationalEigenvalue (unitBallOpen d) n := by
  have hne : (unitBallOpen d : Set (Eucl d)).Nonempty := by
    rw [coe_unitBallOpen]; exact ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hb : IsBounded (unitBallOpen d : Set (Eucl d)) := by
    rw [coe_unitBallOpen]; exact Metric.isBounded_ball
  exact (satisfiesPolyaDirichlet_iff_paperEigenvalue (by omega) hne hb).mp
    (satisfiesPolyaDirichlet_unitBallOpen hd) n hn

/-- Explicit coefficient form $w_d^{-2 / d} n^{2 / d} \le \lambda_n(\mathbb{B}^d)$ of the
Dirichlet Pólya eigenvalue lower bound on $\mathbb{B}^d$ for all $d \ge 2$ and $n \ge 1$. -/
theorem unitBallWeylCoeff_rpow_mul_le_dirichletVariationalEigenvalue_unitBallOpen {d : ℕ}
    (hd : 2 ≤ d) {n : ℕ} (hn : 1 ≤ n) :
    (unitBallWeylCoeff d) ^ (-(2 : ℝ) / (d : ℝ)) * (n : ℝ) ^ ((2 : ℝ) / (d : ℝ)) ≤
      dirichletVariationalEigenvalue (unitBallOpen d) n := by
  have hcoeff :
      unitBallWeylCoeff d = weylConst d * volume.real (unitBallOpen d : Set (Eucl d)) := by
    simpa [unitBallWeylTerm_def] using unitBallWeylTerm_eq_weylConst_mul_volume (by omega) 1
  rw [hcoeff]
  exact weylEigenvalueBound_le_dirichletVariationalEigenvalue_unitBallOpen hd hn

end UnitBallDirichlet

/-! ### 3. Neumann Pólya Conjecture on the Planar Unit Disk -/

section UnitDiskNeumann

/-- **High-frequency planar Neumann Pólya inequality**: for every
$\lambda \ge \Lambda_1 = 6\pi / (3\pi - 8)$,
$W_2(\lambda) < \mathcal{N}^{\mathrm{N}}_{\mathbb{D}}(\lambda)$. -/
theorem unitBallWeylTerm_two_lt_neumannFreqCounting_unitDiskOpen_of_Lambda1_le {lam : ℝ}
    (hlam : Lambda1 ≤ lam) :
    unitBallWeylTerm 2 lam < (neumannFreqCounting unitDiskOpen lam : ℝ) := by
  have hlam_nn : 0 ≤ lam := by
    linarith [three_lt_Lambda0_and_Lambda0_lt_four.1,
      Lambda0_lt_Lambda1_and_Lambda1_lt_fourteen.1, hlam]
  exact lt_of_lt_of_le
    (unitBallWeylTerm_two_lt_neumannLatticeCount2D_of_Lambda1_le hlam)
    (Nat.cast_le.mpr (neumannLatticeCount2D_le_neumannFreqCounting_unitDiskOpen hlam_nn))

/-- **Intermediate-frequency planar Neumann Pólya inequality**: for every $\lambda \in [3, 14]$,
$W_2(\lambda) < \mathcal{N}^{\mathrm{N}}_{\mathbb{D}}(\lambda)$. -/
theorem unitBallWeylTerm_two_lt_neumannFreqCounting_unitDiskOpen_of_mem_Icc {lam : ℝ}
    (hlam : lam ∈ Set.Icc 3 14) :
    unitBallWeylTerm 2 lam < (neumannFreqCounting unitDiskOpen lam : ℝ) :=
  lt_of_lt_of_le
    (unitBallWeylTerm_two_lt_neumannLatticeCount2D_of_mem_Icc hlam)
    (Nat.cast_le.mpr
      (neumannLatticeCount2D_le_neumannFreqCounting_unitDiskOpen (by linarith [hlam.1])))

/-- **Strict planar Neumann Pólya inequality on the unit disk**: for every $\lambda > 0$,
$W_2(\lambda) < \mathcal{N}^{\mathrm{N}}_{\mathbb{D}}(\lambda)$. -/
theorem unitBallWeylTerm_two_lt_neumannFreqCounting_unitDiskOpen {lam : ℝ} (hlam : 0 < lam) :
    unitBallWeylTerm 2 lam < (neumannFreqCounting unitDiskOpen lam : ℝ) := by
  rcases lt_or_ge lam Lambda0 with hlt0 | hge0
  · exact neumann_polya_unitDiskOpen_strict_of_lt_Lambda0 hlam.le hlt0
  · rcases lt_or_ge lam Lambda1 with hlt1 | hge1
    · exact unitBallWeylTerm_two_lt_neumannFreqCounting_unitDiskOpen_of_mem_Icc
        ⟨by linarith [three_lt_Lambda0_and_Lambda0_lt_four.1, hge0],
          by linarith [Lambda0_lt_Lambda1_and_Lambda1_lt_fourteen.2, hlt1]⟩
    · exact unitBallWeylTerm_two_lt_neumannFreqCounting_unitDiskOpen_of_Lambda1_le hge1

/-- **Strict planar Neumann Pólya inequality in $\lambda^2 / 4$ form**: for every $\lambda > 0$,
$\lambda^2 / 4 < \mathcal{N}^{\mathrm{N}}_{\mathbb{D}}(\lambda)$. -/
theorem sq_div_four_lt_neumannFreqCounting_unitDiskOpen {lam : ℝ} (hlam : 0 < lam) :
    lam ^ 2 / 4 < (neumannFreqCounting unitDiskOpen lam : ℝ) := by
  rw [← unitBallWeylTerm_two]
  exact unitBallWeylTerm_two_lt_neumannFreqCounting_unitDiskOpen hlam

/-- The planar open unit disk $\mathbb{D}$ satisfies Pólya's conjecture for the Neumann
Laplacian. -/
theorem satisfiesPolyaNeumann_unitDiskOpen : SatisfiesPolyaNeumann unitDiskOpen := by
  refine satisfiesPolyaNeumann_of_strict_freqCounting (by omega) fun lam hlam ↦ ?_
  rw [← unitBallWeylTerm_eq_weylConst_mul_volume (by omega) lam]
  exact unitBallWeylTerm_two_lt_neumannFreqCounting_unitDiskOpen hlam

/-- Variational Neumann eigenvalue upper bound
$\mu_n(\mathbb{D}) \le (C_2 |\mathbb{D}|_2)^{-1} n$ for all $n \ge 1$ ($0$-indexed
$\mu_n(\mathbb{D})$, corresponding to $1$-indexed $\mu_{n + 1}(\mathbb{D})$). -/
theorem neumannEigenvalue_unitDiskOpen_le_weylEigenvalueBound {n : ℕ} (hn : 1 ≤ n) :
    neumannEigenvalue unitDiskOpen n ≤
      (weylConst 2 * volume.real (unitDiskOpen : Set (EuclideanSpace ℝ (Fin 2)))) ^
          (-(2 : ℝ) / (2 : ℝ)) * (n : ℝ) ^ ((2 : ℝ) / (2 : ℝ)) := by
  have hne : (unitDiskOpen : Set (Eucl 2)).Nonempty := by
    rw [coe_unitBallOpen]; exact ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hb : IsBounded (unitDiskOpen : Set (Eucl 2)) := by
    rw [coe_unitBallOpen]; exact Metric.isBounded_ball
  have hK : IsCompactOperator (W1p.valueL (mu := volume) (Omega := unitDiskOpen) (p := 2)) :=
    isCompactOperator_valueL_ball (by omega) 0 1
  exact (satisfiesPolyaNeumann_iff_paperEigenvalue (by omega) hne hb hK).mp
    satisfiesPolyaNeumann_unitDiskOpen n hn

/-- Explicit planar Neumann eigenvalue upper bound $\mu_n(\mathbb{D}) \le 4 n$ for every
$n \in \mathbb{N}$ ($0$-indexed $\mu_n(\mathbb{D})$). -/
theorem neumannEigenvalue_unitDiskOpen_le_four_mul (n : ℕ) :
    neumannEigenvalue unitDiskOpen n ≤ 4 * (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have hne : (unitDiskOpen : Set (Eucl 2)).Nonempty := by
      rw [coe_unitBallOpen]; exact ⟨0, Metric.mem_ball_self zero_lt_one⟩
    have hfin : volume (unitDiskOpen : Set (Eucl 2)) < ⊤ := by
      rw [coe_unitBallOpen]; exact Metric.isBounded_ball.measure_lt_top
    rw [neumannEigenvalue_zero_eq_zero hne hfin, Nat.cast_zero, mul_zero]
  · have hle := neumannEigenvalue_unitDiskOpen_le_weylEigenvalueBound (Nat.pos_of_ne_zero hn0)
    have hcoeff : weylConst 2 * volume.real (unitDiskOpen : Set (Eucl 2)) = 1 / 4 := by
      have h1 := unitBallWeylTerm_eq_weylConst_mul_volume (d := 2) (by omega) 1
      rw [unitBallWeylTerm_two, one_pow, div_eq_mul_inv, one_mul, mul_one] at h1
      linarith
    rw [hcoeff, show -(2 : ℝ) / (2 : ℝ) = -1 by norm_num,
      show (2 : ℝ) / (2 : ℝ) = 1 by norm_num, Real.rpow_neg_one, Real.rpow_one] at hle
    linarith

end UnitDiskNeumann

/-! ### 4. Arbitrary Euclidean Balls and Planar Disks -/

section ArbitraryBalls

private lemma ballOpen_eq_bot_of_nonpos {d : ℕ} (x₀ : Eucl d) {R : ℝ} (hR : R ≤ 0) :
    ballOpen x₀ R = ⊥ := by
  refine Opens.ext ?_; rw [coe_ballOpen, Opens.coe_bot, Metric.ball_eq_empty.mpr hR]

private lemma volume_real_ballOpen_eq_pow_mul {d : ℕ} (x₀ : Eucl d) {R : ℝ} (hR : 0 < R) :
    volume.real (ballOpen x₀ R : Set (Eucl d)) =
      R ^ d * volume.real (unitBallOpen d : Set (Eucl d)) := by
  rw [coe_ballOpen, coe_unitBallOpen, Measure.real, Measure.real,
    Measure.addHaar_ball_of_pos volume x₀ hR, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hR.le d)]

/-- Decomposition of an open Euclidean ball $B(x_0, R)$ ($R > 0$) as the translation by $x_0$ of
the $R$-dilation of `unitBallOpen d`. -/
theorem ballOpen_eq_mapOpen_scaleOpen {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ}
    (hR : 0 < R) :
    ballOpen x₀ R =
      mapOpen (AffineIsometryEquiv.vaddConst ℝ x₀) (scaleOpen R hR (unitBallOpen d)) := by
  refine Opens.ext ?_
  rw [coe_ballOpen, coe_mapOpen, coe_scaleOpen, coe_unitBallOpen]
  ext x
  simp only [Metric.mem_ball, Set.mem_image, AffineIsometryEquiv.coe_vaddConst, vadd_eq_add,
    dist_zero_right]
  refine ⟨fun hx ↦ ⟨R • (R⁻¹ • (x - x₀)), ⟨R⁻¹ • (x - x₀), ?_, rfl⟩, ?_⟩, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), ← div_eq_inv_mul, div_lt_one hR,
      ← dist_eq_norm]
    exact hx
  · rw [smul_inv_smul₀ hR.ne', sub_add_cancel]
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hR.le]
    exact mul_lt_of_lt_one_right hR hy

/-- Every open ball $B(x_0, R)$ in $\mathbb{R}^d$ ($d \ge 2$, arbitrary $R \in \mathbb{R}$)
satisfies Pólya's conjecture for the Dirichlet Laplacian. -/
theorem satisfiesPolyaDirichlet_ballOpen {d : ℕ} (hd : 2 ≤ d) (x₀ : EuclideanSpace ℝ (Fin d))
    (R : ℝ) :
    SatisfiesPolyaDirichlet (ballOpen x₀ R) := by
  rcases le_or_gt R 0 with hR | hR
  · rw [ballOpen_eq_bot_of_nonpos x₀ hR]; exact satisfiesPolyaDirichlet_bot
  · rw [ballOpen_eq_mapOpen_scaleOpen x₀ hR, satisfiesPolyaDirichlet_mapOpen,
      satisfiesPolyaDirichlet_scaleOpen]
    exact satisfiesPolyaDirichlet_unitBallOpen hd

/-- Strict positive-frequency Dirichlet Pólya inequality
$\mathcal{N}^{\mathrm{D}}_{B(x_0, R)}(\lambda) < C_d |B(x_0, R)|_d \lambda^d$ for every open ball
$B(x_0, R)$ in $\mathbb{R}^d$ with $d \ge 2$, $R > 0$, and $\lambda > 0$. -/
theorem dirichletFreqCounting_ballOpen_lt {d : ℕ} (hd : 2 ≤ d)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) {lam : ℝ} (hlam : 0 < lam) :
    (dirichletFreqCounting (ballOpen x₀ R) lam : ℝ) <
      weylConst d * volume.real (ballOpen x₀ R : Set (EuclideanSpace ℝ (Fin d))) * lam ^ d := by
  have hcnt :
      dirichletFreqCounting (ballOpen x₀ R) lam =
        dirichletFreqCounting (unitBallOpen d) (R * lam) := by
    rw [ballOpen_eq_mapOpen_scaleOpen x₀ hR, dirichletFreqCounting_mapOpen,
      dirichletFreqCounting_scaleOpen]
  rw [hcnt, volume_real_ballOpen_eq_pow_mul x₀ hR]
  refine (dirichletFreqCounting_unitBallOpen_lt_unitBallWeylTerm hd (mul_pos hR hlam)).trans_eq ?_
  rw [unitBallWeylTerm_eq_weylConst_mul_volume (by omega) (R * lam), mul_pow]; ring

/-- Variational Dirichlet eigenvalue lower bound on any nonempty open ball $B(x_0, R)$ in
$\mathbb{R}^d$ ($d \ge 2$, $R > 0$, $n \ge 1$). -/
theorem weylEigenvalueBound_le_dirichletVariationalEigenvalue_ballOpen {d : ℕ} (hd : 2 ≤ d)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 1 ≤ n) :
    (weylConst d * volume.real (ballOpen x₀ R : Set (EuclideanSpace ℝ (Fin d)))) ^
        (-(2 : ℝ) / (d : ℝ)) * (n : ℝ) ^ ((2 : ℝ) / (d : ℝ)) ≤
      dirichletVariationalEigenvalue (ballOpen x₀ R) n := by
  have hne : (ballOpen x₀ R : Set (Eucl d)).Nonempty := by
    rw [coe_ballOpen]; exact ⟨x₀, Metric.mem_ball_self hR⟩
  have hb : IsBounded (ballOpen x₀ R : Set (Eucl d)) := by
    rw [coe_ballOpen]; exact Metric.isBounded_ball
  exact (satisfiesPolyaDirichlet_iff_paperEigenvalue (by omega) hne hb).mp
    (satisfiesPolyaDirichlet_ballOpen hd x₀ R) n hn

/-- Every open disk $B(x_0, R)$ in $\mathbb{R}^2$ (arbitrary $R \in \mathbb{R}$) satisfies Pólya's
conjecture for the Neumann Laplacian. -/
theorem satisfiesPolyaNeumann_ballOpen_two (x₀ : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    SatisfiesPolyaNeumann (ballOpen x₀ R) := by
  rcases le_or_gt R 0 with hR | hR
  · rw [ballOpen_eq_bot_of_nonpos x₀ hR]; exact satisfiesPolyaNeumann_bot
  · rw [ballOpen_eq_mapOpen_scaleOpen x₀ hR, satisfiesPolyaNeumann_mapOpen,
      satisfiesPolyaNeumann_scaleOpen]
    exact satisfiesPolyaNeumann_unitDiskOpen

/-- Strict positive-frequency Neumann Pólya inequality
$C_2 |B(x_0, R)|_2 \lambda^2 < \mathcal{N}^{\mathrm{N}}_{B(x_0, R)}(\lambda)$ on every planar open
disk $B(x_0, R)$ with $R > 0$ and $\lambda > 0$. -/
theorem neumannFreqCounting_ballOpen_two_gt (x₀ : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R)
    {lam : ℝ} (hlam : 0 < lam) :
    weylConst 2 * volume.real (ballOpen x₀ R : Set (EuclideanSpace ℝ (Fin 2))) * lam ^ 2 <
      (neumannFreqCounting (ballOpen x₀ R) lam : ℝ) := by
  have hcnt :
      neumannFreqCounting (ballOpen x₀ R) lam = neumannFreqCounting unitDiskOpen (R * lam) := by
    rw [ballOpen_eq_mapOpen_scaleOpen x₀ hR, neumannFreqCounting_mapOpen,
      neumannFreqCounting_scaleOpen]
  rw [hcnt, volume_real_ballOpen_eq_pow_mul x₀ hR]
  refine lt_of_eq_of_lt ?_
    (unitBallWeylTerm_two_lt_neumannFreqCounting_unitDiskOpen (mul_pos hR hlam))
  rw [unitBallWeylTerm_eq_weylConst_mul_volume (by omega) (R * lam), mul_pow]; ring

/-- Variational Neumann eigenvalue upper bound on any nonempty planar open disk $B(x_0, R)$
($R > 0$, $n \ge 1$). -/
theorem neumannEigenvalue_ballOpen_two_le_weylEigenvalueBound (x₀ : EuclideanSpace ℝ (Fin 2))
    {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 1 ≤ n) :
    neumannEigenvalue (ballOpen x₀ R) n ≤
      (weylConst 2 * volume.real (ballOpen x₀ R : Set (EuclideanSpace ℝ (Fin 2)))) ^
          (-(2 : ℝ) / (2 : ℝ)) * (n : ℝ) ^ ((2 : ℝ) / (2 : ℝ)) := by
  have hne : (ballOpen x₀ R : Set (Eucl 2)).Nonempty := by
    rw [coe_ballOpen]; exact ⟨x₀, Metric.mem_ball_self hR⟩
  have hb : IsBounded (ballOpen x₀ R : Set (Eucl 2)) := by
    rw [coe_ballOpen]; exact Metric.isBounded_ball
  have hK : IsCompactOperator (W1p.valueL (mu := volume) (Omega := ballOpen x₀ R) (p := 2)) := by
    rw [ballOpen_def]; exact isCompactOperator_valueL_ball (by omega) x₀ R
  exact (satisfiesPolyaNeumann_iff_paperEigenvalue (by omega) hne hb hK).mp
    (satisfiesPolyaNeumann_ballOpen_two x₀ R) n hn

end ArbitraryBalls

/-! ### 5. Congruent Open Tilings: Bracketing and Strict Pólya Inheritance -/

section CongruentOpenTilings

private lemma dirichletFreqCounting_bot {d : ℕ} (lam : ℝ) :
    dirichletFreqCounting (⊥ : Opens (Eucl d)) lam = 0 := by
  have h := (satisfiesPolyaDirichlet_iff_freqCounting (⊥ : Opens (Eucl d))).mp
    satisfiesPolyaDirichlet_bot |lam| (abs_nonneg lam)
  have hv0 : volume.real ((⊥ : Opens (Eucl d)) : Set (Eucl d)) = 0 := by simp [Measure.real]
  rw [dirichletFreqCounting_abs, hv0, mul_zero, zero_mul] at h
  exact Nat.eq_zero_of_le_zero (by exact_mod_cast h)

/-- **Dirichlet frequency-counting tiling superadditivity**: if $\Omega$ is bounded and tiled by
$\ell$ congruent copies of $\Omega'$ ($d \ge 1$), then
$\ell \mathcal{N}^{\mathrm{D}}_{\Omega'}(\lambda) \le \mathcal{N}^{\mathrm{D}}_\Omega(\lambda)$. -/
theorem mul_dirichletFreqCounting_le_of_isCongruentOpenTiling {d : ℕ} (hd : 1 ≤ d)
    {Ω' Ω : Opens (EuclideanSpace ℝ (Fin d))} {ℓ : ℕ}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (htil : IsCongruentOpenTiling Ω' Ω ℓ) (lam : ℝ) :
    (ℓ : ℝ) * (dirichletFreqCounting Ω' lam : ℝ) ≤ (dirichletFreqCounting Ω lam : ℝ) := by
  by_cases hne' : (Ω' : Set (Eucl d)).Nonempty
  · obtain ⟨_, g, hsub, hdisj, _⟩ := isCongruentOpenTiling_iff Ω' Ω ℓ |>.mp htil
    have hnat := sum_dirichletCountingLe_le_of_pairwiseDisjoint hd hb (fun i ↦ mapOpen (g i) Ω')
      hsub (fun i ↦ by rw [coe_mapOpen]; exact hne'.image _) hdisj (lam ^ 2)
    simp only [← dirichletFreqCounting_def, dirichletFreqCounting_mapOpen, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hnat
    exact_mod_cast hnat
  · have hbot : Ω' = ⊥ := Opens.ext (Set.not_nonempty_iff_eq_empty.mp hne')
    rw [hbot, dirichletFreqCounting_bot, Nat.cast_zero, mul_zero]; exact Nat.cast_nonneg _

/-- **Neumann frequency-counting tiling subadditivity**: if $\Omega$ is tiled by $\ell$ congruent
copies of $\Omega'$ ($d \ge 1$) and both $\Omega$ and $\Omega'$ have compact Sobolev embeddings
$W^{1, 2} \hookrightarrow L^2$, then
$\mathcal{N}^{\mathrm{N}}_\Omega(\lambda) \le \ell \mathcal{N}^{\mathrm{N}}_{\Omega'}(\lambda)$. -/
theorem neumannFreqCounting_le_mul_of_isCongruentOpenTiling {d : ℕ} (hd : 1 ≤ d)
    {Ω' Ω : Opens (EuclideanSpace ℝ (Fin d))} {ℓ : ℕ}
    (hK : IsCompactOperator (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)))
    (hK' : IsCompactOperator (W1p.valueL (mu := volume) (Omega := Ω') (p := 2)))
    (htil : IsCongruentOpenTiling Ω' Ω ℓ) (lam : ℝ) :
    (neumannFreqCounting Ω lam : ℝ) ≤ (ℓ : ℝ) * (neumannFreqCounting Ω' lam : ℝ) := by
  obtain ⟨hℓ, g, hsub, hdisj, hnull⟩ := isCongruentOpenTiling_iff Ω' Ω ℓ |>.mp htil
  by_cases hne' : (Ω' : Set (Eucl d)).Nonempty
  · have hne_i (i : Fin ℓ) : (mapOpen (g i) Ω' : Set (Eucl d)).Nonempty := by
      rw [coe_mapOpen]; exact hne'.image _
    have hnat := neumannCountingLe_le_sum_of_pairwiseDisjoint hd
      ((hne_i ⟨0, hℓ⟩).mono (SetLike.coe_subset_coe.mpr (hsub ⟨0, hℓ⟩))) hK
      (fun i ↦ mapOpen (g i) Ω') hsub hne_i
      (fun i ↦ isCompactOperator_valueL_mapOpen (g i) hK') hdisj hnull (lam ^ 2)
    simp only [← neumannFreqCounting_def, neumannFreqCounting_mapOpen, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hnat
    exact_mod_cast hnat
  · have hbot' : Ω' = ⊥ := Opens.ext (Set.not_nonempty_iff_eq_empty.mp hne')
    subst hbot'
    have hvol0 : volume (Ω : Set (Eucl d)) = 0 := by simpa [coe_mapOpen] using hnull
    have hbotΩ : Ω = ⊥ := Opens.ext <| by_contra fun hneΩ ↦
      (Ω.isOpen.measure_pos volume (Set.nonempty_iff_ne_empty.mpr hneΩ)).ne' hvol0
    rw [hbotΩ]
    exact (one_mul _).symm.trans_le
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hℓ) (Nat.cast_nonneg _))

/-- **Strict positive-frequency Dirichlet Pólya tiling inheritance**: if a bounded open set
$\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$) satisfies strict Dirichlet Pólya for all $\lambda > 0$
and $\Omega'$ tiles $\Omega$ via `IsCongruentOpenTiling Ω' Ω ℓ`, then $\Omega'$ also satisfies
strict Dirichlet Pólya for all $\lambda > 0$. -/
theorem strict_freqPolyaDirichlet_of_isCongruentOpenTiling {d : ℕ} (hd : 1 ≤ d)
    {Ω' Ω : Opens (EuclideanSpace ℝ (Fin d))} {ℓ : ℕ}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hstrict : ∀ lam : ℝ, 0 < lam →
      (dirichletFreqCounting Ω lam : ℝ) <
        weylConst d * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) * lam ^ d)
    (htil : IsCongruentOpenTiling Ω' Ω ℓ) :
    ∀ lam : ℝ, 0 < lam →
      (dirichletFreqCounting Ω' lam : ℝ) <
        weylConst d * volume.real (Ω' : Set (EuclideanSpace ℝ (Fin d))) * lam ^ d := by
  intro lam hlam
  have hs := hstrict lam hlam
  rw [htil.volume_real_eq hb.measure_lt_top.ne] at hs
  exact lt_of_mul_lt_mul_left
    ((mul_dirichletFreqCounting_le_of_isCongruentOpenTiling hd hb htil lam).trans_lt
      (hs.trans_eq (by ring)))
    (Nat.cast_nonneg ℓ)

/-- **Strict positive-frequency Neumann Pólya tiling inheritance**: if a bounded open set
$\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$) satisfies strict Neumann Pólya for all $\lambda > 0$
and $\Omega'$ tiles $\Omega$ via `IsCongruentOpenTiling Ω' Ω ℓ` with compact Sobolev embeddings on
$\Omega$ and $\Omega'$, then $\Omega'$ also satisfies strict Neumann Pólya for all $\lambda > 0$. -/
theorem strict_freqPolyaNeumann_of_isCongruentOpenTiling {d : ℕ} (hd : 1 ≤ d)
    {Ω' Ω : Opens (EuclideanSpace ℝ (Fin d))} {ℓ : ℕ}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hK : IsCompactOperator (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)))
    (hK' : IsCompactOperator (W1p.valueL (mu := volume) (Omega := Ω') (p := 2)))
    (hstrict : ∀ lam : ℝ, 0 < lam →
      weylConst d * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) * lam ^ d <
        (neumannFreqCounting Ω lam : ℝ))
    (htil : IsCongruentOpenTiling Ω' Ω ℓ) :
    ∀ lam : ℝ, 0 < lam →
      weylConst d * volume.real (Ω' : Set (EuclideanSpace ℝ (Fin d))) * lam ^ d <
        (neumannFreqCounting Ω' lam : ℝ) := by
  intro lam hlam
  have hs := hstrict lam hlam
  rw [htil.volume_real_eq hb.measure_lt_top.ne] at hs
  exact lt_of_mul_lt_mul_left
    (lt_of_lt_of_le ((le_of_eq (by ring)).trans_lt hs)
      (neumannFreqCounting_le_mul_of_isCongruentOpenTiling hd hK hK' htil lam))
    (Nat.cast_nonneg ℓ)

end CongruentOpenTilings

/-! ### 6. Spherical Cones over $\mathbb{S}^{d - 1}$ and Spherical Tilings -/

section SphericalCones

/-- Homeomorphism of the unit sphere $\mathbb{S}^{d - 1}$ induced by a linear isometric equivalence
of $\mathbb{R}^d$. -/
def sphereHomeomorph {d : ℕ}
    (e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 where
  toFun u := ⟨e u, mem_sphere_zero_iff_norm.mpr ((e.norm_map u).trans (norm_eq_of_mem_sphere u))⟩
  invFun u := ⟨e.symm u,
    mem_sphere_zero_iff_norm.mpr ((e.symm.norm_map u).trans (norm_eq_of_mem_sphere u))⟩
  left_inv u := Subtype.ext (e.symm_apply_apply u)
  right_inv u := Subtype.ext (e.apply_symm_apply u)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- Unfolding formula for `sphereHomeomorph`. -/
theorem sphereHomeomorph_def {d : ℕ}
    (e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    sphereHomeomorph e u =
      ⟨e u, mem_sphere_zero_iff_norm.mpr ((e.norm_map u).trans (norm_eq_of_mem_sphere u))⟩ := rfl

@[simp, grind =]
theorem coe_sphereHomeomorph_apply {d : ℕ}
    (e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (sphereHomeomorph e u : EuclideanSpace ℝ (Fin d)) = e u := rfl

@[simp, grind =]
theorem sphereHomeomorph_symm {d : ℕ}
    (e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    (sphereHomeomorph e).symm = sphereHomeomorph e.symm := rfl

@[simp, grind =]
theorem sphereHomeomorph_refl (d : ℕ) :
    sphereHomeomorph (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin d))) =
      Homeomorph.refl (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := rfl

@[simp, grind =]
theorem sphereHomeomorph_trans {d : ℕ}
    (e₁ e₂ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    sphereHomeomorph (e₁.trans e₂) = (sphereHomeomorph e₁).trans (sphereHomeomorph e₂) := rfl

/-- Image of an open subset of $\mathbb{S}^{d - 1}$ under a linear isometric equivalence of
$\mathbb{R}^d$. -/
def sphereMapOpen {d : ℕ}
    (e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (U : Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  ⟨sphereHomeomorph e '' (U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)),
    (sphereHomeomorph e).isOpenMap _ U.isOpen⟩

/-- Unfolding formula for `sphereMapOpen`. -/
theorem sphereMapOpen_def {d : ℕ}
    (e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (U : Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    sphereMapOpen e U =
      ⟨sphereHomeomorph e '' (U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)),
        (sphereHomeomorph e).isOpenMap _ U.isOpen⟩ := rfl

@[simp, grind =]
theorem coe_sphereMapOpen {d : ℕ}
    (e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (U : Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    (sphereMapOpen e U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) =
      sphereHomeomorph e '' (U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) := rfl

@[simp, grind =]
theorem mem_sphereMapOpen_iff {d : ℕ}
    {e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)}
    {U : Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} :
    u ∈ sphereMapOpen e U ↔ sphereHomeomorph e.symm u ∈ U := by
  change u ∈ sphereHomeomorph e '' (U : Set _) ↔ _
  refine ⟨by rintro ⟨v, hvU, rfl⟩; simpa [← sphereHomeomorph_symm] using hvU,
    fun hu ↦ ⟨sphereHomeomorph e.symm u, hu, ?_⟩⟩
  rw [← sphereHomeomorph_symm]; exact (sphereHomeomorph e).apply_symm_apply u

@[simp, grind =]
theorem sphereMapOpen_refl {d : ℕ}
    (U : Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    sphereMapOpen (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin d))) U = U := by
  ext u; simp

/-- Composition law `sphereMapOpen (e₁.trans e₂) U = sphereMapOpen e₂ (sphereMapOpen e₁ U)`. -/
theorem sphereMapOpen_trans {d : ℕ}
    (e₁ e₂ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (U : Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    sphereMapOpen (e₁.trans e₂) U = sphereMapOpen e₂ (sphereMapOpen e₁ U) :=
  SetLike.ext fun u ↦ by simp [LinearIsometryEquiv.symm_trans]

@[simp, grind =]
theorem sphereMapOpen_bot {d : ℕ}
    (e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    sphereMapOpen e (⊥ : Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) = ⊥ :=
  SetLike.ext fun u ↦ by simp

/-- Orthogonal invariance of the spherical surface measure `volume.toSphere` on `sphereMapOpen`. -/
theorem toSphere_sphereMapOpen {d : ℕ}
    (e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (U : Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
        (sphereMapOpen e U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
        (U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
  have hmap := e.symm.map_toSphere (volume : Measure (Eucl d))
  rw [e.symm.measurePreserving.map_eq] at hmap
  let φ : Sphere1 d → Sphere1 d := Subtype.map e.symm fun x hx ↦ by simpa using hx
  change Measure.map φ (volume : Measure (Eucl d)).toSphere =
    (volume : Measure (Eucl d)).toSphere at hmap
  have hφ_eq : φ = sphereHomeomorph e.symm := funext fun _ ↦ Subtype.ext rfl
  have hm : Measurable φ := hφ_eq ▸ (sphereHomeomorph e.symm).continuous.measurable
  have hpre : φ ⁻¹' (U : Set (Sphere1 d)) = (sphereMapOpen e U : Set (Sphere1 d)) := by
    ext u; rw [Set.mem_preimage, hφ_eq]; exact mem_sphereMapOpen_iff.symm
  calc (volume : Measure (Eucl d)).toSphere (sphereMapOpen e U : Set (Sphere1 d))
      = (volume : Measure (Eucl d)).toSphere (φ ⁻¹' (U : Set (Sphere1 d))) := by rw [hpre]
    _ = (Measure.map φ (volume : Measure (Eucl d)).toSphere) (U : Set (Sphere1 d)) :=
        (Measure.map_apply hm U.isOpen.measurableSet).symm
    _ = (volume : Measure (Eucl d)).toSphere (U : Set (Sphere1 d)) := by rw [hmap]

/-- **Congruent spherical tiling**: a spherical open set $U \subseteq \mathbb{S}^{d - 1}$ tiles
$\mathbb{S}^{d - 1}$ with multiplicity $\ell \ge 1$ if $\mathbb{S}^{d - 1}$ is covered up to
`volume.toSphere`-measure zero by $\ell$ pairwise-disjoint orthogonal images of $U$. -/
def IsSphericalCongruentTiling {d : ℕ}
    (U : Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) (ℓ : ℕ) : Prop :=
  1 ≤ ℓ ∧ ∃ g : Fin ℓ → (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)),
    (Pairwise fun i j ↦
      Disjoint (sphereMapOpen (g i) U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
        (sphereMapOpen (g j) U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))) ∧
    (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
      ((Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) \
        ⋃ i : Fin ℓ,
          (sphereMapOpen (g i) U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))) = 0

/-- Definitional unfolding of `IsSphericalCongruentTiling`. -/
theorem isSphericalCongruentTiling_def {d : ℕ}
    (U : Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) (ℓ : ℕ) :
    IsSphericalCongruentTiling U ℓ =
      (1 ≤ ℓ ∧ ∃ g : Fin ℓ → (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)),
        (Pairwise fun i j ↦
          Disjoint (sphereMapOpen (g i) U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
            (sphereMapOpen (g j) U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))) ∧
        (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
          ((Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) \
            ⋃ i : Fin ℓ,
              (sphereMapOpen (g i) U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))) =
          0) := rfl

@[simp, grind =]
theorem isSphericalCongruentTiling_iff {d : ℕ}
    (U : Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) (ℓ : ℕ) :
    IsSphericalCongruentTiling U ℓ ↔
      1 ≤ ℓ ∧ ∃ g : Fin ℓ → (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)),
        (Pairwise fun i j ↦
          Disjoint (sphereMapOpen (g i) U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
            (sphereMapOpen (g j) U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))) ∧
        (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
          ((Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) \
            ⋃ i : Fin ℓ,
              (sphereMapOpen (g i) U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))) =
          0 := Iff.rfl

/-- Orthogonal invariance of `IsSphericalCongruentTiling` under `sphereMapOpen`. -/
@[grind =]
theorem isSphericalCongruentTiling_sphereMapOpen {d : ℕ}
    (e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (U : Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) (ℓ : ℕ) :
    IsSphericalCongruentTiling (sphereMapOpen e U) ℓ ↔ IsSphericalCongruentTiling U ℓ := by
  have himp : ∀ {V : Opens (Sphere1 d)} (f : Eucl d ≃ₗᵢ[ℝ] Eucl d),
      IsSphericalCongruentTiling V ℓ → IsSphericalCongruentTiling (sphereMapOpen f V) ℓ := by
    rintro V f ⟨hℓ, g, hdisj, hnull⟩
    have hinv (W : Opens (Sphere1 d)) : sphereMapOpen f.symm (sphereMapOpen f W) = W := by
      rw [← sphereMapOpen_trans, f.self_trans_symm, sphereMapOpen_refl]
    exact ⟨hℓ, fun i ↦ f.symm.trans (g i),
      by simpa only [sphereMapOpen_trans, hinv] using hdisj,
      by simpa only [sphereMapOpen_trans, hinv] using hnull⟩
  refine ⟨fun h ↦ ?_, himp e⟩
  simpa only [← sphereMapOpen_trans, e.self_trans_symm, sphereMapOpen_refl] using himp e.symm h

/-- The full sphere `⊤` trivially tiles $\mathbb{S}^{d - 1}$ with multiplicity $1$. -/
theorem isSphericalCongruentTiling_top (d : ℕ) :
    IsSphericalCongruentTiling
      (⊤ : Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) 1 := by
  refine ⟨le_rfl, fun _ ↦ LinearIsometryEquiv.refl ℝ (Eucl d),
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij, ?_⟩
  have hunion : (⋃ _ : Fin 1, (sphereMapOpen (LinearIsometryEquiv.refl ℝ (Eucl d)) ⊤ :
      Set (Sphere1 d))) = Set.univ := by ext u; simp
  rw [hunion, Set.sdiff_self, measure_empty]

/-- Surface-area additivity of a congruent spherical tiling: `toSphere univ = ℓ * toSphere U`. -/
theorem IsSphericalCongruentTiling.toSphere_univ_eq {d : ℕ}
    {U : Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} {ℓ : ℕ}
    (htil : IsSphericalCongruentTiling U ℓ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ =
      (ℓ : ℝ≥0∞) *
        (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
          (U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
  obtain ⟨_, g, hdisj, hnull⟩ := htil
  let W : Set (Sphere1 d) := ⋃ i : Fin ℓ, (sphereMapOpen (g i) U : Set (Sphere1 d))
  have hvol_univ : (volume : Measure (Eucl d)).toSphere Set.univ =
      (volume : Measure (Eucl d)).toSphere W := by
    refine le_antisymm ?_ (measure_mono (Set.subset_univ W))
    calc (volume : Measure (Eucl d)).toSphere Set.univ
        ≤ (volume : Measure (Eucl d)).toSphere W +
            (volume : Measure (Eucl d)).toSphere (Set.univ \ W) := by
          conv_lhs => rw [(Set.union_sdiff_cancel (Set.subset_univ W)).symm]
          exact measure_union_le W _
      _ = (volume : Measure (Eucl d)).toSphere W := by rw [hnull, add_zero]
  rw [hvol_univ, show W = ⋃ i ∈ (Finset.univ : Finset (Fin ℓ)),
      (sphereMapOpen (g i) U : Set (Sphere1 d)) by simp [W],
    measure_biUnion_finset (fun i _ j _ hij ↦ hdisj hij)
      fun i _ ↦ (sphereMapOpen (g i) U).isOpen.measurableSet]
  simp only [toSphere_sphereMapOpen, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- Any spherical domain $U$ that tiles $\mathbb{S}^{d - 1}$ in dimension $d \ge 1$ is nonempty. -/
theorem IsSphericalCongruentTiling.nonempty {d : ℕ} (hd : 1 ≤ d)
    {U : Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} {ℓ : ℕ}
    (htil : IsSphericalCongruentTiling U ℓ) :
    (U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)).Nonempty := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  by_contra hemp
  have huniv0 := htil.toSphere_univ_eq
  rw [Set.not_nonempty_iff_eq_empty.mp hemp, measure_empty, mul_zero] at huniv0
  exact Measure.toSphere_ne_zero (volume : Measure (Eucl d))
    (Measure.measure_univ_eq_zero.mp huniv0)

private lemma sphericalConeSet_eq_smul {d : ℕ} (U : Opens (Sphere1 d)) :
    {x : Eucl d | ∃ hx : x ≠ 0, ‖x‖ < 1 ∧
        (⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩ : Sphere1 d) ∈ U} =
      Set.Ioo (0 : ℝ) 1 • ((↑) '' (U : Set (Sphere1 d)) : Set (Eucl d)) := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_smul, Set.mem_Ioo, Set.mem_image, SetLike.mem_coe]
  refine ⟨fun ⟨hx0, hx1, huU⟩ ↦ ⟨‖x‖, ⟨norm_pos_iff.mpr hx0, hx1⟩, ‖x‖⁻¹ • x,
    ⟨⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx0)⟩, huU, rfl⟩,
    smul_inv_smul₀ (norm_ne_zero_iff.mpr hx0) x⟩, ?_⟩
  rintro ⟨r, ⟨hr0, hr1⟩, _, ⟨u, huU, rfl⟩, rfl⟩
  have hnorm : ‖r • (u : Eucl d)‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr0.le, norm_eq_of_mem_sphere u, mul_one]
  have hx0 : r • (u : Eucl d) ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact hr0.ne')
  refine ⟨hx0, by rw [hnorm]; exact hr1, ?_⟩
  suffices (⟨‖r • (u : Eucl d)‖⁻¹ • (r • (u : Eucl d)),
      mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx0)⟩ : Sphere1 d) = u by rwa [this]
  ext; simp [hnorm, inv_smul_smul₀ hr0.ne']

/-- Open spherical cone in $\mathbb{R}^d$ over a spherical open set $U \subseteq \mathbb{S}^{d - 1}$
with vertex at the origin and unit radius:
$\{x \in \mathbb{R}^d : x \ne 0,\; \|x\| < 1,\; \|x\|^{-1} x \in U\}$. -/
def sphericalConeOpen {d : ℕ}
    (U : Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨{x : EuclideanSpace ℝ (Fin d) | ∃ hx : x ≠ 0, ‖x‖ < 1 ∧
      (⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩ :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∈ U}, by
    rw [sphericalConeSet_eq_smul]; exact isOpen_Ioo.smul_sphere one_ne_zero (by simp) U.isOpen⟩

/-- Unfolding formula for `sphericalConeOpen`. -/
theorem sphericalConeOpen_def {d : ℕ}
    (U : Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    (sphericalConeOpen U : Set (EuclideanSpace ℝ (Fin d))) =
      {x : EuclideanSpace ℝ (Fin d) | ∃ hx : x ≠ 0, ‖x‖ < 1 ∧
        (⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩ :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∈ U} := rfl

@[simp, grind =]
theorem mem_sphericalConeOpen_iff {d : ℕ}
    {U : Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ sphericalConeOpen U ↔
      ∃ hx : x ≠ 0, ‖x‖ < 1 ∧
        (⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩ :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∈ U := Iff.rfl

/-- Pointwise radial-ray representation of `(sphericalConeOpen U : Set _)`. -/
theorem coe_sphericalConeOpen_eq_smul {d : ℕ}
    (U : Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    (sphericalConeOpen U : Set (EuclideanSpace ℝ (Fin d))) =
      Set.Ioo (0 : ℝ) 1 •
        ((↑) '' (U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
          Set (EuclideanSpace ℝ (Fin d))) :=
  sphericalConeSet_eq_smul U

@[simp, grind =]
theorem sphericalConeOpen_bot (d : ℕ) :
    sphericalConeOpen (⊥ : Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) = ⊥ := by
  ext x; simp

/-- Nonemptiness equivalence for `sphericalConeOpen U`. -/
@[simp, grind =]
theorem sphericalConeOpen_nonempty_iff {d : ℕ}
    {U : Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} :
    (sphericalConeOpen U : Set (EuclideanSpace ℝ (Fin d))).Nonempty ↔
      (U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)).Nonempty := by
  rw [coe_sphericalConeOpen_eq_smul]
  refine ⟨fun ⟨_, ⟨_, _, _, ⟨u, huU, _⟩, _⟩⟩ ↦ ⟨u, huU⟩, fun ⟨u, huU⟩ ↦ ?_⟩
  exact ⟨(1 / 2 : ℝ) • (u : Eucl d), 1 / 2, by norm_num, u, ⟨u, huU, rfl⟩, rfl⟩

/-- Inclusion `sphericalConeOpen U ≤ unitBallOpen d`. -/
theorem sphericalConeOpen_le_unitBallOpen {d : ℕ}
    (U : Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    sphericalConeOpen U ≤ unitBallOpen d :=
  fun _ hx ↦ mem_unitBallOpen_iff.mpr (mem_sphericalConeOpen_iff.mp hx).choose_spec.1

/-- Boundedness of `sphericalConeOpen U` in $\mathbb{R}^d$. -/
theorem isBounded_sphericalConeOpen {d : ℕ}
    (U : Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    IsBounded (sphericalConeOpen U : Set (EuclideanSpace ℝ (Fin d))) :=
  Metric.isBounded_ball.subset (SetLike.coe_subset_coe.mpr (sphericalConeOpen_le_unitBallOpen U))

/-- Equivariance of `sphericalConeOpen` under linear isometric equivalences of $\mathbb{R}^d$. -/
@[simp, grind =]
theorem mapOpen_sphericalConeOpen {d : ℕ}
    (e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (U : Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    mapOpen e.toAffineIsometryEquiv (sphericalConeOpen U) =
      sphericalConeOpen (sphereMapOpen e U) := by
  refine Opens.ext ?_
  rw [coe_mapOpen, coe_sphericalConeOpen_eq_smul, coe_sphericalConeOpen_eq_smul, coe_sphereMapOpen]
  ext y
  simp only [Set.mem_image, Set.mem_smul, Set.mem_Ioo, SetLike.mem_coe,
    LinearIsometryEquiv.coe_toAffineIsometryEquiv]
  exact ⟨by rintro ⟨_, ⟨r, hr, _, ⟨u, huU, rfl⟩, rfl⟩, rfl⟩
            exact ⟨r, hr, e u, ⟨sphereHomeomorph e u, ⟨u, huU, rfl⟩, rfl⟩, (e.map_smul r u).symm⟩,
    by rintro ⟨r, hr, _, ⟨_, ⟨u, huU, rfl⟩, rfl⟩, rfl⟩
       exact ⟨r • (u : Eucl d), ⟨r, hr, u, ⟨u, huU, rfl⟩, rfl⟩, e.map_smul r u⟩⟩

/-- Polar volume formula `volume (sphericalConeOpen U) = volume.toSphere U / d` for $d \ge 1$. -/
theorem volume_sphericalConeOpen {d : ℕ} (hd : 1 ≤ d)
    (U : Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    volume (sphericalConeOpen U : Set (EuclideanSpace ℝ (Fin d))) =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
        (U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) / (d : ℝ≥0∞) := by
  rw [coe_sphericalConeOpen_eq_smul,
    (volume : Measure (Eucl d)).toSphere_apply' U.isOpen.measurableSet,
    finrank_euclideanSpace_fin, mul_comm,
    ENNReal.mul_div_cancel_right (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top d)]

/-- Real volume formula `volume.real (sphericalConeOpen U) = volume.toSphere.real U / d` for
$d \ge 1$. -/
theorem volume_real_sphericalConeOpen {d : ℕ} (hd : 1 ≤ d)
    (U : Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    volume.real (sphericalConeOpen U : Set (EuclideanSpace ℝ (Fin d))) =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real
        (U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) / (d : ℝ) := by
  rw [Measure.real, Measure.real, volume_sphericalConeOpen hd U, ENNReal.toReal_div,
    ENNReal.toReal_natCast]

/-- Every congruent spherical tiling `IsSphericalCongruentTiling U ℓ` ($d \ge 1$) induces a
congruent Euclidean open tiling `IsCongruentOpenTiling (sphericalConeOpen U) (unitBallOpen d) ℓ`. -/
theorem IsSphericalCongruentTiling.isCongruentOpenTiling_sphericalConeOpen {d : ℕ} (hd : 1 ≤ d)
    {U : Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} {ℓ : ℕ}
    (htil : IsSphericalCongruentTiling U ℓ) :
    IsCongruentOpenTiling (sphericalConeOpen U) (unitBallOpen d) ℓ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨hℓ, g, hdisj, hnull⟩ := htil
  refine isCongruentOpenTiling_iff _ _ _ |>.mpr ⟨hℓ, fun i ↦ (g i).toAffineIsometryEquiv,
    fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · dsimp only; rw [mapOpen_sphericalConeOpen]; exact sphericalConeOpen_le_unitBallOpen _
  · dsimp only; rw [mapOpen_sphericalConeOpen, mapOpen_sphericalConeOpen, Set.disjoint_left]
    intro x hxi hxj
    exact Set.disjoint_left.mp (hdisj hij)
      (mem_sphericalConeOpen_iff.mp hxi).choose_spec.2
      (mem_sphericalConeOpen_iff.mp hxj).choose_spec.2
  · simp_rw [mapOpen_sphericalConeOpen]
    let S : Set (Sphere1 d) := Set.univ \ ⋃ i : Fin ℓ, (sphereMapOpen (g i) U : Set (Sphere1 d))
    have hS_meas : MeasurableSet S :=
      MeasurableSet.univ.diff
        (MeasurableSet.iUnion fun i ↦ (sphereMapOpen (g i) U).isOpen.measurableSet)
    have hconeS_null : volume (Set.Ioo (0 : ℝ) 1 • ((↑) '' S : Set (Eucl d))) = 0 := by
      have hsph := (volume : Measure (Eucl d)).toSphere_apply' hS_meas
      rw [hnull, finrank_euclideanSpace_fin, eq_comm, mul_eq_zero] at hsph
      exact hsph.resolve_left (Nat.cast_ne_zero.mpr (by omega))
    have hsub : (unitBallOpen d : Set (Eucl d)) \
          (⋃ i : Fin ℓ, (sphericalConeOpen (sphereMapOpen (g i) U) : Set (Eucl d))) ⊆
        ({0} : Set (Eucl d)) ∪ Set.Ioo (0 : ℝ) 1 • ((↑) '' S : Set (Eucl d)) := by
      rintro x ⟨hxB, hxnot⟩
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · refine Or.inr ⟨‖x‖, ⟨norm_pos_iff.mpr hx0, mem_unitBallOpen_iff.mp hxB⟩, ‖x‖⁻¹ • x,
          ⟨⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx0)⟩,
            ⟨trivial, fun hu ↦ hxnot ?_⟩, rfl⟩,
          smul_inv_smul₀ (norm_ne_zero_iff.mpr hx0) x⟩
        obtain ⟨i, hui⟩ := Set.mem_iUnion.mp hu
        exact Set.mem_iUnion.mpr
          ⟨i, mem_sphericalConeOpen_iff.mpr ⟨hx0, mem_unitBallOpen_iff.mp hxB, hui⟩⟩
    exact measure_mono_null hsub (measure_union_null (measure_singleton 0) hconeS_null)

/-- **Dirichlet Pólya conjecture on tiling spherical cones**: if $U \subseteq \mathbb{S}^{d - 1}$
tiles $\mathbb{S}^{d - 1}$ ($d \ge 2$), then `sphericalConeOpen U` satisfies Pólya's conjecture for
the Dirichlet Laplacian. -/
theorem satisfiesPolyaDirichlet_sphericalConeOpen {d : ℕ} (hd : 2 ≤ d)
    {U : Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} {ℓ : ℕ}
    (htil : IsSphericalCongruentTiling U ℓ) :
    SatisfiesPolyaDirichlet (sphericalConeOpen U) :=
  SatisfiesPolyaDirichlet.of_isCongruentOpenTiling (by omega)
    (by rw [coe_unitBallOpen]; exact Metric.isBounded_ball)
    (satisfiesPolyaDirichlet_unitBallOpen hd)
    (htil.isCongruentOpenTiling_sphericalConeOpen (by omega))

/-- **Strict positive-frequency Dirichlet Pólya inequality on tiling spherical cones**: if
$U \subseteq \mathbb{S}^{d - 1}$ tiles $\mathbb{S}^{d - 1}$ ($d \ge 2$), then
$\mathcal{N}^{\mathrm{D}}_{\mathrm{cone}(U)}(\lambda) < C_d |\mathrm{cone}(U)|_d \lambda^d$ for all
$\lambda > 0$. -/
theorem dirichletFreqCounting_sphericalConeOpen_lt {d : ℕ} (hd : 2 ≤ d)
    {U : Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} {ℓ : ℕ}
    (htil : IsSphericalCongruentTiling U ℓ) {lam : ℝ} (hlam : 0 < lam) :
    (dirichletFreqCounting (sphericalConeOpen U) lam : ℝ) <
      weylConst d *
        volume.real (sphericalConeOpen U : Set (EuclideanSpace ℝ (Fin d))) * lam ^ d := by
  refine strict_freqPolyaDirichlet_of_isCongruentOpenTiling (by omega)
    (by rw [coe_unitBallOpen]; exact Metric.isBounded_ball) (fun mu hmu ↦ ?_)
    (htil.isCongruentOpenTiling_sphericalConeOpen (by omega)) lam hlam
  rw [← unitBallWeylTerm_eq_weylConst_mul_volume (by omega) mu]
  exact dirichletFreqCounting_unitBallOpen_lt_unitBallWeylTerm hd hmu

/-- Variational Dirichlet eigenvalue lower bound on any tiling spherical cone in $\mathbb{R}^d$
($d \ge 2$, $n \ge 1$). -/
theorem weylEigenvalueBound_le_dirichletVariationalEigenvalue_sphericalConeOpen {d : ℕ}
    (hd : 2 ≤ d) {U : Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} {ℓ : ℕ}
    (htil : IsSphericalCongruentTiling U ℓ) {n : ℕ} (hn : 1 ≤ n) :
    (weylConst d * volume.real (sphericalConeOpen U : Set (EuclideanSpace ℝ (Fin d)))) ^
        (-(2 : ℝ) / (d : ℝ)) * (n : ℝ) ^ ((2 : ℝ) / (d : ℝ)) ≤
      dirichletVariationalEigenvalue (sphericalConeOpen U) n :=
  (satisfiesPolyaDirichlet_iff_paperEigenvalue (by omega)
    (sphericalConeOpen_nonempty_iff.mpr (htil.nonempty (by omega)))
    (isBounded_sphericalConeOpen U)).mp
    (satisfiesPolyaDirichlet_sphericalConeOpen hd htil) n hn

end SphericalCones

/-! ### 7. Hemisphere and Empty-Base Spherical Cone Witnesses -/

section SphericalWitnesses

/-- Open upper hemisphere $\{u \in \mathbb{S}^{d - 1} : u_0 > 0\}$ in $\mathbb{S}^{d - 1}$ (empty
when $d = 0$). -/
def upperHemisphereOpen (d : ℕ) :
    Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  ⟨{u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
      ∃ hd : 1 ≤ d, 0 < (u : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩}, by
    by_cases hd : 1 ≤ d
    · have heq : {u : Sphere1 d | ∃ hd' : 1 ≤ d, 0 < (u : Eucl d) ⟨0, hd'⟩} =
          {u : Sphere1 d | 0 < (u : Eucl d) ⟨0, hd⟩} :=
        Set.ext fun _ ↦ ⟨fun ⟨_, hu⟩ ↦ hu, fun hu ↦ ⟨hd, hu⟩⟩
      rw [heq]
      exact isOpen_lt continuous_const
        ((EuclideanSpace.proj (⟨0, hd⟩ : Fin d)).continuous.comp continuous_subtype_val)
    · have heq : {u : Sphere1 d | ∃ hd' : 1 ≤ d, 0 < (u : Eucl d) ⟨0, hd'⟩} = ∅ :=
        Set.ext fun _ ↦ ⟨fun ⟨h, _⟩ ↦ absurd h hd, False.elim⟩
      rw [heq]; exact isOpen_empty⟩

/-- Unfolding formula for `upperHemisphereOpen`. -/
theorem upperHemisphereOpen_def (d : ℕ) :
    (upperHemisphereOpen d : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) =
      {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        ∃ hd : 1 ≤ d, 0 < (u : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩} := rfl

@[simp, grind =]
theorem upperHemisphereOpen_zero : upperHemisphereOpen 0 = ⊥ :=
  SetLike.ext fun u ↦ by change (∃ hd : 1 ≤ 0, 0 < (u : Eucl 0) ⟨0, hd⟩) ↔ False; simp

/-- Coordinate membership characterization of `upperHemisphereOpen d` for $d \ge 1$. -/
theorem mem_upperHemisphereOpen_iff_of_one_le {d : ℕ} (hd : 1 ≤ d)
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} :
    u ∈ upperHemisphereOpen d ↔ 0 < (u : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩ :=
  ⟨fun ⟨_, hu⟩ ↦ hu, fun hu ↦ ⟨hd, hu⟩⟩

@[simp, grind =]
theorem mem_upperHemisphereOpen_succ_iff {d : ℕ}
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1} :
    u ∈ upperHemisphereOpen (d + 1) ↔ 0 < (u : EuclideanSpace ℝ (Fin (d + 1))) 0 :=
  mem_upperHemisphereOpen_iff_of_one_le (Nat.le_add_left 1 d)

private def reflectFirstCoordLinearMap {d : ℕ} (hd : 1 ≤ d) : Eucl d →ₗ[ℝ] Eucl d :=
  let v : Eucl d := EuclideanSpace.single (⟨0, hd⟩ : Fin d) 1
  LinearMap.id - (2 : ℝ) • (innerSL ℝ v).toLinearMap.smulRight v

private lemma reflectFirstCoordLinearMap_apply {d : ℕ} (hd : 1 ≤ d) (x : Eucl d) :
    reflectFirstCoordLinearMap hd x =
      x - (2 * ⟪EuclideanSpace.single (⟨0, hd⟩ : Fin d) 1, x⟫_ℝ) •
        EuclideanSpace.single (⟨0, hd⟩ : Fin d) 1 := by
  simp [reflectFirstCoordLinearMap, mul_smul]

private lemma reflectFirstCoordLinearMap_involutive {d : ℕ} (hd : 1 ≤ d) :
    Function.Involutive (reflectFirstCoordLinearMap hd) := by
  intro x
  let v : Eucl d := EuclideanSpace.single (⟨0, hd⟩ : Fin d) 1
  have hv : ⟪v, v⟫_ℝ = 1 := by dsimp only [v]; rw [EuclideanSpace.inner_single_left]; simp
  rw [reflectFirstCoordLinearMap_apply, reflectFirstCoordLinearMap_apply]
  change (x - (2 * ⟪v, x⟫_ℝ) • v) - (2 * ⟪v, x - (2 * ⟪v, x⟫_ℝ) • v⟫_ℝ) • v = x
  rw [inner_sub_right, real_inner_smul_right, hv]; module

private lemma norm_reflectFirstCoordLinearMap {d : ℕ} (hd : 1 ≤ d) (x : Eucl d) :
    ‖reflectFirstCoordLinearMap hd x‖ = ‖x‖ := by
  let v : Eucl d := EuclideanSpace.single (⟨0, hd⟩ : Fin d) 1
  have hv : ⟪v, v⟫_ℝ = 1 := by dsimp only [v]; rw [EuclideanSpace.inner_single_left]; simp
  refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, reflectFirstCoordLinearMap_apply]
  change ⟪x - (2 * ⟪v, x⟫_ℝ) • v, x - (2 * ⟪v, x⟫_ℝ) • v⟫_ℝ = ⟪x, x⟫_ℝ
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm x v, hv]
  ring

private def reflectFirstCoordLIE {d : ℕ} (hd : 1 ≤ d) : Eucl d ≃ₗᵢ[ℝ] Eucl d :=
  { LinearEquiv.ofInvolutive (reflectFirstCoordLinearMap hd)
      (reflectFirstCoordLinearMap_involutive hd) with
    norm_map' := norm_reflectFirstCoordLinearMap hd }

private lemma reflectFirstCoordLIE_symm {d : ℕ} (hd : 1 ≤ d) :
    (reflectFirstCoordLIE hd).symm = reflectFirstCoordLIE hd := by ext x i; rfl

private lemma reflectFirstCoordLIE_coord_zero {d : ℕ} (hd : 1 ≤ d) (x : Eucl d) :
    reflectFirstCoordLIE hd x ⟨0, hd⟩ = -x ⟨0, hd⟩ := by
  change reflectFirstCoordLinearMap hd x ⟨0, hd⟩ = -x ⟨0, hd⟩
  rw [reflectFirstCoordLinearMap_apply, EuclideanSpace.inner_single_left]; simp; ring

/-- Positive `[Nontrivial]` witness: `upperHemisphereOpen d` tiles $\mathbb{S}^{d - 1}$ with
multiplicity $2$ in every dimension $d \ge 1$. -/
theorem isSphericalCongruentTiling_upperHemisphereOpen {d : ℕ} (hd : 1 ≤ d) :
    IsSphericalCongruentTiling (upperHemisphereOpen d) 2 := by
  let g : Fin 2 → (Eucl d ≃ₗᵢ[ℝ] Eucl d) :=
    ![LinearIsometryEquiv.refl ℝ (Eucl d), reflectFirstCoordLIE hd]
  refine ⟨by omega, g, fun i j hij ↦ ?_, ?_⟩
  · dsimp only; rw [Set.disjoint_left]; intro u hui huj
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · exact absurd rfl hij
    · simp only [SetLike.mem_coe, g, Matrix.cons_val_zero, Matrix.cons_val_one, sphereMapOpen_refl,
        mem_sphereMapOpen_iff, reflectFirstCoordLIE_symm] at hui huj
      have hpos := (mem_upperHemisphereOpen_iff_of_one_le hd).mp hui
      have hneg := (mem_upperHemisphereOpen_iff_of_one_le hd).mp huj
      rw [coe_sphereHomeomorph_apply, reflectFirstCoordLIE_coord_zero] at hneg; linarith
    · simp only [SetLike.mem_coe, g, Matrix.cons_val_zero, Matrix.cons_val_one, sphereMapOpen_refl,
        mem_sphereMapOpen_iff, reflectFirstCoordLIE_symm] at hui huj
      have hneg := (mem_upperHemisphereOpen_iff_of_one_le hd).mp hui
      have hpos := (mem_upperHemisphereOpen_iff_of_one_le hd).mp huj
      rw [coe_sphereHomeomorph_apply, reflectFirstCoordLIE_coord_zero] at hneg; linarith
    · exact absurd rfl hij
  · let EqSet : Set (Sphere1 d) := {u : Sphere1 d | (u : Eucl d) ⟨0, hd⟩ = 0}
    have hEq_meas : MeasurableSet EqSet :=
      (isClosed_eq ((EuclideanSpace.proj (⟨0, hd⟩ : Fin d)).continuous.comp continuous_subtype_val)
        continuous_const).measurableSet
    have hsub : (Set.univ : Set (Sphere1 d)) \
        (⋃ i : Fin 2, (sphereMapOpen (g i) (upperHemisphereOpen d) : Set (Sphere1 d))) ⊆ EqSet := by
      rintro u ⟨_, hunot⟩
      have h0 : u ∉ sphereMapOpen (g 0) (upperHemisphereOpen d) :=
        fun h ↦ hunot (Set.mem_iUnion.mpr ⟨0, h⟩)
      have h1 : u ∉ sphereMapOpen (g 1) (upperHemisphereOpen d) :=
        fun h ↦ hunot (Set.mem_iUnion.mpr ⟨1, h⟩)
      simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, sphereMapOpen_refl,
        mem_sphereMapOpen_iff, reflectFirstCoordLIE_symm, mem_upperHemisphereOpen_iff_of_one_le hd,
        coe_sphereHomeomorph_apply, reflectFirstCoordLIE_coord_zero, not_lt] at h0 h1
      change (u : Eucl d) ⟨0, hd⟩ = 0; linarith
    let K : Submodule ℝ (Eucl d) :=
      LinearMap.ker (EuclideanSpace.proj (⟨0, hd⟩ : Fin d)).toLinearMap
    have hK_ne_top : K ≠ ⊤ := fun htop ↦ by
      have hmem : EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) ∈ K := htop ▸ Submodule.mem_top
      have hzero : (EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)) ⟨0, hd⟩ = 0 :=
        LinearMap.mem_ker.mp hmem
      simp at hzero
    have hcone_sub : Set.Ioo (0 : ℝ) 1 • ((↑) '' EqSet : Set (Eucl d)) ⊆ (K : Set (Eucl d)) := by
      rintro _ ⟨r, _, _, ⟨u, huEq, rfl⟩, rfl⟩; exact K.smul_mem r (LinearMap.mem_ker.mpr huEq)
    have hEq_null : (volume : Measure (Eucl d)).toSphere EqSet = 0 := by
      rw [(volume : Measure (Eucl d)).toSphere_apply' hEq_meas,
        measure_mono_null hcone_sub (Measure.addHaar_submodule volume K hK_ne_top), mul_zero]
    exact measure_mono_null hsub hEq_null

/-- Positive `[Nontrivial]` witness: the open upper half-ball
`sphericalConeOpen (upperHemisphereOpen d)` satisfies Pólya's conjecture for the Dirichlet Laplacian
in every dimension $d \ge 2$. -/
theorem satisfiesPolyaDirichlet_upperHemisphereCone {d : ℕ} (hd : 2 ≤ d) :
    SatisfiesPolyaDirichlet (sphericalConeOpen (upperHemisphereOpen d)) :=
  satisfiesPolyaDirichlet_sphericalConeOpen hd
    (isSphericalCongruentTiling_upperHemisphereOpen (by omega))

/-- Strict positive-frequency Dirichlet Pólya bound on the open upper half-ball ($d \ge 2$,
$\lambda > 0$). -/
theorem dirichletFreqCounting_upperHemisphereCone_lt {d : ℕ} (hd : 2 ≤ d) {lam : ℝ}
    (hlam : 0 < lam) :
    (dirichletFreqCounting (sphericalConeOpen (upperHemisphereOpen d)) lam : ℝ) <
      weylConst d *
        volume.real
          (sphericalConeOpen (upperHemisphereOpen d) : Set (EuclideanSpace ℝ (Fin d))) *
        lam ^ d :=
  dirichletFreqCounting_sphericalConeOpen_lt hd
    (isSphericalCongruentTiling_upperHemisphereOpen (by omega)) hlam

/-- Negative `[Nontrivial]` witness: the empty spherical open set `⊥` does not tile
$\mathbb{S}^{d - 1}$ in any dimension $d \ge 1$. -/
theorem not_isSphericalCongruentTiling_bot {d : ℕ} (hd : 1 ≤ d) (ℓ : ℕ) :
    ¬ IsSphericalCongruentTiling
      (⊥ : Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) ℓ :=
  fun htil ↦ Set.not_nonempty_empty (htil.nonempty hd)

/-- Nonempty negative `[Nontrivial]` witness: `upperHemisphereOpen d` ($d \ge 1$) does not tile
$\mathbb{S}^{d - 1}$ with multiplicity $1$. -/
theorem not_isSphericalCongruentTiling_upperHemisphereOpen_one {d : ℕ} (hd : 1 ≤ d) :
    ¬ IsSphericalCongruentTiling (upperHemisphereOpen d) 1 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  intro htil1
  have h1 := htil1.toSphere_univ_eq
  have h2 := (isSphericalCongruentTiling_upperHemisphereOpen hd).toSphere_univ_eq
  rw [Nat.cast_one, one_mul] at h1
  rw [← h1, Nat.cast_ofNat] at h2
  have huniv_ne : (volume : Measure (Eucl d)).toSphere Set.univ ≠ 0 :=
    fun h0 ↦ Measure.toSphere_ne_zero (volume : Measure (Eucl d))
      (Measure.measure_univ_eq_zero.mp h0)
  have huniv_lt : (volume : Measure (Eucl d)).toSphere Set.univ < ⊤ := measure_lt_top _ _
  have htwo : (1 : ℝ≥0∞) = 2 :=
    (ENNReal.mul_left_inj huniv_ne huniv_lt.ne).mp (by rwa [one_mul])
  norm_num at htwo

end SphericalWitnesses

end Papers.arxiv_2203_07696

end
