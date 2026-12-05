module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Praise Adeyemo, Balazs Szendroi, "Refined
   Ehrhart series and bigraded rings", arXiv:2206.15029, https://arxiv.org/abs/2206.15029.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2206_15029.RefinedEhrhart

import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Hypercube Classical Ehrhart Series and Quadratic Coordinate Ring Presentation

Classical Ehrhart polynomials and generating series, and the quadratic binomial presentation of the
toric coordinate ring $R_{C_d}$ of the unit hypercube $C_d = [0, 1]^d$ (together with explicit
$d = 2$ and $d = 3$ specializations) for Adeyemo and Szendrői, *Refined Ehrhart series and
bigraded rings* (`arXiv:2206.15029v1`), formalized under standard Lean axioms.

## Main declarations

- Classical Ehrhart theory and geometry of $C_d$:
  - `Papers.arxiv_2206_15029.cubeEhrhartPoly`,
    `Papers.arxiv_2206_15029.eval_cubeEhrhartPoly`,
    `Papers.arxiv_2206_15029.natDegree_cubeEhrhartPoly`,
    `Papers.arxiv_2206_15029.affineDim_unitHypercube`,
    `Papers.arxiv_2206_15029.interior_unitHypercube_inter_intCast_eq_empty`: Ehrhart polynomial
    $(1 + X)^d$, full affine dimension $d$, and absence of interior lattice points for $d \ge 1$.
  - `Papers.arxiv_2206_15029.one_sub_X_pow_mul_sum_one_add_pow`,
    `Papers.arxiv_2206_15029.one_sub_X_pow_mul_ehrhartSeries_unitHypercube`,
    `Papers.arxiv_2206_15029.ehrhartSeries_unitHypercube_eq_mul_inv`,
    `Papers.arxiv_2206_15029.coe_ehrhartSeries_unitHypercube_div`,
    `Papers.arxiv_2206_15029.hasEhrhartRationalSeries_unitHypercube`,
    `Papers.arxiv_2206_15029.hStarPoly_unitHypercube`: Eulerian generating series identity,
    rationality of `ehrhartSeries (unitHypercube d)`, and $h^*_{C_d} = A_d$.
- Quadratic binomial coordinate ring presentation for $C_d$:
  - `Papers.arxiv_2206_15029.cubeQuadricIdeal`,
    `Papers.arxiv_2206_15029.ker_polytopeEvalHom_unitHypercube`,
    `Papers.arxiv_2206_15029.unitHypercubeQuotientAlgEquiv`: quadratic binomial presentation
    $R_{C_d} \cong S_{C_d} / I_{C_d}$ over any commutative ring $k$.
  - `Papers.arxiv_2206_15029.cubeTransposedIdeal`,
    `Papers.arxiv_2206_15029.cubeTransposedIdeal_ne_ker_polytopeEvalHom`,
    `Papers.arxiv_2206_15029.cubeTransposedIdeal_two_rat_ne_ker`: counterexample to the
    transposed relation $v + w' = w + v'$ for $d \ge 1$.
  - `Papers.arxiv_2206_15029.unitSquareQuotientAlgEquiv`,
    `Papers.arxiv_2206_15029.ehrhartSeries_unitSquare_eq`,
    `Papers.arxiv_2206_15029.coe_ehrhartSeries_unitSquare_div`,
    `Papers.arxiv_2206_15029.ehrhartSeries_unitCube_eq`,
    `Papers.arxiv_2206_15029.coe_ehrhartSeries_unitCube_div`: $d = 2$ and $d = 3$ algebra and
    Ehrhart–Hilbert series specializations.

## Source correspondence

- `main.tex` (`arXiv:2206.15029v1`):
  - §1.1, Example 1.3 (`\label{ex_cube}`, `\label{eq_cu}`, lines 137–152):
    `cubeEhrhartPoly`, `eval_cubeEhrhartPoly`, `natDegree_cubeEhrhartPoly`,
    `one_sub_X_pow_mul_sum_one_add_pow`, `one_sub_X_pow_mul_ehrhartSeries_unitHypercube`,
    `ehrhartSeries_unitHypercube_eq_mul_inv`, `coe_ehrhartSeries_unitHypercube_div`,
    `hasEhrhartRationalSeries_unitHypercube`, `hStarPoly_unitHypercube`.
  - §1.2, Example 1.5 (`\label{ex_toric_cube}`, `\label{ringC3}`, lines 189–216):
    `affineDim_unitHypercube`, `interior_unitHypercube_inter_intCast_eq_empty`,
    `cubeQuadricIdeal`, `ker_polytopeEvalHom_unitHypercube`, `unitHypercubeQuotientAlgEquiv`,
    `unitSquareQuotientAlgEquiv`, `ehrhartSeries_unitSquare_eq`, `coe_ehrhartSeries_unitSquare_div`,
    `ehrhartSeries_unitCube_eq`, `coe_ehrhartSeries_unitCube_div`.

## Formalization notes

- In `main.tex` (`arXiv:2206.15029v1`, §1.2, Example 1.5, line 192),
  the quadratic binomial kernel ideal $I_{C_d} \lhd S_{C_d}$ is printed as
  $$
    I_{C_d} = \langle x_{\bv, 1} x_{\bv', 1} - x_{\bw, 1} x_{\bw', 1} :
      \bv + \bw' = \bw + \bv' \rangle,
  $$
  transposing $\bv'$ and $\bw'$ in the vector-sum condition relative to the kernel condition
  $x_{\bv, 1} x_{\bv', 1} = x_{\bv + \bv', 2}$ ($\bv + \bv' = \bw + \bw'$). Under the printed
  relation $\bv + \bw' = \bw + \bv'$, taking $\bv = \bv' = \mathbf{e}_1$ and
  $\bw = \bw' = \mathbf{0}$ yields
  $x_{\mathbf{e}_1, 1}^2 - x_{\mathbf{0}, 1}^2 \in I^{\mathrm{trans}}_{C_d}$, whereas its image in
  $R_{C_d}$ is $x_{2 \mathbf{e}_1, 2} - x_{\mathbf{0}, 2} \ne 0$. This discrepancy for every
  $d \ge 1$ over any nontrivial commutative ring $k$ (and specifically over $\mathbb{Q}$ at $d = 2$)
  is verified in `cubeTransposedIdeal_ne_ker_polytopeEvalHom` and
  `cubeTransposedIdeal_two_rat_ne_ker`, while the corrected ideal `cubeQuadricIdeal` (with
  $\bv + \bv' = \bw + \bw'$) equals $\ker(S_{C_d} \to R_{C_d})$ for all $d \in \mathbb{N}$
  (`ker_polytopeEvalHom_unitHypercube`).
-/

@[expose] public section

open scoped Pointwise Polynomial PowerSeries LaurentPolynomial LaurentSeries

namespace Papers.arxiv_2206_15029

/-! ### 1. Hypercube $C_d$: Classical Ehrhart and Geometry -/

section HypercubeClassical

/-- The classical Ehrhart polynomial $(1 + X)^d \in \mathbb{Q}[X]$ of the unit $d$-hypercube
$C_d = [0, 1]^d$. -/
noncomputable def cubeEhrhartPoly (d : ℕ) : Polynomial ℚ :=
  (1 + Polynomial.X) ^ d

/-- Definitional unfolding of `cubeEhrhartPoly`. -/
theorem cubeEhrhartPoly_def (d : ℕ) : cubeEhrhartPoly d = (1 + Polynomial.X) ^ d := rfl

/-- Evaluating `cubeEhrhartPoly d` at any natural dilation $r$ gives the Ehrhart count
$(r + 1)^d$ of `unitHypercube d`. -/
@[simp, grind =]
theorem eval_cubeEhrhartPoly (d r : ℕ) :
    (cubeEhrhartPoly d).eval (r : ℚ) = (LatticePolytope.ehrCount (unitHypercube d) r : ℚ) := by
  rw [cubeEhrhartPoly_def, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_X, ehrCount_unitHypercube]
  push_cast
  ring

/-- `cubeEhrhartPoly d` has natural degree $d$. -/
@[simp, grind =]
theorem natDegree_cubeEhrhartPoly (d : ℕ) : (cubeEhrhartPoly d).natDegree = d := by
  have h1X : (1 + Polynomial.X : Polynomial ℚ) = Polynomial.X + Polynomial.C 1 := by
    rw [add_comm, Polynomial.C_1]
  rw [cubeEhrhartPoly_def, h1X, Polynomial.natDegree_pow_X_add_C]

/-- The unit $d$-hypercube is full-dimensional: $\dim_{\mathrm{aff}}(C_d) = d$. -/
@[simp, grind =]
theorem affineDim_unitHypercube (d : ℕ) : LatticePolytope.affineDim (unitHypercube d) = d := by
  have hne : (interior (unitHypercube d)).Nonempty := by
    refine ⟨fun _ ↦ (1 / 2 : ℝ), ?_⟩
    rw [unitHypercube_eq_Icc, mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨1 / 4, by norm_num, fun y hy ↦ ⟨fun j ↦ ?_, fun j ↦ ?_⟩⟩
    · have hdist : |y j - 1 / 2| < 1 / 4 := by
        have h1 : |y j - 1 / 2| ≤ ‖y - fun _ ↦ (1 / 2 : ℝ)‖ := by
          rw [← Real.norm_eq_abs]
          exact norm_le_pi_norm (y - fun _ ↦ (1 / 2 : ℝ)) j
        have h2 : ‖y - fun _ ↦ (1 / 2 : ℝ)‖ < 1 / 4 := by
          simpa only [Metric.mem_ball, dist_eq_norm] using hy
        exact h1.trans_lt h2
      change (0 : ℝ) ≤ y j
      linarith [(abs_lt.mp hdist).1]
    · have hdist : |y j - 1 / 2| < 1 / 4 := by
        have h1 : |y j - 1 / 2| ≤ ‖y - fun _ ↦ (1 / 2 : ℝ)‖ := by
          rw [← Real.norm_eq_abs]
          exact norm_le_pi_norm (y - fun _ ↦ (1 / 2 : ℝ)) j
        have h2 : ‖y - fun _ ↦ (1 / 2 : ℝ)‖ < 1 / 4 := by
          simpa only [Metric.mem_ball, dist_eq_norm] using hy
        exact h1.trans_lt h2
      change y j ≤ (1 : ℝ)
      linarith [(abs_lt.mp hdist).2]
  rw [LatticePolytope.affineDim_eq_card_of_nonempty_interior hne, Fintype.card_fin]

/-- For $d \ge 1$, the open interior of `unitHypercube d` contains no integer lattice points. -/
theorem interior_unitHypercube_inter_intCast_eq_empty {d : ℕ} (hd : 1 ≤ d) :
    interior (unitHypercube d) ∩ Set.range LatticePolytope.intCast = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨hx_int, z, rfl⟩
  have hz_mem : LatticePolytope.intCast z ∈ unitHypercube d := interior_subset hx_int
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx_int
  rcases hx_int with ⟨ε, hε, hball⟩
  let j₀ : Fin d := ⟨0, hd⟩
  have hball_norm : ‖(Pi.single j₀ (ε / 2) : Fin d → ℝ)‖ ≤ ε / 2 := by
    rw [pi_norm_le_iff_of_nonneg (half_pos hε).le]
    intro j
    by_cases hj : j = j₀
    · subst hj; simp only [Pi.single_eq_same, Real.norm_eq_abs, abs_of_pos (half_pos hε)]; rfl
    · simp only [Pi.single_eq_of_ne hj, norm_zero]; exact (half_pos hε).le
  have hpos_ball : LatticePolytope.intCast z + Pi.single j₀ (ε / 2) ∈
      Metric.ball (LatticePolytope.intCast z) ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    linarith
  have hneg_ball : LatticePolytope.intCast z - Pi.single j₀ (ε / 2) ∈
      Metric.ball (LatticePolytope.intCast z) ε := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
    linarith
  have hz_pos : LatticePolytope.intCast z + Pi.single j₀ (ε / 2) ∈ unitHypercube d :=
    hball hpos_ball
  have hz_neg : LatticePolytope.intCast z - Pi.single j₀ (ε / 2) ∈ unitHypercube d :=
    hball hneg_ball
  have h01 : 0 ≤ z j₀ ∧ z j₀ ≤ 1 := by
    have hmem := mem_unitHypercube.mp hz_mem j₀
    rw [LatticePolytope.intCast_apply] at hmem
    exact ⟨Int.cast_nonneg_iff.mp hmem.1, Int.cast_le.mp (by simpa using hmem.2)⟩
  have hhi := (mem_unitHypercube.mp hz_pos j₀).2
  have hlo := (mem_unitHypercube.mp hz_neg j₀).1
  simp only [Pi.add_apply, Pi.sub_apply, LatticePolytope.intCast_apply,
    Pi.single_eq_same] at hhi hlo
  have hcases : z j₀ = 0 ∨ z j₀ = 1 := by omega
  rcases hcases with h0 | h1
  · rw [h0, Int.cast_zero, zero_sub] at hlo; linarith
  · rw [h1, Int.cast_one] at hhi; linarith

/-- Shifted Euler generating series identity in $\mathbb{Z}\llbracket X \rrbracket$ for all
$d \in \mathbb{N}$:
$$
  (1 - X)^{d + 1} \sum_{r = 0}^\infty (1 + r)^d X^r = A_d(X).
$$ -/
theorem one_sub_X_pow_mul_sum_one_add_pow (d : ℕ) :
    (1 - PowerSeries.X) ^ (d + 1) * PowerSeries.mk (fun r : ℕ ↦ ((1 + r : ℕ) : ℤ) ^ d) =
      (eulerianPoly d : PowerSeries ℤ) := by
  cases d with
  | zero =>
    have hmk : (PowerSeries.mk fun r : ℕ ↦ ((1 + r : ℕ) : ℤ) ^ 0) = PowerSeries.mk 1 := by
      ext r; simp
    rw [zero_add, pow_one, hmk, eulerianPoly_zero, Polynomial.coe_one, mul_comm]
    exact PowerSeries.mk_one_mul_one_sub_eq_one ℤ
  | succ d =>
    have hd : 1 ≤ d + 1 := Nat.succ_pos d
    have hshift :
        PowerSeries.X * PowerSeries.mk (fun r : ℕ ↦ ((1 + r : ℕ) : ℤ) ^ (d + 1)) =
          PowerSeries.mk (fun r : ℕ ↦ (r : ℤ) ^ (d + 1)) := by
      ext r
      cases r with
      | zero => simp
      | succ r =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
        simp [Nat.add_comm]
    have hmul :
        PowerSeries.X *
            ((1 - PowerSeries.X) ^ ((d + 1) + 1) *
              PowerSeries.mk (fun r : ℕ ↦ ((1 + r : ℕ) : ℤ) ^ (d + 1))) =
          PowerSeries.X * (eulerianPoly (d + 1) : PowerSeries ℤ) := by
      calc
        PowerSeries.X *
            ((1 - PowerSeries.X) ^ ((d + 1) + 1) *
              PowerSeries.mk (fun r : ℕ ↦ ((1 + r : ℕ) : ℤ) ^ (d + 1)))
          = (1 - PowerSeries.X) ^ ((d + 1) + 1) *
              (PowerSeries.X * PowerSeries.mk (fun r : ℕ ↦ ((1 + r : ℕ) : ℤ) ^ (d + 1))) := by
              ring
        _ = (1 - PowerSeries.X) ^ ((d + 1) + 1) *
              PowerSeries.mk (fun r : ℕ ↦ (r : ℤ) ^ (d + 1)) := by rw [hshift]
        _ = PowerSeries.X * (Polynomial.hirzebruchEulerianPoly ℤ (d + 1) : PowerSeries ℤ) :=
              PowerSeries.one_sub_X_pow_mul_sum_pow ℤ hd
        _ = PowerSeries.X * (eulerianPoly (d + 1) : PowerSeries ℤ) := by
              rw [eulerianPoly_eq_hirzebruchEulerianPoly hd]
    ext r
    have hr := congrArg (PowerSeries.coeff (r + 1)) hmul
    simpa only [PowerSeries.coeff_succ_X_mul] using hr

/-- Denominator-cleared classical Ehrhart series identity for `unitHypercube d`:
$$
  (1 - X)^{d + 1} E_{C_d}(X) = A_d(X)
$$
in $\mathbb{R}\llbracket X \rrbracket$. -/
theorem one_sub_X_pow_mul_ehrhartSeries_unitHypercube (d : ℕ) :
    (1 - PowerSeries.X) ^ (d + 1) * LatticePolytope.ehrhartSeries (unitHypercube d) =
      ((eulerianPoly d).map (Int.castRingHom ℝ) : PowerSeries ℝ) := by
  have hehr : LatticePolytope.ehrhartSeries (unitHypercube d) =
      (PowerSeries.mk fun r : ℕ ↦ ((1 + r : ℕ) : ℤ) ^ d).map (Int.castRingHom ℝ) := by
    ext r
    rw [LatticePolytope.coeff_ehrhartSeries, PowerSeries.coeff_map, PowerSeries.coeff_mk,
      ehrCount_unitHypercube, Nat.add_comm]
    simp
  have hmap := congrArg (PowerSeries.map (Int.castRingHom ℝ))
    (one_sub_X_pow_mul_sum_one_add_pow d)
  simp only [map_mul, map_pow, map_sub, map_one, PowerSeries.map_X] at hmap
  rw [hehr]
  refine hmap.trans ?_
  ext k
  simp

/-- Inverse-factor Ehrhart series identity for `unitHypercube d` in
$\mathbb{R}\llbracket X \rrbracket$:
$E_{C_d}(X) = A_d(X) ((1 - X)^{d + 1})^{-1}$. -/
theorem ehrhartSeries_unitHypercube_eq_mul_inv (d : ℕ) :
    LatticePolytope.ehrhartSeries (unitHypercube d) =
      ((eulerianPoly d).map (Int.castRingHom ℝ) : PowerSeries ℝ) *
        ((1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1))⁻¹ := by
  have hconst : PowerSeries.constantCoeff ((1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1)) ≠ 0 := by
    simp
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hconst, mul_comm]
  exact one_sub_X_pow_mul_ehrhartSeries_unitHypercube d

/-- Rational Ehrhart series identity for `unitHypercube d` in
$\mathbb{R}\llparenthesis X \rrparenthesis$:
$$
  E_{C_d}(X) = \frac{A_d(X)}{(1 - X)^{d + 1}}.
$$ -/
theorem coe_ehrhartSeries_unitHypercube_div (d : ℕ) :
    (LatticePolytope.ehrhartSeries (unitHypercube d) : LaurentSeries ℝ) =
      (((eulerianPoly d).map (Int.castRingHom ℝ) : PowerSeries ℝ) : LaurentSeries ℝ) /
        (((1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) : PowerSeries ℝ) : LaurentSeries ℝ) := by
  have hden0 : ((1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1)) ≠ 0 := fun h ↦ by
    have hc := congrArg PowerSeries.constantCoeff h
    simp at hc
  have hdl0 :
      (((1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) : PowerSeries ℝ) :
          LaurentSeries ℝ) ≠ 0 :=
    fun h ↦ hden0 (HahnSeries.ofPowerSeries_injective (h.trans PowerSeries.coe_zero.symm))
  rw [eq_div_iff hdl0, mul_comm, ← PowerSeries.coe_mul,
    one_sub_X_pow_mul_ehrhartSeries_unitHypercube d]

private lemma natDegree_map_eulerianPoly_le (d : ℕ) :
    ((eulerianPoly d).map (Int.castRingHom ℝ)).natDegree ≤ d := by
  refine (Polynomial.natDegree_map_le (p := eulerianPoly d) (f := Int.castRingHom ℝ)).trans ?_
  cases d with
  | zero => simp
  | succ d =>
    rw [eulerianPoly_eq_hirzebruchEulerianPoly (Nat.succ_pos d),
      Polynomial.natDegree_hirzebruchEulerianPoly ℤ (Nat.succ_pos d), Nat.succ_sub_one]
    exact Nat.le_succ d

/-- The unit $d$-hypercube satisfies `LatticePolytope.HasEhrhartRationalSeries`. -/
theorem hasEhrhartRationalSeries_unitHypercube (d : ℕ) :
    LatticePolytope.HasEhrhartRationalSeries (unitHypercube d) :=
  LatticePolytope.hasEhrhartRationalSeries_of_one_sub_X_pow_mul_ehrhartSeries
    (affineDim_unitHypercube d) (natDegree_map_eulerianPoly_le d)
    (one_sub_X_pow_mul_ehrhartSeries_unitHypercube d)

/-- The intrinsic $h^*$-polynomial of `unitHypercube d` equals the Eulerian polynomial
$A_d \in \mathbb{R}[X]$. -/
@[simp, grind =]
theorem hStarPoly_unitHypercube (d : ℕ) :
    LatticePolytope.hStarPoly (unitHypercube d) = (eulerianPoly d).map (Int.castRingHom ℝ) :=
  LatticePolytope.hStarPoly_eq_of_one_sub_X_pow_mul_ehrhartSeries
    (affineDim_unitHypercube d) (natDegree_map_eulerianPoly_le d)
    (one_sub_X_pow_mul_ehrhartSeries_unitHypercube d)

end HypercubeClassical

/-! ### 2. Quadratic Binomial Coordinate Ring Presentation for $C_d$ -/

section HypercubeCoordinateRing

/-- Degree-$1$ lattice points of `unitHypercube d` correspond canonically to binary vectors
`Fin d → Bool` (or subsets of `{0, ..., d - 1}`). -/
def latticeSetUnitHypercubeOneEquiv (d : ℕ) :
    LatticePolytope.latticeSet (unitHypercube d) 1 ≃ (Fin d → Fin 2) :=
  latticeSetUnitHypercubeEquiv d 1

/-- Two degree-$1$ lattice points of `unitHypercube d` sum to the same vector in $\mathbb{Z}^d$
iff their pairs of quadratic variables generate a binomial relation in `cubeQuadricIdeal`. -/
noncomputable def cubeQuadricIdeal (k : Type*) [CommRing k] (d : ℕ) :
    Ideal (FreePolytopeAlgebra k (unitHypercube d)) :=
  Ideal.span
    {f | ∃ v v' w w' : LatticePolytope.latticeSet (unitHypercube d) 1,
      v.1 + v'.1 = w.1 + w'.1 ∧
        f = MvPolynomial.X v * MvPolynomial.X v' - MvPolynomial.X w * MvPolynomial.X w'}

/-- Definitional unfolding of `cubeQuadricIdeal`. -/
theorem cubeQuadricIdeal_def (k : Type*) [CommRing k] (d : ℕ) :
    cubeQuadricIdeal k d =
      Ideal.span
        {f | ∃ v v' w w' : LatticePolytope.latticeSet (unitHypercube d) 1,
          v.1 + v'.1 = w.1 + w'.1 ∧
            f = MvPolynomial.X v * MvPolynomial.X v' - MvPolynomial.X w * MvPolynomial.X w'} :=
  rfl

/-- Helper: given any vector $z \in \{0, \dots, r\}^d$, canonical decomposition into $r$ vectors
$w_0, \dots, w_{r - 1} \in \{0, 1\}^d$ defined coordinatewise by
$w_i(j) = 1$ iff $i < z(j)$ (so $w_0 \ge w_1 \ge \dots \ge w_{r - 1}$ in each coordinate). -/
private def cubeSliceTuple {d : ℕ} (r : ℕ) (z : Fin d → ℤ) :
    Fin r → Fin d → ℤ :=
  fun i j ↦ if (i : ℤ) < z j then 1 else 0

private lemma cubeSliceTuple_mem_one {d r : ℕ} {z : Fin d → ℤ}
    (_hz : z ∈ LatticePolytope.latticeSet (unitHypercube d) r) (i : Fin r) :
    cubeSliceTuple r z i ∈ LatticePolytope.latticeSet (unitHypercube d) 1 := by
  rw [latticeSet_unitHypercube_one]
  intro j; dsimp [cubeSliceTuple]; split_ifs <;> simp

private lemma card_filter_fin_lt {r n : ℕ} (hle : n ≤ r) :
    (Finset.univ.filter fun i : Fin r ↦ i.1 < n).card = n := by
  have heq : Finset.univ.filter (fun i : Fin r ↦ i.1 < n) =
      (Finset.range n).attach.map
        ⟨fun x ↦ ⟨x.1, (Finset.mem_range.mp x.2).trans_le hle⟩,
          fun a b hab ↦ Subtype.ext (Fin.mk.inj hab)⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
      Subtype.exists, Finset.mem_range]
    exact ⟨fun hi ↦ ⟨i.1, hi, Fin.ext rfl⟩, fun ⟨m, hm, hmi⟩ ↦ hmi ▸ hm⟩
  rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]

private lemma sum_cubeSliceTuple {d r : ℕ} {z : Fin d → ℤ}
    (hz : z ∈ LatticePolytope.latticeSet (unitHypercube d) r) :
    (∑ i : Fin r, cubeSliceTuple r z i) = z := by
  rw [mem_latticeSet_unitHypercube] at hz
  funext j
  rw [Finset.sum_apply]
  have hmem := hz j
  have hcast : ((z j).toNat : ℤ) = z j := Int.toNat_of_nonneg hmem.1
  have hle : (z j).toNat ≤ r := by omega
  calc
    (∑ i : Fin r, if (i : ℤ) < z j then (1 : ℤ) else 0)
      = ∑ i : Fin r, if i.1 < (z j).toNat then (1 : ℤ) else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> omega
    _ = ((Finset.univ.filter fun i : Fin r ↦ i.1 < (z j).toNat).card : ℤ) := by
          rw [Finset.sum_boole]
    _ = ((z j).toNat : ℤ) := by rw [card_filter_fin_lt hle]
    _ = z j := hcast

/-- Normal-form monomial in $S_{C_d}$ representing $(r, z) \in \mathbb{N} \times (\{0,\dots,r\}^d)$.
-/
private noncomputable def cubeNormalMonomial (k : Type*) [CommRing k] {d : ℕ} (r : ℕ)
    (z : LatticePolytope.latticeSet (unitHypercube d) r) :
    FreePolytopeAlgebra k (unitHypercube d) :=
  ∏ i : Fin r, MvPolynomial.X ⟨cubeSliceTuple r z.1 i, cubeSliceTuple_mem_one z.2 i⟩

private lemma polytopeEvalHom_cubeNormalMonomial (k : Type*) [CommRing k] {d : ℕ} (r : ℕ)
    (z : LatticePolytope.latticeSet (unitHypercube d) r) :
    polytopeEvalHom k (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d)
        (cubeNormalMonomial k r z) =
      coneMonomial k (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d)
        r z.1 z.2 := by
  rw [cubeNormalMonomial, map_prod]
  simp_rw [polytopeEvalHom_X]
  rw [coneMonomial_prod_fin k (unitHypercube d) (unitHypercube_nonempty d)
    (convex_unitHypercube d) (fun _ ↦ 1) (cubeSliceTuple r z.1)
    (fun i ↦ cubeSliceTuple_mem_one z.2 i)]
  congr 1
  · simp
  · exact sum_cubeSliceTuple z.2

/-- Key discrete-convexity swapping lemma: any tuple $w : \mathrm{Fin}\, r \to \{0, 1\}^d$
satisfies $\prod_i x_{w_i, 1} \equiv \prod_i x_{\mathrm{slice}_i(\sum w), 1} \pmod{I_{C_d}}$.
At each step with $i < j$ and $w_i(c_0) < w_j(c_0)$, replacing $(w_i, w_j)$ by coordinatewise
$(\max(w_i, w_j), \min(w_i, w_j))$ preserves $w_i + w_j$ and strictly decreases the inversion
potential $\sum_{i, c} i \cdot w_i(c)$. -/
private def tuplePotential {d r : ℕ} (w : Fin r → Fin d → ℤ) : ℕ :=
  ∑ i : Fin r, ∑ c : Fin d, (i : ℕ) * (w i c).toNat

private lemma cube_sum_mem {d r : ℕ}
    (u : Fin r → LatticePolytope.latticeSet (unitHypercube d) 1) :
    (∑ i : Fin r, (u i).1) ∈ LatticePolytope.latticeSet (unitHypercube d) r := by
  simpa using latticeSet_sum_mem (unitHypercube_nonempty d) (convex_unitHypercube d) Finset.univ
    (fun _ ↦ 1) (fun i ↦ (u i).1) fun i _ ↦ (u i).2

private lemma cube_tuple_eq_slice {d r : ℕ}
    (u : Fin r → LatticePolytope.latticeSet (unitHypercube d) 1)
    (hanti : ∀ c : Fin d, Antitone (fun i : Fin r ↦ (u i).1 c)) (i : Fin r) :
    u i = ⟨cubeSliceTuple r (∑ t : Fin r, (u t).1) i,
      cubeSliceTuple_mem_one (cube_sum_mem u) i⟩ := by
  apply Subtype.ext
  funext c
  dsimp [cubeSliceTuple]
  have hu_mem : ∀ t : Fin r, (u t).1 c = 0 ∨ (u t).1 c = 1 := fun t ↦ by
    have h := (mem_latticeSet_unitHypercube.mp (u t).2) c
    omega
  have hsum_c : (∑ t : Fin r, (u t).1 c) =
      ((Finset.univ.filter fun t : Fin r ↦ (u t).1 c = 1).card : ℤ) := by
    have hterm : ∀ t : Fin r, (u t).1 c = if (u t).1 c = 1 then 1 else 0 := fun t ↦ by
      rcases hu_mem t with h0 | h1
      · simp [h0]
      · simp [h1]
    calc
      (∑ t : Fin r, (u t).1 c) = ∑ t : Fin r, if (u t).1 c = 1 then (1 : ℤ) else 0 :=
          Finset.sum_congr rfl fun t _ ↦ hterm t
      _ = ((Finset.univ.filter fun t : Fin r ↦ (u t).1 c = 1).card : ℤ) := by
          rw [Finset.sum_boole]
  have hlt_iff : (i : ℤ) < (∑ t : Fin r, (u t).1) c ↔ (u i).1 c = 1 := by
    rw [Finset.sum_apply, hsum_c]
    rcases hu_mem i with hi0 | hi1
    · have hsub : Finset.univ.filter (fun t : Fin r ↦ (u t).1 c = 1) ⊆
          Finset.univ.filter (fun t : Fin r ↦ t.1 < i.1) := fun t ht ↦ by
        rw [Finset.mem_filter] at ht ⊢
        refine ⟨Finset.mem_univ t, ?_⟩
        by_contra hge
        have hle : i ≤ t := Fin.le_def.mpr (not_lt.mp hge)
        have htc : (u t).1 c ≤ (u i).1 c := hanti c hle
        have h1 : (u t).1 c = 1 := ht.2
        omega
      have hcard : (Finset.univ.filter (fun t : Fin r ↦ (u t).1 c = 1)).card ≤ i.1 :=
        (Finset.card_le_card hsub).trans (card_filter_fin_lt i.isLt.le).le
      omega
    · have hsub : (Finset.range (i.1 + 1)).attach.map
          ⟨fun x ↦ ⟨x.1, Nat.lt_of_lt_of_le (Finset.mem_range.mp x.2) i.isLt⟩,
            fun a b hab ↦ Subtype.ext (Fin.mk.inj hab)⟩ ⊆
          Finset.univ.filter (fun t : Fin r ↦ (u t).1 c = 1) := by
        intro t ht
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ t, ?_⟩
        simp only [Finset.mem_map, Finset.mem_attach, Subtype.exists, Finset.mem_range,
          true_and] at ht
        rcases ht with ⟨m, hm, rfl⟩
        have hle : (⟨m, Nat.lt_of_lt_of_le hm i.isLt⟩ : Fin r) ≤ i :=
          Fin.le_def.mpr (Nat.le_of_lt_succ hm)
        have hge : (u i).1 c ≤ (u ⟨m, Nat.lt_of_lt_of_le hm i.isLt⟩).1 c := hanti c hle
        rcases hu_mem ⟨m, Nat.lt_of_lt_of_le hm i.isLt⟩ with h0 | h1
        · omega
        · exact h1
      have hcard : i.1 + 1 ≤ (Finset.univ.filter (fun t : Fin r ↦ (u t).1 c = 1)).card := by
        have h := Finset.card_le_card hsub
        rwa [Finset.card_map, Finset.card_attach, Finset.card_range] at h
      omega
  split_ifs with hlt
  · exact hlt_iff.mp hlt
  · rcases hu_mem i with hi0 | hi1
    · exact hi0
    · exact absurd (hlt_iff.mpr hi1) hlt

private lemma cube_swap_step (k : Type*) [CommRing k] {d r : ℕ}
    (u : Fin r → LatticePolytope.latticeSet (unitHypercube d) 1)
    {i j : Fin r} {c₀ : Fin d} (hij : i < j) (hlt : (u i).1 c₀ < (u j).1 c₀) :
    ∃ u' : Fin r → LatticePolytope.latticeSet (unitHypercube d) 1,
      (∑ t : Fin r, (u' t).1) = ∑ t : Fin r, (u t).1 ∧
      tuplePotential (fun t ↦ (u' t).1) < tuplePotential (fun t ↦ (u t).1) ∧
      Ideal.Quotient.mk (cubeQuadricIdeal k d) (∏ t : Fin r, MvPolynomial.X (u t)) =
        Ideal.Quotient.mk (cubeQuadricIdeal k d) (∏ t : Fin r, MvPolynomial.X (u' t)) := by
  let vmax : Fin d → ℤ := fun c ↦ max ((u i).1 c) ((u j).1 c)
  let vmin : Fin d → ℤ := fun c ↦ min ((u i).1 c) ((u j).1 c)
  have hui_mem : ∀ c : Fin d, (u i).1 c = 0 ∨ (u i).1 c = 1 := fun c ↦ by
    have h := (mem_latticeSet_unitHypercube.mp (u i).2) c; omega
  have huj_mem : ∀ c : Fin d, (u j).1 c = 0 ∨ (u j).1 c = 1 := fun c ↦ by
    have h := (mem_latticeSet_unitHypercube.mp (u j).2) c; omega
  have hvmax : vmax ∈ LatticePolytope.latticeSet (unitHypercube d) 1 := by
    rw [latticeSet_unitHypercube_one]
    intro c
    rcases hui_mem c with hi0 | hi1 <;> rcases huj_mem c with hj0 | hj1
    · left; simp [vmax, hi0, hj0]
    · right; simp [vmax, hi0, hj1]
    · right; simp [vmax, hi1, hj0]
    · right; simp [vmax, hi1, hj1]
  have hvmin : vmin ∈ LatticePolytope.latticeSet (unitHypercube d) 1 := by
    rw [latticeSet_unitHypercube_one]
    intro c
    rcases hui_mem c with hi0 | hi1 <;> rcases huj_mem c with hj0 | hj1
    · left; simp [vmin, hi0, hj0]
    · left; simp [vmin, hi0, hj1]
    · left; simp [vmin, hi1, hj0]
    · right; simp [vmin, hi1, hj1]
  let u' : Fin r → LatticePolytope.latticeSet (unitHypercube d) 1 :=
    fun t ↦ if t = i then ⟨vmax, hvmax⟩ else if t = j then ⟨vmin, hvmin⟩ else u t
  have hij_ne : i ≠ j := hij.ne
  have hpair_sum : (u i).1 + (u j).1 = vmax + vmin := funext fun c ↦ by
    simp [vmax, vmin, max_add_min]
  refine ⟨u', ?_, ?_, ?_⟩
  · funext c
    simp only [Finset.sum_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij_ne.symm, Finset.mem_univ j⟩)]
    conv_rhs =>
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij_ne.symm, Finset.mem_univ j⟩)]
    have herase : (∑ t ∈ (Finset.univ.erase i).erase j, (u' t).1 c) =
        ∑ t ∈ (Finset.univ.erase i).erase j, (u t).1 c :=
      Finset.sum_congr rfl fun t ht ↦ by
        have htj : t ≠ j := (Finset.mem_erase.mp ht).1
        have hti : t ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
        simp [u', hti, htj]
    have hu'i : (u' i).1 c = vmax c := by simp [u']
    have hu'j : (u' j).1 c = vmin c := by simp [u', hij_ne.symm]
    rw [herase, hu'i, hu'j]
    have hadd := congrFun hpair_sum c
    simp only [Pi.add_apply] at hadd
    linarith
  · have hterm_le : ∀ c : Fin d,
        ((i : ℕ) * (vmax c).toNat + (j : ℕ) * (vmin c).toNat) ≤
          ((i : ℕ) * ((u i).1 c).toNat + (j : ℕ) * ((u j).1 c).toNat) := fun c ↦ by
      have hij_nat : (i : ℕ) < (j : ℕ) := hij
      rcases hui_mem c with hi0 | hi1 <;> rcases huj_mem c with hj0 | hj1
      · simp [vmax, vmin, hi0, hj0]
      · simp only [vmax, vmin, hi0, hj1, zero_le_one, max_eq_right, min_eq_left,
          Int.toNat_one, mul_one, Int.toNat_zero, mul_zero, add_zero, zero_add]
        exact hij_nat.le
      · simp [vmax, vmin, hi1, hj0]
      · simp [vmax, vmin, hi1, hj1]
    have hterm_lt : ((i : ℕ) * (vmax c₀).toNat + (j : ℕ) * (vmin c₀).toNat) <
        ((i : ℕ) * ((u i).1 c₀).toNat + (j : ℕ) * ((u j).1 c₀).toNat) := by
      have hij_nat : (i : ℕ) < (j : ℕ) := hij
      rcases hui_mem c₀ with hi0 | hi1 <;> rcases huj_mem c₀ with hj0 | hj1
      · simp [hi0, hj0] at hlt
      · simp only [vmax, vmin, hi0, hj1, zero_le_one, max_eq_right, min_eq_left,
          Int.toNat_one, mul_one, Int.toNat_zero, mul_zero, add_zero, zero_add]
        exact hij_nat
      · simp [hi1, hj0] at hlt
      · simp [hi1, hj1] at hlt
    have hsum_lt :
        ∑ c : Fin d, ((i : ℕ) * (vmax c).toNat + (j : ℕ) * (vmin c).toNat) <
          ∑ c : Fin d, ((i : ℕ) * ((u i).1 c).toNat + (j : ℕ) * ((u j).1 c).toNat) :=
      Finset.sum_lt_sum (fun c _ ↦ hterm_le c) ⟨c₀, Finset.mem_univ c₀, hterm_lt⟩
    have hsplit : ∀ v : Fin r → Fin d → ℤ,
        tuplePotential v =
          (∑ c : Fin d, ((i : ℕ) * (v i c).toNat + (j : ℕ) * (v j c).toNat)) +
            ∑ t ∈ (Finset.univ.erase i).erase j, ∑ c : Fin d, (t : ℕ) * (v t c).toNat :=
      fun v ↦ by
        rw [tuplePotential, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij_ne.symm, Finset.mem_univ j⟩),
          ← add_assoc, Finset.sum_add_distrib]
    have hrest :
        (∑ t ∈ (Finset.univ.erase i).erase j, ∑ c : Fin d, (t : ℕ) * ((u' t).1 c).toNat) =
          ∑ t ∈ (Finset.univ.erase i).erase j, ∑ c : Fin d, (t : ℕ) * ((u t).1 c).toNat :=
      Finset.sum_congr rfl fun t ht ↦ Finset.sum_congr rfl fun c _ ↦ by
        have htj : t ≠ j := (Finset.mem_erase.mp ht).1
        have hti : t ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
        simp [u', hti, htj]
    rw [hsplit (fun t ↦ (u' t).1), hsplit (fun t ↦ (u t).1)]
    have hu'i : ∀ c, (u' i).1 c = vmax c := fun c ↦ by simp [u']
    have hu'j : ∀ c, (u' j).1 c = vmin c := fun c ↦ by simp [u', hij_ne.symm]
    simp_rw [hu'i, hu'j]
    rw [hrest]
    exact Nat.add_lt_add_right hsum_lt _
  · have hpair_mem :
        MvPolynomial.X (u i) * MvPolynomial.X (u j) -
            MvPolynomial.X ⟨vmax, hvmax⟩ * MvPolynomial.X ⟨vmin, hvmin⟩ ∈
          cubeQuadricIdeal k d :=
      Ideal.subset_span ⟨u i, u j, ⟨vmax, hvmax⟩, ⟨vmin, hvmin⟩, hpair_sum, rfl⟩
    have hpair_mk :
        Ideal.Quotient.mk (cubeQuadricIdeal k d)
            (MvPolynomial.X (u i) * MvPolynomial.X (u j)) =
          Ideal.Quotient.mk (cubeQuadricIdeal k d)
            (MvPolynomial.X ⟨vmax, hvmax⟩ * MvPolynomial.X ⟨vmin, hvmin⟩) :=
      Ideal.Quotient.eq.mpr hpair_mem
    have hsplit_prod : ∀ v : Fin r → LatticePolytope.latticeSet (unitHypercube d) 1,
        (∏ t : Fin r, (MvPolynomial.X (v t) : FreePolytopeAlgebra k (unitHypercube d))) =
          (MvPolynomial.X (v i) * MvPolynomial.X (v j)) *
            ∏ t ∈ (Finset.univ.erase i).erase j, MvPolynomial.X (v t) := fun v ↦ by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij_ne.symm, Finset.mem_univ j⟩),
        ← mul_assoc]
    have hrest_prod :
        (∏ t ∈ (Finset.univ.erase i).erase j, (MvPolynomial.X (u' t) :
            FreePolytopeAlgebra k (unitHypercube d))) =
          ∏ t ∈ (Finset.univ.erase i).erase j, MvPolynomial.X (u t) :=
      Finset.prod_congr rfl fun t ht ↦ by
        have htj : t ≠ j := (Finset.mem_erase.mp ht).1
        have hti : t ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
        simp [u', hti, htj]
    rw [hsplit_prod u, hsplit_prod u', map_mul, hrest_prod, hpair_mk]
    have hu'i : u' i = ⟨vmax, hvmax⟩ := by simp [u']
    have hu'j : u' j = ⟨vmin, hvmin⟩ := by simp [u', hij_ne.symm]
    rw [hu'i, hu'j, ← map_mul]

private lemma monomial_prod_mkSubmodule_eq_normal (k : Type*) [CommRing k] {d : ℕ} (r : ℕ)
    (w : Fin r → LatticePolytope.latticeSet (unitHypercube d) 1) :
    Ideal.Quotient.mk (cubeQuadricIdeal k d) (∏ i : Fin r, MvPolynomial.X (w i)) =
      Ideal.Quotient.mk (cubeQuadricIdeal k d)
        (cubeNormalMonomial k r ⟨∑ i : Fin r, (w i).1, cube_sum_mem w⟩) := by
  suffices hmain : ∀ m (u : Fin r → LatticePolytope.latticeSet (unitHypercube d) 1),
      tuplePotential (fun i ↦ (u i).1) ≤ m →
      Ideal.Quotient.mk (cubeQuadricIdeal k d) (∏ i : Fin r, MvPolynomial.X (u i)) =
        Ideal.Quotient.mk (cubeQuadricIdeal k d)
          (cubeNormalMonomial k r ⟨∑ i : Fin r, (u i).1, cube_sum_mem u⟩) from
    hmain (tuplePotential fun i ↦ (w i).1) w le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro u hm
    by_cases hinv : ∃ (i j : Fin r) (c : Fin d), i < j ∧ (u i).1 c < (u j).1 c
    · rcases hinv with ⟨i, j, c₀, hij, hlt⟩
      obtain ⟨u', hsum_eq, hpot_lt, hquot_eq⟩ := cube_swap_step k u hij hlt
      have hih := ih (tuplePotential fun t ↦ (u' t).1) (hpot_lt.trans_le hm) u' le_rfl
      have hcongr_sum :
          (⟨∑ t : Fin r, (u t).1, cube_sum_mem u⟩ :
            LatticePolytope.latticeSet (unitHypercube d) r) =
          ⟨∑ t : Fin r, (u' t).1, cube_sum_mem u'⟩ :=
        Subtype.ext hsum_eq.symm
      rw [hquot_eq, hih, hcongr_sum]
    · push Not at hinv
      have hanti : ∀ c : Fin d, Antitone (fun i : Fin r ↦ (u i).1 c) := fun c i j hij ↦ by
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · exact hinv i j c hlt
      congr 1
      dsimp [cubeNormalMonomial]
      exact Finset.prod_congr rfl fun i _ ↦ congrArg MvPolynomial.X (cube_tuple_eq_slice u hanti i)

private lemma exists_fin_prod_eq_monomial {α k : Type*} [CommSemiring k] (s : α →₀ ℕ) :
    ∃ (r : ℕ) (w : Fin r → α),
      (MvPolynomial.monomial s (1 : k) : MvPolynomial α k) = ∏ i : Fin r, MvPolynomial.X (w i) := by
  classical
  induction s using Finsupp.induction with
  | zero => exact ⟨0, Fin.elim0, by simp⟩
  | single_add a n s ha hn ih =>
    rcases ih with ⟨r, w, hw⟩
    refine ⟨n + r, Fin.append (fun _ ↦ a) w, ?_⟩
    rw [add_comm (Finsupp.single a n) s, MvPolynomial.monomial_add_single, hw,
      Fin.prod_univ_add]
    simp [mul_comm]

private lemma monomial_mkSubmodule_eq_normal (k : Type*) [CommRing k] {d : ℕ}
    (s : LatticePolytope.latticeSet (unitHypercube d) 1 →₀ ℕ) :
    ∃ (r : ℕ) (z : LatticePolytope.latticeSet (unitHypercube d) r),
      Ideal.Quotient.mk (cubeQuadricIdeal k d) (MvPolynomial.monomial s 1) =
        Ideal.Quotient.mk (cubeQuadricIdeal k d) (cubeNormalMonomial k r z) := by
  obtain ⟨r, w, hw⟩ := exists_fin_prod_eq_monomial (k := k) s
  refine ⟨r, ⟨∑ i : Fin r, (w i).1, cube_sum_mem w⟩, ?_⟩
  rw [hw]
  exact monomial_prod_mkSubmodule_eq_normal k r w

/-- The kernel of `polytopeEvalHom k (unitHypercube d)` is generated by the quadratic binomial
relations `cubeQuadricIdeal k d`. -/
theorem ker_polytopeEvalHom_unitHypercube (k : Type*) [CommRing k] (d : ℕ) :
    RingHom.ker
        (polytopeEvalHom k (unitHypercube d) (unitHypercube_nonempty d)
          (convex_unitHypercube d)).toRingHom =
      cubeQuadricIdeal k d := by
  apply le_antisymm
  · intro f hf
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hf
    let r_of : (LatticePolytope.latticeSet (unitHypercube d) 1 →₀ ℕ) → ℕ := fun s ↦
      Classical.choose (monomial_mkSubmodule_eq_normal k s)
    let z_of : (s : LatticePolytope.latticeSet (unitHypercube d) 1 →₀ ℕ) →
        LatticePolytope.latticeSet (unitHypercube d) (r_of s) := fun s ↦
      Classical.choose (Classical.choose_spec (monomial_mkSubmodule_eq_normal k s))
    let q : FreePolytopeAlgebra k (unitHypercube d) :=
      ∑ s ∈ f.support, f.coeff s • cubeNormalMonomial k (r_of s) (z_of s)
    have hq_mk : Ideal.Quotient.mk (cubeQuadricIdeal k d) f =
        Ideal.Quotient.mk (cubeQuadricIdeal k d) q := by
      conv_lhs => rw [f.as_sum]
      simp only [map_sum, q]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      conv_lhs =>
        rw [← mul_one (f.coeff s), ← MvPolynomial.C_mul_monomial, map_mul,
          Classical.choose_spec (Classical.choose_spec (monomial_mkSubmodule_eq_normal k s))]
      conv_rhs => rw [MvPolynomial.smul_eq_C_mul, map_mul]
    have hle : cubeQuadricIdeal k d ≤ RingHom.ker
        (polytopeEvalHom k (unitHypercube d) (unitHypercube_nonempty d)
          (convex_unitHypercube d)).toRingHom := by
      rw [cubeQuadricIdeal_def, Ideal.span_le]
      rintro g ⟨v, v', w, w', hsum, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        map_sub, map_mul, map_mul, polytopeEvalHom_X, polytopeEvalHom_X, polytopeEvalHom_X,
        polytopeEvalHom_X, coneMonomial_mul, coneMonomial_mul]
      have hsub : (coneMonomial k (unitHypercube d) (unitHypercube_nonempty d)
          (convex_unitHypercube d) (1 + 1) (v.1 + v'.1)
          (latticeSet_add_mem (convex_unitHypercube d) v.2 v'.2)) =
          coneMonomial k (unitHypercube d) (unitHypercube_nonempty d)
          (convex_unitHypercube d) (1 + 1) (w.1 + w'.1)
          (latticeSet_add_mem (convex_unitHypercube d) w.2 w'.2) := by
        simp_rw [hsum]
      rw [hsub, sub_self]
    have hq_eval : polytopeEvalHom k (unitHypercube d) (unitHypercube_nonempty d)
        (convex_unitHypercube d) q = 0 := by
      have hdiff : f - q ∈ cubeQuadricIdeal k d := Ideal.Quotient.eq.mp hq_mk
      have hker := hle hdiff
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, hf, zero_sub,
        neg_eq_zero] at hker
      exact hker
    have hq_zero : q = 0 := by
      have heval_sum :
          (∑ s ∈ f.support, f.coeff s •
            coneMonomial k (unitHypercube d) (unitHypercube_nonempty d)
              (convex_unitHypercube d) (r_of s) (z_of s).1 (z_of s).2) = 0 := by
        have := hq_eval
        dsimp only [q] at this
        rw [map_sum] at this
        simpa only [map_smul, polytopeEvalHom_cubeNormalMonomial] using this
      let m_of : (LatticePolytope.latticeSet (unitHypercube d) 1 →₀ ℕ) →
          polytopeConeMonoid (unitHypercube d) (unitHypercube_nonempty d)
            (convex_unitHypercube d) :=
        fun s ↦ ⟨(r_of s, (z_of s).1), (z_of s).2⟩
      have hcoeff_m : ∀ s ∈ f.support,
          (∑ s' ∈ f.support.filter (fun s' ↦ m_of s' = m_of s), f.coeff s') = 0 := by
        intro s _
        have h0 := congrArg (fun x : PolytopeRing k (unitHypercube d) (unitHypercube_nonempty d)
            (convex_unitHypercube d) ↦ x.coeff (m_of s)) heval_sum
        rw [AddMonoidAlgebra.coeff_zero, AddMonoidAlgebra.coeff_sum] at h0
        have h0' : (∑ x ∈ f.support,
            (f.coeff x • coneMonomial k (unitHypercube d) (unitHypercube_nonempty d)
              (convex_unitHypercube d) (r_of x) (z_of x).1 (z_of x).2).coeff (m_of s)) = 0 := by
          simpa using h0
        have hterm : ∀ x ∈ f.support,
            (f.coeff x • coneMonomial k (unitHypercube d) (unitHypercube_nonempty d)
                (convex_unitHypercube d) (r_of x) (z_of x).1 (z_of x).2).coeff (m_of s) =
              if m_of x = m_of s then f.coeff x else 0 := fun x _ ↦ by
          change f.coeff x * ((coneMonomial k (unitHypercube d) (unitHypercube_nonempty d)
              (convex_unitHypercube d) (r_of x) (z_of x).1 (z_of x).2).coeff (m_of s)) = _
          rw [coneMonomial_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
          change f.coeff x * (if m_of x = m_of s then (1 : k) else 0) = _
          split_ifs with h
          · rw [mul_one]
          · rw [mul_zero]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter] at h0'
        exact h0'
      classical
      dsimp only [q]
      rw [← Finset.sum_fiberwise_of_maps_to (fun s _ ↦ Finset.mem_image_of_mem m_of ‹_›)
        (fun s ↦ f.coeff s • cubeNormalMonomial k (r_of s) (z_of s))]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rcases Finset.mem_image.mp hm with ⟨s₀, hs₀, rfl⟩
      have hconst : ∀ s ∈ f.support.filter (fun s ↦ m_of s = m_of s₀),
          cubeNormalMonomial k (r_of s) (z_of s) = cubeNormalMonomial k (r_of s₀) (z_of s₀) := by
        intro s hs
        have hmeq : m_of s = m_of s₀ := (Finset.mem_filter.mp hs).2
        have hr : r_of s = r_of s₀ := (Prod.mk.inj (Subtype.mk.inj hmeq)).1
        have hz : (z_of s).1 = (z_of s₀).1 := (Prod.mk.inj (Subtype.mk.inj hmeq)).2
        have helper : ∀ {r₁ r₂ : ℕ} (hr : r₁ = r₂)
            (z₁ : LatticePolytope.latticeSet (unitHypercube d) r₁)
            (z₂ : LatticePolytope.latticeSet (unitHypercube d) r₂),
            z₁.1 = z₂.1 → cubeNormalMonomial k r₁ z₁ = cubeNormalMonomial k r₂ z₂ := by
          rintro r₁ r₁ rfl z₁ z₂ hz
          rw [Subtype.ext hz]
        exact helper hr (z_of s) (z_of s₀) hz
      calc
        (∑ s ∈ f.support.filter (fun s ↦ m_of s = m_of s₀),
            f.coeff s • cubeNormalMonomial k (r_of s) (z_of s))
          = ∑ s ∈ f.support.filter (fun s ↦ m_of s = m_of s₀),
              f.coeff s • cubeNormalMonomial k (r_of s₀) (z_of s₀) :=
            Finset.sum_congr rfl fun s hs ↦ by rw [hconst s hs]
        _ = (∑ s ∈ f.support.filter (fun s ↦ m_of s = m_of s₀), f.coeff s) •
              cubeNormalMonomial k (r_of s₀) (z_of s₀) := (Finset.sum_smul ..).symm
        _ = 0 := by rw [hcoeff_m s₀ hs₀, zero_smul]
    rw [hq_zero, map_zero] at hq_mk
    exact Ideal.Quotient.eq_zero_iff_mem.mp hq_mk
  · rw [cubeQuadricIdeal_def, Ideal.span_le]
    rintro g ⟨v, v', w, w', hsum, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_sub, map_mul, map_mul, polytopeEvalHom_X, polytopeEvalHom_X, polytopeEvalHom_X,
      polytopeEvalHom_X, coneMonomial_mul, coneMonomial_mul]
    have hsub : (coneMonomial k (unitHypercube d) (unitHypercube_nonempty d)
        (convex_unitHypercube d) (1 + 1) (v.1 + v'.1)
        (latticeSet_add_mem (convex_unitHypercube d) v.2 v'.2)) =
        coneMonomial k (unitHypercube d) (unitHypercube_nonempty d)
        (convex_unitHypercube d) (1 + 1) (w.1 + w'.1)
        (latticeSet_add_mem (convex_unitHypercube d) w.2 w'.2) := by
      simp_rw [hsum]
    rw [hsub, sub_self]

/-- Canonical $k$-algebra isomorphism
$$
  S_{C_d} / I_{C_d} \simeq_{\mathrm{alg}} R_{C_d}
$$
over any commutative ring $k$. -/
noncomputable def unitHypercubeQuotientAlgEquiv (k : Type*) [CommRing k] (d : ℕ) :
    (FreePolytopeAlgebra k (unitHypercube d) ⧸ cubeQuadricIdeal k d) ≃ₐ[k]
      PolytopeRing k (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d) :=
  let φ := (polytopeEvalHom k (unitHypercube d) (unitHypercube_nonempty d)
    (convex_unitHypercube d)).toRingHom
  let hsurj : Function.Surjective φ :=
    polytopeEvalHom_surjective_of_isNormal k (unitHypercube_nonempty d)
      (convex_unitHypercube d) (isNormalLatticePolytope_unitHypercube d)
  let re : (FreePolytopeAlgebra k (unitHypercube d) ⧸ cubeQuadricIdeal k d) ≃+*
      PolytopeRing k (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d) :=
    (Ideal.quotEquivOfEq (ker_polytopeEvalHom_unitHypercube k d).symm).trans
      (RingHom.quotientKerEquivOfSurjective hsurj)
  { re with
    commutes' := fun c ↦ by
      change re (Ideal.Quotient.mk (cubeQuadricIdeal k d) (MvPolynomial.C c)) =
        algebraMap k _ c
      dsimp only [re]
      rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
        RingHom.quotientKerEquivOfSurjective_apply_mk]
      exact (polytopeEvalHom k (unitHypercube d) (unitHypercube_nonempty d)
        (convex_unitHypercube d)).commutes c }

/-- Pointwise evaluation of `unitHypercubeQuotientAlgEquiv` on quotient classes. -/
@[simp, grind =]
theorem unitHypercubeQuotientAlgEquiv_mk (k : Type*) [CommRing k] (d : ℕ)
    (f : FreePolytopeAlgebra k (unitHypercube d)) :
    unitHypercubeQuotientAlgEquiv k d (Ideal.Quotient.mk (cubeQuadricIdeal k d) f) =
      polytopeEvalHom k (unitHypercube d) (unitHypercube_nonempty d)
        (convex_unitHypercube d) f := rfl

/-- The transposed binomial ideal
$\langle x_{v, 1} x_{v', 1} - x_{w, 1} x_{w', 1} : v + w' = w + v' \rangle \lhd S_{C_d}$
printed in `arXiv:2206.15029v1` §1.2, Example 1.5, line 192. -/
noncomputable def cubeTransposedIdeal (k : Type*) [CommRing k] (d : ℕ) :
    Ideal (FreePolytopeAlgebra k (unitHypercube d)) :=
  Ideal.span
    {f | ∃ v v' w w' : LatticePolytope.latticeSet (unitHypercube d) 1,
      v.1 + w'.1 = w.1 + v'.1 ∧
        f = MvPolynomial.X v * MvPolynomial.X v' - MvPolynomial.X w * MvPolynomial.X w'}

/-- For every $d \ge 1$ and every nontrivial commutative ring $k$, the transposed ideal
`cubeTransposedIdeal k d` differs from $\ker(S_{C_d} \to R_{C_d})$: specifically,
$x_{e_0, 1}^2 - x_{0, 1}^2$ lies in `cubeTransposedIdeal k d` (via $v = v' = e_0$, $w = w' = 0$,
since $e_0 + 0 = 0 + e_0$) but is not in $\ker(S_{C_d} \to R_{C_d})$. -/
theorem cubeTransposedIdeal_ne_ker_polytopeEvalHom (k : Type*) [CommRing k] [Nontrivial k]
    {d : ℕ} (hd : 1 ≤ d) :
    cubeTransposedIdeal k d ≠
      RingHom.ker
        (polytopeEvalHom k (unitHypercube d) (unitHypercube_nonempty d)
          (convex_unitHypercube d)).toRingHom := by
  let j₀ : Fin d := ⟨0, hd⟩
  let e0 : Fin d → ℤ := Pi.single j₀ 1
  have he0 : e0 ∈ LatticePolytope.latticeSet (unitHypercube d) 1 := by
    rw [latticeSet_unitHypercube_one]
    intro j; by_cases hj : j = j₀ <;> simp [e0, hj]
  have h0 : (0 : Fin d → ℤ) ∈ LatticePolytope.latticeSet (unitHypercube d) 1 := by
    rw [latticeSet_unitHypercube_one]; intro j; simp
  let gen : FreePolytopeAlgebra k (unitHypercube d) :=
    MvPolynomial.X ⟨e0, he0⟩ * MvPolynomial.X ⟨e0, he0⟩ -
      MvPolynomial.X ⟨0, h0⟩ * MvPolynomial.X ⟨0, h0⟩
  have hmem : gen ∈ cubeTransposedIdeal k d :=
    Ideal.subset_span ⟨⟨e0, he0⟩, ⟨e0, he0⟩, ⟨0, h0⟩, ⟨0, h0⟩,
      by rw [add_zero, zero_add], rfl⟩
  intro heq
  rw [heq, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_mul, map_mul,
    polytopeEvalHom_X, polytopeEvalHom_X, coneMonomial_mul, coneMonomial_mul, sub_eq_zero] at hmem
  have hcoeff := congrArg (fun x : PolytopeRing k (unitHypercube d) (unitHypercube_nonempty d)
      (convex_unitHypercube d) ↦
      x.coeff ⟨(1 + 1, e0 + e0), latticeSet_add_mem (convex_unitHypercube d) he0 he0⟩) hmem
  simp only [coneMonomial_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hcoeff
  have hne : (⟨(1 + 1, e0 + e0), latticeSet_add_mem (convex_unitHypercube d) he0 he0⟩ :
      polytopeConeMonoid (unitHypercube d) (unitHypercube_nonempty d)
        (convex_unitHypercube d)) ≠
      ⟨(1 + 1, (0 : Fin d → ℤ) + 0), latticeSet_add_mem (convex_unitHypercube d) h0 h0⟩ := by
    intro h
    have hv := congrFun (Prod.mk.inj (Subtype.mk.inj h)).2 j₀
    simp [e0] at hv
  have hzero : (Finsupp.single (⟨(1 + 1, (0 : Fin d → ℤ) + 0),
      latticeSet_add_mem (convex_unitHypercube d) h0 h0⟩ :
      polytopeConeMonoid (unitHypercube d) (unitHypercube_nonempty d)
        (convex_unitHypercube d)) (1 : k))
      ⟨(1 + 1, e0 + e0), latticeSet_add_mem (convex_unitHypercube d) he0 he0⟩ = 0 :=
    Finsupp.single_eq_of_ne hne
  change (1 : k) = (Finsupp.single (⟨(1 + 1, (0 : Fin d → ℤ) + 0),
      latticeSet_add_mem (convex_unitHypercube d) h0 h0⟩ :
      polytopeConeMonoid (unitHypercube d) (unitHypercube_nonempty d)
        (convex_unitHypercube d)) (1 : k))
      ⟨(1 + 1, e0 + e0), latticeSet_add_mem (convex_unitHypercube d) he0 he0⟩ at hcoeff
  rw [hzero] at hcoeff
  exact one_ne_zero hcoeff

/-- Concrete $\mathbb{Q}$-witness at $d = 2$ for the transposed-ideal erratum. -/
theorem cubeTransposedIdeal_two_rat_ne_ker :
    cubeTransposedIdeal ℚ 2 ≠
      RingHom.ker
        (polytopeEvalHom ℚ (unitHypercube 2) (unitHypercube_nonempty 2)
          (convex_unitHypercube 2)).toRingHom :=
  cubeTransposedIdeal_ne_ker_polytopeEvalHom ℚ (by omega)

/-! #### Specializations at $d = 2$ (Segre quadric) and $d = 3$ (Gorenstein resolution) -/

/-- Canonical $k$-algebra isomorphism
$$
  R_{C_2} \simeq_{\mathrm{alg}} k[x_{00}, x_{01}, x_{10}, x_{11}] /
    \langle x_{00} x_{11} - x_{01} x_{10} \rangle
$$
over any commutative ring $k$ (where indices `(b₀, b₁) : Fin 2 × Fin 2` correspond to the four
vertices of the unit square). -/
noncomputable def unitSquareQuotientAlgEquiv (k : Type*) [CommRing k] :
    (MvPolynomial (Fin 2 × Fin 2) k ⧸
        Ideal.span {(MvPolynomial.X ((0 : Fin 2), (0 : Fin 2)) : MvPolynomial (Fin 2 × Fin 2) k) *
            MvPolynomial.X (1, 1) -
          MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0)}) ≃ₐ[k]
      PolytopeRing k (unitHypercube 2) (unitHypercube_nonempty 2) (convex_unitHypercube 2) := by
  let e : (Fin 2 × Fin 2) ≃ LatticePolytope.latticeSet (unitHypercube 2) 1 :=
    { toFun := fun p ↦ ⟨![(p.1 : ℤ), (p.2 : ℤ)], by
        rw [latticeSet_unitHypercube_one]
        intro j; fin_cases j <;> simp <;> omega⟩
      invFun := fun z ↦
        (⟨(z.1 0).toNat, by have := (mem_latticeSet_unitHypercube.mp z.2) 0; omega⟩,
         ⟨(z.1 1).toNat, by have := (mem_latticeSet_unitHypercube.mp z.2) 1; omega⟩)
      left_inv := fun ⟨a, b⟩ ↦ by ext <;> simp
      right_inv := fun z ↦ by
        apply Subtype.ext; funext j; fin_cases j
        · exact Int.toNat_of_nonneg ((mem_latticeSet_unitHypercube.mp z.2) 0).1
        · exact Int.toNat_of_nonneg ((mem_latticeSet_unitHypercube.mp z.2) 1).1 }
  let re : MvPolynomial (Fin 2 × Fin 2) k ≃ₐ[k] FreePolytopeAlgebra k (unitHypercube 2) :=
    MvPolynomial.renameEquiv k e
  let J : Ideal (MvPolynomial (Fin 2 × Fin 2) k) :=
    Ideal.span {(MvPolynomial.X ((0 : Fin 2), (0 : Fin 2)) : MvPolynomial (Fin 2 × Fin 2) k) *
      MvPolynomial.X (1, 1) - MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0)}
  have hid : Ideal.map re.toAlgHom.toRingHom J = cubeQuadricIdeal k 2 := by
    apply le_antisymm
    · rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨g, hg, rfl⟩
      rw [Set.mem_singleton_iff] at hg
      subst hg
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgEquiv.coe_toAlgHom, map_sub,
        map_mul, re, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
      exact Ideal.subset_span ⟨e (0, 0), e (1, 1), e (0, 1), e (1, 0), by
        funext j; fin_cases j <;> simp [e], rfl⟩
    · rw [cubeQuadricIdeal_def, Ideal.span_le]
      rintro g ⟨v, v', w, w', hsum, rfl⟩
      obtain ⟨a, ha⟩ := e.surjective v
      obtain ⟨a', ha'⟩ := e.surjective v'
      obtain ⟨b, hb⟩ := e.surjective w
      obtain ⟨b', hb'⟩ := e.surjective w'
      subst ha ha' hb hb'
      have h0 : (a.1 : ℕ) + (a'.1 : ℕ) = (b.1 : ℕ) + (b'.1 : ℕ) := by
        have hv0 := congrFun hsum 0
        simp [e] at hv0
        omega
      have h1 : (a.2 : ℕ) + (a'.2 : ℕ) = (b.2 : ℕ) + (b'.2 : ℕ) := by
        have hv1 := congrFun hsum 1
        simp [e] at hv1
        omega
      let π := Ideal.Quotient.mk J
      have hpair :
          π (MvPolynomial.X ((0 : Fin 2), (0 : Fin 2))) * π (MvPolynomial.X (1, 1)) =
            π (MvPolynomial.X (0, 1)) * π (MvPolynomial.X (1, 0)) := by
        have hf0 : MvPolynomial.X ((0 : Fin 2), (0 : Fin 2)) * MvPolynomial.X (1, 1) -
            MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) ∈ J :=
          Ideal.subset_span (Set.mem_singleton _)
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul, sub_eq_zero] at hf0
        exact hf0
      let canon (s₀ s₁ : ℕ) : MvPolynomial (Fin 2 × Fin 2) k ⧸ J :=
        match s₀, s₁ with
        | 0, 0 => π (MvPolynomial.X (0, 0)) * π (MvPolynomial.X (0, 0))
        | 0, 1 => π (MvPolynomial.X (0, 0)) * π (MvPolynomial.X (0, 1))
        | 0, 2 => π (MvPolynomial.X (0, 1)) * π (MvPolynomial.X (0, 1))
        | 1, 0 => π (MvPolynomial.X (0, 0)) * π (MvPolynomial.X (1, 0))
        | 1, 1 => π (MvPolynomial.X (0, 0)) * π (MvPolynomial.X (1, 1))
        | 1, 2 => π (MvPolynomial.X (0, 1)) * π (MvPolynomial.X (1, 1))
        | 2, 0 => π (MvPolynomial.X (1, 0)) * π (MvPolynomial.X (1, 0))
        | 2, 1 => π (MvPolynomial.X (1, 0)) * π (MvPolynomial.X (1, 1))
        | 2, 2 => π (MvPolynomial.X (1, 1)) * π (MvPolynomial.X (1, 1))
        | _, _ => 0
      have hcanon : ∀ x y : Fin 2 × Fin 2,
          π (MvPolynomial.X x) * π (MvPolynomial.X y) =
            canon ((x.1 : ℕ) + (y.1 : ℕ)) ((x.2 : ℕ) + (y.2 : ℕ)) := by
        rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
        fin_cases x₁ <;> fin_cases y₁ <;> fin_cases x₂ <;> fin_cases y₂ <;>
          dsimp [canon]
        all_goals
          try rfl
        all_goals
          try exact mul_comm _ _
        all_goals
          try exact hpair.symm
        exact (mul_comm _ _).trans hpair.symm
      have hpre : MvPolynomial.X a * MvPolynomial.X a' -
          MvPolynomial.X b * MvPolynomial.X b' ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul, sub_eq_zero]
        change π (MvPolynomial.X a) * π (MvPolynomial.X a') =
          π (MvPolynomial.X b) * π (MvPolynomial.X b')
        rw [hcanon, hcanon, h0, h1]
      have himg := Ideal.mem_map_of_mem re.toAlgHom.toRingHom hpre
      simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgEquiv.coe_toAlgHom, map_sub,
        map_mul, re, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X] using
        (SetLike.mem_coe.mpr himg)
  let qeq := Ideal.quotientEquiv J (cubeQuadricIdeal k 2) re.toRingEquiv hid.symm
  exact
    { (qeq.trans (unitHypercubeQuotientAlgEquiv k 2).toRingEquiv) with
      commutes' := fun c ↦ by
        change unitHypercubeQuotientAlgEquiv k 2 (qeq (algebraMap k _ c)) = algebraMap k _ c
        have hc : algebraMap k (MvPolynomial (Fin 2 × Fin 2) k ⧸ J) c =
            Ideal.Quotient.mk J (MvPolynomial.C c) := rfl
        rw [hc]
        change unitHypercubeQuotientAlgEquiv k 2 (Ideal.Quotient.mk (cubeQuadricIdeal k 2)
          (re (MvPolynomial.C c))) = algebraMap k _ c
        rw [unitHypercubeQuotientAlgEquiv_mk]
        simp [re] }

/-- Explicit $d = 2$ Ehrhart–Hilbert series identities in $\mathbb{R}\llbracket X \rrbracket$:
$(1 - X)^3 E_{C_2}(X) = 1 + X$ and $(1 - X)^4 E_{C_2}(X) = 1 - X^2$. -/
theorem ehrhartSeries_unitSquare_eq :
    (1 - PowerSeries.X : PowerSeries ℝ) ^ 3 * LatticePolytope.ehrhartSeries (unitHypercube 2) =
        1 + PowerSeries.X ∧
      (1 - PowerSeries.X : PowerSeries ℝ) ^ 4 * LatticePolytope.ehrhartSeries (unitHypercube 2) =
        1 - PowerSeries.X ^ 2 := by
  have h1 : (1 - PowerSeries.X : PowerSeries ℝ) ^ 3 *
      LatticePolytope.ehrhartSeries (unitHypercube 2) = 1 + PowerSeries.X := by
    have h := one_sub_X_pow_mul_ehrhartSeries_unitHypercube 2
    rw [eulerianPoly_two] at h
    simpa [map_add, map_one, Polynomial.map_X] using h
  refine ⟨h1, ?_⟩
  calc
    (1 - PowerSeries.X : PowerSeries ℝ) ^ 4 * LatticePolytope.ehrhartSeries (unitHypercube 2)
      = (1 - PowerSeries.X : PowerSeries ℝ) *
          ((1 - PowerSeries.X : PowerSeries ℝ) ^ 3 *
            LatticePolytope.ehrhartSeries (unitHypercube 2)) := by ring
    _ = (1 - PowerSeries.X : PowerSeries ℝ) * (1 + PowerSeries.X) := by rw [h1]
    _ = 1 - PowerSeries.X ^ 2 := by ring

/-- Explicit $d = 2$ rational Ehrhart–Hilbert series in $\mathbb{R}\llparenthesis X \rrparenthesis$:
$E_{C_2}(X) = \frac{1 + X}{(1 - X)^3} = \frac{1 - X^2}{(1 - X)^4}$. -/
theorem coe_ehrhartSeries_unitSquare_div :
    (LatticePolytope.ehrhartSeries (unitHypercube 2) : LaurentSeries ℝ) =
        (1 + (PowerSeries.X : PowerSeries ℝ) : PowerSeries ℝ) /
          ((1 - PowerSeries.X : PowerSeries ℝ) ^ 3 : PowerSeries ℝ) ∧
      (LatticePolytope.ehrhartSeries (unitHypercube 2) : LaurentSeries ℝ) =
        (1 - (PowerSeries.X : PowerSeries ℝ) ^ 2 : PowerSeries ℝ) /
          ((1 - PowerSeries.X : PowerSeries ℝ) ^ 4 : PowerSeries ℝ) := by
  have h3 : (((1 - PowerSeries.X : PowerSeries ℝ) ^ 3 : PowerSeries ℝ) : LaurentSeries ℝ) ≠ 0 :=
    fun h ↦ by
      have h0 := HahnSeries.ofPowerSeries_injective (h.trans PowerSeries.coe_zero.symm)
      have hc := congrArg PowerSeries.constantCoeff h0
      simp at hc
  have h4 : (((1 - PowerSeries.X : PowerSeries ℝ) ^ 4 : PowerSeries ℝ) : LaurentSeries ℝ) ≠ 0 :=
    fun h ↦ by
      have h0 := HahnSeries.ofPowerSeries_injective (h.trans PowerSeries.coe_zero.symm)
      have hc := congrArg PowerSeries.constantCoeff h0
      simp at hc
  refine ⟨?_, ?_⟩
  · rw [eq_div_iff h3, mul_comm, ← PowerSeries.coe_mul, ehrhartSeries_unitSquare_eq.1]
  · rw [eq_div_iff h4, mul_comm, ← PowerSeries.coe_mul, ehrhartSeries_unitSquare_eq.2]

/-- Explicit $d = 3$ Ehrhart–Hilbert series identities in $\mathbb{R}\llbracket X \rrbracket$:
$(1 - X)^4 E_{C_3}(X) = 1 + 4 X + X^2$ and
$(1 - X)^8 E_{C_3}(X) = 1 - 9 X^2 + 16 X^3 - 9 X^4 + X^6$. -/
theorem ehrhartSeries_unitCube_eq :
    (1 - PowerSeries.X : PowerSeries ℝ) ^ 4 * LatticePolytope.ehrhartSeries (unitHypercube 3) =
        1 + 4 * PowerSeries.X + PowerSeries.X ^ 2 ∧
      (1 - PowerSeries.X : PowerSeries ℝ) ^ 8 * LatticePolytope.ehrhartSeries (unitHypercube 3) =
        1 - 9 * PowerSeries.X ^ 2 + 16 * PowerSeries.X ^ 3 - 9 * PowerSeries.X ^ 4 +
          PowerSeries.X ^ 6 := by
  have h1 : (1 - PowerSeries.X : PowerSeries ℝ) ^ 4 *
      LatticePolytope.ehrhartSeries (unitHypercube 3) =
      1 + 4 * PowerSeries.X + PowerSeries.X ^ 2 := by
    have h := one_sub_X_pow_mul_ehrhartSeries_unitHypercube 3
    rw [eulerianPoly_three] at h
    have hrhs : (((1 + 4 * Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ).map
        (Int.castRingHom ℝ) : Polynomial ℝ) : PowerSeries ℝ) =
        1 + 4 * PowerSeries.X + PowerSeries.X ^ 2 := by
      ext n
      rcases n with _ | _ | _ | n <;> simp [PowerSeries.coeff_X]
    rw [hrhs] at h
    exact h
  refine ⟨h1, ?_⟩
  calc
    (1 - PowerSeries.X : PowerSeries ℝ) ^ 8 * LatticePolytope.ehrhartSeries (unitHypercube 3)
      = (1 - PowerSeries.X : PowerSeries ℝ) ^ 4 *
          ((1 - PowerSeries.X : PowerSeries ℝ) ^ 4 *
            LatticePolytope.ehrhartSeries (unitHypercube 3)) := by ring
    _ = (1 - PowerSeries.X : PowerSeries ℝ) ^ 4 *
          (1 + 4 * PowerSeries.X + PowerSeries.X ^ 2) := by rw [h1]
    _ = 1 - 9 * PowerSeries.X ^ 2 + 16 * PowerSeries.X ^ 3 - 9 * PowerSeries.X ^ 4 +
          PowerSeries.X ^ 6 := by ring

/-- Explicit $d = 3$ rational Ehrhart–Hilbert series in $\mathbb{R}\llparenthesis X \rrparenthesis$:
$$
  E_{C_3}(X) = \frac{1 + 4 X + X^2}{(1 - X)^4} =
    \frac{1 - 9 X^2 + 16 X^3 - 9 X^4 + X^6}{(1 - X)^8}.
$$ -/
theorem coe_ehrhartSeries_unitCube_div :
    (LatticePolytope.ehrhartSeries (unitHypercube 3) : LaurentSeries ℝ) =
        ((1 + 4 * PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries ℝ) : LaurentSeries ℝ) /
          (((1 - PowerSeries.X : PowerSeries ℝ) ^ 4 : PowerSeries ℝ) : LaurentSeries ℝ) ∧
      (LatticePolytope.ehrhartSeries (unitHypercube 3) : LaurentSeries ℝ) =
        ((1 - 9 * PowerSeries.X ^ 2 + 16 * PowerSeries.X ^ 3 - 9 * PowerSeries.X ^ 4 +
            PowerSeries.X ^ 6 : PowerSeries ℝ) : LaurentSeries ℝ) /
          (((1 - PowerSeries.X : PowerSeries ℝ) ^ 8 : PowerSeries ℝ) : LaurentSeries ℝ) := by
  have h4 : (((1 - PowerSeries.X : PowerSeries ℝ) ^ 4 : PowerSeries ℝ) : LaurentSeries ℝ) ≠ 0 :=
    fun h ↦ by
      have h0 := HahnSeries.ofPowerSeries_injective (h.trans PowerSeries.coe_zero.symm)
      have hc := congrArg PowerSeries.constantCoeff h0
      simp at hc
  have h8 : (((1 - PowerSeries.X : PowerSeries ℝ) ^ 8 : PowerSeries ℝ) : LaurentSeries ℝ) ≠ 0 :=
    fun h ↦ by
      have h0 := HahnSeries.ofPowerSeries_injective (h.trans PowerSeries.coe_zero.symm)
      have hc := congrArg PowerSeries.constantCoeff h0
      simp at hc
  refine ⟨?_, ?_⟩
  · rw [eq_div_iff h4, mul_comm, ← PowerSeries.coe_mul, ehrhartSeries_unitCube_eq.1]
  · rw [eq_div_iff h8, mul_comm, ← PowerSeries.coe_mul, ehrhartSeries_unitCube_eq.2]

end HypercubeCoordinateRing

end Papers.arxiv_2206_15029
