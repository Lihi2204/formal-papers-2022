module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zecheng Zhang, Wing Tat Leung, Hayden
   Schaeffer, "BelNet: Basis enhanced learning, a mesh-free neural operator", arXiv:2212.07336
   (v1), https://arxiv.org/abs/2212.07336. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.OperatorApproximation.TauberWiener
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2212_07336.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Polynomial

/-!
# Sensor-Independent Lagrange Quadrature and Uniform BelNet Approximation

Formalization under standard Lean axioms of the discretization-invariant Lagrange quadrature
theory in Section 3 (`BelNet Formulation`, lines 291–305) of Zecheng Zhang, Wing Tat Leung, and
Hayden Schaeffer, *BelNet: Basis enhanced learning, a mesh-free neural operator*
(`arXiv:2212.07336v1`; *Proceedings of the Royal Society A* **479**, 20230043, 2023, DOI
`10.1098/rspa.2023.0043`).

## Main declarations

* **Lagrange quadrature weights and exactness on $\mathbb{P}_N$**:
  - `lagrangeQuadWeight`, `lagrangeQuadWeight_def`, `lagrangeQuadWeight_apply`,
    `eval_lagrange_basis_eq_prod`, `poly_eq_sum_lagrange_basis`,
    `integral_mul_poly_eq_sum_lagrangeQuadWeight`,
    `setIntegral_Icc_mul_poly_eq_sum_lagrangeQuadWeight`,
    `linearBelNetEval_lagrangeQuadWeight_eq_integral`,
    `linearBelNetEval_lagrangeQuadWeight_congr`.
* **Continuity of quadrature weights and uniform Tauber–Wiener BelNet approximation**:
  - `continuousAt_lagrangeQuadWeight`, `continuousOn_lagrangeQuadWeight`: continuity of
    `lagrangeQuadWeight a b pk · j` on `{y : Fin (N + 1) → ℝ | Function.Injective y}` for
    continuous `pk` on `[a, b]`.
  - `belNet_projVec_uniform_lagrange_approx`, `belNet_uniform_lagrange_approx`: existence of a
    single trained `BelNetParams d K (N + 1) N₁` with Tauber–Wiener projection activation `aY`
    uniformly approximating the quadrature weights and continuum integral operator across any
    compact family `K_y` of injective `(N + 1)`-sensor grids, bounded `u ∈ degreeLE ℝ N`, and
    compact `K_x ⊆ ℝ^d`.
* **Printed formula counterexample and intended-domain non-vacuity witnesses**:
  - `literalLagrangeBasis`, `literalLagrangeBasis_def`,
    `literalLagrangeBasis_quadrature_counterexample`: refutation on $[0, 1]$ of the literal printed
    Lagrange numerator $y - y_j$ (Section 3, line 294).
  - `lagrangeQuad_degree_two_disjoint_sensors_witness`, `belNet_uniform_lagrange_approx_witness`.
-/

public section

namespace Papers.arxiv_2212_07336

open MeasureTheory PaperLib
open scoped BigOperators InnerProductSpace Interval Matrix Polynomial Topology

/-! ### 1. Lagrange quadrature weights and exactness on $\mathbb{P}_N$ -/

/-- Lagrange quadrature weight $w_j(y) = \int_a^b \ell_j(t) p_k(t)\, dt$ associated with sensor
nodes `y : Fin (N + 1) → ℝ` and kernel factor `pk : ℝ → ℝ`, using Mathlib's `Lagrange.basis`. -/
noncomputable def lagrangeQuadWeight (a b : ℝ) (pk : ℝ → ℝ) {N : ℕ}
    (y : Fin (N + 1) → ℝ) (j : Fin (N + 1)) : ℝ :=
  ∫ t in a..b, (Lagrange.basis Finset.univ y j).eval t * pk t

/-- Definitional unfolding of `lagrangeQuadWeight`. -/
theorem lagrangeQuadWeight_def (a b : ℝ) (pk : ℝ → ℝ) {N : ℕ} (y : Fin (N + 1) → ℝ) :
    lagrangeQuadWeight a b pk y =
      fun j ↦ ∫ t in a..b, (Lagrange.basis Finset.univ y j).eval t * pk t := by rfl

@[simp, grind =] theorem lagrangeQuadWeight_apply (a b : ℝ) (pk : ℝ → ℝ) {N : ℕ}
    (y : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    lagrangeQuadWeight a b pk y j =
      ∫ t in a..b, (Lagrange.basis Finset.univ y j).eval t * pk t := by rfl

/-- Explicit product formula $\ell_j(t) = \prod_{l \neq j} \frac{t - y_l}{y_j - y_l}$ for
`(Lagrange.basis Finset.univ y j).eval t`. -/
theorem eval_lagrange_basis_eq_prod {N : ℕ} (y : Fin (N + 1) → ℝ) (j : Fin (N + 1)) (t : ℝ) :
    (Lagrange.basis Finset.univ y j).eval t =
      ∏ l ∈ Finset.univ.erase j, (t - y l) / (y j - y l) := by
  rw [Lagrange.basis, Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun l _ ↦ by simp [Lagrange.basisDivisor, div_eq_inv_mul, mul_comm]

/-- Every polynomial $u \in \mathbb{R}[X]$ of degree at most $N$ expands uniquely in the Lagrange
basis of any $N + 1$ distinct nodes $y_0, \dots, y_N \in \mathbb{R}$. -/
theorem poly_eq_sum_lagrange_basis {N : ℕ} {y : Fin (N + 1) → ℝ}
    (hy : Function.Injective y) {u : ℝ[X]} (hu : u ∈ Polynomial.degreeLE ℝ N) :
    u = ∑ j : Fin (N + 1), Polynomial.C (u.eval (y j)) * Lagrange.basis Finset.univ y j := by
  have hdeg : u.degree < (Finset.univ : Finset (Fin (N + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (Polynomial.mem_degreeLE.mp hu)
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self N))
  simpa [Lagrange.interpolate_apply] using Lagrange.eq_interpolate hy.injOn hdeg

/-- Exact Lagrange quadrature on $\mathbb{P}_N$: for any interval $[a, b]$, interval-integrable
weight $p_k$, injective $(N + 1)$-point sensor configuration $y$, and polynomial
$u \in \mathrm{degreeLE}\, \mathbb{R}\, N$, the weighted integral $\int_a^b p_k(t) u(t)\, dt$ equals
$\sum_{j=0}^N u(y_j) w_j(y)$. -/
theorem integral_mul_poly_eq_sum_lagrangeQuadWeight (a b : ℝ) (pk : ℝ → ℝ)
    (hpk : IntervalIntegrable pk volume a b) {N : ℕ} (y : Fin (N + 1) → ℝ)
    (hy : Function.Injective y) (u : ℝ[X]) (hu : u ∈ Polynomial.degreeLE ℝ N) :
    ∫ t in a..b, pk t * u.eval t =
      ∑ j : Fin (N + 1), u.eval (y j) * lagrangeQuadWeight a b pk y j := by
  have hu_eval : ∀ t : ℝ,
      u.eval t = ∑ j : Fin (N + 1), u.eval (y j) * (Lagrange.basis Finset.univ y j).eval t := by
    intro t; conv_lhs => rw [poly_eq_sum_lagrange_basis hy hu]
    simp [Polynomial.eval_finsetSum]
  have hpoint : (fun t ↦ pk t * u.eval t) = fun t ↦
      ∑ j : Fin (N + 1), u.eval (y j) * ((Lagrange.basis Finset.univ y j).eval t * pk t) := by
    ext t; rw [hu_eval t, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin (N + 1))),
      IntervalIntegrable (fun t ↦ u.eval (y j) * ((Lagrange.basis Finset.univ y j).eval t * pk t))
        volume a b := fun j _ ↦
    (hpk.continuousOn_mul (Lagrange.basis Finset.univ y j).continuous.continuousOn).const_mul
      (u.eval (y j))
  rw [hpoint, intervalIntegral.integral_finsetSum hint]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [intervalIntegral.integral_const_mul, lagrangeQuadWeight_apply]

/-- Set-integral form of exact Lagrange quadrature over `Set.Icc a b` for `a ≤ b` and
$p_k \in L^1([a, b])$. -/
theorem setIntegral_Icc_mul_poly_eq_sum_lagrangeQuadWeight {a b : ℝ} (hab : a ≤ b)
    (pk : ℝ → ℝ) (hpk : IntegrableOn pk (Set.Icc a b) volume) {N : ℕ} (y : Fin (N + 1) → ℝ)
    (hy : Function.Injective y) (u : ℝ[X]) (hu : u ∈ Polynomial.degreeLE ℝ N) :
    ∫ t in Set.Icc a b, pk t * u.eval t =
      ∑ j : Fin (N + 1), u.eval (y j) * lagrangeQuadWeight a b pk y j := by
  have hpk_int : IntervalIntegrable pk volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hpk.mono_set Set.Ioc_subset_Icc_self)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  exact integral_mul_poly_eq_sum_lagrangeQuadWeight a b pk hpk_int y hy u hu

/-- Sensor-independent exactness of `linearBelNetEval`: on `Polynomial.degreeLE ℝ N`, equipping
`linearBelNetEval` with Lagrange quadrature weights recovers the exact separable kernel integral
$\int_{[a, b]} \kappa(x, t) u(t)\, dt$ for every injective $(N + 1)$-sensor configuration `y`. -/
theorem linearBelNetEval_lagrangeQuadWeight_eq_integral {X : Type*} {a b : ℝ} (hab : a ≤ b)
    {K N : ℕ} (p : Fin K → ℝ → ℝ) (hp : ∀ k, IntegrableOn (p k) (Set.Icc a b) volume)
    (q : Fin K → X → ℝ) (y : Fin (N + 1) → ℝ) (hy : Function.Injective y)
    (u : ℝ[X]) (hu : u ∈ Polynomial.degreeLE ℝ N) (x : X) :
    linearBelNetEval q (fun k ↦ lagrangeQuadWeight a b (p k) y) y (fun t ↦ u.eval t) x =
      ∫ t in Set.Icc a b, separableKernel p q x t * u.eval t := by
  have hint : ∀ k : Fin K,
      Integrable (fun t ↦ q k x * (p k t * u.eval t)) (volume.restrict (Set.Icc a b)) := fun k ↦ by
    have hpk_int : IntervalIntegrable (p k) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
        ((hp k).mono_set Set.Ioc_subset_Icc_self)
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
      (hpk_int.mul_continuousOn u.continuous.continuousOn)).const_mul (q k x)
  have hpoint : (fun t ↦ separableKernel p q x t * u.eval t) =
      fun t ↦ ∑ k : Fin K, q k x * (p k t * u.eval t) := by
    ext t; rw [separableKernel_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hpoint, integral_finsetSum _ fun k _ ↦ hint k, linearBelNetEval_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul,
    setIntegral_Icc_mul_poly_eq_sum_lagrangeQuadWeight hab (p k) (hp k) y hy u hu]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Discretization invariance on $\mathbb{P}_N$: any two injective $(N + 1)$-point sensor
configurations `y₁` and `y₂` produce the exact same `linearBelNetEval` output when equipped with
their respective Lagrange quadrature weights. -/
theorem linearBelNetEval_lagrangeQuadWeight_congr {X : Type*} {a b : ℝ} (hab : a ≤ b)
    {K N : ℕ} (p : Fin K → ℝ → ℝ) (hp : ∀ k, IntegrableOn (p k) (Set.Icc a b) volume)
    (q : Fin K → X → ℝ) (y₁ y₂ : Fin (N + 1) → ℝ)
    (hy₁ : Function.Injective y₁) (hy₂ : Function.Injective y₂)
    (u : ℝ[X]) (hu : u ∈ Polynomial.degreeLE ℝ N) (x : X) :
    linearBelNetEval q (fun k ↦ lagrangeQuadWeight a b (p k) y₁) y₁ (fun t ↦ u.eval t) x =
      linearBelNetEval q (fun k ↦ lagrangeQuadWeight a b (p k) y₂) y₂ (fun t ↦ u.eval t) x := by
  rw [linearBelNetEval_lagrangeQuadWeight_eq_integral hab p hp q y₁ hy₁ u hu x,
    linearBelNetEval_lagrangeQuadWeight_eq_integral hab p hp q y₂ hy₂ u hu x]

/-! ### 2. Continuity of quadrature weights and uniform Tauber–Wiener BelNet approximation -/

/-- Pointwise continuity of `lagrangeQuadWeight a b pk · j` at any injective `(N + 1)`-sensor
grid `y₀`, whenever `pk` is continuous on `[a, b]`. -/
theorem continuousAt_lagrangeQuadWeight {a b : ℝ} (hab : a ≤ b) {pk : ℝ → ℝ}
    (hpk : ContinuousOn pk (Set.Icc a b)) {N : ℕ} {y₀ : Fin (N + 1) → ℝ}
    (hy₀ : Function.Injective y₀) (j : Fin (N + 1)) :
    ContinuousAt (fun y : Fin (N + 1) → ℝ ↦ lagrangeQuadWeight a b pk y j) y₀ := by
  let F : (Fin (N + 1) → ℝ) → ℝ → ℝ := fun y t ↦ (Lagrange.basis Finset.univ y j).eval t * pk t
  let S : Finset ℝ := insert 1 ((Finset.univ.erase j).image fun l ↦ |y₀ j - y₀ l|)
  have hSne : S.Nonempty := Finset.insert_nonempty _ _
  let m : ℝ := S.min' hSne
  have hm_pos : 0 < m := (Finset.lt_min'_iff S hSne).mpr fun r hr ↦ by
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact zero_lt_one
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hr
      exact abs_pos.mpr (sub_ne_zero.mpr (hy₀.ne (Finset.mem_erase.mp hl).1.symm))
  let δ : ℝ := m / 4
  have hδ_pos : 0 < δ := by positivity
  have hm_le : ∀ l ∈ Finset.univ.erase j, 4 * δ ≤ |y₀ j - y₀ l| := fun l hl ↦ by
    have hle : m ≤ |y₀ j - y₀ l| :=
      Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hl))
    dsimp only [δ]; linarith
  let C_num : ℝ := max |a| |b| + δ + ∑ i : Fin (N + 1), |y₀ i|
  have hC_nonneg : 0 ≤ C_num := by positivity
  let M : ℝ := (C_num / (2 * δ)) ^ (Finset.univ.erase j).card
  have huIoc_sub : Set.uIoc a b ⊆ Set.Icc a b :=
    Set.uIoc_subset_uIcc.trans_eq (Set.uIcc_of_le hab)
  have hF_meas : ∀ᶠ y in 𝓝 y₀, AEStronglyMeasurable (F y) (volume.restrict (Ι a b)) :=
    Filter.Eventually.of_forall fun y ↦
      ((Lagrange.basis Finset.univ y j).continuous.continuousOn.mul
        (hpk.mono huIoc_sub)).aestronglyMeasurable measurableSet_uIoc
  have h_bound : ∀ᶠ y in 𝓝 y₀, ∀ᵐ t ∂volume, t ∈ Ι a b → ‖F y t‖ ≤ M * |pk t| := by
    refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun {y} hy ↦
      Filter.Eventually.of_forall fun t ht ↦ ?_⟩
    have ht_Icc : t ∈ Set.Icc a b := huIoc_sub ht
    have ht_abs : |t| ≤ max |a| |b| := abs_le.mpr
      ⟨by linarith [ht_Icc.1, neg_abs_le a, le_max_left |a| |b|],
       by linarith [ht_Icc.2, le_abs_self b, le_max_right |a| |b|]⟩
    rw [Real.norm_eq_abs, abs_mul, eval_lagrange_basis_eq_prod, Finset.abs_prod]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg (pk t))
    have hterm : ∀ l ∈ Finset.univ.erase j, |(t - y l) / (y j - y l)| ≤ C_num / (2 * δ) := by
      intro l hl
      have hy_coord : ∀ i : Fin (N + 1), |y i - y₀ i| < δ := fun i ↦
        (norm_le_pi_norm (y - y₀) i).trans_lt (by simpa [dist_eq_norm] using hy)
      have hden : 2 * δ ≤ |y j - y l| := by
        have htri : |y₀ j - y₀ l| ≤ |y j - y₀ j| + |y j - y l| + |y l - y₀ l| := by
          calc |y₀ j - y₀ l| = |(y₀ j - y j) + (y j - y l) + (y l - y₀ l)| := by ring_nf
            _ ≤ |(y₀ j - y j) + (y j - y l)| + |y l - y₀ l| := abs_add_le _ _
            _ ≤ |y₀ j - y j| + |y j - y l| + |y l - y₀ l| := by
                linarith [abs_add_le (y₀ j - y j) (y j - y l)]
            _ = |y j - y₀ j| + |y j - y l| + |y l - y₀ l| := by rw [abs_sub_comm (y₀ j) (y j)]
        linarith [hm_le l hl, hy_coord j, hy_coord l]
      have hnum : |t - y l| ≤ C_num := by
        have hyl_sum : |y₀ l| ≤ ∑ i : Fin (N + 1), |y₀ i| :=
          Finset.single_le_sum (f := fun i ↦ |y₀ i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ l)
        calc |t - y l| = |t + (y₀ l - y l) - y₀ l| := by ring_nf
          _ ≤ |t + (y₀ l - y l)| + |y₀ l| := abs_sub _ _
          _ ≤ |t| + |y l - y₀ l| + |y₀ l| := by
              rw [abs_sub_comm (y l) (y₀ l)]; linarith [abs_add_le t (y₀ l - y l)]
          _ ≤ C_num := by dsimp only [C_num]; linarith [hy_coord l]
      rw [abs_div]; exact div_le_div₀ hC_nonneg hnum (by positivity) hden
    calc ∏ l ∈ Finset.univ.erase j, |(t - y l) / (y j - y l)|
        ≤ ∏ _l ∈ Finset.univ.erase j, (C_num / (2 * δ)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) hterm
      _ = M := by rw [Finset.prod_const]
  have bound_int : IntervalIntegrable (fun t ↦ M * |pk t|) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (continuousOn_const.mul hpk.abs).integrableOn_Icc
  have h_cont : ∀ᵐ t ∂volume, t ∈ Ι a b → ContinuousAt (fun y ↦ F y t) y₀ :=
    Filter.Eventually.of_forall fun t _ ↦ by
      have heq : (fun y : Fin (N + 1) → ℝ ↦ F y t) =
          fun y ↦ (∏ l ∈ Finset.univ.erase j, (t - y l) / (y j - y l)) * pk t := by
        ext y; simp [F, eval_lagrange_basis_eq_prod]
      rw [heq]
      have hprod : ∀ s : Finset (Fin (N + 1)), (∀ l ∈ s, l ≠ j) →
          ContinuousAt (fun y : Fin (N + 1) → ℝ ↦ ∏ l ∈ s, (t - y l) / (y j - y l)) y₀ := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simpa using continuousAt_const
        | insert a s ha ih =>
          simp_rw [Finset.prod_insert ha]
          exact ((continuousAt_const.sub (continuous_apply a).continuousAt).div
            ((continuous_apply j).continuousAt.sub (continuous_apply a).continuousAt)
            (sub_ne_zero.mpr (hy₀.ne (hs a (Finset.mem_insert_self a s)).symm))).mul
            (ih fun l hl ↦ hs l (Finset.mem_insert_of_mem hl))
      exact (hprod _ fun l hl ↦ (Finset.mem_erase.mp hl).1).mul continuousAt_const
  exact intervalIntegral.continuousAt_of_dominated_interval hF_meas h_bound bound_int h_cont

/-- Continuity of `lagrangeQuadWeight a b pk · j` on `{y : Fin (N + 1) → ℝ | Function.Injective y}`
whenever `pk` is continuous on `[a, b]`. -/
theorem continuousOn_lagrangeQuadWeight {a b : ℝ} (hab : a ≤ b) {pk : ℝ → ℝ}
    (hpk : ContinuousOn pk (Set.Icc a b)) {N : ℕ} (j : Fin (N + 1)) :
    ContinuousOn (fun y : Fin (N + 1) → ℝ ↦ lagrangeQuadWeight a b pk y j)
      {y : Fin (N + 1) → ℝ | Function.Injective y} :=
  fun _ hy₀ ↦ (continuousAt_lagrangeQuadWeight hab hpk hy₀ j).continuousWithinAt

/-- Uniform Tauber–Wiener approximation of Lagrange quadrature weights by a single BelNet
projection network across any compact family `K_y` of injective `(N + 1)`-sensor grids. -/
theorem belNet_projVec_uniform_lagrange_approx {d K N : ℕ} {a b : ℝ} (hab : a ≤ b)
    (p : Fin K → ℝ → ℝ) (hp : ∀ k, ContinuousOn (p k) (Set.Icc a b))
    {K_y : Set (EuclideanSpace ℝ (Fin (N + 1)))} (hKy : IsCompact K_y)
    (hKy_inj : ∀ y ∈ K_y, Function.Injective (y : Fin (N + 1) → ℝ))
    {aY : ℝ → ℝ} (haY : Real.IsTauberWiener aY)
    (qDir : Fin K → EuclideanSpace ℝ (Fin d)) (bX : Fin K → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N₁ : ℕ) (_ : 0 < N₁) (θ : BelNetParams d K (N + 1) N₁),
      θ.qDir = qDir ∧ θ.bX = bX ∧
      ∀ y ∈ K_y, ∀ k : Fin K, ∀ j : Fin (N + 1),
        |θ.projVec aY (y : Fin (N + 1) → ℝ) k j -
          lagrangeQuadWeight a b (p k) (y : Fin (N + 1) → ℝ) j| < ε := by
  classical
  have hcoe : Continuous (fun y : EuclideanSpace ℝ (Fin (N + 1)) ↦ (y : Fin (N + 1) → ℝ)) :=
    continuous_pi fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  have hex : ∀ (k : Fin K) (j : Fin (N + 1)),
      ∃ (M : ℕ) (_ : 0 < M) (c bias : Fin M → ℝ)
        (ω : Fin M → EuclideanSpace ℝ (Fin (N + 1))),
        ∀ y : K_y,
          |lagrangeQuadWeight a b (p k) (y : EuclideanSpace ℝ (Fin (N + 1))) j -
            ∑ m, c m * aY (⟪ω m, (y : EuclideanSpace ℝ (Fin (N + 1)))⟫_ℝ + bias m)| < ε := by
    intro k j
    have hcont : ContinuousOn
        (fun y : EuclideanSpace ℝ (Fin (N + 1)) ↦ lagrangeQuadWeight a b (p k) y j) K_y :=
      (continuousOn_lagrangeQuadWeight hab (hp k) j).comp hcoe.continuousOn
        fun y hy ↦ hKy_inj y hy
    let f : C(K_y, ℝ) := ⟨fun y : K_y ↦
      lagrangeQuadWeight a b (p k) (y : EuclideanSpace ℝ (Fin (N + 1))) j,
      continuousOn_iff_continuous_domRestrict.mp hcont⟩
    obtain ⟨M, hM, c, bias, ω, hpt, _, _⟩ := haY.exists_euclidean_ridge_approx hKy f hε
    exact ⟨M, hM, c, bias, ω, hpt⟩
  choose M _ c bias ω happrox using hex
  let Idx := Option ((k : Fin K) × (j : Fin (N + 1)) × Fin (M k j))
  let N₁ : ℕ := Fintype.card Idx
  have hN₁ : 0 < N₁ := Fintype.card_pos
  let e : Idx ≃ Fin N₁ := Fintype.equivFin Idx
  let wY1 : Fin K → Matrix (Fin N₁) (Fin (N + 1)) ℝ := fun k ↦
    Matrix.of fun r l ↦ match e.symm r with
      | none => 0
      | some ⟨k', j', m⟩ => if k' = k then ω k' j' m l else 0
  let bY : Fin K → Fin N₁ → ℝ := fun k r ↦ match e.symm r with
    | none => 0
    | some ⟨k', j', m⟩ => if k' = k then bias k' j' m else 0
  let wY2 : Fin K → Matrix (Fin (N + 1)) (Fin N₁) ℝ := fun k ↦
    Matrix.of fun j r ↦ match e.symm r with
      | none => 0
      | some ⟨k', j', m⟩ => if k' = k ∧ j' = j then c k' j' m else 0
  let θ : BelNetParams d K (N + 1) N₁ := ⟨qDir, wY1, wY2, bX, bY⟩
  have hproj : ∀ (y : EuclideanSpace ℝ (Fin (N + 1))) (k : Fin K) (j : Fin (N + 1)),
      θ.projVec aY (y : Fin (N + 1) → ℝ) k j =
        ∑ m : Fin (M k j), c k j m * aY (⟪ω k j m, y⟫_ℝ + bias k j m) := by
    intro y k j
    rw [BelNetParams.projVec_apply, Matrix.mulVec, dotProduct]
    let term : Idx → ℝ := fun idx ↦ match idx with
      | none => 0
      | some ⟨k', j', m⟩ =>
          (if k' = k ∧ j' = j then c k' j' m else 0) *
            aY ((∑ l : Fin (N + 1), (if k' = k then ω k' j' m l else 0) * y l) +
              (if k' = k then bias k' j' m else 0))
    have hsum : (∑ r : Fin N₁,
        (θ.wY2 k) j r * aY ((θ.wY1 k).mulVec (y : Fin (N + 1) → ℝ) r + θ.bY k r)) =
        ∑ idx : Idx, term idx := by
      refine (Fintype.sum_equiv e term _ fun idx ↦ ?_).symm
      rcases idx with _ | ⟨k', j', m⟩
      · simp [term, θ, wY2]
      · simp [term, θ, wY1, wY2, bY, Matrix.mulVec, dotProduct]
    rw [hsum, Fintype.sum_option]
    simp only [term, zero_add, Fintype.sum_sigma]
    rw [Fintype.sum_eq_single k (fun k' hk' ↦ ?_)]
    · rw [Fintype.sum_eq_single j (fun j' hj' ↦ ?_)]
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [↓reduceIte, and_self]; congr 3; rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun l _ ↦ by simp [mul_comm]
      · exact Finset.sum_eq_zero fun m _ ↦ by simp [hj']
    · exact Finset.sum_eq_zero fun p _ ↦ by simp [hk']
  refine ⟨N₁, hN₁, θ, rfl, rfl, fun y hy k j ↦ ?_⟩
  rw [hproj y k j, abs_sub_comm]; exact happrox k j ⟨y, hy⟩

/-- Uniform Tauber–Wiener BelNet operator approximation across arbitrary sensor discretizations
(Section 3, lines 291–305): for any compact family `K_y` of injective `(N + 1)`-sensor grids, any
compact prediction domain `K_x ⊆ ℝ^d`, any coefficient-bounded family `V ⊆ degreeLE ℝ N`, and any
Tauber–Wiener projection activation `aY`, a single trained `BelNetParams d K (N + 1) N₁` uniformly
approximates the exact continuum integral $\int_a^b \kappa(x, t) u(t)\, dt$ within `ε` for all
$y \in K_y$, $u \in V$, and $x \in K_x$. -/
theorem belNet_uniform_lagrange_approx {d K N : ℕ} {a b : ℝ} (hab : a ≤ b)
    (p : Fin K → ℝ → ℝ) (hp : ∀ k, ContinuousOn (p k) (Set.Icc a b))
    {K_y : Set (EuclideanSpace ℝ (Fin (N + 1)))} (hKy : IsCompact K_y)
    (hKy_inj : ∀ y ∈ K_y, Function.Injective (y : Fin (N + 1) → ℝ))
    {aX aY : ℝ → ℝ} (haX : Continuous aX) (haY : Real.IsTauberWiener aY)
    (qDir : Fin K → EuclideanSpace ℝ (Fin d)) (bX : Fin K → ℝ)
    {K_x : Set (EuclideanSpace ℝ (Fin d))} (hKx : IsCompact K_x)
    {V : Set ℝ[X]} (hV_deg : ∀ u ∈ V, u ∈ Polynomial.degreeLE ℝ N)
    (hV_bdd : ∃ M_u : ℝ, ∀ u ∈ V, ∀ i : ℕ, |u.coeff i| ≤ M_u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N₁ : ℕ) (_ : 0 < N₁) (θ : BelNetParams d K (N + 1) N₁),
      θ.qDir = qDir ∧ θ.bX = bX ∧
      ∀ y ∈ K_y, ∀ u ∈ V, ∀ x ∈ K_x,
        |θ.eval aX aY id (y : Fin (N + 1) → ℝ) (fun t ↦ u.eval t) x -
          ∫ t in Set.Icc a b,
            separableKernel p (fun k w ↦ aX (⟪qDir k, w⟫_ℝ + bX k)) x t * u.eval t| < ε := by
  have hq_bdd : ∀ k : Fin K, ∃ C : ℝ, ∀ x ∈ K_x, |aX (⟪qDir k, x⟫_ℝ + bX k)| ≤ C := fun k ↦ by
    obtain ⟨C, hC⟩ := (hKx.image (by fun_prop :
      Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ |aX (⟪qDir k, x⟫_ℝ + bX k)|)).bddAbove
    exact ⟨C, fun x hx ↦ hC ⟨x, hx, rfl⟩⟩
  choose C hC using hq_bdd
  let M_q : ℝ := ∑ k : Fin K, max (C k) 0
  have hMq_nonneg : 0 ≤ M_q := Finset.sum_nonneg fun k _ ↦ le_max_right _ _
  have hMq : ∀ k : Fin K, ∀ x ∈ K_x, |aX (⟪qDir k, x⟫_ℝ + bX k)| ≤ M_q := fun k x hx ↦
    (hC k x hx).trans ((le_max_left _ _).trans
      (Finset.single_le_sum (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ k)))
  have hy_bdd : ∀ j : Fin (N + 1), ∃ D : ℝ, ∀ y ∈ K_y, |y j| ≤ D := fun j ↦ by
    obtain ⟨D, hD⟩ := (hKy.image (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.abs).bddAbove
    exact ⟨D, fun y hy ↦ hD ⟨y, hy, rfl⟩⟩
  choose D hD using hy_bdd
  let R_y : ℝ := 1 + ∑ j : Fin (N + 1), max (D j) 0
  have hRy_one : 1 ≤ R_y := le_add_of_nonneg_right
    (Finset.sum_nonneg fun j _ ↦ le_max_right _ _)
  have hRy : ∀ y ∈ K_y, ∀ j : Fin (N + 1), |y j| ≤ R_y := fun y hy j ↦
    le_add_of_nonneg_of_le zero_le_one ((hD j y hy).trans ((le_max_left _ _).trans
      (Finset.single_le_sum (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ j))))
  obtain ⟨M_u, hMu⟩ := hV_bdd
  let M_u' : ℝ := max M_u 0
  have hMu'_nonneg : 0 ≤ M_u' := le_max_right _ _
  have hMu' : ∀ u ∈ V, ∀ i : ℕ, |u.coeff i| ≤ M_u' := fun u hu i ↦
    (hMu u hu i).trans (le_max_left _ _)
  let S : ℝ := (K : ℝ) * M_q * ((N + 1 : ℝ) ^ 2 * M_u' * R_y ^ N)
  have hS_nonneg : 0 ≤ S := by positivity
  let B : ℝ := 1 + S
  have hB_pos : 0 < B := by positivity
  let δ : ℝ := ε / B
  have hδ_pos : 0 < δ := div_pos hε hB_pos
  obtain ⟨N₁, hN₁, θ, hqDir, hbX, hproj⟩ :=
    belNet_projVec_uniform_lagrange_approx hab p hp hKy hKy_inj haY qDir bX hδ_pos
  refine ⟨N₁, hN₁, θ, hqDir, hbX, fun y hy u hu x hx ↦ ?_⟩
  let q : Fin K → EuclideanSpace ℝ (Fin d) → ℝ := fun k w ↦ aX (⟪qDir k, w⟫_ℝ + bX k)
  have hint := linearBelNetEval_lagrangeQuadWeight_eq_integral hab p
    (fun k ↦ (hp k).integrableOn_Icc) q (y : Fin (N + 1) → ℝ) (hKy_inj y hy) u (hV_deg u hu) x
  have hu_eval : ∀ j : Fin (N + 1), |u.eval (y j)| ≤ (N + 1 : ℝ) * M_u' * R_y ^ N := fun j ↦ by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le
      (Polynomial.natDegree_le_iff_degree_le.mpr (Polynomial.mem_degreeLE.mp (hV_deg u hu))))]
    calc |∑ i ∈ Finset.range (N + 1), u.coeff i * (y j) ^ i|
        ≤ ∑ i ∈ Finset.range (N + 1), |u.coeff i| * |y j| ^ i := by
          simpa [abs_mul, abs_pow] using Finset.abs_sum_le_sum_abs
            (fun i ↦ u.coeff i * (y j) ^ i) (Finset.range (N + 1))
      _ ≤ ∑ _i ∈ Finset.range (N + 1), M_u' * R_y ^ N := Finset.sum_le_sum fun i hi ↦
          mul_le_mul (hMu' u hu i) ((pow_le_pow_left₀ (abs_nonneg _) (hRy y hy j) i).trans
            (pow_le_pow_right₀ hRy_one (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
            (by positivity) hMu'_nonneg
      _ = (N + 1 : ℝ) * M_u' * R_y ^ N := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
  have heval_sub : θ.eval aX aY id (y : Fin (N + 1) → ℝ) (fun t ↦ u.eval t) x -
      ∫ t in Set.Icc a b, separableKernel p q x t * u.eval t =
      ∑ k : Fin K, q k x * ∑ j : Fin (N + 1),
        (θ.projVec aY (y : Fin (N + 1) → ℝ) k j -
          lagrangeQuadWeight a b (p k) (y : Fin (N + 1) → ℝ) j) * u.eval (y j) := by
    rw [← hint, BelNetParams.eval_def, linearBelNetEval_apply, hqDir, hbX, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [q, id]
    rw [← θ.projVec_def, dotProduct, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heval_sub]
  calc |∑ k : Fin K, q k x * ∑ j : Fin (N + 1),
        (θ.projVec aY (y : Fin (N + 1) → ℝ) k j -
          lagrangeQuadWeight a b (p k) (y : Fin (N + 1) → ℝ) j) * u.eval (y j)|
      ≤ ∑ k : Fin K, |q k x| * ∑ j : Fin (N + 1),
          |θ.projVec aY (y : Fin (N + 1) → ℝ) k j -
            lagrangeQuadWeight a b (p k) (y : Fin (N + 1) → ℝ) j| * |u.eval (y j)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun j ↦
          (θ.projVec aY (y : Fin (N + 1) → ℝ) k j -
            lagrangeQuadWeight a b (p k) (y : Fin (N + 1) → ℝ) j) * u.eval (y j)) Finset.univ
    _ ≤ ∑ _k : Fin K, M_q * ∑ _j : Fin (N + 1), δ * ((N + 1 : ℝ) * M_u' * R_y ^ N) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul (hMq k x hx)
          (Finset.sum_le_sum fun j _ ↦
            mul_le_mul (le_of_lt (hproj y hy k j)) (hu_eval j) (abs_nonneg _) hδ_pos.le)
          (Finset.sum_nonneg fun _ _ ↦ by positivity) hMq_nonneg
    _ = S * δ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one, S]
        ring
    _ < B * δ := mul_lt_mul_of_pos_right (lt_one_add S) hδ_pos
    _ = ε := mul_div_cancel₀ ε hB_pos.ne'

/-! ### 3. Printed Lagrange product counterexample (Section 3, line 294) -/

/-- Literal printed product $\prod_{l \neq j} \frac{t - y_j}{y_j - y_l}$ with numerator $t - y_j$
in place of $t - y_l$. -/
noncomputable def literalLagrangeBasis {N : ℕ} (y : Fin (N + 1) → ℝ)
    (j : Fin (N + 1)) (t : ℝ) : ℝ :=
  ∏ l ∈ Finset.univ.erase j, (t - y j) / (y j - y l)

/-- Definitional unfolding of `literalLagrangeBasis`. -/
theorem literalLagrangeBasis_def {N : ℕ} (y : Fin (N + 1) → ℝ) (j : Fin (N + 1)) (t : ℝ) :
    literalLagrangeBasis y j t =
      ∏ l ∈ Finset.univ.erase j, (t - y j) / (y j - y l) := by rfl

/-- Counterexample on $I = [0, 1]$, $N = 1$, distinct nodes $(y_0, y_1) = (0, 1) \subset [0, 1]$,
strictly positive integrable weight $p_k \equiv 1$, and constant polynomial
$u = 1 \in \mathbb{P}_1$: the true integral equals $1$, whereas the quadrature sum formed from
`literalLagrangeBasis` equals $-1$. -/
theorem literalLagrangeBasis_quadrature_counterexample :
    let y : Fin 2 → ℝ := ![0, 1]
    let pk : ℝ → ℝ := fun _ ↦ 1
    let u : ℝ[X] := 1
    (0 : ℝ) < 1 ∧ Function.Injective y ∧ (∀ j : Fin 2, y j ∈ Set.Icc (0 : ℝ) 1) ∧
      ((∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < pk t) ∧ IntegrableOn pk (Set.Icc (0 : ℝ) 1) volume) ∧
      u ∈ Polynomial.degreeLE ℝ 1 ∧ (∫ t in (0 : ℝ)..1, pk t * u.eval t) = 1 ∧
      (∑ j : Fin 2, u.eval (y j) * ∫ t in (0 : ℝ)..1, literalLagrangeBasis y j t * pk t) = -1 ∧
      (∫ t in (0 : ℝ)..1, pk t * u.eval t) ≠
        ∑ j : Fin 2, u.eval (y j) * ∫ t in (0 : ℝ)..1, literalLagrangeBasis y j t * pk t := by
  dsimp only
  have hinj : Function.Injective (![(0 : ℝ), 1] : Fin 2 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j; all_goals first | rfl | norm_num at hij
  have hy_mem : ∀ j : Fin 2, (![(0 : ℝ), 1] : Fin 2 → ℝ) j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
    fin_cases j <;> simp
  have hu_deg : (1 : ℝ[X]) ∈ Polynomial.degreeLE ℝ 1 := by
    rw [Polynomial.mem_degreeLE, Polynomial.degree_one]; exact zero_le_one
  have hint_lhs : (∫ t in (0 : ℝ)..1, (1 : ℝ) * (1 : ℝ[X]).eval t) = 1 := by simp
  have h0 : ∀ t : ℝ, literalLagrangeBasis ![(0 : ℝ), 1] 0 t * 1 = -t := fun t ↦ by
    have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [literalLagrangeBasis_def, herase, Finset.prod_singleton]; norm_num; ring
  have h1 : ∀ t : ℝ, literalLagrangeBasis ![(0 : ℝ), 1] 1 t * 1 = t - 1 := fun t ↦ by
    have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [literalLagrangeBasis_def, herase, Finset.prod_singleton]; norm_num
  have hid : (∫ t in (0 : ℝ)..1, t) = 1 / 2 := by
    simpa only [pow_one] using (show (∫ t in (0 : ℝ)..1, t ^ 1) = 1 / 2 by
      rw [integral_pow]; norm_num)
  have hint_rhs : (∑ j : Fin 2, (1 : ℝ[X]).eval (![(0 : ℝ), 1] j) *
      ∫ t in (0 : ℝ)..1, literalLagrangeBasis ![(0 : ℝ), 1] j t * 1) = -1 := by
    rw [Fin.sum_univ_two]; simp only [Polynomial.eval_one, one_mul, h0, h1]
    have hi0 : (∫ t in (0 : ℝ)..1, -t) = -(1 / 2 : ℝ) := by rw [intervalIntegral.integral_neg, hid]
    have hi1 : (∫ t in (0 : ℝ)..1, (t - 1)) = -(1 / 2 : ℝ) := by
      rw [intervalIntegral.integral_sub (continuous_id'.intervalIntegrable 0 1)
        intervalIntegrable_const, hid, intervalIntegral.integral_const]; norm_num
    rw [hi0, hi1]; norm_num
  refine ⟨zero_lt_one, hinj, hy_mem, ⟨fun _ _ ↦ zero_lt_one, by simp⟩, hu_deg,
    hint_lhs, hint_rhs, by rw [hint_lhs, hint_rhs]; norm_num⟩

/-! ### 4. Intended-domain non-vacuity witnesses -/

/-- Non-vacuity witness for sensor-independent Lagrange quadrature on $\mathbb{P}_2$: two
disjoint non-uniform 3-sensor grids in $[0, 1]$ (`![0, 1/4, 1]` and `![1/5, 1/2, 9/10]`) yield
the exact same `linearBelNetEval` output $(7 / 3) x + 15 / 4$ on $u(t) = t^2 + 2 t + 1$. -/
theorem lagrangeQuad_degree_two_disjoint_sensors_witness (x : ℝ) :
    let y₁ : Fin 3 → ℝ := ![0, 1 / 4, 1]
    let y₂ : Fin 3 → ℝ := ![1 / 5, 1 / 2, 9 / 10]
    let p : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun t ↦ t + 1]
    let q : Fin 2 → ℝ → ℝ := ![fun z ↦ z, fun _ ↦ 1]
    let u : ℝ[X] := Polynomial.X ^ 2 + 2 * Polynomial.X + 1
    Function.Injective y₁ ∧ Function.Injective y₂ ∧ (∀ i j : Fin 3, y₁ i ≠ y₂ j) ∧
      u ∈ Polynomial.degreeLE ℝ 2 ∧
      linearBelNetEval q (fun k ↦ lagrangeQuadWeight 0 1 (p k) y₁) y₁ (fun t ↦ u.eval t) x =
        linearBelNetEval q (fun k ↦ lagrangeQuadWeight 0 1 (p k) y₂) y₂ (fun t ↦ u.eval t) x ∧
      linearBelNetEval q (fun k ↦ lagrangeQuadWeight 0 1 (p k) y₁) y₁ (fun t ↦ u.eval t) x =
        (7 / 3 : ℝ) * x + 15 / 4 := by
  dsimp only
  have hy₁ : Function.Injective (![(0 : ℝ), 1 / 4, 1] : Fin 3 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j; all_goals first | rfl | norm_num at hij
  have hy₂ : Function.Injective (![(1 / 5 : ℝ), 1 / 2, 9 / 10] : Fin 3 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j; all_goals first | rfl | norm_num at hij
  have hdisj : ∀ i j : Fin 3,
      (![(0 : ℝ), 1 / 4, 1] : Fin 3 → ℝ) i ≠ (![(1 / 5 : ℝ), 1 / 2, 9 / 10] : Fin 3 → ℝ) j :=
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num
  have hu : (Polynomial.X ^ 2 + 2 * Polynomial.X + 1 : ℝ[X]) ∈ Polynomial.degreeLE ℝ 2 := by
    rw [Polynomial.mem_degreeLE]; compute_degree!
  let p : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun t ↦ t + 1]
  let q : Fin 2 → ℝ → ℝ := ![fun z ↦ z, fun _ ↦ 1]
  let u : ℝ[X] := Polynomial.X ^ 2 + 2 * Polynomial.X + 1
  have hp : ∀ k : Fin 2, IntegrableOn (p k) (Set.Icc (0 : ℝ) 1) volume := fun k ↦ by
    fin_cases k
    · simp [p]
    · change IntegrableOn (fun t : ℝ ↦ t + 1) (Set.Icc (0 : ℝ) 1) volume
      exact (continuousOn_id.add continuousOn_const).integrableOn_Icc
  have hcongr := linearBelNetEval_lagrangeQuadWeight_congr (zero_le_one' ℝ) p hp q
    ![0, 1 / 4, 1] ![1 / 5, 1 / 2, 9 / 10] hy₁ hy₂ u hu x
  have hval : linearBelNetEval q (fun k ↦ lagrangeQuadWeight 0 1 (p k) ![0, 1 / 4, 1])
      ![0, 1 / 4, 1] (fun t ↦ u.eval t) x = (7 / 3 : ℝ) * x + 15 / 4 := by
    rw [linearBelNetEval_lagrangeQuadWeight_eq_integral (zero_le_one' ℝ) p hp q
      ![0, 1 / 4, 1] hy₁ u hu x,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
    have hfun : (fun t : ℝ ↦ separableKernel p q x t * u.eval t) =
        fun t : ℝ ↦ t ^ 3 + (x + 3) * t ^ 2 + (2 * x + 3) * t + (x + 1) := by
      ext t; simp [separableKernel_apply, Fin.sum_univ_two, p, q, u]; ring
    have hi3 : IntervalIntegrable (fun t : ℝ ↦ t ^ 3) volume (0 : ℝ) 1 :=
      (continuous_pow 3).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ (x + 3) * t ^ 2) volume (0 : ℝ) 1 :=
      ((continuous_pow 2).const_mul (x + 3)).intervalIntegrable 0 1
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ (2 * x + 3) * t) volume (0 : ℝ) 1 :=
      (continuous_id.const_mul (2 * x + 3)).intervalIntegrable 0 1
    rw [hfun, intervalIntegral.integral_add (hi3.add hi2 |>.add hi1) intervalIntegrable_const,
      intervalIntegral.integral_add (hi3.add hi2) hi1, intervalIntegral.integral_add hi3 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    have hp3 : (∫ t in (0 : ℝ)..1, t ^ 3) = 1 / 4 := by rw [integral_pow]; norm_num
    have hp2 : (∫ t in (0 : ℝ)..1, t ^ 2) = 1 / 3 := by rw [integral_pow]; norm_num
    have hp1 : (∫ t in (0 : ℝ)..1, t) = 1 / 2 := by
      simpa only [pow_one] using (show (∫ t in (0 : ℝ)..1, t ^ 1) = 1 / 2 by
        rw [integral_pow]; norm_num)
    rw [hp3, hp2, hp1]; ring
  exact ⟨hy₁, hy₂, hdisj, hu, hcongr, hval⟩

/-- Joint intended-domain non-vacuity witness for `belNet_uniform_lagrange_approx` with
`Real.tanh` activations over a continuum `K_y` of injective 2-sensor grids in $[0, 1]$. -/
theorem belNet_uniform_lagrange_approx_witness :
    let K_y : Set (EuclideanSpace ℝ (Fin 2)) :=
      (fun s : ℝ ↦ WithLp.toLp 2 ![0, s]) '' Set.Icc (1 / 2 : ℝ) 1
    let K_x : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let V : Set ℝ[X] := (fun c : ℝ ↦ Polynomial.X + Polynomial.C c) '' Set.Icc (0 : ℝ) 1
    let p : Fin 1 → ℝ → ℝ := ![fun t ↦ t + 1]
    let qDir : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![1] ]
    IsCompact K_y ∧ (∀ y ∈ K_y, Function.Injective (y : Fin 2 → ℝ)) ∧
      IsCompact K_x ∧ (∀ u ∈ V, u ∈ Polynomial.degreeLE ℝ 1) ∧
      ∃ (N₁ : ℕ) (_ : 0 < N₁) (θ : BelNetParams 1 1 2 N₁),
        ∀ y ∈ K_y, ∀ u ∈ V, ∀ x ∈ K_x,
          |θ.eval Real.tanh Real.tanh id (y : Fin 2 → ℝ) (fun t ↦ u.eval t) x -
            ∫ t in Set.Icc (0 : ℝ) 1,
              separableKernel p (fun k w ↦ Real.tanh (⟪qDir k, w⟫_ℝ)) x t * u.eval t| <
            1 / 100 := by
  dsimp only
  let embed : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ WithLp.toLp 2 ![0, s]
  have hembed : Continuous embed := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ by fin_cases i <;> first | exact continuous_const | exact continuous_id)
  have hKy : IsCompact (embed '' Set.Icc (1 / 2 : ℝ) 1) := isCompact_Icc.image hembed
  have hKy_inj : ∀ y ∈ embed '' Set.Icc (1 / 2 : ℝ) 1, Function.Injective (y : Fin 2 → ℝ) := by
    rintro _ ⟨s, ⟨hs, _⟩, rfl⟩ i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · simp [embed] at hij; linarith
    · simp [embed] at hij; linarith
    · rfl
  have hKx : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    isCompact_closedBall 0 1
  let V : Set ℝ[X] := (fun c : ℝ ↦ Polynomial.X + Polynomial.C c) '' Set.Icc (0 : ℝ) 1
  have hV_deg : ∀ u ∈ V, u ∈ Polynomial.degreeLE ℝ 1 := by
    rintro _ ⟨c, _, rfl⟩; rw [Polynomial.mem_degreeLE]; compute_degree!
  have hV_bdd : ∃ M_u : ℝ, ∀ u ∈ V, ∀ i : ℕ, |u.coeff i| ≤ M_u := by
    refine ⟨1, ?_⟩
    rintro _ ⟨c, ⟨hc₀, hc₁⟩, rfl⟩ i
    simp only [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
    rcases i with _ | _ | i
    · simpa [abs_of_nonneg hc₀] using hc₁
    · simp
    · simp
  have hp : ∀ k : Fin 1, ContinuousOn ((![fun t : ℝ ↦ t + 1] : Fin 1 → ℝ → ℝ) k)
      (Set.Icc (0 : ℝ) 1) := fun k ↦ by
    fin_cases k; exact continuousOn_id.add continuousOn_const
  have htanh : Continuous Real.tanh := by
    rw [show Real.tanh = fun t ↦ Real.sinh t / Real.cosh t from funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh fun t ↦ (Real.cosh_pos t).ne'
  obtain ⟨N₁, hN₁, θ, _, _, happrox⟩ := belNet_uniform_lagrange_approx (zero_le_one' ℝ)
    ![fun t ↦ t + 1] hp hKy hKy_inj htanh Real.isTauberWiener_tanh
    ![WithLp.toLp 2 ![1] ] 0 hKx hV_deg hV_bdd (by norm_num : (0 : ℝ) < 1 / 100)
  refine ⟨hKy, hKy_inj, hKx, hV_deg, N₁, hN₁, θ, fun y hy u hu x hx ↦ ?_⟩
  simpa using happrox y hy u hu x hx

end Papers.arxiv_2212_07336
