module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Buijsman, "Solvable random matrix
   ensemble with a logarithmic weakly confining potential", arXiv:2211.07594 (v1),
   https://arxiv.org/abs/2211.07594, DOI: https://doi.org/10.1103/PhysRevE.107.034107. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Distributions.Cauchy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Coulomb Gas Picture and Lorentzian Equilibrium Density (`arXiv:2211.07594v1`, Section 2)

This module formalizes Section 2 (`sec: Coulomb`) of Wouter Buijsman, *"Solvable random matrix
ensemble with a logarithmic weakly confining potential"* (`arXiv:2211.07594v1`).

## Main definitions and results

* `logConfiningPotential`: the weakly confining logarithmic potential
  `V(x) = (β * N / 2) * log (1 + x ^ 2)` (Eq. `eq: V`), together with positivity, evenness,
  derivative `β * N * x / (1 + x ^ 2)`, and asymptotic approximation `β * N * log |x|` as
  `|x| → ∞`.
* `coulombEnergy`, `coulombBoltzmannWeight`: the $N$-particle Coulomb gas potential energy and
  Boltzmann weight `exp (-β * V(x₁, ..., xₙ))` (Eqs. `eq: Px`, `eq: pot`), rewritten as a product
  over ordered pairs `i < j` and differentiated to obtain the discrete saddle-point equilibrium
  condition.
* `printedCoulombEnergy`: explicit counterexamples demonstrating that the printed `+ (1 / 2)`
  sign in Eq. (`eq: pot`) gives an attractive interaction `|x₀ - x₁| ^ (-β)` and reverses the
  sign of the saddle-point force.
* `lorentzianDensity`: the equilibrium Lorentzian (Cauchy) eigenvalue density
  `ρ_N(x) = N / (π * (1 + x ^ 2)) = N * cauchyPDFReal 0 1 x`, its total mass `N`, and its
  Cauchy principal-value Hilbert transform solving the continuum saddle-point equation
  (Eqs. `eq: V-rho`–(82)).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2211_07594

open scoped Topology

/-! ### 1. Logarithmic weakly confining potential -/

/-- The logarithmic weakly confining potential `V(x) = (β * N / 2) * log (1 + x ^ 2)`
(Eq. `eq: V` of `arXiv:2211.07594v1`). -/
@[expose] noncomputable def logConfiningPotential (N : ℕ) (β x : ℝ) : ℝ :=
  (β * (N : ℝ) / 2) * Real.log (1 + x ^ 2)

/-- Unapplied definitional equality for `logConfiningPotential`. -/
theorem logConfiningPotential_def :
    logConfiningPotential = fun (N : ℕ) (β x : ℝ) ↦ (β * (N : ℝ) / 2) * Real.log (1 + x ^ 2) :=
  rfl

/-- Pointwise evaluation of `logConfiningPotential`. -/
@[simp]
theorem logConfiningPotential_apply (N : ℕ) (β x : ℝ) :
    logConfiningPotential N β x = (β * (N : ℝ) / 2) * Real.log (1 + x ^ 2) :=
  rfl

/-- The logarithmic confining potential vanishes at the origin. -/
theorem logConfiningPotential_zero (N : ℕ) (β : ℝ) :
    logConfiningPotential N β 0 = 0 := by
  simp

/-- For `0 ≤ β`, the logarithmic confining potential is everywhere nonnegative. -/
theorem logConfiningPotential_nonneg {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) (x : ℝ) :
    0 ≤ logConfiningPotential N β x := by
  have h1 : 0 ≤ β * (N : ℝ) / 2 := by positivity
  have h2 : 0 ≤ Real.log (1 + x ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg x])
  exact mul_nonneg h1 h2

/-- For `0 < β`, `0 < N`, and `x ≠ 0`, the logarithmic confining potential is strictly positive. -/
theorem logConfiningPotential_pos {N : ℕ} (hN : 0 < N) {β : ℝ} (hβ : 0 < β) {x : ℝ}
    (hx : x ≠ 0) : 0 < logConfiningPotential N β x := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 : 0 < β * (N : ℝ) / 2 := by positivity
  have h2 : 0 < Real.log (1 + x ^ 2) := Real.log_pos (by nlinarith [sq_pos_of_ne_zero hx])
  exact mul_pos h1 h2

/-- The logarithmic confining potential is an even function of `x`. -/
theorem logConfiningPotential_neg (N : ℕ) (β x : ℝ) :
    logConfiningPotential N β (-x) = logConfiningPotential N β x := by
  simp [logConfiningPotential]

/-- The derivative of `logConfiningPotential N β` at `x` is `β * N * x / (1 + x ^ 2)`. -/
theorem hasDerivAt_logConfiningPotential (N : ℕ) (β x : ℝ) :
    HasDerivAt (logConfiningPotential N β) (β * (N : ℝ) * x / (1 + x ^ 2)) x := by
  have hsq : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).const_add (1 : ℝ))
  have hpos : 1 + x ^ 2 ≠ 0 := by positivity
  have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y ^ 2)) ((2 * x) / (1 + x ^ 2)) x :=
    hsq.log hpos
  have hmul := hlog.const_mul (β * (N : ℝ) / 2)
  convert hmul using 1
  · ext y
    simp [logConfiningPotential]
  · field_simp

/-- `logConfiningPotential N β` is everywhere differentiable on `ℝ`. -/
theorem differentiable_logConfiningPotential (N : ℕ) (β : ℝ) :
    Differentiable ℝ (logConfiningPotential N β) :=
  fun x ↦ (hasDerivAt_logConfiningPotential N β x).differentiableAt

/-- Explicit formula for `deriv (logConfiningPotential N β) x`. -/
theorem deriv_logConfiningPotential (N : ℕ) (β x : ℝ) :
    deriv (logConfiningPotential N β) x = β * (N : ℝ) * x / (1 + x ^ 2) :=
  (hasDerivAt_logConfiningPotential N β x).deriv

/-- Dividing the derivative of `logConfiningPotential N β` by `β ≠ 0` yields
`N * x / (1 + x ^ 2)`, the right-hand side of Eq. (`eq: V-rho`). -/
theorem inv_beta_mul_deriv_logConfiningPotential (N : ℕ) {β : ℝ} (hβ : β ≠ 0) (x : ℝ) :
    β⁻¹ * deriv (logConfiningPotential N β) x = (N : ℝ) * x / (1 + x ^ 2) := by
  rw [deriv_logConfiningPotential]
  field_simp

/-- Exact asymptotic decomposition for `x ≠ 0`:
`logConfiningPotential N β x - β * N * log |x| = (β * N / 2) * log (1 + x⁻¹ ^ 2)`. -/
theorem logConfiningPotential_sub_log_abs (N : ℕ) (β : ℝ) {x : ℝ} (hx : x ≠ 0) :
    logConfiningPotential N β x - β * (N : ℝ) * Real.log |x| =
      (β * (N : ℝ) / 2) * Real.log (1 + x⁻¹ ^ 2) := by
  have habs : |x| ≠ 0 := abs_ne_zero.mpr hx
  have h1 : 0 < |x| ^ 2 := sq_pos_of_ne_zero habs
  have h2 : 0 < 1 + x⁻¹ ^ 2 := by positivity
  have hprod : 1 + x ^ 2 = |x| ^ 2 * (1 + x⁻¹ ^ 2) := by
    rw [sq_abs]
    field_simp
    ring
  rw [logConfiningPotential_apply, hprod, Real.log_mul h1.ne' h2.ne', Real.log_pow]
  push_cast
  ring

/-- As `|x| → ∞` (along `Filter.cocompact ℝ`), `logConfiningPotential N β x - β * N * log |x|`
tends to `0`. -/
theorem tendsto_logConfiningPotential_sub_log_abs (N : ℕ) (β : ℝ) :
    Filter.Tendsto (fun x : ℝ ↦ logConfiningPotential N β x - β * (N : ℝ) * Real.log |x|)
      (Filter.cocompact ℝ) (nhds 0) := by
  have hnorm : Filter.Tendsto (fun x : ℝ ↦ ‖x‖) (Filter.cocompact ℝ) Filter.atTop :=
    tendsto_norm_cocompact_atTop
  have hinv : Filter.Tendsto (fun x : ℝ ↦ ‖x‖⁻¹) (Filter.cocompact ℝ) (nhds 0) :=
    tendsto_inv_atTop_zero.comp hnorm
  have harg : Filter.Tendsto (fun x : ℝ ↦ 1 + ‖x‖⁻¹ ^ 2) (Filter.cocompact ℝ) (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hinv.pow 2)
  have hlim : Filter.Tendsto (fun x : ℝ ↦ (β * (N : ℝ) / 2) * Real.log (1 + ‖x‖⁻¹ ^ 2))
      (Filter.cocompact ℝ) (nhds 0) := by
    have hlog : Filter.Tendsto (fun x : ℝ ↦ Real.log (1 + ‖x‖⁻¹ ^ 2))
        (Filter.cocompact ℝ) (nhds 0) := by
      simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp harg
    simpa using hlog.const_mul (β * (N : ℝ) / 2)
  refine hlim.congr' ?_
  filter_upwards [hnorm.eventually_gt_atTop 0] with x hx
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp hx.ne'
  rw [logConfiningPotential_sub_log_abs N β hx0, Real.norm_eq_abs, inv_pow |x| 2, sq_abs,
    ← inv_pow x 2]

/-! ### 2. Coulomb gas energy, Boltzmann weight, and discrete saddle-point equation -/

/-- Repulsive $N$-particle Coulomb gas potential energy (repaired Eq. `eq: pot` of
`arXiv:2211.07594v1`):
`V(x₁, ..., xₙ) = β⁻¹ * ∑ i, V (x i) - (1 / 2) * ∑ i, ∑ j ≠ i, log |x i - x j|`. -/
@[expose] noncomputable def coulombEnergy {N : ℕ} (V : ℝ → ℝ) (β : ℝ) (x : Fin N → ℝ) : ℝ :=
  β⁻¹ * ∑ i, V (x i) - (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i, Real.log |x i - x j|

/-- Unapplied definitional equality for `coulombEnergy`. -/
theorem coulombEnergy_def {N : ℕ} :
    @coulombEnergy N = fun V β x ↦
      β⁻¹ * ∑ i, V (x i) - (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i, Real.log |x i - x j| :=
  rfl

/-- Pointwise evaluation of `coulombEnergy`. -/
@[simp]
theorem coulombEnergy_apply {N : ℕ} (V : ℝ → ℝ) (β : ℝ) (x : Fin N → ℝ) :
    coulombEnergy V β x =
      β⁻¹ * ∑ i, V (x i) - (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i, Real.log |x i - x j| :=
  rfl

/-- Unnormalized Coulomb gas Boltzmann weight `exp (-β * V(x₁, ..., xₙ))`
(numerator of Eq. `eq: Px` of `arXiv:2211.07594v1`). -/
@[expose] noncomputable def coulombBoltzmannWeight {N : ℕ} (V : ℝ → ℝ) (β : ℝ)
    (x : Fin N → ℝ) : ℝ :=
  Real.exp (-β * coulombEnergy V β x)

/-- Unapplied definitional equality for `coulombBoltzmannWeight`. -/
theorem coulombBoltzmannWeight_def {N : ℕ} :
    @coulombBoltzmannWeight N = fun V β x ↦ Real.exp (-β * coulombEnergy V β x) :=
  rfl

/-- Pointwise evaluation of `coulombBoltzmannWeight`. -/
@[simp]
theorem coulombBoltzmannWeight_apply {N : ℕ} (V : ℝ → ℝ) (β : ℝ) (x : Fin N → ℝ) :
    coulombBoltzmannWeight V β x = Real.exp (-β * coulombEnergy V β x) :=
  rfl

/-- The Coulomb gas Boltzmann weight is everywhere nonnegative. -/
theorem coulombBoltzmannWeight_nonneg {N : ℕ} (V : ℝ → ℝ) (β : ℝ) (x : Fin N → ℝ) :
    0 ≤ coulombBoltzmannWeight V β x :=
  Real.exp_nonneg _

/-- The Coulomb gas Boltzmann weight is everywhere strictly positive. -/
theorem coulombBoltzmannWeight_pos {N : ℕ} (V : ℝ → ℝ) (β : ℝ) (x : Fin N → ℝ) :
    0 < coulombBoltzmannWeight V β x :=
  Real.exp_pos _

/-- Any symmetric off-diagonal double sum over `Fin N` equals twice the upper-triangular sum
over `i < j`. -/
private theorem sum_erase_eq_two_mul_sum_Ioi {N : ℕ} (f : Fin N → Fin N → ℝ)
    (hf : ∀ i j, f i j = f j i) :
    ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f i j =
      2 * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, f i j := by
  have hsplit : ∀ i : Fin N,
      ∑ j ∈ Finset.univ.erase i, f i j =
        (∑ j ∈ Finset.Iio i, f i j) + ∑ j ∈ Finset.Ioi i, f i j := by
    intro i
    have hunion : Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_Iio, Finset.mem_Ioi]
      exact ne_iff_lt_or_gt
    have hdisj : Disjoint (Finset.Iio i) (Finset.Ioi i) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_Iio, Finset.mem_Ioi] at hj1 hj2
      exact lt_asymm hj1 hj2
    rw [hunion, Finset.sum_union hdisj]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap :
      ∑ i : Fin N, ∑ j ∈ Finset.Iio i, f i j = ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, f i j := by
    calc
      ∑ i : Fin N, ∑ j ∈ Finset.Iio i, f i j
          = ∑ i : Fin N, ∑ j : Fin N, if j < i then f i j else 0 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hfil : Finset.Iio i = Finset.univ.filter (fun j : Fin N ↦ j < i) := by
                ext j
                simp
              rw [hfil, Finset.sum_filter]
      _ = ∑ j : Fin N, ∑ i : Fin N, if j < i then f i j else 0 := Finset.sum_comm
      _ = ∑ j : Fin N, ∑ i ∈ Finset.Ioi j, f j i := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hfil : Finset.Ioi j = Finset.univ.filter (fun i : Fin N ↦ j < i) := by
                ext i
                simp
              rw [hfil, Finset.sum_filter]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              split_ifs <;> simp [hf]
  rw [hswap, two_mul]

/-- Rewriting `coulombEnergy` in terms of ordered pairs `i < j`. -/
theorem coulombEnergy_eq_sum_Ioi {N : ℕ} (V : ℝ → ℝ) (β : ℝ) (x : Fin N → ℝ) :
    coulombEnergy V β x =
      β⁻¹ * ∑ i, V (x i) - ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, Real.log |x i - x j| := by
  rw [coulombEnergy_apply, sum_erase_eq_two_mul_sum_Ioi _ (fun i j ↦ by rw [abs_sub_comm])]
  ring

/-- For `β ≠ 0` and pairwise distinct particles `x`, the Coulomb gas Boltzmann weight factors
as `(∏ i, exp (-V (x i))) * ∏ i < j, |x i - x j| ^ β`, matching Eq. (`eq: P-Jacobi`). -/
theorem coulombBoltzmannWeight_eq_prod {N : ℕ} (V : ℝ → ℝ) {β : ℝ} (hβ : β ≠ 0)
    {x : Fin N → ℝ} (hx : Function.Injective x) :
    coulombBoltzmannWeight V β x =
      (∏ i, Real.exp (-V (x i))) * ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ β := by
  rw [coulombBoltzmannWeight_apply, coulombEnergy_eq_sum_Ioi]
  have hexp :
      -β * (β⁻¹ * ∑ i, V (x i) - ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, Real.log |x i - x j|) =
        (∑ i, (-V (x i))) + ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, β * Real.log |x i - x j| := by
    calc
      -β * (β⁻¹ * ∑ i, V (x i) - ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, Real.log |x i - x j|)
          = -(β * β⁻¹) * ∑ i, V (x i) +
              β * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, Real.log |x i - x j| := by ring
      _ = (∑ i, (-V (x i))) + ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, β * Real.log |x i - x j| := by
            rw [mul_inv_cancel₀ hβ, neg_one_mul, ← Finset.sum_neg_distrib, Finset.mul_sum]
            simp [Finset.mul_sum]
  rw [hexp, Real.exp_add, Real.exp_sum, Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
  have hpos : 0 < |x i - x j| := abs_sub_pos.mpr (hx.ne hij)
  rw [Real.rpow_def_of_pos hpos, mul_comm]

/-- Derivative of `t ↦ Real.log |t|` at any `y ≠ 0`. -/
private theorem hasDerivAt_log_abs {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.log |t|) y⁻¹ y := by
  rcases lt_trichotomy y 0 with hlt | rfl | hgt
  · have hneg : -y ≠ 0 := neg_ne_zero.mpr hy
    have hd : HasDerivAt (fun t : ℝ ↦ Real.log (-t)) ((-y)⁻¹ * (-1)) y :=
      (Real.hasDerivAt_log hneg).comp y (hasDerivAt_neg y)
    have hcongr : (fun t : ℝ ↦ Real.log |t|) =ᶠ[nhds y] (fun t : ℝ ↦ Real.log (-t)) := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      rw [abs_of_neg ht]
    convert hd.congr_of_eventuallyEq hcongr using 1
    field_simp
  · exact absurd rfl hy
  · have hd : HasDerivAt Real.log y⁻¹ y := Real.hasDerivAt_log hy
    have hcongr : (fun t : ℝ ↦ Real.log |t|) =ᶠ[nhds y] Real.log := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      rw [abs_of_pos ht]
    exact hd.congr_of_eventuallyEq hcongr

/-- Isolating the `t`-dependence of `coulombEnergy V β (Function.update x n t)` with respect to
coordinate `n`. -/
private theorem coulombEnergy_update_eq {N : ℕ} (V : ℝ → ℝ) (β : ℝ) (x : Fin N → ℝ)
    (n : Fin N) (t : ℝ) :
    coulombEnergy V β (Function.update x n t) =
      β⁻¹ * V t - ∑ m ∈ Finset.univ.erase n, Real.log |t - x m| +
        (β⁻¹ * ∑ i ∈ Finset.univ.erase n, V (x i) -
          (1 / 2 : ℝ) * ∑ i ∈ Finset.univ.erase n,
            ∑ j ∈ (Finset.univ.erase i).erase n, Real.log |x i - x j|) := by
  rw [coulombEnergy_apply]
  have hsumV :
      ∑ i, V (Function.update x n t i) = V t + ∑ i ∈ Finset.univ.erase n, V (x i) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hsumLog :
      ∑ i, ∑ j ∈ Finset.univ.erase i,
        Real.log |Function.update x n t i - Function.update x n t j| =
          2 * ∑ m ∈ Finset.univ.erase n, Real.log |t - x m| +
            ∑ i ∈ Finset.univ.erase n,
              ∑ j ∈ (Finset.univ.erase i).erase n, Real.log |x i - x j| := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)]
    have hdiag :
        ∑ j ∈ Finset.univ.erase n,
          Real.log |Function.update x n t n - Function.update x n t j| =
            ∑ m ∈ Finset.univ.erase n, Real.log |t - x m| := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Function.update_self, Function.update_of_ne (Finset.ne_of_mem_erase hm)]
    have hoff :
        ∑ i ∈ Finset.univ.erase n, ∑ j ∈ Finset.univ.erase i,
          Real.log |Function.update x n t i - Function.update x n t j| =
            (∑ m ∈ Finset.univ.erase n, Real.log |t - x m|) +
              ∑ i ∈ Finset.univ.erase n,
                ∑ j ∈ (Finset.univ.erase i).erase n, Real.log |x i - x j| := by
      have hinner : ∀ i ∈ Finset.univ.erase n,
          ∑ j ∈ Finset.univ.erase i,
            Real.log |Function.update x n t i - Function.update x n t j| =
              Real.log |t - x i| +
                ∑ j ∈ (Finset.univ.erase i).erase n, Real.log |x i - x j| := by
        intro i hi
        have hin : i ≠ n := Finset.ne_of_mem_erase hi
        have hmem : n ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hin.symm, Finset.mem_univ n⟩
        rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hmem,
          Function.update_of_ne hin, Function.update_self, abs_sub_comm (x i) t]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjn : j ≠ n := Finset.ne_of_mem_erase hj
        rw [Function.update_of_ne hjn]
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
    rw [hdiag, hoff]
    ring
  rw [hsumV, hsumLog]
  ring

/-- Partial derivative of `coulombEnergy V β` with respect to the `n`-th coordinate `x n`. -/
theorem hasDerivAt_coulombEnergy_update {N : ℕ} {V : ℝ → ℝ} {β : ℝ} {x : Fin N → ℝ}
    (hx : Function.Injective x) (n : Fin N) (hV : DifferentiableAt ℝ V (x n)) :
    HasDerivAt (fun t : ℝ ↦ coulombEnergy V β (Function.update x n t))
      (β⁻¹ * deriv V (x n) - ∑ m ∈ Finset.univ.erase n, (x n - x m)⁻¹) (x n) := by
  have h1 : HasDerivAt (fun t : ℝ ↦ β⁻¹ * V t) (β⁻¹ * deriv V (x n)) (x n) :=
    hV.hasDerivAt.const_mul β⁻¹
  have h2 : HasDerivAt (fun t : ℝ ↦ ∑ m ∈ Finset.univ.erase n, Real.log |t - x m|)
      (∑ m ∈ Finset.univ.erase n, (x n - x m)⁻¹) (x n) := by
    refine HasDerivAt.fun_sum fun m hm ↦ ?_
    have hmn : m ≠ n := Finset.ne_of_mem_erase hm
    have hne : x n - x m ≠ 0 := sub_ne_zero.mpr (hx.ne hmn.symm)
    have hcomp := (hasDerivAt_log_abs hne).comp (x n) ((hasDerivAt_id (x n)).sub_const (x m))
    convert hcomp using 1
    · ext t
      simp [sub_eq_add_neg]
    · ring
  have h3 := (h1.sub h2).add_const
    (β⁻¹ * ∑ i ∈ Finset.univ.erase n, V (x i) -
      (1 / 2 : ℝ) * ∑ i ∈ Finset.univ.erase n,
        ∑ j ∈ (Finset.univ.erase i).erase n, Real.log |x i - x j|)
  have heq : (fun t : ℝ ↦ coulombEnergy V β (Function.update x n t)) =
      fun t : ℝ ↦ β⁻¹ * V t - ∑ m ∈ Finset.univ.erase n, Real.log |t - x m| +
        (β⁻¹ * ∑ i ∈ Finset.univ.erase n, V (x i) -
          (1 / 2 : ℝ) * ∑ i ∈ Finset.univ.erase n,
            ∑ j ∈ (Finset.univ.erase i).erase n, Real.log |x i - x j|) :=
    funext (coulombEnergy_update_eq V β x n)
  rwa [heq]

/-- Value of the `n`-th partial derivative of `coulombEnergy V β` at `x`. -/
theorem deriv_coulombEnergy_update {N : ℕ} {V : ℝ → ℝ} {β : ℝ} {x : Fin N → ℝ}
    (hx : Function.Injective x) (n : Fin N) (hV : DifferentiableAt ℝ V (x n)) :
    deriv (fun t : ℝ ↦ coulombEnergy V β (Function.update x n t)) (x n) =
      β⁻¹ * deriv V (x n) - ∑ m ∈ Finset.univ.erase n, (x n - x m)⁻¹ :=
  (hasDerivAt_coulombEnergy_update hx n hV).deriv

/-- Discrete Coulomb gas saddle-point equilibrium equation (discrete precursor to
Eq. `eq: V-rho` of `arXiv:2211.07594v1`): for pairwise distinct particles `x` and a
potential `V` differentiable at `x n`, the `n`-th partial derivative of `coulombEnergy V β`
vanishes if and only if `∑ m ≠ n, (x n - x m)⁻¹ = β⁻¹ * deriv V (x n)`. -/
theorem coulomb_saddlePoint_iff {N : ℕ} {V : ℝ → ℝ} {β : ℝ} {x : Fin N → ℝ}
    (hx : Function.Injective x) (n : Fin N) (hV : DifferentiableAt ℝ V (x n)) :
    deriv (fun t : ℝ ↦ coulombEnergy V β (Function.update x n t)) (x n) = 0 ↔
      ∑ m ∈ Finset.univ.erase n, (x n - x m)⁻¹ = β⁻¹ * deriv V (x n) := by
  rw [deriv_coulombEnergy_update hx n hV, sub_eq_zero, eq_comm]

/-! #### Erratum witness for the sign printed in Eq. (`eq: pot`) -/

/-- Expression obtained from Eq. (`eq: pot`) of `arXiv:2211.07594v1` when the printed `+ (1 / 2)`
sign before the logarithmic pair interaction is taken literally (with diagonal terms `i = j`
omitted). -/
@[expose] noncomputable def printedCoulombEnergy {N : ℕ} (V : ℝ → ℝ) (β : ℝ)
    (x : Fin N → ℝ) : ℝ :=
  β⁻¹ * ∑ i, V (x i) + (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i, Real.log |x i - x j|

/-- Unapplied definitional equality for `printedCoulombEnergy`. -/
theorem printedCoulombEnergy_def {N : ℕ} :
    @printedCoulombEnergy N = fun V β x ↦
      β⁻¹ * ∑ i, V (x i) + (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i, Real.log |x i - x j| :=
  rfl

/-- Pointwise evaluation of `printedCoulombEnergy`. -/
@[simp]
theorem printedCoulombEnergy_apply {N : ℕ} (V : ℝ → ℝ) (β : ℝ) (x : Fin N → ℝ) :
    printedCoulombEnergy V β x =
      β⁻¹ * ∑ i, V (x i) + (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i, Real.log |x i - x j| :=
  rfl

/-- With the printed `+ (1 / 2)` sign, `exp (-β * printedCoulombEnergy V β x)` yields an
attractive factor `|x i - x j| ^ (-β)` rather than the repulsive `|x i - x j| ^ β` factor in
Eq. (`eq: P-Jacobi`). -/
theorem exp_neg_mul_printedCoulombEnergy {N : ℕ} (V : ℝ → ℝ) {β : ℝ} (hβ : β ≠ 0)
    {x : Fin N → ℝ} (hx : Function.Injective x) :
    Real.exp (-β * printedCoulombEnergy V β x) =
      (∏ i, Real.exp (-V (x i))) * ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ (-β) := by
  rw [printedCoulombEnergy_apply,
    sum_erase_eq_two_mul_sum_Ioi _ (fun i j ↦ by rw [abs_sub_comm])]
  have hexp :
      -β * (β⁻¹ * ∑ i, V (x i) + (1 / 2 : ℝ) * (2 * ∑ i : Fin N,
        ∑ j ∈ Finset.Ioi i, Real.log |x i - x j|)) =
      (∑ i, (-V (x i))) + ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (-β) * Real.log |x i - x j| := by
    calc
      -β * (β⁻¹ * ∑ i, V (x i) + (1 / 2 : ℝ) * (2 * ∑ i : Fin N,
        ∑ j ∈ Finset.Ioi i, Real.log |x i - x j|))
          = -(β * β⁻¹) * ∑ i, V (x i) +
              (-β) * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, Real.log |x i - x j| := by ring
      _ = (∑ i, (-V (x i))) + ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (-β) * Real.log |x i - x j| := by
            rw [mul_inv_cancel₀ hβ, neg_one_mul, ← Finset.sum_neg_distrib, Finset.mul_sum]
            simp [Finset.mul_sum]
  rw [hexp, Real.exp_add, Real.exp_sum, Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
  have hpos : 0 < |x i - x j| := abs_sub_pos.mpr (hx.ne hij)
  rw [Real.rpow_def_of_pos hpos, mul_comm]

/-- Concrete two-particle witness (`N = 2`, `β = 2`, `x = ![0, 1]`) showing that
`printedCoulombEnergy` yields the attractive factor `|x 0 - x 1| ^ (-2 : ℝ)`. -/
theorem printedCoulombEnergy_boltzmann_counterexample :
    Real.exp (-(2 : ℝ) *
      printedCoulombEnergy (logConfiningPotential 2 2) 2 (![0, 1] : Fin 2 → ℝ)) =
      (∏ i : Fin 2, Real.exp (-logConfiningPotential 2 2 ((![0, 1] : Fin 2 → ℝ) i))) *
        |((![0, 1] : Fin 2 → ℝ) 0) - ((![0, 1] : Fin 2 → ℝ) 1)| ^ (-2 : ℝ) := by
  have hinj : Function.Injective (![0, 1] : Fin 2 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  rw [exp_neg_mul_printedCoulombEnergy _ two_ne_zero hinj]
  congr 1
  rw [Fin.prod_univ_two]
  have hIoi0 : (Finset.Ioi (0 : Fin 2)) = {1} := by decide
  have hIoi1 : (Finset.Ioi (1 : Fin 2)) = ∅ := by decide
  rw [hIoi0, hIoi1, Finset.prod_singleton, Finset.prod_empty, mul_one]

/-- On the same two-particle witness `x = ![0, 1]` with `N = 2`, `β = 2`, the partial derivative
with respect to `x 0` of `printedCoulombEnergy` is `-1`, whereas the true repulsive
`coulombEnergy` has partial derivative `+1`. -/
theorem printedCoulombEnergy_saddlePoint_counterexample :
    deriv (fun t : ℝ ↦ printedCoulombEnergy (logConfiningPotential 2 2) 2
      (Function.update (![0, 1] : Fin 2 → ℝ) 0 t)) 0 = -1 ∧
    deriv (fun t : ℝ ↦ coulombEnergy (logConfiningPotential 2 2) 2
      (Function.update (![0, 1] : Fin 2 → ℝ) 0 t)) 0 = 1 := by
  have hinj : Function.Injective (![0, 1] : Fin 2 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hdiff : DifferentiableAt ℝ (logConfiningPotential 2 2) ((![0, 1] : Fin 2 → ℝ) 0) :=
    (differentiable_logConfiningPotential 2 2) _
  have h0 : ((![0, 1] : Fin 2 → ℝ) 0) = 0 := rfl
  have hd_true :
      HasDerivAt (fun t : ℝ ↦ coulombEnergy (logConfiningPotential 2 2) 2
        (Function.update (![0, 1] : Fin 2 → ℝ) 0 t)) 1 0 := by
    have hd := @hasDerivAt_coulombEnergy_update 2 (logConfiningPotential 2 2) 2
      (![0, 1] : Fin 2 → ℝ) hinj 0 hdiff
    rw [h0, deriv_logConfiningPotential] at hd
    have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    rw [herase, Finset.sum_singleton] at hd
    convert hd using 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hsum :
      HasDerivAt (fun t : ℝ ↦ ∑ i : Fin 2, logConfiningPotential 2 2
        (Function.update (![0, 1] : Fin 2 → ℝ) 0 t i)) 0 0 := by
    have heq :
        (fun t : ℝ ↦ ∑ i : Fin 2, logConfiningPotential 2 2
          (Function.update (![0, 1] : Fin 2 → ℝ) 0 t i)) =
        fun t : ℝ ↦ logConfiningPotential 2 2 t + logConfiningPotential 2 2 1 := by
      ext t
      rw [Fin.sum_univ_two]
      simp
    rw [heq]
    have hd := (hasDerivAt_logConfiningPotential 2 2 0).add_const (logConfiningPotential 2 2 1)
    simpa using hd
  have hd_printed :
      HasDerivAt (fun t : ℝ ↦ printedCoulombEnergy (logConfiningPotential 2 2) 2
        (Function.update (![0, 1] : Fin 2 → ℝ) 0 t)) (-1) 0 := by
    have hrel :
        (fun t : ℝ ↦ printedCoulombEnergy (logConfiningPotential 2 2) 2
          (Function.update (![0, 1] : Fin 2 → ℝ) 0 t)) =
        fun t : ℝ ↦
          (2 : ℝ) * ((2 : ℝ)⁻¹ * ∑ i : Fin 2, logConfiningPotential 2 2
            (Function.update (![0, 1] : Fin 2 → ℝ) 0 t i)) -
          coulombEnergy (logConfiningPotential 2 2) 2
            (Function.update (![0, 1] : Fin 2 → ℝ) 0 t) := by
      ext t
      simp only [printedCoulombEnergy_apply, coulombEnergy_apply]
      ring
    rw [hrel]
    have hd1 := (hsum.const_mul (2 : ℝ)⁻¹).const_mul (2 : ℝ)
    convert hd1.sub hd_true using 1
    norm_num
  exact ⟨hd_printed.deriv, hd_true.deriv⟩

/-! ### 3. Lorentzian equilibrium density and Cauchy principal-value Hilbert transform -/

/-- The Lorentzian (Cauchy) equilibrium eigenvalue density
`ρ_N(x) = N / (π * (1 + x ^ 2))` (Eq. (80) of `arXiv:2211.07594v1`). -/
@[expose] noncomputable def lorentzianDensity (N : ℕ) (x : ℝ) : ℝ :=
  (N : ℝ) / (Real.pi * (1 + x ^ 2))

/-- Unapplied definitional equality for `lorentzianDensity`. -/
theorem lorentzianDensity_def :
    lorentzianDensity = fun (N : ℕ) (x : ℝ) ↦ (N : ℝ) / (Real.pi * (1 + x ^ 2)) :=
  rfl

/-- Pointwise evaluation of `lorentzianDensity`. -/
@[simp]
theorem lorentzianDensity_apply (N : ℕ) (x : ℝ) :
    lorentzianDensity N x = (N : ℝ) / (Real.pi * (1 + x ^ 2)) :=
  rfl

/-- `lorentzianDensity N` equals `N` times the standard Cauchy density
`ProbabilityTheory.cauchyPDFReal 0 1`. -/
theorem lorentzianDensity_eq_mul_cauchyPDFReal (N : ℕ) (x : ℝ) :
    lorentzianDensity N x = (N : ℝ) * ProbabilityTheory.cauchyPDFReal 0 1 x := by
  rw [lorentzianDensity_apply, ProbabilityTheory.cauchyPDFReal_def]
  push_cast
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : 1 + x ^ 2 ≠ 0 := by positivity
  have h2 : (x - 0) ^ 2 + 1 ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- The Lorentzian density is everywhere nonnegative. -/
theorem lorentzianDensity_nonneg (N : ℕ) (x : ℝ) : 0 ≤ lorentzianDensity N x := by
  rw [lorentzianDensity_eq_mul_cauchyPDFReal]
  exact mul_nonneg (Nat.cast_nonneg N)
    (ProbabilityTheory.cauchyPDF_pos 0 one_ne_zero x).le

/-- For `0 < N`, the Lorentzian density is strictly positive on `ℝ`. -/
theorem lorentzianDensity_pos {N : ℕ} (hN : 0 < N) (x : ℝ) : 0 < lorentzianDensity N x := by
  rw [lorentzianDensity_eq_mul_cauchyPDFReal]
  exact mul_pos (Nat.cast_pos.mpr hN) (ProbabilityTheory.cauchyPDF_pos 0 one_ne_zero x)

/-- The Lorentzian density is an even function of `x`. -/
theorem lorentzianDensity_even (N : ℕ) (x : ℝ) :
    lorentzianDensity N (-x) = lorentzianDensity N x := by
  simp [lorentzianDensity]

/-- Value of the Lorentzian density at the origin `x = 0`. -/
theorem lorentzianDensity_zero (N : ℕ) :
    lorentzianDensity N 0 = (N : ℝ) / Real.pi := by
  simp [lorentzianDensity]

/-- `lorentzianDensity N` is Lebesgue integrable on `ℝ`. -/
theorem integrable_lorentzianDensity (N : ℕ) :
    MeasureTheory.Integrable (lorentzianDensity N) := by
  have heq : lorentzianDensity N = fun x ↦ (N : ℝ) * ProbabilityTheory.cauchyPDFReal 0 1 x :=
    funext (lorentzianDensity_eq_mul_cauchyPDFReal N)
  rw [heq]
  exact (ProbabilityTheory.integrable_cauchyPDFReal 0).const_mul (N : ℝ)

/-- Total mass normalization `∫ x, lorentzianDensity N x = N` (line 82 of
`arXiv:2211.07594v1`). -/
theorem integral_lorentzianDensity (N : ℕ) :
    ∫ x : ℝ, lorentzianDensity N x = (N : ℝ) := by
  have heq : lorentzianDensity N = fun x ↦ (N : ℝ) * ProbabilityTheory.cauchyPDFReal 0 1 x :=
    funext (lorentzianDensity_eq_mul_cauchyPDFReal N)
  rw [heq, MeasureTheory.integral_const_mul,
    ProbabilityTheory.integral_cauchyPDFReal_eq_one 0 one_ne_zero, mul_one]

/-- Symmetric truncated Hilbert transform on `[-R, R] \ (x - ε, x + ε)` (finite-cutoff
regularization of Eq. (76) of `arXiv:2211.07594v1`):
`hilbertTransformTrunc f x R ε = π⁻¹ * ∫ y in [-R, R] \ (x - ε, x + ε), f y / (x - y)`. -/
@[expose] noncomputable def hilbertTransformTrunc (f : ℝ → ℝ) (x R ε : ℝ) : ℝ :=
  Real.pi⁻¹ * ∫ y in Set.Icc (-R) R \ Set.Ioo (x - ε) (x + ε), f y / (x - y)

/-- Unapplied definitional equality for `hilbertTransformTrunc`. -/
theorem hilbertTransformTrunc_def :
    hilbertTransformTrunc = fun f x R ε ↦
      Real.pi⁻¹ * ∫ y in Set.Icc (-R) R \ Set.Ioo (x - ε) (x + ε), f y / (x - y) :=
  rfl

/-- Pointwise evaluation of `hilbertTransformTrunc`. -/
@[simp]
theorem hilbertTransformTrunc_apply (f : ℝ → ℝ) (x R ε : ℝ) :
    hilbertTransformTrunc f x R ε =
      Real.pi⁻¹ * ∫ y in Set.Icc (-R) R \ Set.Ioo (x - ε) (x + ε), f y / (x - y) :=
  rfl

/-- Cauchy principal-value Hilbert transform (Eq. (76) of `arXiv:2211.07594v1`), obtained by
first sending the outer cutoff `R → ∞` and then taking the symmetric principal-value limit
`ε → 0⁺`. -/
@[expose] noncomputable def hilbertTransformPV (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Filter.limUnder (𝓝[>] (0 : ℝ)) fun ε : ℝ ↦
    Filter.limUnder Filter.atTop fun R : ℝ ↦ hilbertTransformTrunc f x R ε

/-- Unapplied definitional equality for `hilbertTransformPV`. -/
theorem hilbertTransformPV_def :
    hilbertTransformPV = fun f x ↦
      Filter.limUnder (𝓝[>] (0 : ℝ)) fun ε : ℝ ↦
        Filter.limUnder Filter.atTop fun R : ℝ ↦ hilbertTransformTrunc f x R ε :=
  rfl

/-- Partial-fractions decomposition for the Cauchy kernel against `(1 + y ^ 2)⁻¹`. -/
private theorem inv_one_add_sq_div_sub_eq (x y : ℝ) (hyx : y ≠ x) :
    (1 + y ^ 2)⁻¹ / (x - y) =
      (1 + x ^ 2)⁻¹ * ((x - y)⁻¹ + x * (1 + y ^ 2)⁻¹ + y * (1 + y ^ 2)⁻¹) := by
  have hx : 1 + x ^ 2 ≠ 0 := by positivity
  have hy : 1 + y ^ 2 ≠ 0 := by positivity
  have hxy : x - y ≠ 0 := sub_ne_zero.mpr hyx.symm
  field_simp
  ring

/-- Antiderivative of `y ↦ (x - y)⁻¹ + x * (1 + y ^ 2)⁻¹ + y * (1 + y ^ 2)⁻¹` for `y ≠ x`. -/
private theorem hasDerivAt_cauchyKernelPrim (x y : ℝ) (hyx : y ≠ x) :
    HasDerivAt
      (fun z : ℝ ↦ -Real.log |x - z| + x * Real.arctan z + (1 / 2 : ℝ) * Real.log (1 + z ^ 2))
      ((x - y)⁻¹ + x * (1 + y ^ 2)⁻¹ + y * (1 + y ^ 2)⁻¹) y := by
  have hxy : x - y ≠ 0 := sub_ne_zero.mpr hyx.symm
  have h1 : HasDerivAt (fun z : ℝ ↦ -Real.log |x - z|) (x - y)⁻¹ y := by
    have hcomp := ((hasDerivAt_log_abs hxy).comp y ((hasDerivAt_id y).const_sub x)).neg
    convert hcomp using 1
    · ext z
      rfl
    · ring
  have h2 : HasDerivAt (fun z : ℝ ↦ x * Real.arctan z) (x * (1 + y ^ 2)⁻¹) y :=
    (Real.hasDerivAt_arctan' y).const_mul x
  have h3 : HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * Real.log (1 + z ^ 2))
      (y * (1 + y ^ 2)⁻¹) y := by
    have hsq : HasDerivAt (fun z : ℝ ↦ 1 + z ^ 2) (2 * y) y := by
      simpa using ((hasDerivAt_pow 2 y).const_add (1 : ℝ))
    have hy : 1 + y ^ 2 ≠ 0 := by positivity
    have hlog := (hsq.log hy).const_mul (1 / 2 : ℝ)
    convert hlog using 1
    ring
  exact (h1.add h2).add h3

/-- Continuity of `y ↦ (1 + y ^ 2)⁻¹` on `ℝ`. -/
private theorem continuous_inv_one_add_sq : Continuous (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) :=
  (continuous_const.add (continuous_pow 2)).inv₀
    (fun y ↦ ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg y)))

/-- Exact evaluation of `hilbertTransformTrunc (fun y ↦ (1 + y ^ 2)⁻¹) x R ε` for `0 < ε`
and `|x| + ε < R`. -/
theorem hilbertTransformTrunc_inv_one_add_sq (x R ε : ℝ) (hε : 0 < ε) (hR : |x| + ε < R) :
    hilbertTransformTrunc (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) x R ε =
      Real.pi⁻¹ * (1 + x ^ 2)⁻¹ *
        (Real.log ((R + x) / (R - x)) +
          x * (2 * Real.arctan R + Real.arctan (x - ε) - Real.arctan (x + ε)) +
          (1 / 2 : ℝ) * Real.log ((1 + (x - ε) ^ 2) / (1 + (x + ε) ^ 2))) := by
  have hx_lt : |x| < R - ε := by linarith
  have hx_abs := abs_lt.mp hx_lt
  have hR_left : -R < x - ε := by linarith [hx_abs.1]
  have hR_right : x + ε < R := by linarith [hx_abs.2]
  have hdom : Set.Icc (-R) R \ Set.Ioo (x - ε) (x + ε) =
      Set.Icc (-R) (x - ε) ∪ Set.Icc (x + ε) R := by
    ext y
    simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ioo, Set.mem_union]
    constructor
    · rintro ⟨⟨hy1, hy2⟩, hnot⟩
      by_cases hle : y ≤ x - ε
      · exact Or.inl ⟨hy1, hle⟩
      · push Not at hle
        exact Or.inr ⟨not_lt.mp fun hlt ↦ hnot ⟨hle, hlt⟩, hy2⟩
    · rintro (⟨hy1, hy2⟩ | ⟨hy1, hy2⟩)
      · exact ⟨⟨hy1, by linarith⟩, fun h ↦ by linarith [h.1]⟩
      · exact ⟨⟨by linarith, hy2⟩, fun h ↦ by linarith [h.2]⟩
  have hdisj : Disjoint (Set.Icc (-R) (x - ε)) (Set.Icc (x + ε) R) := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    linarith [hy1.2, hy2.1]
  have hcontL : ContinuousOn (fun y : ℝ ↦ (1 + y ^ 2)⁻¹ / (x - y)) (Set.Icc (-R) (x - ε)) :=
    continuous_inv_one_add_sq.continuousOn.div
      (continuous_const.sub continuous_id).continuousOn (fun y hy ↦ by linarith [hy.2])
  have hcontR : ContinuousOn (fun y : ℝ ↦ (1 + y ^ 2)⁻¹ / (x - y)) (Set.Icc (x + ε) R) :=
    continuous_inv_one_add_sq.continuousOn.div
      (continuous_const.sub continuous_id).continuousOn (fun y hy ↦ by linarith [hy.1])
  rw [hilbertTransformTrunc_apply, hdom,
    MeasureTheory.setIntegral_union hdisj measurableSet_Icc
      hcontL.integrableOn_Icc hcontR.integrableOn_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hR_left.le,
    ← intervalIntegral.integral_of_le hR_right.le]
  let F : ℝ → ℝ := fun z ↦
    -Real.log |x - z| + x * Real.arctan z + (1 / 2 : ℝ) * Real.log (1 + z ^ 2)
  have hFTC_L :
      ∫ y in (-R)..(x - ε), (1 + y ^ 2)⁻¹ / (x - y) =
        (1 + x ^ 2)⁻¹ * (F (x - ε) - F (-R)) := by
    have heq : Set.EqOn (fun y : ℝ ↦ (1 + y ^ 2)⁻¹ / (x - y))
        (fun y ↦ (1 + x ^ 2)⁻¹ * ((x - y)⁻¹ + x * (1 + y ^ 2)⁻¹ + y * (1 + y ^ 2)⁻¹))
        (Set.uIcc (-R) (x - ε)) := by
      intro y hy
      rw [Set.uIcc_of_le hR_left.le] at hy
      exact inv_one_add_sq_div_sub_eq x y (by linarith [hy.2])
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy ↦ ?_) ?_
    · rw [Set.uIcc_of_le hR_left.le] at hy
      exact hasDerivAt_cauchyKernelPrim x y (by linarith [hy.2])
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hR_left.le]
      refine ((ContinuousOn.inv₀ (continuous_const.sub continuous_id).continuousOn
        (fun y hy ↦ by dsimp at *; linarith [hy.2])).add ?_).add ?_
      · exact continuousOn_const.mul continuous_inv_one_add_sq.continuousOn
      · exact continuousOn_id.mul continuous_inv_one_add_sq.continuousOn
  have hFTC_R :
      ∫ y in (x + ε)..R, (1 + y ^ 2)⁻¹ / (x - y) =
        (1 + x ^ 2)⁻¹ * (F R - F (x + ε)) := by
    have heq : Set.EqOn (fun y : ℝ ↦ (1 + y ^ 2)⁻¹ / (x - y))
        (fun y ↦ (1 + x ^ 2)⁻¹ * ((x - y)⁻¹ + x * (1 + y ^ 2)⁻¹ + y * (1 + y ^ 2)⁻¹))
        (Set.uIcc (x + ε) R) := by
      intro y hy
      rw [Set.uIcc_of_le hR_right.le] at hy
      exact inv_one_add_sq_div_sub_eq x y (by linarith [hy.1])
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy ↦ ?_) ?_
    · rw [Set.uIcc_of_le hR_right.le] at hy
      exact hasDerivAt_cauchyKernelPrim x y (by linarith [hy.1])
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hR_right.le]
      refine ((ContinuousOn.inv₀ (continuous_const.sub continuous_id).continuousOn
        (fun y hy ↦ by dsimp at *; linarith [hy.1])).add ?_).add ?_
      · exact continuousOn_const.mul continuous_inv_one_add_sq.continuousOn
      · exact continuousOn_id.mul continuous_inv_one_add_sq.continuousOn
  rw [hFTC_L, hFTC_R]
  have hlog_Rx : Real.log ((R + x) / (R - x)) = Real.log (R + x) - Real.log (R - x) :=
    Real.log_div (by linarith [hx_abs.1]) (by linarith [hx_abs.2])
  have hlog_eps :
      Real.log ((1 + (x - ε) ^ 2) / (1 + (x + ε) ^ 2)) =
        Real.log (1 + (x - ε) ^ 2) - Real.log (1 + (x + ε) ^ 2) :=
    Real.log_div (by positivity) (by positivity)
  have habs1 : |x - (x - ε)| = ε := by
    rw [sub_sub_cancel, abs_of_pos hε]
  have habs2 : |x - (-R)| = R + x := by
    rw [sub_neg_eq_add, abs_of_pos (by linarith [hx_abs.1])]
    ring
  have habs3 : |x - R| = R - x := by
    rw [abs_sub_comm, abs_of_pos (by linarith [hx_abs.2])]
  have habs4 : |x - (x + ε)| = ε := by
    rw [sub_add_cancel_left, abs_neg, abs_of_pos hε]
  simp only [F, habs1, habs2, habs3, habs4, Real.arctan_neg, neg_sq, hlog_Rx, hlog_eps]
  ring

/-- Outer limit `R → ∞` for fixed `ε > 0` of
`hilbertTransformTrunc (fun y ↦ (1 + y ^ 2)⁻¹) x R ε`. -/
theorem tendsto_hilbertTransformTrunc_atTop (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun R : ℝ ↦ hilbertTransformTrunc (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) x R ε)
      Filter.atTop
      (nhds (Real.pi⁻¹ * (1 + x ^ 2)⁻¹ *
        (x * (Real.pi + Real.arctan (x - ε) - Real.arctan (x + ε)) +
          (1 / 2 : ℝ) * Real.log ((1 + (x - ε) ^ 2) / (1 + (x + ε) ^ 2))))) := by
  have hratio : Filter.Tendsto (fun R : ℝ ↦ (R + x) / (R - x)) Filter.atTop (nhds 1) := by
    have hrewrite :
        (fun R : ℝ ↦ (R + x) / (R - x)) =ᶠ[Filter.atTop]
          fun R : ℝ ↦ (1 + x * R⁻¹) / (1 - x * R⁻¹) := by
      filter_upwards [Filter.eventually_gt_atTop (max |x| 0)] with R hR
      have hR0 : R ≠ 0 := (lt_of_le_of_lt (le_max_right _ _) hR).ne'
      have hRx : R - x ≠ 0 := by
        have hx := abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) hR)
        linarith [hx.2]
      have h1x : 1 - x * R⁻¹ ≠ 0 := by
        intro hzero
        apply hRx
        calc
          R - x = R * (1 - x * R⁻¹) := by field_simp
          _ = 0 := by rw [hzero, mul_zero]
      field_simp
    refine Filter.Tendsto.congr' hrewrite.symm ?_
    have hnum : Filter.Tendsto (fun R : ℝ ↦ 1 + x * R⁻¹) Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.const_mul x)
    have hden : Filter.Tendsto (fun R : ℝ ↦ 1 - x * R⁻¹) Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.const_mul x)
    simpa [Pi.div_def] using hnum.div hden one_ne_zero
  have hlogR : Filter.Tendsto (fun R : ℝ ↦ Real.log ((R + x) / (R - x))) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
  have hatanR : Filter.Tendsto (fun R : ℝ ↦ 2 * Real.arctan R) Filter.atTop (nhds Real.pi) := by
    have h := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).const_mul 2
    convert h using 1
    ring
  have hcomb :
      Filter.Tendsto
        (fun R : ℝ ↦
          Real.pi⁻¹ * (1 + x ^ 2)⁻¹ *
            (Real.log ((R + x) / (R - x)) +
              x * (2 * Real.arctan R + Real.arctan (x - ε) - Real.arctan (x + ε)) +
              (1 / 2 : ℝ) * Real.log ((1 + (x - ε) ^ 2) / (1 + (x + ε) ^ 2))))
        Filter.atTop
        (nhds (Real.pi⁻¹ * (1 + x ^ 2)⁻¹ *
          (x * (Real.pi + Real.arctan (x - ε) - Real.arctan (x + ε)) +
            (1 / 2 : ℝ) * Real.log ((1 + (x - ε) ^ 2) / (1 + (x + ε) ^ 2))))) := by
    have h1 := hatanR.add (tendsto_const_nhds (x := Real.arctan (x - ε)))
    have h2 := h1.sub (tendsto_const_nhds (x := Real.arctan (x + ε)))
    have h3 := hlogR.add (h2.const_mul x)
    have h4 := (h3.add (tendsto_const_nhds
      (x := (1 / 2 : ℝ) * Real.log ((1 + (x - ε) ^ 2) / (1 + (x + ε) ^ 2))))).const_mul
      (Real.pi⁻¹ * (1 + x ^ 2)⁻¹)
    convert h4 using 2
    ring
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (|x| + ε)] with R hR
  exact (hilbertTransformTrunc_inv_one_add_sq x R ε hε hR).symm

/-- Inner principal-value limit `ε → 0⁺` for `hilbertTransformTrunc (fun y ↦ (1 + y ^ 2)⁻¹)`. -/
theorem tendsto_limUnder_hilbertTransformTrunc_nhdsGT (x : ℝ) :
    Filter.Tendsto
      (fun ε : ℝ ↦ Filter.limUnder Filter.atTop fun R : ℝ ↦
        hilbertTransformTrunc (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) x R ε)
      (𝓝[>] (0 : ℝ)) (nhds (x / (1 + x ^ 2))) := by
  have heq :
      (fun ε : ℝ ↦ Filter.limUnder Filter.atTop fun R : ℝ ↦
        hilbertTransformTrunc (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) x R ε) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦
        Real.pi⁻¹ * (1 + x ^ 2)⁻¹ *
          (x * (Real.pi + Real.arctan (x - ε) - Real.arctan (x + ε)) +
            (1 / 2 : ℝ) * Real.log ((1 + (x - ε) ^ 2) / (1 + (x + ε) ^ 2))) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (tendsto_hilbertTransformTrunc_atTop x hε).limUnder_eq
  refine Filter.Tendsto.congr' heq.symm ?_
  have hid : Filter.Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
  have hsub : Filter.Tendsto (fun ε : ℝ ↦ x - ε) (𝓝[>] (0 : ℝ)) (nhds x) := by
    simpa using (tendsto_const_nhds (x := x)).sub hid
  have hadd : Filter.Tendsto (fun ε : ℝ ↦ x + ε) (𝓝[>] (0 : ℝ)) (nhds x) := by
    simpa using (tendsto_const_nhds (x := x)).add hid
  have hatan1 : Filter.Tendsto (fun ε : ℝ ↦ Real.arctan (x - ε)) (𝓝[>] (0 : ℝ))
      (nhds (Real.arctan x)) :=
    Real.continuous_arctan.continuousAt.tendsto.comp hsub
  have hatan2 : Filter.Tendsto (fun ε : ℝ ↦ Real.arctan (x + ε)) (𝓝[>] (0 : ℝ))
      (nhds (Real.arctan x)) :=
    Real.continuous_arctan.continuousAt.tendsto.comp hadd
  have hnum : Filter.Tendsto (fun ε : ℝ ↦ 1 + (x - ε) ^ 2) (𝓝[>] (0 : ℝ)) (nhds (1 + x ^ 2)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hsub.pow 2)
  have hden : Filter.Tendsto (fun ε : ℝ ↦ 1 + (x + ε) ^ 2) (𝓝[>] (0 : ℝ)) (nhds (1 + x ^ 2)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hadd.pow 2)
  have hquot :
      Filter.Tendsto (fun ε : ℝ ↦ (1 + (x - ε) ^ 2) / (1 + (x + ε) ^ 2))
        (𝓝[>] (0 : ℝ)) (nhds 1) := by
    have hq : Filter.Tendsto (fun ε : ℝ ↦ (1 + (x - ε) ^ 2) / (1 + (x + ε) ^ 2))
        (𝓝[>] (0 : ℝ)) (nhds ((1 + x ^ 2) / (1 + x ^ 2))) :=
      hnum.div hden (by positivity : 1 + x ^ 2 ≠ 0)
    rwa [div_self (by positivity : 1 + x ^ 2 ≠ 0)] at hq
  have hlog : Filter.Tendsto (fun ε : ℝ ↦ Real.log ((1 + (x - ε) ^ 2) / (1 + (x + ε) ^ 2)))
      (𝓝[>] (0 : ℝ)) (nhds 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hquot
  have h1 := ((tendsto_const_nhds (x := Real.pi)).add hatan1).sub hatan2
  have h2 := (h1.const_mul x).add (hlog.const_mul (1 / 2 : ℝ))
  have h3 := h2.const_mul (Real.pi⁻¹ * (1 + x ^ 2)⁻¹)
  convert h3 using 2
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1x : 1 + x ^ 2 ≠ 0 := by positivity
  simp only [mul_zero, add_zero, add_sub_cancel_right]
  field_simp

/-- Exact Hilbert transform of `y ↦ (1 + y ^ 2)⁻¹` (Eq. (78) of `arXiv:2211.07594v1`):
`H[y ↦ (1 + y ^ 2)⁻¹](x) = x / (1 + x ^ 2)`. -/
theorem hilbertTransformPV_inv_one_add_sq (x : ℝ) :
    hilbertTransformPV (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) x = x / (1 + x ^ 2) :=
  (tendsto_limUnder_hilbertTransformTrunc_nhdsGT x).limUnder_eq

/-- Exact Hilbert transform of the standard Cauchy density `ProbabilityTheory.cauchyPDFReal 0 1`:
`H[cauchyPDFReal 0 1](x) = x / (π * (1 + x ^ 2))`. -/
theorem hilbertTransformPV_cauchyPDFReal (x : ℝ) :
    hilbertTransformPV (ProbabilityTheory.cauchyPDFReal 0 1) x = x / (Real.pi * (1 + x ^ 2)) := by
  have hinner :
      (fun ε : ℝ ↦ Filter.limUnder Filter.atTop fun R : ℝ ↦
        hilbertTransformTrunc (ProbabilityTheory.cauchyPDFReal 0 1) x R ε) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦ Real.pi⁻¹ * Filter.limUnder Filter.atTop fun R : ℝ ↦
        hilbertTransformTrunc (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) x R ε := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hR :
        (fun R : ℝ ↦ hilbertTransformTrunc (ProbabilityTheory.cauchyPDFReal 0 1) x R ε) =
        fun R : ℝ ↦ Real.pi⁻¹ * hilbertTransformTrunc (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) x R ε := by
      ext R
      simp only [hilbertTransformTrunc_apply, ProbabilityTheory.cauchyPDFReal_def,
        NNReal.coe_one, mul_one, sub_zero, one_pow]
      have hint :
          (∫ y in Set.Icc (-R) R \ Set.Ioo (x - ε) (x + ε),
            Real.pi⁻¹ * (y ^ 2 + 1)⁻¹ / (x - y)) =
          Real.pi⁻¹ * ∫ y in Set.Icc (-R) R \ Set.Ioo (x - ε) (x + ε),
            (1 + y ^ 2)⁻¹ / (x - y) := by
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun
          (measurableSet_Icc.diff measurableSet_Ioo) fun y _ ↦ ?_
        ring
      rw [hint]
    rw [hR, ((tendsto_hilbertTransformTrunc_atTop x hε).const_mul Real.pi⁻¹).limUnder_eq,
      (tendsto_hilbertTransformTrunc_atTop x hε).limUnder_eq]
  have htend :
      Filter.Tendsto
        (fun ε : ℝ ↦ Filter.limUnder Filter.atTop fun R : ℝ ↦
          hilbertTransformTrunc (ProbabilityTheory.cauchyPDFReal 0 1) x R ε)
        (𝓝[>] (0 : ℝ)) (nhds (Real.pi⁻¹ * (x / (1 + x ^ 2)))) :=
    ((tendsto_limUnder_hilbertTransformTrunc_nhdsGT x).const_mul Real.pi⁻¹).congr' hinner.symm
  dsimp only [hilbertTransformPV]
  rw [htend.limUnder_eq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1x : 1 + x ^ 2 ≠ 0 := by positivity
  field_simp

/-- Exact Hilbert transform of the Lorentzian density `lorentzianDensity N`
(Eqs. (76)–(80) of `arXiv:2211.07594v1`). -/
theorem hilbertTransformPV_lorentzianDensity (N : ℕ) (x : ℝ) :
    hilbertTransformPV (lorentzianDensity N) x = (N : ℝ) * x / (Real.pi * (1 + x ^ 2)) := by
  have hinner :
      (fun ε : ℝ ↦ Filter.limUnder Filter.atTop fun R : ℝ ↦
        hilbertTransformTrunc (lorentzianDensity N) x R ε) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦ ((N : ℝ) * Real.pi⁻¹) * Filter.limUnder Filter.atTop fun R : ℝ ↦
        hilbertTransformTrunc (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) x R ε := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hR :
        (fun R : ℝ ↦ hilbertTransformTrunc (lorentzianDensity N) x R ε) =
        fun R : ℝ ↦ ((N : ℝ) * Real.pi⁻¹) *
          hilbertTransformTrunc (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) x R ε := by
      ext R
      simp only [hilbertTransformTrunc_apply, lorentzianDensity_apply]
      have hint :
          (∫ y in Set.Icc (-R) R \ Set.Ioo (x - ε) (x + ε),
            (N : ℝ) / (Real.pi * (1 + y ^ 2)) / (x - y)) =
          ((N : ℝ) * Real.pi⁻¹) * ∫ y in Set.Icc (-R) R \ Set.Ioo (x - ε) (x + ε),
            (1 + y ^ 2)⁻¹ / (x - y) := by
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun
          (measurableSet_Icc.diff measurableSet_Ioo) fun y _ ↦ ?_
        field_simp
      rw [hint]
      ring
    rw [hR,
      ((tendsto_hilbertTransformTrunc_atTop x hε).const_mul ((N : ℝ) * Real.pi⁻¹)).limUnder_eq,
      (tendsto_hilbertTransformTrunc_atTop x hε).limUnder_eq]
  have htend :
      Filter.Tendsto
        (fun ε : ℝ ↦ Filter.limUnder Filter.atTop fun R : ℝ ↦
          hilbertTransformTrunc (lorentzianDensity N) x R ε)
        (𝓝[>] (0 : ℝ)) (nhds (((N : ℝ) * Real.pi⁻¹) * (x / (1 + x ^ 2)))) :=
    ((tendsto_limUnder_hilbertTransformTrunc_nhdsGT x).const_mul
      ((N : ℝ) * Real.pi⁻¹)).congr' hinner.symm
  dsimp only [hilbertTransformPV]
  rw [htend.limUnder_eq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1x : 1 + x ^ 2 ≠ 0 := by positivity
  field_simp

/-- Continuum saddle-point integral equation (Eq. `eq: V-rho` of `arXiv:2211.07594v1`):
for `β ≠ 0`, `π * H[ρ_N](x) = β⁻¹ * deriv (logConfiningPotential N β) x`. -/
theorem pi_mul_hilbertTransformPV_lorentzianDensity_eq_saddlePoint (N : ℕ) {β : ℝ}
    (hβ : β ≠ 0) (x : ℝ) :
    Real.pi * hilbertTransformPV (lorentzianDensity N) x =
      β⁻¹ * deriv (logConfiningPotential N β) x := by
  rw [hilbertTransformPV_lorentzianDensity, inv_beta_mul_deriv_logConfiningPotential N hβ]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Direct Cauchy principal-value formulation of Eq. (`eq: V-rho`) of `arXiv:2211.07594v1`:
`PV ∫_{-∞}^∞ ρ_N(y) / (x - y) dy = β⁻¹ * dV/dx`. -/
theorem pv_integral_lorentzianDensity_eq_saddlePoint (N : ℕ) {β : ℝ} (hβ : β ≠ 0) (x : ℝ) :
    (Filter.limUnder (𝓝[>] (0 : ℝ)) fun ε : ℝ ↦
      Filter.limUnder Filter.atTop fun R : ℝ ↦
        ∫ y in Set.Icc (-R) R \ Set.Ioo (x - ε) (x + ε),
          lorentzianDensity N y / (x - y)) =
      β⁻¹ * deriv (logConfiningPotential N β) x := by
  have hinner :
      (fun ε : ℝ ↦ Filter.limUnder Filter.atTop fun R : ℝ ↦
        ∫ y in Set.Icc (-R) R \ Set.Ioo (x - ε) (x + ε),
          lorentzianDensity N y / (x - y)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦ (N : ℝ) * Filter.limUnder Filter.atTop fun R : ℝ ↦
        hilbertTransformTrunc (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) x R ε := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hR :
        (fun R : ℝ ↦
          ∫ y in Set.Icc (-R) R \ Set.Ioo (x - ε) (x + ε), lorentzianDensity N y / (x - y)) =
        fun R : ℝ ↦ (N : ℝ) * hilbertTransformTrunc (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) x R ε := by
      ext R
      rw [hilbertTransformTrunc_apply]
      have hint :
          (∫ y in Set.Icc (-R) R \ Set.Ioo (x - ε) (x + ε),
            lorentzianDensity N y / (x - y)) =
          ((N : ℝ) * Real.pi⁻¹) * ∫ y in Set.Icc (-R) R \ Set.Ioo (x - ε) (x + ε),
            (1 + y ^ 2)⁻¹ / (x - y) := by
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun
          (measurableSet_Icc.diff measurableSet_Ioo) fun y _ ↦ ?_
        simp only [lorentzianDensity_apply]
        field_simp
      rw [hint]
      ring
    rw [hR, ((tendsto_hilbertTransformTrunc_atTop x hε).const_mul (N : ℝ)).limUnder_eq,
      (tendsto_hilbertTransformTrunc_atTop x hε).limUnder_eq]
  have htend :
      Filter.Tendsto
        (fun ε : ℝ ↦ Filter.limUnder Filter.atTop fun R : ℝ ↦
          ∫ y in Set.Icc (-R) R \ Set.Ioo (x - ε) (x + ε), lorentzianDensity N y / (x - y))
        (𝓝[>] (0 : ℝ)) (nhds ((N : ℝ) * (x / (1 + x ^ 2)))) :=
    ((tendsto_limUnder_hilbertTransformTrunc_nhdsGT x).const_mul (N : ℝ)).congr' hinner.symm
  rw [htend.limUnder_eq, inv_beta_mul_deriv_logConfiningPotential N hβ]
  ring

end Papers.arxiv_2211_07594
