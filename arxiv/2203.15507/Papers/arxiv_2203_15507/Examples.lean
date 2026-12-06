module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhagyashri Telsang, Seddik Djouadi,
   "Computation of Centroidal Voronoi Tessellations in High Dimensional spaces",
   arXiv:2203.15507v1, https://arxiv.org/abs/2203.15507. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_15507.ProductCVT
public import Papers.arxiv_2203_15507.Variational

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Density Factorizations, Concrete CVT Witnesses, Non-Uniqueness, and Independence Sharpness

Concrete instantiations of the product CVT construction from Sections 2–4 of Telsang and Djouadi,
*Computation of Centroidal Voronoi Tessellations in High Dimensional spaces* (`arXiv:2203.15507`),
together with intended-domain joint-hypothesis witnesses, 2D non-uniqueness (Fig. 2), and a
strictly positive counterexample proving necessity of density independence (Section 5), under
standard Lean axioms.

## Main definitions

- `gaussianDensity1D`, `diagGaussianDensity`: 1D and diagonal-covariance multivariate Gaussian
  probability densities (Sections 3–4).
- `expNegSqNorm`: isotropic exponential density $e^{-c \|x\|^2}$ (Section 4, $c = 10$).
- `coupledSquareDensity`: strictly positive smooth non-independent density
  $1 + \frac{1}{2}(x_1 - 1)(x_2 - 1)$ on $[0, 2]^2$ with constant uniform marginals.

## Main results

- `diagGaussianDensity_eq_prod`, `product_isCVT_diagGaussian`: factorization and high-dimensional
  CVT construction for diagonal-covariance multivariate Gaussians (Sections 3–4).
- `expNegSqNorm_eq_prod`, `product_isCVT_expNegSqNorm`: factorization and high-dimensional CVT
  construction for $e^{-c \|x\|^2}$ (Section 4).
- `isCVT_uniform_zero_fifteen_three`: concrete 1D uniform CVT on $[0, 15]$ with $N = 3$ (Fig. 1).
- `product_isCVT_rect_20_10_six`, `product_isCVT_cube_10_eight`: concrete 2D ($N = 6$) and 3D
  ($N = 8$) intended-domain witnesses of `product_isCVT` with exact quantization energies.
- `exists_four_distinct_six_generator_cvts_rect`: non-uniqueness of 6-generator CVTs on any
  rectangle $[0, a] \times [0, b]$ under uniform density (Fig. 2, Section 2.1).
- `not_isCVT_nonindependent_uniform_marginals`: sharpness theorem proving that independence of
  densities cannot be dropped from `product_isCVT` (Section 5).
- `nonconvex_minimizer_not_isCVT`: counterexample showing why convexity of $\Omega$ is necessary
  when generators are constrained to $\Omega$ (Section 2.1).
-/

public section

open Function MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2203_15507

/-! ### Diagonal-Covariance Gaussian and Isotropic Exponential Factorizations (Sections 3–4) -/

section DensityFactorizations

/-- One-dimensional Gaussian probability density $\mathcal{N}(\mu, \sigma^2)$ with mean `μ` and
standard deviation `σ`. -/
noncomputable def gaussianDensity1D (μ σ t : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-((t - μ) ^ 2) / (2 * σ ^ 2))

/-- Multivariate Gaussian density $\mathcal{N}(\mu, \mathrm{diag}(\sigma_1^2, \dots, \sigma_n^2))$
with mean vector `μ` and diagonal standard deviations `σ` (Sections 3–4). -/
noncomputable def diagGaussianDensity {n : ℕ} (μ σ : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((2 * Real.pi) ^ ((n : ℝ) / 2) * ∏ i : Fin n, σ i)⁻¹ *
    Real.exp (-(1 / 2) * ∑ i : Fin n, (x i - μ i) ^ 2 / (σ i) ^ 2)

/-- **Diagonal Gaussian factorization**: the diagonal-covariance multivariate Gaussian density
factors as the product of the 1D marginal Gaussian densities. -/
theorem diagGaussianDensity_eq_prod {n : ℕ} (μ σ : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    diagGaussianDensity μ σ x = ∏ i : Fin n, gaussianDensity1D (μ i) (σ i) (x i) := by
  unfold diagGaussianDensity gaussianDensity1D
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.prod_inv_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  have hsqrt : Real.sqrt (2 * Real.pi) ^ n = (2 * Real.pi) ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hpi]
    ring_nf
  have hexp :
      (-(1 / 2 : ℝ) * ∑ i : Fin n, (x i - μ i) ^ 2 / σ i ^ 2) =
        ∑ i : Fin n, -((x i - μ i) ^ 2) / (2 * σ i ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsqrt, hexp]

/-- **Product CVT for diagonal-covariance Gaussians (Sections 3–4)**: combining 1D CVTs for the
marginal Gaussians `gaussianDensity1D (μ i) (σ i)` on measurable `Ω i` produces a CVT for
`diagGaussianDensity μ σ` on `productRegion Ω`. -/
theorem product_isCVT_diagGaussian {n : ℕ} {N : Fin n → ℕ} {Ω : Fin n → Set ℝ}
    {μ σ : Fin n → ℝ} {z : ∀ i : Fin n, Fin (N i) → ℝ}
    (hΩ : ∀ i, MeasurableSet (Ω i))
    (hz : ∀ i, IsCVT (Ω i) (gaussianDensity1D (μ i) (σ i)) (z i)) :
    IsCVT (productRegion Ω) (diagGaussianDensity μ σ) (productGenerator z) :=
  (product_isCVT hΩ (fun x _ ↦ diagGaussianDensity_eq_prod μ σ x) hz).2.2

/-- Isotropic exponential density $\rho(x) = e^{-c \|x\|_2^2}$ on
`EuclideanSpace ℝ (Fin n)` (Section 4, with $c = 10$). -/
noncomputable def expNegSqNorm (c : ℝ) {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (-c * ‖x‖ ^ 2)

/-- **Isotropic exponential factorization**: $e^{-c \|x\|_2^2} = \prod_i e^{-c x_i^2}$. -/
theorem expNegSqNorm_eq_prod (c : ℝ) {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    expNegSqNorm c x = ∏ i : Fin n, Real.exp (-c * (x i) ^ 2) := by
  unfold expNegSqNorm
  rw [← Real.exp_sum, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

/-- **Product CVT for $e^{-c \|x\|^2}$ (Section 4)**: combining 1D CVTs for `t ↦ exp (-c * t ^ 2)`
on measurable `Ω i` yields a CVT for `expNegSqNorm c` on `productRegion Ω`. -/
theorem product_isCVT_expNegSqNorm {n : ℕ} {N : Fin n → ℕ} {Ω : Fin n → Set ℝ}
    {c : ℝ} {z : ∀ i : Fin n, Fin (N i) → ℝ}
    (hΩ : ∀ i, MeasurableSet (Ω i))
    (hz : ∀ i, IsCVT (Ω i) (fun t ↦ Real.exp (-c * t ^ 2)) (z i)) :
    IsCVT (productRegion Ω) (expNegSqNorm c) (productGenerator z) :=
  (product_isCVT hΩ (fun x _ ↦ expNegSqNorm_eq_prod c x) hz).2.2

end DensityFactorizations

/-! ### Concrete Intended-Domain Witnesses (Figs. 1–2 and Sections 3–4) -/

section ConcreteWitnesses

/-- **Fig. 1 uniform witness**: on `[0, 15]` under uniform density `1 / 15`, the 3-generator
configuration `(5/2, 15/2, 25/2)` is a 1D CVT. -/
theorem isCVT_uniform_zero_fifteen_three :
    IsCVT (Set.Icc (0 : ℝ) 15) (fun _ ↦ 1 / 15) ![(5 / 2 : ℝ), 15 / 2, 25 / 2] := by
  have hEq : uniformGenerators 0 15 3 = ![(5 / 2 : ℝ), 15 / 2, 25 / 2] := by
    funext j
    fin_cases j <;> simp only [uniformGenerators_eq, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> norm_num
  rw [← hEq]
  exact isCVT_uniform_Icc (by norm_num) (by norm_num) 3

/-- **2D intended-domain witness of `product_isCVT` (Section 3, `[0, 20] × [0, 10]`,
$N = 3 \times 2 = 6$)**: the 6-generator product grid is a CVT under uniform probability density
`1 / 200` with exact quantization energy `625 / 108`. -/
theorem product_isCVT_rect_20_10_six :
    let Ω : Fin 2 → Set ℝ := ![Set.Icc 0 20, Set.Icc 0 10]
    let N : Fin 2 → ℕ := ![3, 2]
    let z : ∀ i : Fin 2, Fin (N i) → ℝ :=
      Fin.cases (uniformGenerators 0 20 3) (Fin.cases (uniformGenerators 0 10 2) finZeroElim)
    IsCVT (productRegion Ω) (fun _ ↦ (1 / 200 : ℝ)) (productGenerator z) ∧
      energyK (productRegion Ω) (fun _ ↦ (1 / 200 : ℝ)) (productGenerator z) = 625 / 108 := by
  intro Ω N z
  let ρ_i : Fin 2 → ℝ → ℝ := ![fun _ ↦ (20 : ℝ)⁻¹, fun _ ↦ (10 : ℝ)⁻¹]
  have hΩ : ∀ i : Fin 2, MeasurableSet (Ω i) := by
    intro i; fin_cases i <;> exact measurableSet_Icc
  have h_indep : ∀ x ∈ productRegion Ω, (1 / 200 : ℝ) = ∏ i : Fin 2, ρ_i i (x i) := by
    intro _ _
    rw [Fin.prod_univ_two]
    simp only [ρ_i, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hz : ∀ i : Fin 2, IsCVT (Ω i) (ρ_i i) (z i) := by
    intro i
    fin_cases i
    · exact isCVT_uniform_Icc (by norm_num) (inv_ne_zero (by norm_num)) 3
    · exact isCVT_uniform_Icc (by norm_num) (inv_ne_zero (by norm_num)) 2
  have hcvt := (product_isCVT hΩ h_indep hz).2.2
  refine ⟨hcvt, ?_⟩
  have hN : ∀ i : Fin 2, 0 < N i := by intro i; fin_cases i <;> decide
  have hz_inj : ∀ i : Fin 2, Function.Injective (z i) := fun i ↦ (hz i).injective
  have hρ : ∀ i : Fin 2, IntegrableOn (ρ_i i) (Ω i) volume := by
    intro i; fin_cases i <;> exact continuousOn_const.integrableOn_Icc
  have hρx : ∀ i : Fin 2, IntegrableOn (fun t : ℝ ↦ t * ρ_i i t) (Ω i) volume := by
    intro i; fin_cases i <;> exact (continuousOn_id.mul continuousOn_const).integrableOn_Icc
  have hρ2 : ∀ i : Fin 2, IntegrableOn (fun t : ℝ ↦ ρ_i i t * t ^ 2) (Ω i) volume := by
    intro i; fin_cases i <;>
      exact (continuousOn_const.mul (continuousOn_id.pow 2)).integrableOn_Icc
  have hprob : ∀ i : Fin 2, ∫ t in Ω i, ρ_i i t = 1 := by
    intro i
    fin_cases i <;> simp [Ω, ρ_i]
  rw [energyK_productGenerator_of_probDensity hN hΩ h_indep hz_inj hρ hρx hρ2 hprob,
    Fin.sum_univ_two]
  have h0 : energyK (Ω 0) (ρ_i 0) (z 0) = (20 : ℝ)⁻¹ * (20 - 0) ^ 3 / (12 * (3 : ℝ) ^ 2) :=
    energyK_uniform_Icc (by norm_num) (by norm_num)
  have h1 : energyK (Ω 1) (ρ_i 1) (z 1) = (10 : ℝ)⁻¹ * (10 - 0) ^ 3 / (12 * (2 : ℝ) ^ 2) :=
    energyK_uniform_Icc (by norm_num) (by norm_num)
  rw [h0, h1]
  norm_num

/-- **3D intended-domain witness of `product_isCVT` (Section 4, `[0, 10]³`, $N = 2^3 = 8$)**:
the 8-generator product grid is a CVT under uniform probability density `1 / 1000` with exact
quantization energy `25 / 4`. -/
theorem product_isCVT_cube_10_eight :
    let Ω : Fin 3 → Set ℝ := fun _ ↦ Set.Icc 0 10
    let N : Fin 3 → ℕ := fun _ ↦ 2
    let z : ∀ i : Fin 3, Fin (N i) → ℝ := fun _ ↦ uniformGenerators 0 10 2
    IsCVT (productRegion Ω) (fun _ ↦ (1 / 1000 : ℝ)) (productGenerator z) ∧
      energyK (productRegion Ω) (fun _ ↦ (1 / 1000 : ℝ)) (productGenerator z) = 25 / 4 := by
  intro Ω N z
  let ρ_i : Fin 3 → ℝ → ℝ := fun _ _ ↦ (10 : ℝ)⁻¹
  have hΩ : ∀ i : Fin 3, MeasurableSet (Ω i) := fun _ ↦ measurableSet_Icc
  have h_indep : ∀ x ∈ productRegion Ω, (1 / 1000 : ℝ) = ∏ i : Fin 3, ρ_i i (x i) := by
    intro _ _
    simp only [ρ_i, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hz : ∀ i : Fin 3, IsCVT (Ω i) (ρ_i i) (z i) := fun _ ↦
    isCVT_uniform_Icc (by norm_num) (inv_ne_zero (by norm_num)) 2
  refine ⟨(product_isCVT hΩ h_indep hz).2.2, ?_⟩
  have hprob : ∀ i : Fin 3, ∫ t in Ω i, ρ_i i t = 1 := fun _ ↦ by
    simp [Ω, ρ_i]
  rw [energyK_productGenerator_of_probDensity (fun _ ↦ by decide) hΩ h_indep
    (fun i ↦ (hz i).injective)
    (fun _ ↦ continuousOn_const.integrableOn_Icc)
    (fun _ ↦ (continuousOn_id.mul continuousOn_const).integrableOn_Icc)
    (fun _ ↦ (continuousOn_const.mul (continuousOn_id.pow 2)).integrableOn_Icc)
    hprob]
  have hterm : ∀ r : Fin 3,
      energyK (Ω r) (ρ_i r) (z r) = (10 : ℝ)⁻¹ * (10 - 0) ^ 3 / (12 * (2 : ℝ) ^ 2) := fun _ ↦
    energyK_uniform_Icc (by norm_num) (by norm_num)
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-! ### Non-Uniqueness of 6-Generator CVTs on a Rectangle in $\mathbb{R}^2$ (Fig. 2) -/

private noncomputable def rectGridGen (a b : ℝ) (n₁ n₂ : ℕ) :
    ∀ i : Fin 2, Fin ((![n₁, n₂] : Fin 2 → ℕ) i) → ℝ :=
  Fin.cases (uniformGenerators 0 a n₁) (Fin.cases (uniformGenerators 0 b n₂) finZeroElim)

private noncomputable def rectGridCVT (a b : ℝ) (n₁ n₂ : ℕ) :
    Fin (∏ i : Fin 2, (![n₁, n₂] : Fin 2 → ℕ) i) → EuclideanSpace ℝ (Fin 2) :=
  productGenerator (rectGridGen a b n₁ n₂)

private lemma isCVT_rectGridCVT {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : c ≠ 0)
    (n₁ n₂ : ℕ) :
    IsCVT (productRegion ![Set.Icc 0 a, Set.Icc 0 b]) (fun _ ↦ c) (rectGridCVT a b n₁ n₂) := by
  let ρ_i : Fin 2 → ℝ → ℝ := ![fun _ ↦ c, fun _ ↦ 1]
  have hΩ : ∀ i : Fin 2, MeasurableSet ((![Set.Icc 0 a, Set.Icc 0 b] : Fin 2 → Set ℝ) i) := by
    intro i; fin_cases i <;> exact measurableSet_Icc
  have h_indep : ∀ x ∈ productRegion ![Set.Icc 0 a, Set.Icc 0 b],
      c = ∏ i : Fin 2, ρ_i i (x i) := by
    intro _ _
    rw [Fin.prod_univ_two]
    simp [ρ_i]
  have hz : ∀ i : Fin 2,
      IsCVT ((![Set.Icc 0 a, Set.Icc 0 b] : Fin 2 → Set ℝ) i) (ρ_i i)
        (rectGridGen a b n₁ n₂ i) := by
    intro i
    fin_cases i
    · exact isCVT_uniform_Icc ha hc n₁
    · exact isCVT_uniform_Icc hb one_ne_zero n₂
  exact (product_isCVT hΩ h_indep hz).2.2

private lemma rectGridCVT_first_coord_ge {a b : ℝ} (ha : 0 < a) {n₁ n₂ : ℕ}
    (k : Fin (∏ i : Fin 2, (![n₁, n₂] : Fin 2 → ℕ) i)) :
    a / (2 * (n₁ : ℝ)) ≤ rectGridCVT a b n₁ n₂ k 0 := by
  let j : Fin n₁ := indexMatrix ![n₁, n₂] 0 k
  rw [rectGridCVT, productGenerator_apply]
  change a / (2 * (n₁ : ℝ)) ≤ uniformGenerators 0 a n₁ j
  rw [uniformGenerators_eq]
  have hn1 : (0 : ℝ) < n₁ := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) j.2)
  have hj0 : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
  have hfrac : 1 / (2 * (n₁ : ℝ)) ≤ (2 * (j.1 : ℝ) + 1) / (2 * (n₁ : ℝ)) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  nlinarith [show a / (2 * (n₁ : ℝ)) = 1 / (2 * (n₁ : ℝ)) * a by ring]

private lemma rectGridCVT_first_coord_zero {a b : ℝ} {n₁ n₂ : ℕ}
    (h1 : 0 < n₁) (h2 : 0 < n₂) :
    ∃ k, rectGridCVT a b n₁ n₂ k 0 = a / (2 * (n₁ : ℝ)) := by
  let m : ∀ i : Fin 2, Fin ((![n₁, n₂] : Fin 2 → ℕ) i) :=
    Fin.cases ⟨0, h1⟩ (Fin.cases ⟨0, h2⟩ finZeroElim)
  refine ⟨(multiIndexEquiv ![n₁, n₂]).symm m, ?_⟩
  rw [rectGridCVT, productGenerator_apply, indexMatrix_eq, Equiv.apply_symm_apply]
  change uniformGenerators 0 a n₁ ⟨0, h1⟩ = a / (2 * (n₁ : ℝ))
  rw [uniformGenerators_eq]
  simp only [Nat.cast_zero, mul_zero, zero_add, sub_zero]
  ring

private lemma rectGridCVT_range_ne_of_lt {a b : ℝ} (ha : 0 < a) {n₁ n₂ m₁ m₂ : ℕ}
    (h1 : 0 < n₁) (h2 : 0 < n₂) (hlt : m₁ < n₁) (hm1 : 0 < m₁) :
    Set.range (rectGridCVT a b n₁ n₂) ≠ Set.range (rectGridCVT a b m₁ m₂) := by
  intro hEq
  obtain ⟨k, hk⟩ := rectGridCVT_first_coord_zero (a := a) (b := b) h1 h2
  have hmem : rectGridCVT a b n₁ n₂ k ∈ Set.range (rectGridCVT a b m₁ m₂) := hEq ▸ ⟨k, rfl⟩
  obtain ⟨l, hl⟩ := hmem
  have hge := rectGridCVT_first_coord_ge (a := a) (b := b) ha l
  have h0 : rectGridCVT a b m₁ m₂ l 0 = a / (2 * (n₁ : ℝ)) := by
    rw [hl, hk]
  rw [h0] at hge
  have hlt' : (m₁ : ℝ) < (n₁ : ℝ) := Nat.cast_lt.mpr hlt
  have hm1' : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr hm1
  have hn1' : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr h1
  have hstrict : a / (2 * (n₁ : ℝ)) < a / (2 * (m₁ : ℝ)) :=
    div_lt_div_of_pos_left ha (by positivity) (by linarith)
  linarith

/-- **Non-uniqueness of 6-generator CVTs in $\mathbb{R}^2$ (Section 2.1, Fig. 2)**:
on any rectangle $[0, a] \times [0, b]$ ($a, b > 0$) with uniform density `c ≠ 0`, there exist
four 6-generator CVTs (`6 × 1`, `3 × 2`, `2 × 3`, `1 × 6`) whose generator sets are pairwise
distinct. -/
theorem exists_four_distinct_six_generator_cvts_rect {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : c ≠ 0) :
    ∃ z₁ z₂ z₃ z₄ : Fin 6 → EuclideanSpace ℝ (Fin 2),
      IsCVT (productRegion ![Set.Icc 0 a, Set.Icc 0 b]) (fun _ ↦ c) z₁ ∧
      IsCVT (productRegion ![Set.Icc 0 a, Set.Icc 0 b]) (fun _ ↦ c) z₂ ∧
      IsCVT (productRegion ![Set.Icc 0 a, Set.Icc 0 b]) (fun _ ↦ c) z₃ ∧
      IsCVT (productRegion ![Set.Icc 0 a, Set.Icc 0 b]) (fun _ ↦ c) z₄ ∧
      Set.range z₁ ≠ Set.range z₂ ∧ Set.range z₁ ≠ Set.range z₃ ∧
      Set.range z₁ ≠ Set.range z₄ ∧ Set.range z₂ ≠ Set.range z₃ ∧
      Set.range z₂ ≠ Set.range z₄ ∧ Set.range z₃ ≠ Set.range z₄ := by
  let z₁ : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ rectGridCVT a b 6 1 (Fin.cast (by decide) k)
  let z₂ : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ rectGridCVT a b 3 2 (Fin.cast (by decide) k)
  let z₃ : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ rectGridCVT a b 2 3 (Fin.cast (by decide) k)
  let z₄ : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ rectGridCVT a b 1 6 (Fin.cast (by decide) k)
  have hcast_cvt : ∀ (n₁ n₂ : ℕ) (heq : 6 = ∏ i : Fin 2, (![n₁, n₂] : Fin 2 → ℕ) i),
      IsCVT (productRegion ![Set.Icc 0 a, Set.Icc 0 b]) (fun _ ↦ c)
        (fun k : Fin 6 ↦ rectGridCVT a b n₁ n₂ (Fin.cast heq k)) := by
    intro n₁ n₂ heq
    have hbase := isCVT_rectGridCVT ha hb hc n₁ n₂
    rw [isCVT_iff] at hbase ⊢
    intro k
    have hcell :
        openVoronoiRegion (productRegion ![Set.Icc 0 a, Set.Icc 0 b])
            (fun j : Fin 6 ↦ rectGridCVT a b n₁ n₂ (Fin.cast heq j)) k =
          openVoronoiRegion (productRegion ![Set.Icc 0 a, Set.Icc 0 b])
            (rectGridCVT a b n₁ n₂) (Fin.cast heq k) := by
      ext x
      simp only [mem_openVoronoiRegion_iff]
      refine and_congr_right fun _ ↦ ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
      · have hne : Fin.cast heq.symm j ≠ k := fun h' ↦
          hj (by rw [← h']; simp)
        simpa using h (Fin.cast heq.symm j) hne
      · exact h (Fin.cast heq j) (fun h' ↦ hj (Fin.cast_injective heq h'))
    rw [hcell]
    exact hbase (Fin.cast heq k)
  have hcast_range : ∀ (n₁ n₂ : ℕ) (heq : 6 = ∏ i : Fin 2, (![n₁, n₂] : Fin 2 → ℕ) i),
      Set.range (fun k : Fin 6 ↦ rectGridCVT a b n₁ n₂ (Fin.cast heq k)) =
        Set.range (rectGridCVT a b n₁ n₂) := by
    intro n₁ n₂ heq
    exact (finCongr heq).surjective.range_comp (rectGridCVT a b n₁ n₂)
  refine ⟨z₁, z₂, z₃, z₄,
    hcast_cvt 6 1 (by decide), hcast_cvt 3 2 (by decide),
    hcast_cvt 2 3 (by decide), hcast_cvt 1 6 (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcast_range 6 1 (by decide), hcast_range 3 2 (by decide)]
    exact rectGridCVT_range_ne_of_lt ha (by omega) (by omega) (by omega) (by omega)
  · rw [hcast_range 6 1 (by decide), hcast_range 2 3 (by decide)]
    exact rectGridCVT_range_ne_of_lt ha (by omega) (by omega) (by omega) (by omega)
  · rw [hcast_range 6 1 (by decide), hcast_range 1 6 (by decide)]
    exact rectGridCVT_range_ne_of_lt ha (by omega) (by omega) (by omega) (by omega)
  · rw [hcast_range 3 2 (by decide), hcast_range 2 3 (by decide)]
    exact rectGridCVT_range_ne_of_lt ha (by omega) (by omega) (by omega) (by omega)
  · rw [hcast_range 3 2 (by decide), hcast_range 1 6 (by decide)]
    exact rectGridCVT_range_ne_of_lt ha (by omega) (by omega) (by omega) (by omega)
  · rw [hcast_range 2 3 (by decide), hcast_range 1 6 (by decide)]
    exact rectGridCVT_range_ne_of_lt ha (by omega) (by omega) (by omega) (by omega)

end ConcreteWitnesses

/-! ### Sharpness: Necessity of the Independence Hypothesis (Section 5) -/

section IndependenceSharpness

/-- Strictly positive smooth non-independent joint density on $[0, 2]^2$,
$\rho(x_1, x_2) = 1 + \frac{1}{2}(x_1 - 1)(x_2 - 1)$, whose 1D marginals are both identically
equal to `2`. -/
noncomputable def coupledSquareDensity (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 + (1 / 2 : ℝ) * (x 0 - 1) * (x 1 - 1)

/-- `coupledSquareDensity` is strictly positive everywhere on `[0, 2] × [0, 2]`. -/
theorem coupledSquareDensity_pos {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ productRegion ![Set.Icc (0 : ℝ) 2, Set.Icc (0 : ℝ) 2]) :
    0 < coupledSquareDensity x := by
  have h0 : x 0 ∈ Set.Icc (0 : ℝ) 2 := mem_productRegion_iff.mp hx 0
  have h1 : x 1 ∈ Set.Icc (0 : ℝ) 2 := mem_productRegion_iff.mp hx 1
  unfold coupledSquareDensity
  have ha : |x 0 - 1| ≤ 1 := abs_le.mpr ⟨by linarith [h0.1], by linarith [h0.2]⟩
  have hb : |x 1 - 1| ≤ 1 := abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hab : |(x 0 - 1) * (x 1 - 1)| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg (x 0 - 1), abs_nonneg (x 1 - 1)]
  linarith [(abs_le.mp hab).1]

/-- Both 1D marginals of `coupledSquareDensity` on `[0, 2]^2` are constant uniform `≡ 2`. -/
theorem coupledSquareDensity_marginals (t : ℝ) :
    (∫ s in Set.Icc (0 : ℝ) 2, coupledSquareDensity (WithLp.toLp 2 ![t, s])) = 2 ∧
      (∫ s in Set.Icc (0 : ℝ) 2, coupledSquareDensity (WithLp.toLp 2 ![s, t])) = 2 := by
  have hint : ∀ c : ℝ,
      (∫ s in Set.Icc (0 : ℝ) 2, (1 + c * (s - 1))) = 2 := by
    intro c
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by norm_num)]
    have hid_int : IntervalIntegrable (fun s : ℝ ↦ s) volume 0 2 :=
      continuous_id.intervalIntegrable 0 2
    have hsplit : (∫ s in (0 : ℝ)..2, (1 + c * (s - 1))) =
        (∫ _ in (0 : ℝ)..2, (1 : ℝ)) + c * ∫ s in (0 : ℝ)..2, (s - 1) := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((hid_int.sub intervalIntegrable_const).const_mul c),
        intervalIntegral.integral_const_mul]
    rw [hsplit, intervalIntegral.integral_const,
      intervalIntegral.integral_sub hid_int intervalIntegrable_const,
      intervalIntegral.integral_const]
    have hid : (∫ s in (0 : ℝ)..2, s) = (2 ^ 2 - 0 ^ 2) / 2 := by simp
    rw [hid]
    norm_num
  constructor
  · have hEq : (fun s : ℝ ↦ coupledSquareDensity (WithLp.toLp 2 ![t, s])) =
        fun s ↦ 1 + ((1 / 2 : ℝ) * (t - 1)) * (s - 1) := by
      funext s; simp [coupledSquareDensity]
    rw [hEq]; exact hint _
  · have hEq : (fun s : ℝ ↦ coupledSquareDensity (WithLp.toLp 2 ![s, t])) =
        fun s ↦ 1 + ((1 / 2 : ℝ) * (t - 1)) * (s - 1) := by
      funext s; simp [coupledSquareDensity]; ring
    rw [hEq]; exact hint _

/-- **Sharpness of the independence hypothesis (Section 5)**: on `[0, 2] × [0, 2]` with the
strictly positive smooth density `coupledSquareDensity` whose 1D marginals are uniform (`≡ 2`),
the product of the 2-generator 1D uniform CVTs `uniformGenerators 0 2 2` is **not** a 2D CVT
(its `(0, 0)` Voronoi cell has first-coordinate mass centroid `13 / 27 ≠ 1 / 2`). -/
theorem not_isCVT_nonindependent_uniform_marginals :
    let Ω : Fin 2 → Set ℝ := fun _ ↦ Set.Icc (0 : ℝ) 2
    let z : ∀ _ : Fin 2, Fin 2 → ℝ := fun _ ↦ uniformGenerators 0 2 2
    (∀ i : Fin 2, IsCVT (Ω i) (fun _ ↦ 2) (z i)) ∧
      ¬ IsCVT (productRegion Ω) coupledSquareDensity (productGenerator z) := by
  intro Ω z
  refine ⟨fun _ ↦ isCVT_uniform_Icc (by norm_num) (by norm_num) 2, fun hcvt ↦ ?_⟩
  have hz_inj : Function.Injective (productGenerator z) :=
    productGenerator_injective fun _ ↦ (strictMono_uniformGenerators (by norm_num) 2).injective
  have hcl : IsClosedCVT (productRegion Ω) coupledSquareDensity (productGenerator z) :=
    (isCVT_iff_isClosedCVT_of_injective hz_inj).mp hcvt
  let k0 : Fin (∏ _ : Fin 2, (2 : ℕ)) :=
    (multiIndexEquiv (fun _ : Fin 2 ↦ (2 : ℕ))).symm (fun _ ↦ 0)
  have hk0 : IsMassCentroid (closedVoronoiRegion (productRegion Ω) (productGenerator z) k0)
      coupledSquareDensity (productGenerator z k0) :=
    (isClosedCVT_iff.mp hcl) k0
  -- Identify the closed Voronoi cell of `k0` as `[0, 1] × [0, 1]`.
  have hidx0 : ∀ i : Fin 2, indexMatrix (fun _ : Fin 2 ↦ (2 : ℕ)) i k0 = 0 := by
    intro i
    simp only [indexMatrix_eq, k0, Equiv.apply_symm_apply]
  have hcell_1d : ∀ i : Fin 2,
      closedVoronoiRegion (Ω i) (z i) (indexMatrix (fun _ : Fin 2 ↦ (2 : ℕ)) i k0) =
        Set.Icc (0 : ℝ) 1 := by
    intro i
    rw [hidx0 i, closedVoronoiRegion_Icc_eq_snle (strictMono_uniformGenerators (by norm_num) 2)
      (uniformGenerators_mem_Icc (by norm_num) 2)]
    rw [snleLeft_uniformGenerators, snleRight_uniformGenerators]
    norm_num
  have hcell : closedVoronoiRegion (productRegion Ω) (productGenerator z) k0 =
      productRegion (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
    rw [closedVoronoiRegion_productGenerator]
    congr 1; funext i; exact hcell_1d i
  set Q : Set (EuclideanSpace ℝ (Fin 2)) := productRegion (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)
  rw [hcell] at hk0
  have hcoord : productGenerator z k0 0 = (massCentroid Q coupledSquareDensity) 0 := by
    have hEq := (isMassCentroid_iff.mp hk0).2.2.2
    exact congrFun (congrArg WithLp.ofLp hEq) 0
  have hgen0 : productGenerator z k0 0 = 1 / 2 := by
    rw [productGenerator_apply, hidx0 0]
    simp only [z, uniformGenerators_eq, Fin.val_zero]
    norm_num
  -- Compute `∫ x in Q, coupledSquareDensity x = 9 / 8` and
  -- `∫ x in Q, coupledSquareDensity x * x 0 = 13 / 24`.
  let f1 : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1
  let f2 : Fin 2 → ℝ → ℝ := ![fun t ↦ (1 / 2 : ℝ) * (t - 1), fun t ↦ t - 1]
  have hf1_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ ∏ i, f1 i (x i)) Q volume :=
    integrableOn_productRegion_prod fun _ ↦ continuousOn_const.integrableOn_Icc
  have hf2_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ ∏ i, f2 i (x i)) Q volume := by
    refine integrableOn_productRegion_prod fun i ↦ ?_
    fin_cases i
    · exact (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).integrableOn_Icc
    · exact (continuousOn_id.sub continuousOn_const).integrableOn_Icc
  have hρ_split : coupledSquareDensity =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ (∏ i, f1 i (x i)) + ∏ i, f2 i (x i) := by
    funext x
    rw [Fin.prod_univ_two, Fin.prod_univ_two]
    simp [coupledSquareDensity, f1, f2]
  have hI01_one : (∫ _ in Set.Icc (0 : ℝ) 1, (1 : ℝ)) = 1 := by
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by norm_num)]
    simp
  have hI01_id : (∫ t in Set.Icc (0 : ℝ) 1, t) = 1 / 2 := by
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by norm_num)]
    simp
  have hI01_sub : (∫ t in Set.Icc (0 : ℝ) 1, (t - 1)) = -(1 / 2) := by
    have hid_int : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 1 :=
      continuous_id.intervalIntegrable 0 1
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_sub hid_int intervalIntegrable_const]
    norm_num
  have hI01_mul_sub : (∫ t in Set.Icc (0 : ℝ) 1, t * (t - 1)) = -(1 / 6) := by
    have hid_int : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 1 :=
      continuous_id.intervalIntegrable 0 1
    have hsq_int : IntervalIntegrable (fun t : ℝ ↦ t ^ 2) volume 0 1 :=
      (continuous_pow 2).intervalIntegrable 0 1
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by norm_num)]
    have heq : (fun t : ℝ ↦ t * (t - 1)) = fun t ↦ t ^ 2 - t := by funext t; ring
    rw [heq, intervalIntegral.integral_sub hsq_int hid_int]
    norm_num
  have hmass : (∫ x in Q, coupledSquareDensity x) = 9 / 8 := by
    rw [hρ_split, integral_add hf1_int hf2_int, setIntegral_productRegion_prod,
      setIntegral_productRegion_prod, Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [f1, f2, Matrix.cons_val_zero, Matrix.cons_val_one, integral_const_mul, hI01_one,
      hI01_sub]
    norm_num
  let g1 : Fin 2 → ℝ → ℝ := ![fun t ↦ t, fun _ ↦ 1]
  let g2 : Fin 2 → ℝ → ℝ := ![fun t ↦ (1 / 2 : ℝ) * (t * (t - 1)), fun t ↦ t - 1]
  have hg1_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ ∏ i, g1 i (x i)) Q volume := by
    refine integrableOn_productRegion_prod fun i ↦ ?_
    fin_cases i
    · exact continuousOn_id.integrableOn_Icc
    · exact continuousOn_const.integrableOn_Icc
  have hg2_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ ∏ i, g2 i (x i)) Q volume := by
    refine integrableOn_productRegion_prod fun i ↦ ?_
    fin_cases i
    · exact (continuousOn_const.mul
        (continuousOn_id.mul (continuousOn_id.sub continuousOn_const))).integrableOn_Icc
    · exact (continuousOn_id.sub continuousOn_const).integrableOn_Icc
  have hnum : (∫ x in Q, (EuclideanSpace.proj (0 : Fin 2)) (coupledSquareDensity x • x)) =
      13 / 24 := by
    have hsplit : (fun x : EuclideanSpace ℝ (Fin 2) ↦
          (EuclideanSpace.proj (0 : Fin 2)) (coupledSquareDensity x • x)) =
        fun x ↦ (∏ i, g1 i (x i)) + ∏ i, g2 i (x i) := by
      funext x
      change coupledSquareDensity x * x 0 = _
      rw [Fin.prod_univ_two, Fin.prod_univ_two]
      simp only [coupledSquareDensity, g1, g2, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hsplit, integral_add hg1_int hg2_int, setIntegral_productRegion_prod,
      setIntegral_productRegion_prod, Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [g1, g2, Matrix.cons_val_zero, Matrix.cons_val_one, integral_const_mul, hI01_one,
      hI01_id, hI01_sub, hI01_mul_sub]
    norm_num
  have hvec_int := (isMassCentroid_iff.mp hk0).2.1
  rw [hgen0, massCentroid_eq_inv_smul] at hcoord
  change (1 / 2 : ℝ) = (∫ x in Q, coupledSquareDensity x)⁻¹ *
    (EuclideanSpace.proj (0 : Fin 2)) (∫ x in Q, coupledSquareDensity x • x) at hcoord
  rw [← (EuclideanSpace.proj (0 : Fin 2)).integral_comp_comm hvec_int, hmass, hnum] at hcoord
  norm_num at hcoord

end IndependenceSharpness

/-! ### Sharpness: Necessity of Convexity on Non-Convex Domains (Section 2.1) -/

section NonconvexSharpness

/-- **Necessity of convexity for constrained minimizers of $\mathcal{F}$ (Section 2.1)**: on the
non-convex measurable domain `Ω = [-2, -1] ∪ [1, 2] ⊂ ℝ` with positive measure and constant
density `ρ ≡ 1`, the single-generator configuration `(![1], ![Ω])` minimizes `energyF` over all
generators in `Ω` and measurable tessellations of `Ω`, yet `IsCVT Ω ρ z` fails because the cell
mass centroid `0` lies outside `Ω`. -/
theorem nonconvex_minimizer_not_isCVT :
    let Ω : Set ℝ := Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc (1 : ℝ) 2
    let ρ : ℝ → ℝ := fun _ ↦ 1
    let z : Fin 1 → ℝ := ![1]
    let V : Fin 1 → Set ℝ := ![Ω]
    MeasurableSet Ω ∧ 0 < volume Ω ∧
      (∀ᵐ x ∂(volume.restrict Ω), 0 < ρ x) ∧
      IntegrableOn ρ Ω volume ∧
      IntegrableOn (fun x ↦ ρ x • x) Ω volume ∧
      IntegrableOn (fun x ↦ ρ x * ‖x‖ ^ 2) Ω volume ∧
      (∀ i, z i ∈ Ω) ∧ IsTessellation Ω V ∧ (∀ i, MeasurableSet (V i)) ∧
      (∀ (z' : Fin 1 → ℝ) (V' : Fin 1 → Set ℝ), (∀ i, z' i ∈ Ω) →
        IsTessellation Ω V' → (∀ i, MeasurableSet (V' i)) →
          energyF ρ z V ≤ energyF ρ z' V') ∧
      ¬ IsCVT Ω ρ z := by
  intro Ω ρ z V
  have hΩ_meas : MeasurableSet Ω := measurableSet_Icc.union measurableSet_Icc
  have hΩ_pos : 0 < volume Ω := by
    have h1 : (0 : ENNReal) < volume (Set.Icc (1 : ℝ) 2) := by
      rw [Real.volume_Icc]
      norm_num
    exact lt_of_lt_of_le h1 (measure_mono Set.subset_union_right)
  have hρ_pos : ∀ᵐ x ∂(volume.restrict Ω), 0 < ρ x :=
    Filter.Eventually.of_forall fun _ ↦ by norm_num
  have hρ_int : IntegrableOn ρ Ω volume :=
    continuousOn_const.integrableOn_Icc.union continuousOn_const.integrableOn_Icc
  have hρx_int : IntegrableOn (fun x ↦ ρ x • x) Ω volume := by
    have hEq : (fun x : ℝ ↦ ρ x • x) = id := by funext x; simp [ρ]
    rw [hEq]
    exact continuousOn_id.integrableOn_Icc.union continuousOn_id.integrableOn_Icc
  have hρ2_int : IntegrableOn (fun x ↦ ρ x * ‖x‖ ^ 2) Ω volume := by
    have hEq : (fun x : ℝ ↦ ρ x * ‖x‖ ^ 2) = fun x ↦ x ^ 2 := by
      funext x; simp [ρ, Real.norm_eq_abs, sq_abs]
    rw [hEq]
    exact (continuousOn_id.pow 2).integrableOn_Icc.union
      (continuousOn_id.pow 2).integrableOn_Icc
  have hz_mem : ∀ i, z i ∈ Ω := by
    intro i
    fin_cases i
    exact Or.inr ⟨by norm_num [z], by norm_num [z]⟩
  have hV_tess : IsTessellation Ω V := by
    rw [isTessellation_iff]
    refine ⟨fun a b hab ↦ absurd (Subsingleton.elim a b) hab, ?_⟩
    ext x
    simp [V]
  have hV_meas : ∀ i, MeasurableSet (V i) := fun i ↦ by
    fin_cases i
    exact hΩ_meas
  have hdisj : Disjoint (Set.Icc (-2 : ℝ) (-1)) (Set.Icc (1 : ℝ) 2) :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ by linarith [h1.2, h2.1]
  have hsplit : ∀ (f : ℝ → ℝ), ContinuousOn f (Set.Icc (-2 : ℝ) (-1)) →
      ContinuousOn f (Set.Icc (1 : ℝ) 2) →
      ∫ x in Ω, f x = (∫ x in (-2 : ℝ)..(-1), f x) + ∫ x in (1 : ℝ)..2, f x := by
    intro f hf1 hf2
    rw [show Ω = Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc (1 : ℝ) 2 from rfl,
      setIntegral_union hdisj measurableSet_Icc hf1.integrableOn_Icc hf2.integrableOn_Icc,
      ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by norm_num),
      ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by norm_num)]
  have henergy_eval : ∀ (z' : Fin 1 → ℝ) (V' : Fin 1 → Set ℝ),
      IsTessellation Ω V' →
      energyF ρ z' V' = 2 * (z' 0) ^ 2 + 14 / 3 := by
    intro z' V' hV'
    have hV'0 : V' 0 = Ω := by
      rw [← hV'.iUnion_eq]
      ext x
      simp
    have hEq : (fun x : ℝ ↦ ρ x * ‖x - z' 0‖ ^ 2) = fun x ↦ (x - z' 0) ^ 2 := by
      funext x; simp [ρ, Real.norm_eq_abs, sq_abs]
    rw [energyF_eq_sum, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hV'0, hEq,
      hsplit (fun x ↦ (x - z' 0) ^ 2) ((continuousOn_id.sub continuousOn_const).pow 2)
        ((continuousOn_id.sub continuousOn_const).pow 2),
      intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ 2) (z' 0),
      intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ 2) (z' 0),
      integral_pow, integral_pow]
    ring
  have hmin : ∀ (z' : Fin 1 → ℝ) (V' : Fin 1 → Set ℝ), (∀ i, z' i ∈ Ω) →
      IsTessellation Ω V' → (∀ i, MeasurableSet (V' i)) →
      energyF ρ z V ≤ energyF ρ z' V' := by
    intro z' V' hz' hV' _
    rw [henergy_eval z V hV_tess, henergy_eval z' V' hV']
    have hz0_sq : 1 ≤ (z' 0) ^ 2 := by
      rcases hz' 0 with h | h
      · nlinarith [h.1, h.2]
      · nlinarith [h.1, h.2]
    have hz_val : z 0 = 1 := rfl
    rw [hz_val]
    linarith
  have hnot_cvt : ¬ IsCVT Ω ρ z := by
    intro hcvt
    have hmc := (isCVT_iff.mp hcvt) 0
    have hcell : openVoronoiRegion Ω z 0 = Ω := by
      ext x
      simp only [mem_openVoronoiRegion_iff, and_iff_left_iff_imp]
      intro _ j hj
      exact absurd (Subsingleton.elim j 0) hj
    rw [hcell, isMassCentroid_iff] at hmc
    have hmass2 : ∫ x in Ω, ρ x = 2 := by
      rw [hsplit ρ continuousOn_const continuousOn_const]
      simp [ρ]
      norm_num
    have hmom0 : ∫ x in Ω, x * ρ x = 0 := by
      rw [hsplit (fun x ↦ x * ρ x) (continuousOn_id.mul continuousOn_const)
        (continuousOn_id.mul continuousOn_const)]
      have hEq1 : (fun x : ℝ ↦ x * ρ x) = fun x ↦ x := by funext x; simp [ρ]
      rw [hEq1]
      simp
      norm_num
    have hcentroid : massCentroid Ω ρ = 0 := by
      rw [massCentroid_real_eq_div, hmass2, hmom0, zero_div]
    have hz0 : z 0 = 0 := hmc.2.2.2.trans hcentroid
    have hz1 : z 0 = 1 := rfl
    linarith
  exact ⟨hΩ_meas, hΩ_pos, hρ_pos, hρ_int, hρx_int, hρ2_int,
    hz_mem, hV_tess, hV_meas, hmin, hnot_cvt⟩

end NonconvexSharpness

end Papers.arxiv_2203_15507

end
