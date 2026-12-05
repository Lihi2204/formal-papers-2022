module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksei Kulikov, "Functionals with extrema
   at reproducing kernels", arXiv:2203.12349, https://arxiv.org/abs/2203.12349, DOI:
   https://doi.org/10.1007/s00039-022-00608-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_12349.DirichletBohr
public import Papers.arxiv_2203_12349.HardySpaces

import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.CauchyTaylor
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.SpecificLimits.Normed

/-!
# Helson's Multidimensional Induction, Polydisc Taylor Coefficients, and Bohr Bridge

This module formalizes the multidimensional extension in Section 5 of Aleksei Kulikov,
*Functionals with extrema at reproducing kernels* (`arXiv:2203.12349`), bridging the
one-dimensional Hardy-space coefficient bound to `PolydiscHardy p d` and finite Dirichlet
polynomials via Helson's induction and the Bohr correspondence:

1. **Reverse Minkowski inequality for $0 < s < 1$** (`sum_rpow_integral_le_integral_sum_rpow`):
   for nonnegative integrable functions $a_i$ on a measure space $(X, \mu)$,
   $\left(\sum_{i \in S} \left(\int a_i^s\,d\mu\right)^{1/s}\right)^s \le
   \int \left(\sum_{i \in S} a_i\right)^s\,d\mu$.
2. **Polydisc Taylor coefficients** (`polydiscTaylorCoeff`):
   defined via torus Fourier integrals at radius $1/2$, shown independent of the radius
   $r \in (0, 1)$ (`polydiscTaylorCoeff_eq_integral_of_radius`), evaluated explicitly on
   multivariate polynomials (`polydiscTaylorCoeff_polydiscPolyHardy`), and identified with
   `((n.factorial : ℂ)⁻¹) * iteratedDeriv n f 0` in dimension $d = 1$
   (`polydiscTaylorCoeff_one_eq_iteratedDeriv`).
3. **Helson's multidimensional induction** (`polydiscPoly_coeff_ineq_of_oneDim`,
   `polydiscHardy_coeff_ineq_of_oneDim`, `summable_polydiscHardy_coeff_of_oneDim`,
   `tsum_polydiscHardy_coeff_ineq_of_oneDim`):
   deduces the sharp weighted $\ell^2$ coefficient inequality on `PolydiscHardy p d` for all
   $d \in \mathbb{N}$ and $0 < p < 2$ from its one-dimensional instance.
4. **Dirichlet polynomial Theorem 5.1 bridge** (`dirichletPoly_coeff_ineq_of_oneDim`):
   combines the polydisc polynomial bound with the Bohr--Kronecker norm identity to obtain
   $\sum_{n=1}^N |a_n|^2 / d_{2/p}(n) \le \|f\|_{\mathcal{H}^p}^2$.
5. **Counterexample to the missing square in `\eqref{coef}`**
   (`not_polydisc_coeff_le_norm_without_sq`):
   refutes the literal unsquared right-hand side `≤ ‖f‖` on `PolydiscHardy p d` for all
   $0 < p < 2$ and $d \in \mathbb{N}$ via the constant witness `2 • PolydiscHardy.monomial p d 0`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2203.12349»`:

- `sum_rpow_integral_le_integral_sum_rpow`
- `polydiscTaylorCoeff`, `polydiscTaylorCoeff_def`, `polydiscTaylorCoeff_eq_integral_of_radius`,
  `polydiscTaylorCoeff_polydiscPolyHardy`, `polydiscTaylorCoeff_one_eq_iteratedDeriv`
- `polydiscPoly_coeff_ineq_of_oneDim`, `polydiscHardy_coeff_ineq_of_oneDim`,
  `summable_polydiscHardy_coeff_of_oneDim`, `tsum_polydiscHardy_coeff_ineq_of_oneDim`
- `dirichletPoly_coeff_ineq_of_oneDim`
- `not_polydisc_coeff_le_norm_without_sq`

## Source correspondence

- `main.tex` (`arXiv:2203.12349`), Section 5:
  - Lines 426--429 (`\eqref{coef}`): `sum_rpow_integral_le_integral_sum_rpow`,
    `polydiscTaylorCoeff`, `polydiscPoly_coeff_ineq_of_oneDim`,
    `polydiscHardy_coeff_ineq_of_oneDim`, `tsum_polydiscHardy_coeff_ineq_of_oneDim`,
    `not_polydisc_coeff_le_norm_without_sq`.
  - Lines 431--437 (Theorem 5.1): `dirichletPoly_coeff_ineq_of_oneDim`.

## Formalization notes

In `main.tex:428` (`\eqref{coef}`), the right-hand side is printed
as `||f||_{H^p(\mathbb{D}^k)}` instead of `||f||_{H^p(\mathbb{D}^k)}^2` (whereas `\eqref{coeff}` at
line 422 and Theorem 5.1 at line 434 carry the square). `not_polydisc_coeff_le_norm_without_sq`
proves that the unsquared inequality fails for every $0 < p < 2$ and $d \in \mathbb{N}$, while
`tsum_polydiscHardy_coeff_ineq_of_oneDim` proves the repaired squared inequality.
-/

public section
noncomputable section

open Filter Finset MeasureTheory Metric Set Topology

namespace Papers.arxiv_2203_12349

/-! ### 1. Reverse Minkowski Inequality for $0 < s < 1$ -/

/-- **Reverse Minkowski inequality** for $0 < s < 1$ on a finite sum of nonnegative integrable
functions: $\left(\sum_{i \in S} \left(\int a_i^s\,d\mu\right)^{1/s}\right)^s \le
\int \left(\sum_{i \in S} a_i\right)^s\,d\mu$. -/
theorem sum_rpow_integral_le_integral_sum_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (S : Finset ι) {a : ι → α → ℝ} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ha_nn : ∀ i ∈ S, ∀ x, 0 ≤ a i x)
    (ha_int : ∀ i ∈ S, Integrable (fun x ↦ (a i x) ^ s) μ)
    (hsum_int : Integrable (fun x ↦ (∑ i ∈ S, a i x) ^ s) μ) :
    (∑ i ∈ S, (∫ x, (a i x) ^ s ∂μ) ^ (1 / s)) ^ s ≤ ∫ x, (∑ i ∈ S, a i x) ^ s ∂μ := by
  classical
  let c : ι → ℝ := fun i ↦ (∫ x, (a i x) ^ s ∂μ) ^ (1 / s)
  let C : ℝ := ∑ i ∈ S, c i
  have hc_nn : ∀ i ∈ S, 0 ≤ c i := fun i hi ↦
    Real.rpow_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (ha_nn i hi x) s) _
  have hC_nn : 0 ≤ C := Finset.sum_nonneg hc_nn
  rcases hC_nn.eq_or_lt with hC0 | hC_pos
  · change C ^ s ≤ _
    rw [← hC0, Real.zero_rpow hs0.ne']
    exact integral_nonneg fun x ↦
      Real.rpow_nonneg (Finset.sum_nonneg fun i hi ↦ ha_nn i hi x) s
  · let S' : Finset ι := S.filter (fun i ↦ 0 < c i)
    have hS'_sub : S' ⊆ S := Finset.filter_subset _ S
    have hS'_sum : ∑ i ∈ S', c i = C :=
      Finset.sum_filter_of_ne fun i hi hne ↦ lt_of_le_of_ne (hc_nn i hi) (Ne.symm hne)
    have hpt : ∀ x : α,
        (∑ i ∈ S', (c i) ^ (1 - s) / C * (a i x) ^ s) ≤ (∑ i ∈ S, a i x) ^ s / C ^ s := by
      intro x
      have hconc := (Real.concaveOn_rpow hs0.le hs1.le).le_map_sum
        (t := S') (w := fun i ↦ c i / C) (p := fun i ↦ a i x / c i)
        (fun i hi ↦ div_nonneg (hc_nn i (hS'_sub hi)) hC_pos.le)
        (by rw [← Finset.sum_div, hS'_sum, div_self hC_pos.ne'])
        (fun i hi ↦ div_nonneg (ha_nn i (hS'_sub hi) x) (Finset.mem_filter.mp hi).2.le)
      have hlhs : (∑ i ∈ S', (c i / C) • (a i x / c i) ^ s) =
          ∑ i ∈ S', (c i) ^ (1 - s) / C * (a i x) ^ s := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hci : 0 < c i := (Finset.mem_filter.mp hi).2
        rw [smul_eq_mul, Real.div_rpow (ha_nn i (hS'_sub hi) x) hci.le,
          Real.rpow_sub hci, Real.rpow_one]
        ring
      have hrhs_in : (∑ i ∈ S', (c i / C) • (a i x / c i)) ≤ (∑ i ∈ S, a i x) / C := by
        have heq : (∑ i ∈ S', (c i / C) • (a i x / c i)) = (∑ i ∈ S', a i x) / C := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hci : c i ≠ 0 := (Finset.mem_filter.mp hi).2.ne'
          rw [smul_eq_mul]; field_simp [hci, hC_pos.ne']
        rw [heq]
        exact div_le_div_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg hS'_sub fun i hi _ ↦ ha_nn i hi x) hC_pos.le
      have hrhs : (∑ i ∈ S', (c i / C) • (a i x / c i)) ^ s ≤ (∑ i ∈ S, a i x) ^ s / C ^ s := by
        rw [← Real.div_rpow (Finset.sum_nonneg fun i hi ↦ ha_nn i hi x) hC_pos.le]
        exact Real.rpow_le_rpow
          (Finset.sum_nonneg fun i hi ↦
            mul_nonneg (div_nonneg (hc_nn i (hS'_sub hi)) hC_pos.le)
              (div_nonneg (ha_nn i (hS'_sub hi) x) (Finset.mem_filter.mp hi).2.le))
          hrhs_in hs0.le
      rw [hlhs] at hconc
      exact hconc.trans hrhs
    have hint_lhs : Integrable (fun x ↦ ∑ i ∈ S', (c i) ^ (1 - s) / C * (a i x) ^ s) μ := by
      convert integrable_finsetSum' S' (f := fun i x ↦ (c i) ^ (1 - s) / C * (a i x) ^ s)
        fun i hi ↦ (ha_int i (hS'_sub hi)).const_mul _ using 1
      ext x; simp
    have hmono := integral_mono hint_lhs (hsum_int.div_const (C ^ s)) hpt
    have heval_lhs :
        (∫ x, (∑ i ∈ S', (c i) ^ (1 - s) / C * (a i x) ^ s) ∂μ) = 1 := by
      rw [integral_finsetSum S' fun i hi ↦ (ha_int i (hS'_sub hi)).const_mul _]
      have hterm : ∀ i ∈ S',
          (∫ x, (c i) ^ (1 - s) / C * (a i x) ^ s ∂μ) = c i / C := fun i hi ↦ by
        have hci : 0 < c i := (Finset.mem_filter.mp hi).2
        have hint_nn : 0 ≤ ∫ x, (a i x) ^ s ∂μ :=
          integral_nonneg fun x ↦ Real.rpow_nonneg (ha_nn i (hS'_sub hi) x) s
        have hcis : (c i) ^ s = ∫ x, (a i x) ^ s ∂μ := by
          dsimp [c]
          rw [← Real.rpow_mul hint_nn, one_div_mul_cancel hs0.ne', Real.rpow_one]
        rw [integral_const_mul, ← hcis, div_mul_eq_mul_div, ← Real.rpow_add hci,
          sub_add_cancel, Real.rpow_one]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, hS'_sum, div_self hC_pos.ne']
    rw [heval_lhs, integral_div] at hmono
    change C ^ s ≤ _
    exact (one_le_div (Real.rpow_pos_of_pos hC_pos s)).mp hmono

/-! ### 2. Polydisc Taylor Coefficients -/

/-- Multivariate Taylor coefficient $a_\alpha(f)$ of `f : (Fin d → ℂ) → ℂ` at the origin,
defined via the normalized torus Fourier integral at poly-radius $1/2$. -/
def polydiscTaylorCoeff {d : ℕ} (f : (Fin d → ℂ) → ℂ) (α : Fin d → ℕ) : ℂ :=
  ∫ θ, (∏ i : Fin d, ((1 / 2 : ℂ)⁻¹ ^ α i * fourier (T := 1) (-(α i : ℤ)) (θ i))) *
    f (polydiscRadialPoint (fun _ ↦ (1 / 2 : ℝ)) θ) ∂(polydiscTorusMeasure d)

/-- Definitional unfolding of `polydiscTaylorCoeff`. -/
theorem polydiscTaylorCoeff_def {d : ℕ} (f : (Fin d → ℂ) → ℂ) (α : Fin d → ℕ) :
    polydiscTaylorCoeff f α =
      ∫ θ, (∏ i : Fin d, ((1 / 2 : ℂ)⁻¹ ^ α i * fourier (T := 1) (-(α i : ℤ)) (θ i))) *
        f (polydiscRadialPoint (fun _ ↦ (1 / 2 : ℝ)) θ) ∂(polydiscTorusMeasure d) := by
  rw [polydiscTaylorCoeff]

private lemma circleIntegral_cauchyCoeff_eq_addCircle {R : ℝ} (hR : 0 < R) (m : ℕ)
    (H : ℂ → ℂ) :
    (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∮ z in C(0, R), (z ^ (m + 1))⁻¹ * H z =
      ∫ φ : AddCircle (1 : ℝ),
        ((R : ℂ)⁻¹ ^ m * fourier (T := 1) (-(m : ℤ)) φ) *
          H ((R : ℂ) * fourier (T := 1) (1 : ℤ) φ)
        ∂(@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
    ← AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0, zero_add]
  let F : ℝ → ℂ := fun θ ↦
    ((R : ℂ)⁻¹ ^ m *
        fourier (T := 1) (-(m : ℤ)) ((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))) *
      H ((R : ℂ) *
        fourier (T := 1) (1 : ℤ) ((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)))
  have hcomp :
      (∫ a in (0 : ℝ)..1,
        ((R : ℂ)⁻¹ ^ m * fourier (T := 1) (-(m : ℤ)) (a : AddCircle (1 : ℝ))) *
          H ((R : ℂ) * fourier (T := 1) (1 : ℤ) (a : AddCircle (1 : ℝ)))) =
        ∫ a in (0 : ℝ)..1, F (2 * Real.pi * a) := by
    refine intervalIntegral.integral_congr fun a _ ↦ ?_
    dsimp [F]
    rw [mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
  rw [hcomp, intervalIntegral.integral_comp_mul_left F Real.two_pi_pos.ne', mul_zero, mul_one]
  change (2 * Real.pi * Complex.I : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap 0 R) θ • ((circleMap 0 R θ ^ (m + 1))⁻¹ * H (circleMap 0 R θ)) =
    (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hcongr :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap 0 R) θ • ((circleMap 0 R θ ^ (m + 1))⁻¹ * H (circleMap 0 R θ))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.I * F θ := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hf1 : (fourier (T := 1) (1 : ℤ) ((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) : ℂ) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [fourier_coe_apply]; congr 1; push_cast; field_simp [hpi]
    have hfm :
        (fourier (T := 1) (-(m : ℤ)) ((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) : ℂ) =
        Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [fourier_coe_apply]; congr 1; push_cast; field_simp [hpi]
    have hcm : circleMap 0 R θ = (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      simp [circleMap]
    have hdc : deriv (circleMap 0 R) θ =
        (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I := by
      rw [deriv_circleMap, hcm]
    dsimp only [F]
    rw [hf1, hfm, hcm, hdc, smul_eq_mul]
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hpow : ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (m + 1) =
        (R : ℂ) ^ m * Complex.exp ((m : ℂ) * ((θ : ℂ) * Complex.I)) *
          ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      rw [pow_succ, mul_pow, ← Complex.exp_nat_mul]
    rw [hpow, mul_inv, mul_inv, ← Complex.exp_neg, ← inv_pow]
    have hneg : -((m : ℂ) * ((θ : ℂ) * Complex.I)) = -(m : ℂ) * (θ : ℂ) * Complex.I := by ring
    rw [hneg]
    calc
      (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I *
          (((R : ℂ)⁻¹ ^ m * Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I) *
            ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹) *
            H ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        = Complex.I * ((R : ℂ)⁻¹ ^ m * Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I) *
            H ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            (((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹) := by ring
      _ = Complex.I * ((R : ℂ)⁻¹ ^ m * Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I) *
            H ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
          rw [mul_inv_cancel₀ (mul_ne_zero hRC hexp), mul_one]
  rw [hcongr, intervalIntegral.integral_const_mul, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Complex.I = (2 * (Real.pi : ℂ))⁻¹ := by
    field_simp [hpi, Complex.I_ne_zero]
  rw [← mul_assoc, h2piI]

private lemma cauchyPowerCoeff_eq_torusIntegral {d : ℕ} (f : (Fin d → ℂ) → ℂ)
    {r : Fin d → ℝ} (hr : ∀ i, 0 < r i)
    (hf : ContinuousOn f (Set.univ.pi fun i ↦ sphere (0 : ℂ) (r i))) (α : Fin d → ℕ) :
    Complex.cauchyPowerCoeff f 0 r α =
      ∫ θ, (∏ i : Fin d, ((r i : ℂ)⁻¹ ^ α i * fourier (T := 1) (-(α i : ℤ)) (θ i))) *
        f (polydiscRadialPoint r θ) ∂(polydiscTorusMeasure d) := by
  induction d with
  | zero =>
    rw [Complex.cauchyPowerCoeff_def, pow_zero, one_smul, torusIntegral_dim0]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, inv_one, smul_eq_mul, one_mul]
    have hpt : ∀ θ : Fin 0 → AddCircle (1 : ℝ), polydiscRadialPoint r θ = 0 :=
      fun _ ↦ Subsingleton.elim _ _
    simp_rw [hpt]
    rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
  | succ d ih =>
    have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    let r' : Fin d → ℝ := r ∘ Fin.succ
    let α' : Fin d → ℕ := α ∘ Fin.succ
    have hr' : ∀ j, 0 < r' j := fun j ↦ hr j.succ
    have htm_cont : Continuous (torusMap (0 : Fin (d + 1) → ℂ) r) :=
      TauCeti.continuous_torusMap 0 r
    have htm_mem : ∀ θ : Fin (d + 1) → ℝ,
        torusMap (0 : Fin (d + 1) → ℂ) r θ ∈ Set.univ.pi fun i ↦ sphere (0 : ℂ) (r i) :=
      TauCeti.torusMap_mem_pi_sphere fun i ↦ (hr i).le
    have htm_ne : ∀ θ : Fin (d + 1) → ℝ,
        (∏ j : Fin (d + 1),
          (torusMap (0 : Fin (d + 1) → ℂ) r θ j - (0 : Fin (d + 1) → ℂ) j) ^ (α j + 1)) ≠ 0 :=
      fun θ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ <|
        norm_ne_zero_iff.mp <| by
          rw [TauCeti.norm_torusMap_apply_sub_center θ j (hr j).le]
          exact (hr j).ne'
    have hg_cont : Continuous (fun θ : Fin (d + 1) → ℝ ↦
        (∏ j : Fin (d + 1),
          (torusMap (0 : Fin (d + 1) → ℂ) r θ j - (0 : Fin (d + 1) → ℂ) j) ^ (α j + 1))⁻¹ •
          f (torusMap (0 : Fin (d + 1) → ℂ) r θ)) := by
      refine Continuous.smul (Continuous.inv₀ (by fun_prop) htm_ne)
        (hf.comp_continuous htm_cont htm_mem)
    have hg_int : TorusIntegrable
        (fun ζ : Fin (d + 1) → ℂ ↦
          (∏ j, (ζ j - (0 : Fin (d + 1) → ℂ) j) ^ (α j + 1))⁻¹ • f ζ)
        0 r :=
      hg_cont.integrableOn_Icc
    rw [Complex.cauchyPowerCoeff_def, torusIntegral_succ hg_int]
    let H : ℂ → ℂ := fun x ↦
      ∫ θ', (∏ j : Fin d, ((r' j : ℂ)⁻¹ ^ α' j * fourier (T := 1) (-(α' j : ℤ)) (θ' j))) *
        f (Fin.cons x (polydiscRadialPoint r' θ')) ∂(polydiscTorusMeasure d)
    have hslice_eq :
        (2 * Real.pi * Complex.I : ℂ)⁻¹ ^ (d + 1) •
          ∮ x in C(0, r 0),
            torusIntegral (fun y : Fin d → ℂ ↦
              (∏ j : Fin (d + 1),
                  ((Fin.cons (α := fun _ : Fin (d + 1) ↦ ℂ) x y) j -
                    (0 : Fin (d + 1) → ℂ) j) ^ (α j + 1))⁻¹ •
                f (Fin.cons (α := fun _ : Fin (d + 1) ↦ ℂ) x y)) (0 : Fin d → ℂ) r' =
        (2 * Real.pi * Complex.I : ℂ)⁻¹ *
          ∮ x in C(0, r 0), (x ^ (α 0 + 1))⁻¹ * H x := by
      rw [pow_succ', smul_eq_mul, mul_assoc]
      congr 1
      rw [← circleIntegral.integral_const_mul]
      refine circleIntegral.integral_congr (hr 0).le fun x hx ↦ ?_
      have hx_mem : x ∈ sphere (0 : ℂ) (r 0) := hx
      have hf_slice : ContinuousOn (fun y : Fin d → ℂ ↦ f (Fin.cons x y))
          (Set.univ.pi fun j ↦ sphere (0 : ℂ) (r' j)) := by
        refine hf.comp (continuous_pi fun i ↦ Fin.cases continuous_const
          continuous_apply i).continuousOn fun y hy i _ ↦ ?_
        refine Fin.cases ?_ (fun j ↦ hy j trivial) i
        exact hx_mem
      have hih := ih (fun y ↦ f (Fin.cons x y)) hr' hf_slice α'
      dsimp only [H]
      rw [← hih, Complex.cauchyPowerCoeff_def, smul_eq_mul]
      have htorus_eq :
          (∯ y in T((0 : Fin d → ℂ), r'),
            (∏ j : Fin (d + 1),
                ((Fin.cons (α := fun _ : Fin (d + 1) ↦ ℂ) x y) j -
                  (0 : Fin (d + 1) → ℂ) j) ^ (α j + 1))⁻¹ •
              f (Fin.cons (α := fun _ : Fin (d + 1) ↦ ℂ) x y)) =
          (x ^ (α 0 + 1))⁻¹ *
            ∯ y in T((0 : Fin d → ℂ), r'),
              (∏ j : Fin d, (y j - (0 : Fin d → ℂ) j) ^ (α' j + 1))⁻¹ • f (Fin.cons x y) := by
        rw [← torusIntegral_const_mul]
        congr 1; funext y
        simp only [smul_eq_mul, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply,
          sub_zero, mul_inv]
        dsimp only [α', Function.comp_apply]
        ring
      rw [htorus_eq]
      ring
    have h0 : ((0 : Fin (d + 1) → ℂ) ∘ Fin.succ) = 0 := rfl
    have hr0 : (r ∘ Fin.succ) = r' := rfl
    rw [h0, hr0, Pi.zero_apply, hslice_eq, circleIntegral_cauchyCoeff_eq_addCircle (hr 0) (α 0) H]
    have hpr_mem : ∀ θ : Fin (d + 1) → AddCircle (1 : ℝ),
        polydiscRadialPoint r θ ∈ Set.univ.pi fun i ↦ sphere (0 : ℂ) (r i) :=
      fun θ i _ ↦ by
        rw [mem_sphere_zero_iff_norm, norm_polydiscRadialPoint_apply, abs_of_nonneg (hr i).le]
    have hG_cont : Continuous (fun θ : Fin (d + 1) → AddCircle (1 : ℝ) ↦
        (∏ i : Fin (d + 1), ((r i : ℂ)⁻¹ ^ α i * fourier (T := 1) (-(α i : ℤ)) (θ i))) *
          f (polydiscRadialPoint r θ)) :=
      Continuous.mul (by fun_prop) (hf.comp_continuous (continuous_polydiscRadialPoint r) hpr_mem)
    rw [PolydiscHardy.integral_polydiscTorusMeasure_succ_left hG_cont]
    refine integral_congr_ae (Eventually.of_forall fun θ₀ ↦ ?_)
    dsimp only [H]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun θ' ↦ ?_)
    have hreq : r = Fin.cons (α := fun _ ↦ ℝ) (r 0) r' := (Fin.cons_self_tail r).symm
    have hpt : polydiscRadialPoint r (Fin.cons θ₀ θ') =
        Fin.cons ((r 0 : ℂ) * fourier (T := 1) (1 : ℤ) θ₀) (polydiscRadialPoint r' θ') := by
      conv_lhs => rw [hreq]
      rw [PolydiscHardy.polydiscRadialPoint_cons, PolydiscHardyCore.circleChar_def]
    dsimp only
    rw [hpt, Fin.prod_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ, r', α', Function.comp_apply]
    ring

/-- **Radius independence of polydisc Taylor coefficients**: for any holomorphic function `f` on
`unitPolydisc d` and any poly-radius `r : Fin d → ℝ` with `0 < r i < 1` for all `i`,
`polydiscTaylorCoeff f α` equals the torus Fourier integral at poly-radius `r`. -/
theorem polydiscTaylorCoeff_eq_integral_of_radius {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (unitPolydisc d)) {r : Fin d → ℝ}
    (hr : ∀ i, 0 < r i ∧ r i < 1) (α : Fin d → ℕ) :
    polydiscTaylorCoeff f α =
      ∫ θ, (∏ i : Fin d, ((r i : ℂ)⁻¹ ^ α i * fourier (T := 1) (-(α i : ℤ)) (θ i))) *
        f (polydiscRadialPoint r θ) ∂(polydiscTorusMeasure d) := by
  have hsub : ∀ ρ : Fin d → ℝ, (∀ i, ρ i < 1) →
      (Set.univ.pi fun i : Fin d ↦ Metric.closedBall (0 : ℂ) (ρ i)) ⊆ unitPolydisc d :=
    fun ρ hρ z hz ↦ mem_unitPolydisc_iff.mpr fun i ↦
      (by simpa [Metric.mem_closedBall] using hz i trivial : ‖z i‖ ≤ ρ i).trans_lt (hρ i)
  have h12 : ∀ _ : Fin d, 0 < (1 / 2 : ℝ) := fun _ ↦ by norm_num
  have h12_sub := hsub (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num)
  have hr_sub := hsub r fun i ↦ (hr i).2
  have hc1 : Complex.holomorphicTaylorCoeff f 0 α =
      Complex.cauchyPowerCoeff f 0 (fun _ ↦ (1 / 2 : ℝ)) α :=
    Complex.holomorphicTaylorCoeff_eq_cauchyPowerCoeff (isOpen_unitPolydisc d)
      hf h12 h12_sub α
  have hc2 : Complex.holomorphicTaylorCoeff f 0 α = Complex.cauchyPowerCoeff f 0 r α :=
    Complex.holomorphicTaylorCoeff_eq_cauchyPowerCoeff (isOpen_unitPolydisc d)
      hf (fun i ↦ (hr i).1) hr_sub α
  have ht1 := cauchyPowerCoeff_eq_torusIntegral f h12
    (hf.continuousOn.mono ((pi_mono fun _ _ ↦ sphere_subset_closedBall).trans h12_sub)) α
  have ht2 := cauchyPowerCoeff_eq_torusIntegral f (fun i ↦ (hr i).1)
    (hf.continuousOn.mono ((pi_mono fun _ _ ↦ sphere_subset_closedBall).trans hr_sub)) α
  rw [polydiscTaylorCoeff_def]
  have hcast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
  simp_rw [hcast] at ht1
  rw [← ht1, ← hc1, hc2, ht2]

/-- Radius-independent torus integral formula for `polydiscTaylorCoeff` on `PolydiscHardy p d`. -/
theorem polydiscTaylorCoeff_eq_integral_of_radius_hardy {p : ℝ} {d : ℕ}
    (f : PolydiscHardy p d) {r : Fin d → ℝ} (hr : ∀ i, 0 < r i ∧ r i < 1)
    (α : Fin d → ℕ) :
    polydiscTaylorCoeff f α =
      ∫ θ, (∏ i : Fin d, ((r i : ℂ)⁻¹ ^ α i * fourier (T := 1) (-(α i : ℤ)) (θ i))) *
        f (polydiscRadialPoint r θ) ∂(polydiscTorusMeasure d) :=
  polydiscTaylorCoeff_eq_integral_of_radius f.differentiableOn hr α

/-- Identification of `polydiscTaylorCoeff f α` with `Complex.holomorphicTaylorCoeff f 0 α`
for any holomorphic function `f` on `unitPolydisc d`. -/
theorem polydiscTaylorCoeff_eq_holomorphicTaylorCoeff {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (unitPolydisc d)) (α : Fin d → ℕ) :
    polydiscTaylorCoeff f α = Complex.holomorphicTaylorCoeff f 0 α := by
  have h12 : ∀ _ : Fin d, 0 < (1 / 2 : ℝ) := fun _ ↦ by norm_num
  have h12_sub : (Set.univ.pi fun _ : Fin d ↦ Metric.closedBall (0 : ℂ) (1 / 2 : ℝ)) ⊆
      unitPolydisc d := fun z hz ↦ mem_unitPolydisc_iff.mpr fun i ↦
    (by simpa [Metric.mem_closedBall] using hz i trivial : ‖z i‖ ≤ 1 / 2).trans_lt (by norm_num)
  have hc : Complex.holomorphicTaylorCoeff f 0 α =
      Complex.cauchyPowerCoeff f 0 (fun _ ↦ (1 / 2 : ℝ)) α :=
    Complex.holomorphicTaylorCoeff_eq_cauchyPowerCoeff (isOpen_unitPolydisc d)
      hf h12 h12_sub α
  have ht := cauchyPowerCoeff_eq_torusIntegral f h12
    (hf.continuousOn.mono ((pi_mono fun _ _ ↦ sphere_subset_closedBall).trans h12_sub)) α
  rw [polydiscTaylorCoeff_def]
  have hcast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
  simp_rw [hcast] at ht
  rw [← ht, ← hc]

@[simp, grind =]
theorem polydiscTaylorCoeff_zero {d : ℕ} (α : Fin d → ℕ) :
    polydiscTaylorCoeff (0 : (Fin d → ℂ) → ℂ) α = 0 := by
  simp [polydiscTaylorCoeff_def]

theorem polydiscTaylorCoeff_smul {d : ℕ} (c : ℂ) (f : (Fin d → ℂ) → ℂ) (α : Fin d → ℕ) :
    polydiscTaylorCoeff (fun z ↦ c * f z) α = c * polydiscTaylorCoeff f α := by
  rw [polydiscTaylorCoeff_def, polydiscTaylorCoeff_def, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  ring

theorem polydiscTaylorCoeff_congr_unitPolydisc {d : ℕ} {f g : (Fin d → ℂ) → ℂ}
    (h : Set.EqOn f g (unitPolydisc d)) (α : Fin d → ℕ) :
    polydiscTaylorCoeff f α = polydiscTaylorCoeff g α := by
  rw [polydiscTaylorCoeff_def, polydiscTaylorCoeff_def]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  have hmem : polydiscRadialPoint (fun _ ↦ (1 / 2 : ℝ)) θ ∈ unitPolydisc d :=
    polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ ⟨by norm_num, by norm_num⟩) θ
  dsimp only
  rw [h hmem]

@[simp]
theorem polydiscTaylorCoeff_monomial {p : ℝ} [Fact (0 < p)] {d : ℕ} (α β : Fin d → ℕ) :
    polydiscTaylorCoeff (PolydiscHardy.monomial p d β) α = if α = β then 1 else 0 := by
  rw [polydiscTaylorCoeff_eq_holomorphicTaylorCoeff
    (PolydiscHardy.monomial p d β).differentiableOn α,
    ← PolydiscHardy.taylorCoeffCLM_apply p d α (PolydiscHardy.monomial p d β),
    PolydiscHardy.taylorCoeffCLM_monomial]

/-- Evaluation of `polydiscTaylorCoeff` on bundled multivariate polynomials
`polydiscPolyHardy p hp S c`. -/
@[simp]
theorem polydiscTaylorCoeff_polydiscPolyHardy {p : ℝ} (hp : 0 < p) {d : ℕ}
    (S : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℂ) (α : Fin d → ℕ) :
    polydiscTaylorCoeff (polydiscPolyHardy p hp S c) α = if α ∈ S then c α else 0 := by
  let _ : Fact (0 < p) := ⟨hp⟩
  rw [polydiscTaylorCoeff_eq_holomorphicTaylorCoeff
    (polydiscPolyHardy p hp S c).differentiableOn α,
    ← PolydiscHardy.taylorCoeffCLM_apply p d α (polydiscPolyHardy p hp S c),
    polydiscPolyHardy_eq_sum_monomial p S c, map_sum]
  simp_rw [map_smul, smul_eq_mul, PolydiscHardy.taylorCoeffCLM_monomial]
  classical
  simp

/-- Evaluation of `polydiscTaylorCoeff` on entire multivariate polynomials `polydiscPoly S c`. -/
@[simp]
theorem polydiscTaylorCoeff_polydiscPoly {d : ℕ} (S : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℂ) (α : Fin d → ℕ) :
    polydiscTaylorCoeff (polydiscPoly S c) α = if α ∈ S then c α else 0 := by
  have hcongr : Set.EqOn (polydiscPoly S c) (polydiscPolyHardy 1 zero_lt_one S c)
      (unitPolydisc d) := fun z hz ↦ (polydiscPolyHardy_apply_of_mem zero_lt_one S c hz).symm
  rw [polydiscTaylorCoeff_congr_unitPolydisc hcongr α,
    polydiscTaylorCoeff_polydiscPolyHardy zero_lt_one S c α]

/-- Radial dilation scales `polydiscTaylorCoeff` by `r ^ (∑ i, α i)`. -/
theorem polydiscTaylorCoeff_radDil {p : ℝ} [Fact (0 < p)] {d : ℕ} {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (f : PolydiscHardy p d) (α : Fin d → ℕ) :
    polydiscTaylorCoeff (PolydiscHardy.radDil hr0 hr1 f) α =
      ((r : ℂ) ^ (∑ i : Fin d, α i)) * polydiscTaylorCoeff f α := by
  rw [polydiscTaylorCoeff_eq_holomorphicTaylorCoeff
      (PolydiscHardy.radDil hr0 hr1 f).differentiableOn α,
    polydiscTaylorCoeff_eq_holomorphicTaylorCoeff f.differentiableOn α,
    ← PolydiscHardy.taylorCoeffCLM_apply p d α (PolydiscHardy.radDil hr0 hr1 f),
    ← PolydiscHardy.taylorCoeffCLM_apply p d α f,
    PolydiscHardy.taylorCoeffCLM_dilate hr0 hr1 f α]

private lemma holomorphicTaylorCoeff_one_eq_iteratedDeriv {p : ℝ}
    (f : Complex.DiskHardySpace p) (n : ℕ) :
    Complex.holomorphicTaylorCoeff f.toPolydisc 0 (fun _ ↦ n) =
      ((n.factorial : ℂ)⁻¹) * iteratedDeriv n f 0 := by
  have hsum : (∑ j : Fin 1, (fun _ : Fin 1 ↦ n) j) = n := Fin.sum_univ_one _
  rw [Complex.holomorphicTaylorCoeff_def]
  have hfilter : Finset.univ.filter (fun a : Fin (∑ j : Fin 1, (fun _ : Fin 1 ↦ n) j) → Fin 1 ↦
      ∀ j, Fintype.card {k // a k = j} = (fun _ : Fin 1 ↦ n) j) =
      {fun _ ↦ 0} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun _ ↦ Subsingleton.elim a _, fun ha j ↦ ?_⟩
    subst ha
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    have hcard : Fintype.card {k : Fin (∑ j : Fin 1, (fun _ : Fin 1 ↦ n) j) // (0 : Fin 1) = 0} =
        Fintype.card (Fin (∑ j : Fin 1, (fun _ : Fin 1 ↦ n) j)) :=
      Fintype.card_congr ⟨fun x ↦ x.1, fun k ↦ ⟨k, rfl⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
    rw [hcard, Fintype.card_fin, hsum]
  rw [hfilter, Finset.sum_singleton, hsum, smul_eq_mul]
  congr 1
  let e : (Fin 1 → ℂ) ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
  let L : ℂ →L[ℂ] (Fin 1 → ℂ) := e.symm.toContinuousLinearMap
  have hL0 : L 0 = 0 := map_zero L
  have hopenU : IsOpen (unitPolydisc 1) := isOpen_unitPolydisc 1
  have hopenV : IsOpen (L ⁻¹' unitPolydisc 1) := hopenU.preimage L.continuous
  have h0V : (0 : ℂ) ∈ L ⁻¹' unitPolydisc 1 := by simp [hL0]
  have hf_cd : ContDiffOn ℂ n f.toPolydisc (unitPolydisc 1) :=
    ((f.toPolydisc.differentiableOn.analyticOnNhd_of_finiteDimensional hopenU).contDiffOn
      hopenU.uniqueDiffOn).of_le le_top
  have hderiv : iteratedFDeriv ℂ n f 0 =
      (iteratedFDeriv ℂ n f.toPolydisc 0).compContinuousLinearMap fun _ ↦ L := by
    have heq : (⇑f : ℂ → ℂ) = f.toPolydisc ∘ L := funext fun z ↦ rfl
    rw [heq, ← iteratedFDerivWithin_of_isOpen n hopenV h0V,
      L.iteratedFDerivWithin_comp_right hf_cd hopenU.uniqueDiffOn hopenV.uniqueDiffOn h0V le_rfl,
      hL0, iteratedFDerivWithin_of_isOpen n hopenU (zero_mem_unitPolydisc 1)]
  have happly := congrArg (fun M : ContinuousMultilinearMap ℂ (fun _ : Fin n ↦ ℂ) ℂ ↦
    M (fun _ ↦ 1)) hderiv
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul,
    ContinuousMultilinearMap.compContinuousLinearMap_apply] at happly
  have hvec : (fun _ : Fin n ↦ L 1) = fun _ : Fin n ↦ Pi.single (0 : Fin 1) (1 : ℂ) :=
    funext fun _ ↦ by ext i; fin_cases i; simp [L, e]
  rw [hvec] at happly
  exact happly.symm

/-- Identification of the 1D polydisc Taylor coefficient with
`((n.factorial : ℂ)⁻¹) * iteratedDeriv n f 0` for `f : Complex.DiskHardySpace p`. -/
theorem polydiscTaylorCoeff_one_eq_iteratedDeriv {p : ℝ} (f : Complex.DiskHardySpace p)
    (n : ℕ) :
    polydiscTaylorCoeff f.toPolydisc (fun _ ↦ n) =
      ((n.factorial : ℂ)⁻¹) * iteratedDeriv n f 0 := by
  rw [polydiscTaylorCoeff_eq_holomorphicTaylorCoeff f.toPolydisc.differentiableOn (fun _ ↦ n),
    holomorphicTaylorCoeff_one_eq_iteratedDeriv]

/-! ### 3. Helson's Multidimensional Induction -/

private lemma oneDim_poly_coeff_ineq {p : ℝ} (hp0 : 0 < p)
    (h1d : ∀ g : Complex.DiskHardySpace p, ∀ F : Finset ℕ,
      ∑ n ∈ F, ‖((n.factorial : ℂ)⁻¹) * iteratedDeriv n g 0‖ ^ 2 / genBinom (2 / p) n ≤
        ‖g‖ ^ 2)
    (K : Finset ℕ) (b : ℕ → ℂ) :
    ∑ k ∈ K, ‖b k‖ ^ 2 / genBinom (2 / p) k ≤
      (∫ θ₀ : AddCircle (1 : ℝ),
        ‖∑ k ∈ K, b k * (PolydiscHardyCore.circleChar θ₀) ^ k‖ ^ p
        ∂PolydiscHardyCore.unitCircleMeasure) ^ (2 / p) := by
  let K' : Finset (Fin 1 → ℕ) := K.image (fun k _ ↦ k)
  let b' : (Fin 1 → ℕ) → ℂ := fun α ↦ b (α 0)
  let P : PolydiscHardy p 1 := polydiscPolyHardy p hp0 K' b'
  let g : Complex.DiskHardySpace p := ⟨P⟩
  have hinj : Function.Injective (fun (k : ℕ) (_ : Fin 1) ↦ k) :=
    fun _ _ h ↦ congrFun h 0
  have hcoeff : ∀ k ∈ K,
      ((k.factorial : ℂ)⁻¹) * iteratedDeriv k g 0 = b k := fun k hk ↦ by
    rw [← polydiscTaylorCoeff_one_eq_iteratedDeriv g k]
    change polydiscTaylorCoeff P (fun _ ↦ k) = b k
    rw [polydiscTaylorCoeff_polydiscPolyHardy hp0 K' b' (fun _ ↦ k),
      ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (Finset.mem_image_of_mem _ hk))]
  have hineq : ∑ k ∈ K, ‖b k‖ ^ 2 / genBinom (2 / p) k ≤ ‖g‖ ^ 2 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k hk ↦ ?_)) (h1d g K)
    rw [hcoeff k hk]
  have hnorm_eq : ‖g‖ ^ 2 = (‖P‖ ^ p) ^ (2 / p) := by
    rw [Complex.DiskHardySpace.norm_eq_toPolydisc g,
      ← Real.rpow_mul (PolydiscHardy.norm_nonneg P),
      show p * (2 / p) = 2 by field_simp [hp0.ne'], Real.rpow_two]
  refine hineq.trans_eq (hnorm_eq.trans ?_)
  congr 1
  rw [norm_polydiscPolyHardy_rpow p hp0 K' b', polydiscRadialMean_def]
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) (AddCircle (1 : ℝ)))
      (polydiscTorusMeasure 1) PolydiscHardyCore.unitCircleMeasure := by
    rw [polydiscTorusMeasure_def, PolydiscHardyCore.unitCircleMeasure_def]
    exact MeasureTheory.measurePreserving_funUnique (AddCircle.haarAddCircle (T := 1)) (Fin 1)
  rw [← hmp.symm.integral_comp']
  congr 1; funext θ₀
  have hpt :
      polydiscRadialPoint (fun _ : Fin 1 ↦ (1 : ℝ))
          ((MeasurableEquiv.funUnique (Fin 1) (AddCircle (1 : ℝ))).symm θ₀) =
        fun _ : Fin 1 ↦ PolydiscHardyCore.circleChar θ₀ := by
    ext i; fin_cases i; simp [polydiscRadialPoint_apply, PolydiscHardyCore.circleChar_def]
  rw [hpt, polydiscPoly_def, Finset.sum_image (fun k₁ _ k₂ _ h ↦ hinj h)]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [b']

/-- **Helson's multidimensional inequality for multivariate polynomials (`\eqref{coef}`)**:
for $0 < p < 2$ and $d \in \mathbb{N}$, assuming the one-dimensional Hardy-space coefficient
inequality, every multivariate polynomial $P(z) = \sum_{\alpha \in S} c_\alpha z^\alpha$ satisfies
$\sum_{\alpha \in S} |c_\alpha|^2 / \prod_{i=1}^d c_{2/p}(\alpha_i) \le
\|P\|_{H^p(\mathbb{D}^d)}^2$.
-/
theorem polydiscPoly_coeff_ineq_of_oneDim {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    (h1d : ∀ g : Complex.DiskHardySpace p, ∀ F : Finset ℕ,
      ∑ n ∈ F, ‖((n.factorial : ℂ)⁻¹) * iteratedDeriv n g 0‖ ^ 2 / genBinom (2 / p) n ≤
        ‖g‖ ^ 2)
    {d : ℕ} (S : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℂ) :
    ∑ α ∈ S, ‖c α‖ ^ 2 / (∏ i : Fin d, genBinom (2 / p) (α i)) ≤
      ‖polydiscPolyHardy p hp0 S c‖ ^ 2 := by
  have h2p : 0 < 2 / p := by positivity
  induction d with
  | zero =>
    have hnorm : ‖polydiscPolyHardy p hp0 S c‖ = ‖polydiscPoly S c 0‖ := by
      have hrpow : ‖polydiscPolyHardy p hp0 S c‖ ^ p = ‖polydiscPoly S c 0‖ ^ p := by
        rw [norm_polydiscPolyHardy_rpow p hp0 S c, polydiscRadialMean_def]
        have hpt : ∀ θ : Fin 0 → AddCircle (1 : ℝ),
            polydiscRadialPoint (fun _ ↦ (1 : ℝ)) θ = 0 :=
          fun _ ↦ Subsingleton.elim _ _
        simp_rw [hpt]
        rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
      calc
        ‖polydiscPolyHardy p hp0 S c‖
            = (‖polydiscPolyHardy p hp0 S c‖ ^ p) ^ (1 / p) := by
              rw [← Real.rpow_mul (PolydiscHardy.norm_nonneg _),
                mul_one_div_cancel hp0.ne', Real.rpow_one]
        _ = (‖polydiscPoly S c 0‖ ^ p) ^ (1 / p) := by rw [hrpow]
        _ = ‖polydiscPoly S c 0‖ := by
              rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
    by_cases h0 : (0 : Fin 0 → ℕ) ∈ S
    · have hS : S = {0} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨h0, fun α _ ↦ Subsingleton.elim α 0⟩
      subst hS
      rw [hnorm, polydiscPoly_def]
      simp
    · have hS : S = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun α hα ↦ h0 (Subsingleton.elim α 0 ▸ hα)
      subst hS
      simp [sq_nonneg]
  | succ d ih =>
    classical
    let K : Finset ℕ := S.image (fun α ↦ α 0)
    let S' : Finset (Fin d → ℕ) := S.image Fin.tail
    let c' : ℕ → (Fin d → ℕ) → ℂ :=
      fun k β ↦ if Fin.cons k β ∈ S then c (Fin.cons k β) else 0
    let P : ℕ → (Fin d → ℂ) → ℂ := fun k ↦ polydiscPoly S' (c' k)
    have hmem_prod : ∀ α ∈ S, (α 0, Fin.tail α) ∈ (K ×ˢ S').filter
        (fun q : ℕ × (Fin d → ℕ) ↦ Fin.cons q.1 q.2 ∈ S) := fun α hα ↦
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ hα, Finset.mem_image_of_mem _ hα⟩,
        by simpa only [Fin.cons_self_tail] using hα⟩
    have hpoly_split : ∀ (w : ℂ) (z' : Fin d → ℂ),
        polydiscPoly S c (Fin.cons w z') = ∑ k ∈ K, P k z' * w ^ k := by
      intro w z'
      simp only [P, polydiscPoly_def, Finset.sum_mul]
      rw [← Finset.sum_product']
      have hterm_ite :
          (∑ q ∈ K ×ˢ S',
              (c' q.1 q.2 * ∏ j : Fin d, z' j ^ q.2 j) * w ^ q.1) =
            ∑ q ∈ K ×ˢ S',
              if Fin.cons q.1 q.2 ∈ S then
                c (Fin.cons q.1 q.2) *
                  ∏ i : Fin (d + 1),
                    (Fin.cons (α := fun _ ↦ ℂ) w z' i) ^
                      (Fin.cons (α := fun _ ↦ ℕ) q.1 q.2 i)
              else 0 := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        dsimp only [c']
        split_ifs
        · simp [Fin.prod_univ_succ]; ring
        · simp
      rw [hterm_ite, ← Finset.sum_filter]
      refine Finset.sum_nbij' (fun α ↦ (α 0, Fin.tail α)) (fun q ↦ Fin.cons q.1 q.2)
        hmem_prod (fun q hq ↦ (Finset.mem_filter.mp hq).2)
        (fun α _ ↦ Fin.cons_self_tail α) (fun q _ ↦ by ext <;> simp)
        fun α _ ↦ ?_
      simp only [Fin.cons_self_tail]
    have h1d_pt : ∀ θ' : Fin d → AddCircle (1 : ℝ),
        ∑ k ∈ K, ‖P k (polydiscRadialPoint (fun _ ↦ 1) θ')‖ ^ 2 / genBinom (2 / p) k ≤
          (∫ θ₀ : AddCircle (1 : ℝ),
            ‖polydiscPoly S c (polydiscRadialPoint (fun _ ↦ 1) (Fin.cons θ₀ θ'))‖ ^ p
            ∂PolydiscHardyCore.unitCircleMeasure) ^ (2 / p) := by
      intro θ'
      refine (oneDim_poly_coeff_ineq hp0 h1d K
        (fun k ↦ P k (polydiscRadialPoint (fun _ ↦ 1) θ'))).trans_eq ?_
      congr 2; funext θ₀; congr 2
      have h1eq : (fun _ : Fin (d + 1) ↦ (1 : ℝ)) = Fin.cons 1 (fun _ : Fin d ↦ 1) :=
        funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
      rw [h1eq, PolydiscHardy.polydiscRadialPoint_cons, Complex.ofReal_one, one_mul,
        hpoly_split]
    have hs0 : 0 < p / 2 := half_pos hp0
    have hs1 : p / 2 < 1 := (div_lt_one zero_lt_two).mpr hp2
    have hpt_rpow : ∀ θ' : Fin d → AddCircle (1 : ℝ),
        (∑ k ∈ K, ‖P k (polydiscRadialPoint (fun _ ↦ 1) θ')‖ ^ 2 / genBinom (2 / p) k) ^
          (p / 2) ≤
          ∫ θ₀ : AddCircle (1 : ℝ),
            ‖polydiscPoly S c (polydiscRadialPoint (fun _ ↦ 1) (Fin.cons θ₀ θ'))‖ ^ p
            ∂PolydiscHardyCore.unitCircleMeasure := by
      intro θ'
      have hint_nn : 0 ≤ ∫ θ₀ : AddCircle (1 : ℝ),
          ‖polydiscPoly S c (polydiscRadialPoint (fun _ ↦ 1) (Fin.cons θ₀ θ'))‖ ^ p
          ∂PolydiscHardyCore.unitCircleMeasure :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
      have hpow := Real.rpow_le_rpow
        (Finset.sum_nonneg fun k _ ↦
          div_nonneg (sq_nonneg _) (genBinom_pos h2p k).le)
        (h1d_pt θ') hs0.le
      rwa [← Real.rpow_mul hint_nn, show (2 / p) * (p / 2) = 1 by field_simp [hp0.ne'],
        Real.rpow_one] at hpow
    have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    let μ := polydiscTorusMeasure d
    let μ0 := PolydiscHardyCore.unitCircleMeasure
    let a : ℕ → (Fin d → AddCircle (1 : ℝ)) → ℝ :=
      fun k θ' ↦ ‖P k (polydiscRadialPoint (fun _ ↦ 1) θ')‖ ^ 2 / genBinom (2 / p) k
    have ha_cont : ∀ k : ℕ, Continuous (a k) := fun k ↦
      (((differentiable_polydiscPoly S' (c' k)).continuous.comp
        (continuous_polydiscRadialPoint (fun _ ↦ 1))).norm.pow 2).div_const _
    have ha_nn : ∀ k ∈ K, ∀ θ', 0 ≤ a k θ' :=
      fun k _ θ' ↦ div_nonneg (sq_nonneg _) (genBinom_pos h2p k).le
    have ha_int : ∀ k ∈ K, Integrable (fun θ' ↦ (a k θ') ^ (p / 2)) μ := fun k _ ↦
      ((ha_cont k).rpow_const fun _ ↦ Or.inr hs0.le).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsum_cont : Continuous (fun θ' : Fin d → AddCircle (1 : ℝ) ↦
        (∑ k ∈ K, a k θ') ^ (p / 2)) := by
      refine Continuous.rpow_const ?_ fun _ ↦ Or.inr hs0.le
      induction K using Finset.induction_on with
      | empty => simp [continuous_const]
      | insert k K hk ihK =>
        simp_rw [Finset.sum_insert hk]
        exact (ha_cont k).add ihK
    have hsum_int : Integrable (fun θ' ↦ (∑ k ∈ K, a k θ') ^ (p / 2)) μ :=
      hsum_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    let G : (Fin (d + 1) → AddCircle (1 : ℝ)) → ℝ :=
      fun θ ↦ ‖polydiscPoly S c (polydiscRadialPoint (fun _ ↦ 1) θ)‖ ^ p
    have hG_cont : Continuous G :=
      ((differentiable_polydiscPoly S c).continuous.comp
        (continuous_polydiscRadialPoint (fun _ ↦ 1))).norm.rpow_const
        fun _ ↦ Or.inr hp0.le
    have hG_prod_int : Integrable
        (fun q : AddCircle (1 : ℝ) × (Fin d → AddCircle (1 : ℝ)) ↦
          G (Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) q.1 q.2))
        (μ0.prod μ) := by
      have hcs : Continuous
          (fun q : AddCircle (1 : ℝ) × (Fin d → AddCircle (1 : ℝ)) ↦
            Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) q.1 q.2) :=
        continuous_pi fun i ↦ Fin.cases continuous_fst
          (fun j ↦ (continuous_apply j).comp continuous_snd) i
      exact (hG_cont.comp hcs).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_mono :
        (∫ θ', (∑ k ∈ K, a k θ') ^ (p / 2) ∂μ) ≤
          ∫ θ', (∫ θ₀, G (Fin.cons θ₀ θ') ∂μ0) ∂μ :=
      integral_mono hsum_int hG_prod_int.integral_prod_right hpt_rpow
    have hmink :
        (∑ k ∈ K, (∫ θ', (a k θ') ^ (p / 2) ∂μ) ^ (1 / (p / 2))) ^ (p / 2) ≤
          ‖polydiscPolyHardy p hp0 S c‖ ^ p := by
      refine (sum_rpow_integral_le_integral_sum_rpow K hs0 hs1 ha_nn ha_int hsum_int).trans
        (hint_mono.trans_eq ?_)
      rw [← integral_prod_symm (fun q : AddCircle (1 : ℝ) × (Fin d → AddCircle (1 : ℝ)) ↦
        G (Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) q.1 q.2)) hG_prod_int]
      dsimp only [μ0, μ]
      rw [← PolydiscHardy.integral_polydiscTorus_succ G,
        norm_polydiscPolyHardy_rpow p hp0 S c, polydiscRadialMean_def]
    have houter :
        ∑ k ∈ K, (∫ θ', (a k θ') ^ (p / 2) ∂μ) ^ (2 / p) ≤
          ‖polydiscPolyHardy p hp0 S c‖ ^ 2 := by
      have hsum_nn : 0 ≤ ∑ k ∈ K, (∫ θ', (a k θ') ^ (p / 2) ∂μ) ^ (1 / (p / 2)) :=
        Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg
          (integral_nonneg fun θ' ↦ Real.rpow_nonneg (ha_nn k (by assumption) θ') _) _
      have hpow := Real.rpow_le_rpow
        (Real.rpow_nonneg hsum_nn (p / 2)) hmink h2p.le
      rw [← Real.rpow_mul hsum_nn, show (p / 2) * (2 / p) = 1 by field_simp [hp0.ne'],
        Real.rpow_one, ← Real.rpow_mul (PolydiscHardy.norm_nonneg _),
        show p * (2 / p) = 2 by field_simp [hp0.ne'], Real.rpow_two] at hpow
      simpa only [one_div_div] using hpow
    have hslice_term : ∀ k ∈ K,
        (∫ θ', (a k θ') ^ (p / 2) ∂μ) ^ (2 / p) =
          ‖polydiscPolyHardy p hp0 S' (c' k)‖ ^ 2 / genBinom (2 / p) k := fun k _ ↦ by
      have hgk : 0 < genBinom (2 / p) k := genBinom_pos h2p k
      have hint_eq :
          (∫ θ', (a k θ') ^ (p / 2) ∂μ) =
            ‖polydiscPolyHardy p hp0 S' (c' k)‖ ^ p / (genBinom (2 / p) k) ^ (p / 2) := by
        have hpt : ∀ θ', (a k θ') ^ (p / 2) =
            ‖P k (polydiscRadialPoint (fun _ ↦ 1) θ')‖ ^ p /
              (genBinom (2 / p) k) ^ (p / 2) := fun θ' ↦ by
          dsimp only [a]
          rw [Real.div_rpow (sq_nonneg _) hgk.le, ← Real.rpow_two,
            ← Real.rpow_mul (norm_nonneg _),
            show (2 : ℝ) * (p / 2) = p by ring]
        simp_rw [hpt]
        rw [integral_div, norm_polydiscPolyHardy_rpow p hp0 S' (c' k), polydiscRadialMean_def]
      rw [hint_eq, Real.div_rpow (Real.rpow_nonneg (PolydiscHardy.norm_nonneg _) p)
        (Real.rpow_nonneg hgk.le _),
        ← Real.rpow_mul (PolydiscHardy.norm_nonneg _),
        show p * (2 / p) = 2 by field_simp [hp0.ne'], Real.rpow_two,
        ← Real.rpow_mul hgk.le, show (p / 2) * (2 / p) = 1 by field_simp [hp0.ne'],
        Real.rpow_one]
    have hrec :
        (∑ k ∈ K, ∑ β ∈ S',
            ‖c' k β‖ ^ 2 / (genBinom (2 / p) k * ∏ j : Fin d, genBinom (2 / p) (β j))) ≤
          ‖polydiscPolyHardy p hp0 S c‖ ^ 2 := by
      refine le_trans (Finset.sum_le_sum fun k hk ↦ ?_) houter
      rw [hslice_term k hk]
      have hgk : 0 < genBinom (2 / p) k := genBinom_pos h2p k
      have hih := div_le_div_of_nonneg_right (ih S' (c' k)) hgk.le
      rw [Finset.sum_div] at hih
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun β _ ↦ ?_)) hih
      rw [div_div, mul_comm (∏ j : Fin d, genBinom (2 / p) (β j)) (genBinom (2 / p) k)]
    refine le_trans (le_of_eq ?_) hrec
    rw [← Finset.sum_product']
    have hfilt :
        (∑ q ∈ K ×ˢ S',
            ‖c' q.1 q.2‖ ^ 2 /
              (genBinom (2 / p) q.1 * ∏ j : Fin d, genBinom (2 / p) (q.2 j))) =
          ∑ q ∈ (K ×ˢ S').filter (fun q : ℕ × (Fin d → ℕ) ↦ Fin.cons q.1 q.2 ∈ S),
            ‖c (Fin.cons q.1 q.2)‖ ^ 2 /
              (∏ i : Fin (d + 1), genBinom (2 / p) (Fin.cons (α := fun _ ↦ ℕ) q.1 q.2 i)) := by
      have hzero : ∀ q ∈ K ×ˢ S', Fin.cons q.1 q.2 ∉ S →
          ‖c' q.1 q.2‖ ^ 2 /
            (genBinom (2 / p) q.1 * ∏ j : Fin d, genBinom (2 / p) (q.2 j)) = 0 :=
        fun q _ hq ↦ by simp [c', hq]
      rw [← Finset.sum_filter_of_ne (fun q hq hne ↦ by_contra fun hnot ↦ hne (hzero q hq hnot))]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqS : Fin.cons q.1 q.2 ∈ S := (Finset.mem_filter.mp hq).2
      dsimp only [c']
      rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hqS), Fin.prod_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
    rw [hfilt]
    refine Finset.sum_nbij' (fun α ↦ (α 0, Fin.tail α)) (fun q ↦ Fin.cons q.1 q.2)
      hmem_prod (fun q hq ↦ (Finset.mem_filter.mp hq).2)
      (fun α _ ↦ Fin.cons_self_tail α) (fun q _ ↦ by ext <;> simp)
      fun α _ ↦ ?_
    simp only [Fin.cons_self_tail]

private lemma summable_prod_geometric_of_nonneg_lt_one {d : ℕ} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun α : Fin d → ℕ ↦ ∏ i : Fin d, q ^ α i) := by
  refine (TauCeti.hasSum_prod_geometric_of_norm_lt_one (ι := Fin d) (r := fun _ : Fin d ↦ q)
    fun _ ↦ ?_).summable
  rw [Real.norm_of_nonneg hq0]
  exact hq1

private lemma tendsto_box_finset_atTop (d : ℕ) :
    Filter.Tendsto
      (fun N : ℕ ↦ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (N + 1)))
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro s
  refine ⟨s.sup (fun α ↦ Finset.univ.sup α), fun N hN α hα ↦
    Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr ?_⟩
  have h1 : α i ≤ Finset.univ.sup α := Finset.le_sup (Finset.mem_univ i)
  have h2 : Finset.univ.sup α ≤ s.sup (fun α ↦ Finset.univ.sup α) := Finset.le_sup hα
  omega

private lemma norm_polydiscPoly_box_rpow_le {d : ℕ} {p M ρ : ℝ} (hp0 : 0 < p) (hM : 0 ≤ M)
    (hρ0 : 0 < ρ)
    (hu_sum : Summable (fun α : Fin d → ℕ ↦ M * ∏ i : Fin d, ρ⁻¹ ^ α i))
    {c : (Fin d → ℕ) → ℂ}
    (hc : ∀ α : Fin d → ℕ, ‖c α‖ ≤ M * ∏ i : Fin d, ρ⁻¹ ^ α i)
    (B : Finset (Fin d → ℕ)) (θ : Fin d → AddCircle (1 : ℝ)) :
    ‖‖polydiscPoly B c (polydiscRadialPoint (fun _ ↦ 1) θ)‖ ^ p‖ ≤
      (∑' α : Fin d → ℕ, M * ∏ i : Fin d, ρ⁻¹ ^ α i) ^ p := by
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
  refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp0.le
  rw [polydiscPoly_def]
  have hsum_le :
      (∑ α ∈ B, M * ∏ i : Fin d, ρ⁻¹ ^ α i) ≤
        ∑' α : Fin d → ℕ, M * ∏ i : Fin d, ρ⁻¹ ^ α i :=
    hu_sum.sum_le_tsum B fun α _ ↦
      mul_nonneg hM (Finset.prod_nonneg fun i _ ↦ pow_nonneg (inv_nonneg.mpr hρ0.le) _)
  calc
    ‖∑ α ∈ B, c α * ∏ i : Fin d, (polydiscRadialPoint (fun _ ↦ 1) θ i) ^ α i‖
        ≤ ∑ α ∈ B, ‖c α * ∏ i : Fin d, (polydiscRadialPoint (fun _ ↦ 1) θ i) ^ α i‖ :=
          norm_sum_le _ _
    _ = ∑ α ∈ B, ‖c α‖ := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [norm_mul, norm_prod]
          have hprod1 : (∏ i : Fin d, ‖polydiscRadialPoint (fun _ ↦ 1) θ i ^ α i‖) = 1 :=
            Finset.prod_eq_one fun i _ ↦ by
              rw [norm_pow, norm_polydiscRadialPoint_apply, abs_of_nonneg zero_le_one, one_pow]
          rw [hprod1, mul_one]
    _ ≤ ∑ α ∈ B, M * ∏ i : Fin d, ρ⁻¹ ^ α i := Finset.sum_le_sum fun α _ ↦ hc α
    _ ≤ ∑' α : Fin d → ℕ, M * ∏ i : Fin d, ρ⁻¹ ^ α i := hsum_le

private lemma tendsto_norm_polydiscPolyHardy_radDil {p : ℝ} (hp0 : 0 < p) {d : ℕ}
    (f : PolydiscHardy p d) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Filter.Tendsto
      (fun N : ℕ ↦
        ‖polydiscPolyHardy p hp0
          (Fintype.piFinset (fun _ : Fin d ↦ Finset.range (N + 1)))
          (fun α ↦ ((r : ℂ) ^ (∑ i : Fin d, α i)) * polydiscTaylorCoeff f α)‖ ^ 2)
      Filter.atTop
      (𝓝 (‖let _ : Fact (0 < p) := ⟨hp0⟩; PolydiscHardy.radDil hr0.le hr1 f‖ ^ 2)) := by
  let _ : Fact (0 < p) := ⟨hp0⟩
  have h2p : 0 < 2 / p := by positivity
  set f_r : PolydiscHardy p d := PolydiscHardy.radDil hr0.le hr1 f
  set F_r : (Fin d → ℂ) → ℂ := fun z ↦ f (fun i ↦ (r : ℂ) * z i)
  let U_r : Set (Fin d → ℂ) := Set.univ.pi fun _ : Fin d ↦ Metric.ball (0 : ℂ) r⁻¹
  have hU_open : IsOpen U_r := isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball
  have hU_comp : Complex.IsCompleteReinhardt U_r :=
    Complex.isCompleteReinhardt_iff.mpr fun z w hz hw i _ ↦ by
      have hzi : ‖z i‖ < r⁻¹ := by simpa [Metric.mem_ball] using hz i trivial
      simpa [Metric.mem_ball] using (hw i).trans_lt hzi
  have hF_diff : DifferentiableOn ℂ F_r U_r := by
    refine f.differentiableOn.comp
      (differentiable_pi.mpr fun i ↦
        (differentiable_const (r : ℂ)).mul (differentiable_apply i)).differentiableOn
      fun z hz ↦ mem_unitPolydisc_iff.mpr fun i ↦ ?_
    have hzi : ‖z i‖ < r⁻¹ := by simpa [Metric.mem_ball] using hz i trivial
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact (mul_lt_mul_of_pos_left hzi hr0).trans_eq (mul_inv_cancel₀ hr0.ne')
  set c_r : (Fin d → ℕ) → ℂ :=
    fun α ↦ ((r : ℂ) ^ (∑ i : Fin d, α i)) * polydiscTaylorCoeff f α
  have hc_r : ∀ α : Fin d → ℕ, Complex.holomorphicTaylorCoeff F_r 0 α = c_r α := by
    intro α
    have hev : F_r =ᶠ[𝓝 (0 : Fin d → ℂ)] f_r :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨unitPolydisc d, (isOpen_unitPolydisc d).mem_nhds (zero_mem_unitPolydisc d),
          fun z hz ↦ (PolydiscHardy.radDil_apply_of_mem hr0.le hr1 f hz).symm⟩
    have hht : Complex.holomorphicTaylorCoeff F_r 0 α =
        Complex.holomorphicTaylorCoeff f_r 0 α := by
      rw [Complex.holomorphicTaylorCoeff_def, Complex.holomorphicTaylorCoeff_def]
      congr 2; funext a
      rw [(hev.iteratedFDeriv ℂ (∑ j, α j)).eq_of_nhds]
    rw [hht, ← polydiscTaylorCoeff_eq_holomorphicTaylorCoeff f_r.differentiableOn α,
      polydiscTaylorCoeff_radDil hr0.le hr1 f α]
  have h1r_inv : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr1
  set ρ : ℝ := (1 + r⁻¹) / 2
  have h1ρ : 1 < ρ := by dsimp [ρ]; linarith
  have hρ_lt : ρ < r⁻¹ := by dsimp [ρ]; linarith
  have hρ0 : 0 < ρ := zero_lt_one.trans h1ρ
  have hK_sub : (Set.univ.pi fun _ : Fin d ↦ Metric.closedBall (0 : ℂ) ρ) ⊆ U_r :=
    fun z hz i _ ↦ Metric.mem_ball.mpr <| by
      rw [dist_zero_right]
      have hzi : ‖z i‖ ≤ ρ := by simpa [Metric.mem_closedBall] using hz i trivial
      exact hzi.trans_lt hρ_lt
  have hK_comp : IsCompact (Set.univ.pi fun _ : Fin d ↦ Metric.sphere (0 : ℂ) ρ) :=
    isCompact_univ_pi fun _ ↦ isCompact_sphere 0 ρ
  obtain ⟨M₀, hM₀⟩ := hK_comp.exists_bound_of_continuousOn
    (hF_diff.continuousOn.mono ((pi_mono fun _ _ ↦ sphere_subset_closedBall).trans hK_sub))
  set M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hM : ∀ ζ ∈ Set.univ.pi fun _ : Fin d ↦ Metric.sphere (0 : ℂ) ρ, ‖F_r ζ‖ ≤ M :=
    fun ζ hζ ↦ (hM₀ ζ hζ).trans (le_max_left M₀ 0)
  have hc_bound : ∀ α : Fin d → ℕ, ‖c_r α‖ ≤ M * ∏ i : Fin d, ρ⁻¹ ^ α i := by
    intro α
    rw [← hc_r α]
    exact Complex.norm_holomorphicTaylorCoeff_le hU_open hF_diff
      (c := (0 : Fin d → ℂ)) (R := fun _ ↦ ρ) (fun _ ↦ hρ0) hK_sub hM α
  have hu_sum : Summable (fun α : Fin d → ℕ ↦ M * ∏ i : Fin d, ρ⁻¹ ^ α i) :=
    (summable_prod_geometric_of_nonneg_lt_one (inv_nonneg.mpr hρ0.le)
      (inv_lt_one_of_one_lt₀ h1ρ)).mul_left M
  set B : ℕ → Finset (Fin d → ℕ) :=
    fun N ↦ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (N + 1))
  have hpt_lim : ∀ θ : Fin d → AddCircle (1 : ℝ),
      Filter.Tendsto
        (fun N : ℕ ↦ ‖polydiscPoly (B N) c_r (polydiscRadialPoint (fun _ ↦ 1) θ)‖ ^ p)
        Filter.atTop
        (𝓝 (‖F_r (polydiscRadialPoint (fun _ ↦ 1) θ)‖ ^ p)) := by
    intro θ
    set z : Fin d → ℂ := polydiscRadialPoint (fun _ ↦ 1) θ
    have hzU : z ∈ U_r := fun i _ ↦ Metric.mem_ball.mpr <| by
      rw [dist_zero_right, norm_polydiscRadialPoint_apply, abs_of_nonneg zero_le_one]
      exact h1r_inv
    have hsum :=
      (Complex.hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
        hU_open hU_comp hF_diff hzU).congr_fun fun α ↦ by
          rw [hc_r α, smul_eq_mul, mul_comm]
    have htend : Filter.Tendsto (fun N : ℕ ↦ polydiscPoly (B N) c_r z)
        Filter.atTop (𝓝 (F_r z)) :=
      hsum.comp (tendsto_box_finset_atTop d)
    exact ((continuous_id.rpow_const (p := p) fun _ ↦ Or.inr hp0.le).tendsto _).comp
      htend.norm
  set K_bound : ℝ := ∑' α : Fin d → ℕ, M * ∏ i : Fin d, ρ⁻¹ ^ α i
  have hint_p :
      Filter.Tendsto
        (fun N : ℕ ↦ ‖polydiscPolyHardy p hp0 (B N) c_r‖ ^ p)
        Filter.atTop (𝓝 (‖f_r‖ ^ p)) := by
    have hdom := MeasureTheory.tendsto_integral_of_dominated_convergence
      (μ := polydiscTorusMeasure d)
      (fun _ ↦ K_bound ^ p)
      (fun N ↦ ((differentiable_polydiscPoly (B N) c_r).continuous.comp
        (continuous_polydiscRadialPoint (fun _ ↦ 1))).norm.rpow_const
        (fun _ ↦ Or.inr hp0.le) |>.aestronglyMeasurable)
      (integrable_const (K_bound ^ p))
      (fun N ↦ Eventually.of_forall
        (norm_polydiscPoly_box_rpow_le hp0 hM_nn hρ0 hu_sum hc_bound (B N)))
      (Eventually.of_forall hpt_lim)
    have hcongr_lhs : ∀ N : ℕ,
        (∫ θ, ‖polydiscPoly (B N) c_r (polydiscRadialPoint (fun _ ↦ 1) θ)‖ ^ p
          ∂polydiscTorusMeasure d) = ‖polydiscPolyHardy p hp0 (B N) c_r‖ ^ p := fun N ↦ by
      rw [norm_polydiscPolyHardy_rpow p hp0 (B N) c_r, polydiscRadialMean_def]
    have hcongr_rhs :
        (∫ θ, ‖F_r (polydiscRadialPoint (fun _ ↦ 1) θ)‖ ^ p ∂polydiscTorusMeasure d) =
          ‖f_r‖ ^ p := by
      rw [PolydiscHardy.norm_dilate_rpow hr0.le hr1 f, polydiscRadialMean_def]
      congr 1; funext θ; dsimp only [F_r]
      congr 3; funext i; simp [polydiscRadialPoint_apply]
    rw [hcongr_rhs] at hdom
    exact hdom.congr hcongr_lhs
  have hp2_lim :=
    ((continuous_id.rpow_const (p := 2 / p) fun _ ↦ Or.inr h2p.le).tendsto (‖f_r‖ ^ p)).comp
      hint_p
  have hrhs_eq : (‖f_r‖ ^ p) ^ (2 / p) = ‖f_r‖ ^ 2 := by
    rw [← Real.rpow_mul (PolydiscHardy.norm_nonneg _),
      show p * (2 / p) = 2 by field_simp [hp0.ne'], Real.rpow_two]
  change Filter.Tendsto (fun N : ℕ ↦ ‖polydiscPolyHardy p hp0 (B N) c_r‖ ^ 2)
    Filter.atTop (𝓝 (‖f_r‖ ^ 2))
  rw [← hrhs_eq]
  refine hp2_lim.congr' (Eventually.of_forall fun N ↦ ?_)
  dsimp only [Function.comp_def, id_eq]
  rw [← Real.rpow_mul (PolydiscHardy.norm_nonneg _),
    show p * (2 / p) = 2 by field_simp [hp0.ne'], Real.rpow_two]

private lemma polydiscHardy_coeff_ineq_radDil {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    (h1d : ∀ g : Complex.DiskHardySpace p, ∀ F : Finset ℕ,
      ∑ n ∈ F, ‖((n.factorial : ℂ)⁻¹) * iteratedDeriv n g 0‖ ^ 2 / genBinom (2 / p) n ≤
        ‖g‖ ^ 2)
    {d : ℕ} (f : PolydiscHardy p d) (S : Finset (Fin d → ℕ))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∑ α ∈ S, r ^ (2 * ∑ i : Fin d, α i) *
      (‖polydiscTaylorCoeff f α‖ ^ 2 / (∏ i : Fin d, genBinom (2 / p) (α i))) ≤
      ‖f‖ ^ 2 := by
  let _ : Fact (0 < p) := ⟨hp0⟩
  have h2p : 0 < 2 / p := by positivity
  set f_r : PolydiscHardy p d := PolydiscHardy.radDil hr0.le hr1 f
  set c_r : (Fin d → ℕ) → ℂ :=
    fun α ↦ ((r : ℂ) ^ (∑ i : Fin d, α i)) * polydiscTaylorCoeff f α
  set B : ℕ → Finset (Fin d → ℕ) :=
    fun N ↦ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (N + 1))
  have hint_lim := tendsto_norm_polydiscPolyHardy_radDil hp0 f hr0 hr1
  set N₀ : ℕ := S.sup (fun α ↦ Finset.univ.sup α)
  have hle_fr :
      (∑ α ∈ S, r ^ (2 * ∑ i : Fin d, α i) *
        (‖polydiscTaylorCoeff f α‖ ^ 2 / (∏ i : Fin d, genBinom (2 / p) (α i)))) ≤
        ‖f_r‖ ^ 2 := by
    refine ge_of_tendsto hint_lim ?_
    filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
    have hsub : S ⊆ B N := fun α hα ↦ Fintype.mem_piFinset.mpr fun i ↦
      Finset.mem_range.mpr (by
        have h1 : α i ≤ Finset.univ.sup α := Finset.le_sup (Finset.mem_univ i)
        have h2 : Finset.univ.sup α ≤ N₀ := Finset.le_sup hα
        omega)
    have hterm_eq : ∀ α : Fin d → ℕ,
        r ^ (2 * ∑ i : Fin d, α i) *
          (‖polydiscTaylorCoeff f α‖ ^ 2 / (∏ i : Fin d, genBinom (2 / p) (α i))) =
          ‖c_r α‖ ^ 2 / (∏ i : Fin d, genBinom (2 / p) (α i)) := fun α ↦ by
      dsimp only [c_r]
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le, mul_pow,
        ← pow_mul, mul_comm (∑ i : Fin d, α i) 2, mul_div_assoc']
    simp_rw [hterm_eq]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun α _ _ ↦
      div_nonneg (sq_nonneg _)
        (Finset.prod_nonneg fun i _ ↦ (genBinom_pos h2p (α i)).le)) ?_
    exact polydiscPoly_coeff_ineq_of_oneDim hp0 hp2 h1d (B N) c_r
  exact hle_fr.trans (pow_le_pow_left₀ (PolydiscHardy.norm_nonneg _)
    (PolydiscHardy.norm_radDil_le hr0.le hr1 f) 2)

/-- **Helson's multidimensional inequality on `PolydiscHardy p d` (finite partial sums)**:
for $0 < p < 2$ and $d \in \mathbb{N}$, assuming the one-dimensional Hardy-space coefficient
inequality, every $f \in H^p(\mathbb{D}^d)$ satisfies
$\sum_{\alpha \in S} |a_\alpha(f)|^2 / \prod_{i=1}^d c_{2/p}(\alpha_i) \le
\|f\|_{H^p(\mathbb{D}^d)}^2$
for every finite index set $S \subset \mathbb{N}^d$. -/
theorem polydiscHardy_coeff_ineq_of_oneDim {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    (h1d : ∀ g : Complex.DiskHardySpace p, ∀ F : Finset ℕ,
      ∑ n ∈ F, ‖((n.factorial : ℂ)⁻¹) * iteratedDeriv n g 0‖ ^ 2 / genBinom (2 / p) n ≤
        ‖g‖ ^ 2)
    {d : ℕ} (f : PolydiscHardy p d) (S : Finset (Fin d → ℕ)) :
    ∑ α ∈ S, ‖polydiscTaylorCoeff f α‖ ^ 2 / (∏ i : Fin d, genBinom (2 / p) (α i)) ≤
      ‖f‖ ^ 2 := by
  have hlim_r :
      Filter.Tendsto
        (fun r : ℝ ↦ ∑ α ∈ S, r ^ (2 * ∑ i : Fin d, α i) *
          (‖polydiscTaylorCoeff f α‖ ^ 2 / (∏ i : Fin d, genBinom (2 / p) (α i))))
        (𝓝[<] (1 : ℝ))
        (𝓝 (∑ α ∈ S,
          ‖polydiscTaylorCoeff f α‖ ^ 2 / (∏ i : Fin d, genBinom (2 / p) (α i)))) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert α S hα ihS =>
      simp_rw [Finset.sum_insert hα]
      have hp_lim : Filter.Tendsto (fun r : ℝ ↦ r ^ (2 * ∑ i : Fin d, α i))
          (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
        simpa using ((continuous_pow (2 * ∑ i : Fin d, α i)).tendsto (1 : ℝ)).mono_left
          nhdsWithin_le_nhds
      have hterm_lim :
          Filter.Tendsto
            (fun r : ℝ ↦
              r ^ (2 * ∑ i : Fin d, α i) *
                (‖polydiscTaylorCoeff f α‖ ^ 2 / (∏ i : Fin d, genBinom (2 / p) (α i))))
            (𝓝[<] (1 : ℝ))
            (𝓝 (‖polydiscTaylorCoeff f α‖ ^ 2 / (∏ i : Fin d, genBinom (2 / p) (α i)))) := by
        simpa only [one_mul] using hp_lim.mul tendsto_const_nhds
      exact hterm_lim.add ihS
  refine le_of_tendsto hlim_r ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact polydiscHardy_coeff_ineq_radDil hp0 hp2 h1d f S hr.1 hr.2

/-- **Summability of weighted squared Taylor coefficients in `PolydiscHardy p d`**:
for $0 < p < 2$ and $d \in \mathbb{N}$, assuming the one-dimensional Hardy-space coefficient
inequality, the family
$\alpha \mapsto |a_\alpha(f)|^2 / \prod_{i=1}^d c_{2/p}(\alpha_i)$ is summable over
$\mathbb{N}^d$ for every $f \in H^p(\mathbb{D}^d)$. -/
theorem summable_polydiscHardy_coeff_of_oneDim {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    (h1d : ∀ g : Complex.DiskHardySpace p, ∀ F : Finset ℕ,
      ∑ n ∈ F, ‖((n.factorial : ℂ)⁻¹) * iteratedDeriv n g 0‖ ^ 2 / genBinom (2 / p) n ≤
        ‖g‖ ^ 2)
    {d : ℕ} (f : PolydiscHardy p d) :
    Summable (fun α : Fin d → ℕ ↦
      ‖polydiscTaylorCoeff f α‖ ^ 2 / (∏ i : Fin d, genBinom (2 / p) (α i))) :=
  summable_of_sum_le
    (fun α ↦ div_nonneg (sq_nonneg _)
      (Finset.prod_nonneg fun i _ ↦ (genBinom_pos (by positivity) (α i)).le))
    (polydiscHardy_coeff_ineq_of_oneDim hp0 hp2 h1d f)

/-- **Helson's multidimensional inequality on `PolydiscHardy p d` (infinite series)**:
for $0 < p < 2$ and $d \in \mathbb{N}$, assuming the one-dimensional Hardy-space coefficient
inequality, every $f \in H^p(\mathbb{D}^d)$ satisfies
$$\sum_{\alpha \in \mathbb{N}^d} \frac{|a_\alpha(f)|^2}{\prod_{i=1}^d c_{2/p}(\alpha_i)}
\le \|f\|_{H^p(\mathbb{D}^d)}^2.$$ -/
theorem tsum_polydiscHardy_coeff_ineq_of_oneDim {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    (h1d : ∀ g : Complex.DiskHardySpace p, ∀ F : Finset ℕ,
      ∑ n ∈ F, ‖((n.factorial : ℂ)⁻¹) * iteratedDeriv n g 0‖ ^ 2 / genBinom (2 / p) n ≤
        ‖g‖ ^ 2)
    {d : ℕ} (f : PolydiscHardy p d) :
    ∑' α : Fin d → ℕ,
      ‖polydiscTaylorCoeff f α‖ ^ 2 / (∏ i : Fin d, genBinom (2 / p) (α i)) ≤
        ‖f‖ ^ 2 :=
  Real.tsum_le_of_sum_le
    (fun α ↦ div_nonneg (sq_nonneg _)
      (Finset.prod_nonneg fun i _ ↦ (genBinom_pos (by positivity) (α i)).le))
    (polydiscHardy_coeff_ineq_of_oneDim hp0 hp2 h1d f)

/-! ### 4. Dirichlet Polynomial Theorem 5.1 Bridge -/

/-- **Theorem 5.1 (`arXiv:2203.12349`, `main.tex:432--437`)**: for every $0 < p < 2$,
$N \in \mathbb{N}$, and $a : \mathbb{N} \to \mathbb{C}$,
$$\sum_{n=1}^N \frac{|a_n|^2}{d_{2/p}(n)} \le \|f\|_{\mathcal{H}^p}^2,$$
where $f(s) = \sum_{n=1}^N a_n n^{-s}$, deduced from the one-dimensional Hardy-space
coefficient inequality via Helson's multidimensional induction and the Bohr correspondence. -/
theorem dirichletPoly_coeff_ineq_of_oneDim {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    (h1d : ∀ g : Complex.DiskHardySpace p, ∀ F : Finset ℕ,
      ∑ n ∈ F, ‖((n.factorial : ℂ)⁻¹) * iteratedDeriv n g 0‖ ^ 2 / genBinom (2 / p) n ≤
        ‖g‖ ^ 2)
    (N : ℕ) (a : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 / divisorCoeff (2 / p) n ≤
      dirichletHardyNorm p (dirichletPoly N a) ^ 2 := by
  classical
  let S : Finset (Fin (numPrimesUpTo N) → ℕ) := (Finset.Icc 1 N).image (primeExpVector N)
  let c : (Fin (numPrimesUpTo N) → ℕ) → ℂ :=
    fun α ↦ ∑ n ∈ Finset.Icc 1 N, if primeExpVector N n = α then a n else 0
  have hc_eval : ∀ n ∈ Finset.Icc 1 N, c (primeExpVector N n) = a n := fun n hn ↦ by
    dsimp [c]
    rw [Finset.sum_eq_single n]
    · simp
    · intro m hm hmn
      simp [(injOn_primeExpVector N).ne hm hn hmn]
    · intro hmem
      exact False.elim (hmem hn)
  have hbohr_eq : polydiscPolyHardy p hp0 S c = bohrHardy p hp0 N a := by
    ext z hz
    rw [polydiscPolyHardy_apply_of_mem hp0 S c hz, bohrHardy_apply_of_mem hp0 N a hz,
      polydiscPoly_def, bohrPoly_def,
      Finset.sum_image (fun m hm n hn h ↦ injOn_primeExpVector N hm hn h)]
    exact Finset.sum_congr rfl fun n hn ↦ by rw [hc_eval n hn]
  have hineq := polydiscPoly_coeff_ineq_of_oneDim hp0 hp2 h1d S c
  rw [hbohr_eq, ← dirichletHardyNorm_dirichletPoly_eq_norm_bohrHardy hp0 N a] at hineq
  refine le_trans ?_ hineq
  rw [Finset.sum_image (fun m hm n hn h ↦ injOn_primeExpVector N hm hn h)]
  exact le_of_eq (Finset.sum_congr rfl fun n hn ↦ by
    rw [hc_eval n hn, divisorCoeff_eq_prod_primeExpVector (2 / p) hn])

/-! ### 5. Counterexample to the Missing Square in `\eqref{coef}` -/

/-- **Refutation of the missing square in `\eqref{coef}` (`main.tex:428`)**: for every $0 < p < 2$
and $d \in \mathbb{N}$, the literal printed inequality
$\sum_\alpha |a_\alpha(f)|^2 / \prod_i c_{2/p}(\alpha_i) \le \|f\|_{H^p(\mathbb{D}^d)}$
without the square on the right-hand side is false, witnessed by the constant function
$f(z) \equiv 2 = 2 \cdot \mathrm{monomial}\,p\,d\,0$ (which gives $4 \le 2$). -/
theorem not_polydisc_coeff_le_norm_without_sq {p : ℝ} (hp0 : 0 < p) (_hp2 : p < 2) (d : ℕ) :
    ¬ (∀ f : PolydiscHardy p d,
      ∑' α : Fin d → ℕ,
        ‖polydiscTaylorCoeff f α‖ ^ 2 / (∏ i : Fin d, genBinom (2 / p) (α i)) ≤ ‖f‖) := by
  intro h
  let _ : Fact (0 < p) := ⟨hp0⟩
  let f : PolydiscHardy p d := (2 : ℂ) • PolydiscHardy.monomial p d 0
  have hf_norm : ‖f‖ = 2 := by
    dsimp [f]
    rw [PolydiscHardy.norm_smul, PolydiscHardy.norm_monomial, mul_one]
    norm_num
  have hf_coeff : ∀ α : Fin d → ℕ,
      polydiscTaylorCoeff f α = if α = 0 then (2 : ℂ) else 0 := fun α ↦ by
    have hfn : (⇑f : (Fin d → ℂ) → ℂ) = fun z ↦ (2 : ℂ) * (PolydiscHardy.monomial p d 0) z := rfl
    rw [hfn, polydiscTaylorCoeff_smul, polydiscTaylorCoeff_monomial]
    split_ifs <;> simp
  have htsum :
      (∑' α : Fin d → ℕ,
        ‖polydiscTaylorCoeff f α‖ ^ 2 / (∏ i : Fin d, genBinom (2 / p) (α i))) = 4 := by
    have hterm :
        (fun α : Fin d → ℕ ↦
          ‖polydiscTaylorCoeff f α‖ ^ 2 / (∏ i : Fin d, genBinom (2 / p) (α i))) =
          fun α : Fin d → ℕ ↦ if α = 0 then (4 : ℝ) else 0 := by
      ext α
      rw [hf_coeff α]
      split_ifs with h0
      · subst h0
        simp
        norm_num
      · simp
    rw [hterm, tsum_ite_eq]
  have hle := h f
  rw [htsum, hf_norm] at hle
  norm_num at hle

end Papers.arxiv_2203_12349
