module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bobkov, Gennadiy Chistyakov,
   Friedrich Götze, "Richter's local limit theorem, its refinement, and related results",
   arXiv:2208.09534 (arXiv:2208.09534v2), https://arxiv.org/abs/2208.09534, DOI:
   https://doi.org/10.1007/s10986-023-09598-9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09534.EdgeworthExpansion
public import Papers.arxiv_2208_09534.RenyiTsallisDivergence
public import Papers.arxiv_2208_09534.UniformCLTZones

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Section 8 Edgeworth Estimate, Corollary 1.3, and Joint Main-Theorem Witnesses

Formalizes Section 8 (`Proof of Corollary 1.3`, `main.tex` lines 1742–1783) and Corollary 1.3
(`main.tex` lines 318–343, Equations (1.7)–(1.8)) together with joint non-vacuity instantiations
on `stdUniformLaw` and `stdUniformIIDMeasure`, for S. G. Bobkov, G. P. Chistyakov, and
F. Götze, *Richter's local limit theorem, its refinement, and related results*
(`arXiv:2208.09534v2`), under standard Lean axioms.

## Main declarations

- `abs_normalizedSumDensity_sub_gaussianPDFReal_div_le_of_abs_le`: Section 8 compact-interval
  relative Edgeworth bound $|p_n(x) - \varphi(x)| / \varphi(x) \le C n^{-(m-2)/2}$ on $|x| \le x_0$
  for all $n \ge 2 n_0$.
- `richter_local_limit_tsallis_upper`: **Corollary 1.3** (`Equation (1.7)`) and its restricted
  infinite-order Tsallis supremum bound `restrictedTsallisSup X P n (τ₀ * √n) ≤ c * (log n)^3 / n`.
- `isStronglySubgaussian_richter_local_limit_tsallis_upper`: `Equation (1.8)` corollary under
  strong (sharp) subgaussianity $\mathbb{E}[e^{t X}] \le e^{t^2 / 2}$, $\mathbb{E}[X^2] = 1$,
  non-normality, and bounded $Z_{n_0}$ density.
- `stdUniformLaw_joint_local_limit_theorems`, `stdUniformIIDMeasure_joint_tsallis_witness`: joint
  non-vacuity instantiations witnessing Theorems 1.1, 1.2, 1.4, Equation (1.5), Corollary 1.3,
  Rényi/KL/Tsallis divergence bridges, and the compact-support remark on $\mathrm{Unif}(-\sqrt{3},
  \sqrt{3})$ and its canonical i.i.d. coordinate process.

## Source correspondence

- `main.tex`:
  - Section 8 compact-interval Chebyshev–Edgeworth bound (lines 1766–1783):
    `abs_normalizedSumDensity_sub_gaussianPDFReal_div_le_of_abs_le`.
  - Section 1, Corollary 1.3 (`Equation (1.7)`, lines 310–325) & Section 8 proof (lines 1742–1783):
    `richter_local_limit_tsallis_upper`.
  - Section 1, Equation (1.8) strongly subgaussian corollary (lines 329–343):
    `isStronglySubgaussian_richter_local_limit_tsallis_upper`.
  - Joint intended-domain witnesses: `stdUniformLaw_joint_local_limit_theorems`,
    `stdUniformIIDMeasure_joint_tsallis_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_09534

open Asymptotics Complex Filter Function InformationTheory MeasureTheory Metric
open ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

/-! ### Private analytic, factorial, and Edgeworth helpers -/

section Helpers

private lemma exp_neg_mul_le_rpow_neg {c q : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-(c * (n : ℝ))) ≤
      ((Nat.ceil q).factorial : ℝ) / c ^ (Nat.ceil q) * (n : ℝ) ^ (-q) := by
  set k : ℕ := Nat.ceil q
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hqk : q ≤ (k : ℝ) := Nat.le_ceil q
  have hrpow : (n : ℝ) ^ (-(k : ℝ)) ≤ (n : ℝ) ^ (-q) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg hqk)
  have hpow_exp : (c * (n : ℝ)) ^ k / (k.factorial : ℝ) ≤ Real.exp (c * (n : ℝ)) :=
    Real.pow_div_factorial_le_exp (c * (n : ℝ)) (by positivity) k
  have hkf_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hcn_pos : 0 < (c * (n : ℝ)) ^ k := by positivity
  have hexp_inv : Real.exp (-(c * (n : ℝ))) ≤ (k.factorial : ℝ) / (c * (n : ℝ)) ^ k := by
    rw [Real.exp_neg]
    calc (Real.exp (c * (n : ℝ)))⁻¹
        ≤ ((c * (n : ℝ)) ^ k / (k.factorial : ℝ))⁻¹ :=
          inv_anti₀ (div_pos hcn_pos hkf_pos) hpow_exp
      _ = (k.factorial : ℝ) / (c * (n : ℝ)) ^ k := inv_div _ _
  have hsplit : (k.factorial : ℝ) / (c * (n : ℝ)) ^ k =
      ((k.factorial : ℝ) / c ^ k) * (n : ℝ) ^ (-(k : ℝ)) := by
    rw [mul_pow, Real.rpow_neg hn_pos.le, Real.rpow_natCast]
    have hc_ne : c ^ k ≠ 0 := (pow_pos hc k).ne'
    have hn_ne : (n : ℝ) ^ k ≠ 0 := (pow_pos hn_pos k).ne'
    field_simp [hc_ne, hn_ne]
  calc Real.exp (-(c * (n : ℝ)))
      ≤ (k.factorial : ℝ) / (c * (n : ℝ)) ^ k := hexp_inv
    _ = ((k.factorial : ℝ) / c ^ k) * (n : ℝ) ^ (-(k : ℝ)) := hsplit
    _ ≤ ((k.factorial : ℝ) / c ^ k) * (n : ℝ) ^ (-q) :=
        mul_le_mul_of_nonneg_left hrpow (by positivity)

private lemma inv_gaussianPDFReal_le_of_abs_le {x R : ℝ} (hx : |x| ≤ R) :
    (gaussianPDFReal 0 1 x)⁻¹ ≤ Real.sqrt (2 * Real.pi) * Real.exp (R ^ 2 / 2) := by
  rw [gaussianPDFReal_def]
  simp only [sub_zero, NNReal.coe_one, mul_one]
  rw [mul_inv, inv_inv, show -x ^ 2 / (2 : ℝ) = -(x ^ 2 / 2) by ring, Real.exp_neg, inv_inv]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
  have hx2 : x ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  linarith

private lemma two_mul_sub_two_factorial_eq {m : ℕ} (hm : 4 ≤ m) :
    (2 * ((m - 2).factorial : ℝ))⁻¹ =
      ((m : ℝ) * ((m : ℝ) - 1) / 2) / (m.factorial : ℝ) := by
  have hm_fac : m.factorial = m * (m - 1) * (m - 2).factorial := by
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
    rw [show r + 2 - 1 = r + 1 by omega, show r + 2 - 2 = r by omega,
      Nat.factorial_succ, Nat.factorial_succ]
    ring
  rw [hm_fac]
  push_cast
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1_ne : ((m : ℝ) - 1) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : m ≠ 1))
  have hm2_ne : ((m - 2).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  rw [hcast]
  field_simp [hm_ne, hm1_ne, hm2_ne]

private lemma even_pow_eq_abs_pow {k : ℕ} (τ : ℝ) : τ ^ (2 * k) = |τ| ^ (2 * k) := by
  rw [pow_mul, pow_mul, sq_abs]

private lemma memLp_two_and_var_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {α : ℝ} (hX : AEMeasurable X P) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) P) (hmean : ∫ ω, X ω ∂P = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂P = 1) :
    MemLp X 2 P ∧ variance X P = 1 := by
  have hmem : MemLp X 2 P := memLp_of_integrable_exp_abs hX hα hint 2
  refine ⟨hmem, ?_⟩
  rw [variance_eq_sub hmem, hmean]
  simp [hsq]

end Helpers

/-! ### Section 8: Compact-interval Edgeworth relative error (`main.tex` lines 1766–1783) -/

section Section8Edgeworth

/-- **Section 8 compact-interval Edgeworth relative bound (`main.tex` lines 1766–1783)**:
for any constant threshold $x_0 \in \mathbb{R}$, under the standing exponential-moment,
bounded-$Z_{n_0}$-density, and vanishing-lower-cumulant assumptions with $m \ge 3$, there exists
$C > 0$ such that for all $n \ge 2 n_0$ and $|x| \le x_0$,
$\frac{|p_n(x) - \varphi(x)|}{\varphi(x)} \le C n^{-(m - 2) / 2}$. -/
theorem abs_normalizedSumDensity_sub_gaussianPDFReal_div_le_of_abs_le {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {α M : ℝ}
    {n₀ m : ℕ} (hX : AEMeasurable X P) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) P)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂P ≤ 2) (hmean : ∫ ω, X ω ∂P = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂P = 1) (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M)
    (hm : 3 ≤ m) (hzero : ∀ k, 3 ≤ k → k < m → cumulant X k P = 0) (x₀ : ℝ) :
    ∃ C > (0 : ℝ), ∀ {n : ℕ}, 2 * n₀ ≤ n → ∀ {x : ℝ}, |x| ≤ x₀ →
      |normalizedSumDensity X P n x - gaussianPDFReal 0 1 x| / gaussianPDFReal 0 1 x ≤
        C * (n : ℝ) ^ (-(((m : ℝ) - 2) / 2)) := by
  set R₀ : ℝ := max x₀ 0
  obtain ⟨δ, hδ_pos, hδ_le, C₁, hC₁_pos, hEdg⟩ :=
    exists_central_edgeworth_rel_error_le_of_abs_le hX hα hint hbound hmean hsq hm hzero R₀
  have hα1 : α < 1 := lt_one_of_exp_abs_le_two hX hα hint hbound hsq
  have hδ1 : δ ≤ 1 := by
    have hα3 : α ^ 3 ≤ 1 := by nlinarith [sq_nonneg α, show α ^ 2 ≤ 1 by nlinarith]
    linarith
  obtain ⟨hmem, hvar⟩ := memLp_two_and_var_one hX hα hint hmean hsq
  have hn₀ : 0 < n₀ := pos_of_maxDensity_normalizedSumLaw_le hM
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity)
    (one_div_two_sqrt_three_le_of_maxDensity_normalizedSumLaw_le hmem hvar hM)
  set q : ℝ := ((m : ℝ) - 2) / 2
  have hq_nn : 0 ≤ q := by
    have : (3 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
    dsimp only [q]; linarith
  set c₀ : ℝ := δ ^ 2 / (5200 * (n₀ : ℝ) * M ^ 2)
  have hc₀_pos : 0 < c₀ := by positivity
  set k : ℕ := Nat.ceil q
  set K_tail : ℝ :=
    4 * M * Real.sqrt (2 * Real.pi) * Real.exp (R₀ ^ 2 / 2) * ((k.factorial : ℝ) / c₀ ^ k)
  set K_small : ℝ := Real.sqrt 3 * M * (Real.sqrt (2 * Real.pi) * Real.exp (R₀ ^ 2 / 2)) + 1
  set C : ℝ := max (C₁ + K_tail) (K_small * (4 * (n₀ : ℝ)) ^ q)
  have hK_tail_nn : 0 ≤ K_tail := by positivity
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun {n} hn {x} hx ↦ ?_⟩
  have hx_R₀ : |x| ≤ R₀ := hx.trans (le_max_left _ _)
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hφ_pos : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
  have hφ_inv : (gaussianPDFReal 0 1 x)⁻¹ ≤
      Real.sqrt (2 * Real.pi) * Real.exp (R₀ ^ 2 / 2) :=
    inv_gaussianPDFReal_le_of_abs_le hx_R₀
  by_cases hn4 : 4 * n₀ ≤ n
  · set I_edg : ℝ := (2 * Real.pi)⁻¹ *
      (∫ t in (-δ * Real.sqrt n)..(δ * Real.sqrt n),
        Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) *
          charFun (P.map X) (t / Real.sqrt n) ^ n).re
    set I_cf : ℝ := Real.sqrt n / (2 * Real.pi) *
      (∫ u in -δ..δ, Complex.exp (-(Complex.I * (u : ℂ) * (x : ℂ) * Real.sqrt n)) *
        charFun (P.map X) u ^ n).re
    have hI_eq : I_edg = I_cf := by
      let f : ℝ → ℂ := fun u ↦
        Complex.exp (-(Complex.I * (u : ℂ) * (x : ℂ) * Real.sqrt n)) * charFun (P.map X) u ^ n
      have hsn_c : (Real.sqrt n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsn_pos.ne'
      have hfun_eq : ∀ t : ℝ, Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) *
          charFun (P.map X) (t / Real.sqrt n) ^ n = f (t / Real.sqrt n) := fun t ↦ by
        dsimp only [f]
        congr 2
        push_cast
        field_simp [hsn_c]
      have hcomp := intervalIntegral.integral_comp_div (f := f) (a := -δ * Real.sqrt n)
        (b := δ * Real.sqrt n) hsn_pos.ne'
      rw [show (-δ * Real.sqrt n) / Real.sqrt n = -δ by
          rw [mul_div_cancel_right₀ _ hsn_pos.ne'],
        show (δ * Real.sqrt n) / Real.sqrt n = δ by
          rw [mul_div_cancel_right₀ _ hsn_pos.ne']] at hcomp
      have hre_eq : (∫ t in (-δ * Real.sqrt n)..(δ * Real.sqrt n),
          Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) *
            charFun (P.map X) (t / Real.sqrt n) ^ n).re =
          Real.sqrt n * (∫ u in -δ..δ, f u).re := by
        simp_rw [hfun_eq]
        rw [hcomp, Complex.smul_re, smul_eq_mul]
      dsimp only [I_edg, I_cf]
      rw [hre_eq]
      dsimp only [f]
      ring
    have htrunc := (abs_normalizedSumDensity_sub_central_charFun_integral_le hmem hvar hM hδ_pos
      hδ1 hn4 x).2
    have htail_div : |normalizedSumDensity X P n x - I_edg| / gaussianPDFReal 0 1 x ≤
        K_tail * (n : ℝ) ^ (-q) := by
      rw [hI_eq, div_eq_mul_inv]
      have hexp_eq : -((n : ℝ) * δ ^ 2 / (5200 * (n₀ : ℝ) * M ^ 2)) = -(c₀ * (n : ℝ)) := by
        dsimp only [c₀]; ring
      rw [hexp_eq] at htrunc
      have hrpow := exp_neg_mul_le_rpow_neg (q := q) hc₀_pos hn1
      calc |normalizedSumDensity X P n x - I_cf| * (gaussianPDFReal 0 1 x)⁻¹
          ≤ (4 * M * Real.exp (-(c₀ * (n : ℝ)))) *
              (Real.sqrt (2 * Real.pi) * Real.exp (R₀ ^ 2 / 2)) :=
            mul_le_mul htrunc hφ_inv (inv_nonneg.mpr hφ_pos.le) (by positivity)
        _ ≤ (4 * M * (((k.factorial : ℝ) / c₀ ^ k) * (n : ℝ) ^ (-q))) *
              (Real.sqrt (2 * Real.pi) * Real.exp (R₀ ^ 2 / 2)) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow (by positivity))
              (by positivity)
        _ = K_tail * (n : ℝ) ^ (-q) := by dsimp only [K_tail, k]; ring
    have hedg_div : |I_edg - gaussianPDFReal 0 1 x| / gaussianPDFReal 0 1 x ≤
        C₁ * (n : ℝ) ^ (-q) := by
      simpa [I_edg, q] using hEdg n hn1 x hx_R₀
    have htri : |normalizedSumDensity X P n x - gaussianPDFReal 0 1 x| / gaussianPDFReal 0 1 x ≤
        |normalizedSumDensity X P n x - I_edg| / gaussianPDFReal 0 1 x +
          |I_edg - gaussianPDFReal 0 1 x| / gaussianPDFReal 0 1 x := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (abs_sub_le _ _ _) hφ_pos.le
    calc |normalizedSumDensity X P n x - gaussianPDFReal 0 1 x| / gaussianPDFReal 0 1 x
        ≤ K_tail * (n : ℝ) ^ (-q) + C₁ * (n : ℝ) ^ (-q) := by linarith
      _ = (C₁ + K_tail) * (n : ℝ) ^ (-q) := by ring
      _ ≤ C * (n : ℝ) ^ (-q) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · push Not at hn4
    have hp_nn : 0 ≤ normalizedSumDensity X P n x := normalizedSumDensity_nonneg hX n x
    have hp_le : normalizedSumDensity X P n x ≤ Real.sqrt 3 * M :=
      normalizedSumDensity_le_sqrt_three_mul hX hM hn x
    have hdiff_le : |normalizedSumDensity X P n x - gaussianPDFReal 0 1 x| ≤
        normalizedSumDensity X P n x + gaussianPDFReal 0 1 x := by
      rw [abs_le]; constructor <;> linarith
    have hdiv_le : |normalizedSumDensity X P n x - gaussianPDFReal 0 1 x| / gaussianPDFReal 0 1 x ≤
        K_small := by
      calc |normalizedSumDensity X P n x - gaussianPDFReal 0 1 x| / gaussianPDFReal 0 1 x
          ≤ (normalizedSumDensity X P n x + gaussianPDFReal 0 1 x) / gaussianPDFReal 0 1 x :=
            div_le_div_of_nonneg_right hdiff_le hφ_pos.le
        _ = normalizedSumDensity X P n x * (gaussianPDFReal 0 1 x)⁻¹ + 1 := by
            rw [add_div, div_self hφ_pos.ne', div_eq_mul_inv]
        _ ≤ Real.sqrt 3 * M * (Real.sqrt (2 * Real.pi) * Real.exp (R₀ ^ 2 / 2)) + 1 := by
            gcongr
        _ = K_small := rfl
    have hn_le4 : (n : ℝ) ≤ 4 * (n₀ : ℝ) := by exact_mod_cast hn4.le
    have h1_le : 1 ≤ (4 * (n₀ : ℝ)) ^ q * (n : ℝ) ^ (-q) := by
      calc (1 : ℝ) = (n : ℝ) ^ q * (n : ℝ) ^ (-q) := by
            rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
        _ ≤ (4 * (n₀ : ℝ)) ^ q * (n : ℝ) ^ (-q) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hn_pos.le hn_le4 hq_nn) (by positivity)
    calc |normalizedSumDensity X P n x - gaussianPDFReal 0 1 x| / gaussianPDFReal 0 1 x
        ≤ K_small * 1 := by linarith
      _ ≤ K_small * ((4 * (n₀ : ℝ)) ^ q * (n : ℝ) ^ (-q)) :=
          mul_le_mul_of_nonneg_left h1_le (by positivity)
      _ = (K_small * (4 * (n₀ : ℝ)) ^ q) * (n : ℝ) ^ (-q) := by ring
      _ ≤ C * (n : ℝ) ^ (-q) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end Section8Edgeworth

/-! ### Corollary 1.3 and strong-subgaussian Tsallis bound (`main.tex` lines 318–343) -/

section Corollary13

/-- **Corollary 1.3 (`main.tex` lines 318–325, Equation (1.7), and Section 8 lines 1742–1783)**:
under zero mean, unit variance, finite exponential moment $\mathbb{E}[e^{b |X|}] < \infty$
($b > 0$), and bounded $Z_{n_0}$ density, suppose the first non-zero cumulant $\gamma_m$ satisfies
$m$ even, $m \ge 4$, and $\gamma_m < 0$. Then there exist $\tau_0 > 0$ and $c > 0$ such that for
all $n \ge 2 n_0$, every $|x / \sqrt{n}| \le \tau_0$ satisfies
$\frac{p_n(x) - \varphi(x)}{\varphi(x)} \le c \frac{(\log n)^3}{n}$, and hence
`restrictedTsallisSup X P n (τ₀ * √n) ≤ c * (log n)^3 / n`. -/
theorem richter_local_limit_tsallis_upper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {M : ℝ} {n₀ m : ℕ}
    (hX : AEMeasurable X P) (hexp : ∃ b > (0 : ℝ), Integrable (fun ω ↦ Real.exp (b * |X ω|)) P)
    (hmean : ∫ ω, X ω ∂P = 0) (hsq : ∫ ω, X ω ^ 2 ∂P = 1)
    (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M)
    (hm_even : Even m) (hm4 : 4 ≤ m) (hzero : ∀ k, 3 ≤ k → k < m → cumulant X k P = 0)
    (hcm : cumulant X m P < 0) :
    ∃ τ₀ > (0 : ℝ), ∃ c > (0 : ℝ), ∀ {n : ℕ}, 2 * n₀ ≤ n →
      (∀ {x : ℝ}, |x / Real.sqrt n| ≤ τ₀ →
        (normalizedSumDensity X P n x - gaussianPDFReal 0 1 x) / gaussianPDFReal 0 1 x ≤
          c * (Real.log n) ^ 3 / (n : ℝ)) ∧
      restrictedTsallisSup X P n (τ₀ * Real.sqrt n) ≤ c * (Real.log n) ^ 3 / (n : ℝ) := by
  obtain ⟨b, hb_pos, hint_b⟩ := hexp
  obtain ⟨hα, hint_α, hbound_α⟩ := exp_abs_rescaled_le_two hX hb_pos hint_b
  set α : ℝ := b / Real.logb 2 (max (∫ ω, Real.exp (b * |X ω|) ∂P) 2)
  change 0 < α at hα
  change Integrable (fun ω ↦ Real.exp (α * |X ω|)) P at hint_α
  change ∫ ω, Real.exp (α * |X ω|) ∂P ≤ 2 at hbound_α
  obtain ⟨τ_thm, hτ_thm_pos, _, _, _, C₁₂, hC₁₂_pos, hT12⟩ :=
    richter_local_limit_refined_of_exp_le_two hX hα hint_α hbound_α hmean hsq hM
  obtain ⟨C_edg, hC_edg_pos, hEdg⟩ :=
    abs_normalizedSumDensity_sub_gaussianPDFReal_div_le_of_abs_le hX hα hint_α hbound_α hmean
      hsq hM (by omega : 3 ≤ m) hzero (m : ℝ)
  obtain ⟨C_lam, hC_lam_pos, hC_lam_ev⟩ :=
    (isBigO_cramerSeries_sub_cumulant hX hα hint_α hbound_α hmean hsq (by omega : 3 ≤ m)
      hzero).exists_pos
  obtain ⟨r_lam, hr_lam_pos, hr_lam⟩ := Metric.eventually_nhds_iff.mp hC_lam_ev.bound
  obtain ⟨C_mu, hC_mu_pos, hC_mu_ev⟩ :=
    (isBigO_richterMu_sub_cumulant hX hα hint_α hbound_α hmean hsq (by omega : 3 ≤ m)
      hzero).exists_pos
  obtain ⟨r_mu, hr_mu_pos, hr_mu⟩ := Metric.eventually_nhds_iff.mp hC_mu_ev.bound
  set a : ℝ := (-cumulant X m P) / (m.factorial : ℝ)
  have ha_pos : 0 < a := div_pos (neg_pos.mpr hcm) (Nat.cast_pos.mpr (Nat.factorial_pos m))
  set τ₀ : ℝ :=
    min τ_thm (min (r_lam / 2) (min (r_mu / 2) (min (a / (4 * C_lam)) (a / (4 * C_mu)))))
  have hτ₀_pos : 0 < τ₀ := by
    refine lt_min hτ_thm_pos (lt_min (half_pos hr_lam_pos) (lt_min (half_pos hr_mu_pos)
      (lt_min (by positivity) (by positivity))))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set c : ℝ := max C₁₂ (C_edg / (Real.log 2) ^ 3)
  have hc_pos : 0 < c := lt_of_lt_of_le hC₁₂_pos (le_max_left _ _)
  have hn₀ : 0 < n₀ := pos_of_maxDensity_normalizedSumLaw_le hM
  refine ⟨τ₀, hτ₀_pos, c, hc_pos, fun {n} hn ↦ ?_⟩
  have hpt : ∀ {x : ℝ}, |x / Real.sqrt n| ≤ τ₀ →
      (normalizedSumDensity X P n x - gaussianPDFReal 0 1 x) / gaussianPDFReal 0 1 x ≤
        c * (Real.log n) ^ 3 / (n : ℝ) := by
    intro x hx
    have hn2 : 2 ≤ n := by omega
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn1_cast : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
    have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hlog_ge : Real.log 2 ≤ Real.log n := Real.log_le_log zero_lt_two (by exact_mod_cast hn2)
    have hlog_pos : 0 < Real.log n := lt_of_lt_of_le hlog2_pos hlog_ge
    have hφ_pos : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
    by_cases hx_m : |x| ≤ (m : ℝ)
    · have hedg_n := hEdg hn hx_m
      have hrel : (normalizedSumDensity X P n x - gaussianPDFReal 0 1 x) / gaussianPDFReal 0 1 x ≤
          C_edg * (n : ℝ) ^ (-(((m : ℝ) - 2) / 2)) :=
        (div_le_div_of_nonneg_right (le_abs_self _) hφ_pos.le).trans hedg_n
      have hexp_le : -(((m : ℝ) - 2) / 2) ≤ (-1 : ℝ) := by
        have hm4_cast : (4 : ℝ) ≤ m := by exact_mod_cast hm4
        linarith
      have hrpow_le : (n : ℝ) ^ (-(((m : ℝ) - 2) / 2)) ≤ (n : ℝ)⁻¹ := by
        simpa [Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le hn1_cast hexp_le
      have h1_log : 1 ≤ (Real.log n) ^ 3 / (Real.log 2) ^ 3 := by
        rw [one_le_div (by positivity)]
        exact pow_le_pow_left₀ hlog2_pos.le hlog_ge 3
      have hinv_le : (n : ℝ)⁻¹ ≤ ((Real.log 2) ^ 3)⁻¹ * ((Real.log n) ^ 3 / (n : ℝ)) := by
        calc (n : ℝ)⁻¹ = 1 * (n : ℝ)⁻¹ := (one_mul _).symm
          _ ≤ ((Real.log n) ^ 3 / (Real.log 2) ^ 3) * (n : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right h1_log (by positivity)
          _ = ((Real.log 2) ^ 3)⁻¹ * ((Real.log n) ^ 3 / (n : ℝ)) := by ring
      calc (normalizedSumDensity X P n x - gaussianPDFReal 0 1 x) / gaussianPDFReal 0 1 x
          ≤ C_edg * (n : ℝ) ^ (-(((m : ℝ) - 2) / 2)) := hrel
        _ ≤ C_edg * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hrpow_le hC_edg_pos.le
        _ ≤ C_edg * (((Real.log 2) ^ 3)⁻¹ * ((Real.log n) ^ 3 / (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hinv_le hC_edg_pos.le
        _ = (C_edg / (Real.log 2) ^ 3) * ((Real.log n) ^ 3 / (n : ℝ)) := by ring
        _ ≤ c * ((Real.log n) ^ 3 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ = c * (Real.log n) ^ 3 / (n : ℝ) := by ring
    · push Not at hx_m
      set τ : ℝ := x / Real.sqrt n
      have hτ_thm : |τ| ≤ τ_thm := hx.trans (min_le_left _ _)
      have hτ_rlam : dist (τ : ℂ) 0 < r_lam := by
        rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
        exact (hx.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt
          (half_lt_self hr_lam_pos)
      have hτ_rmu : dist (τ : ℂ) 0 < r_mu := by
        rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
        exact (hx.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          (min_le_left _ _)))).trans_lt (half_lt_self hr_mu_pos)
      have hτ_alam : |τ| ≤ a / (4 * C_lam) :=
        hx.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          (min_le_left _ _))))
      have hτ_amu : |τ| ≤ a / (4 * C_mu) :=
        hx.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          (min_le_right _ _))))
      have hlam_diff :
          |(cramerSeries X P (τ : ℂ)).re - cumulant X m P / (m.factorial : ℝ) * τ ^ (m - 3)| ≤
            C_lam * |τ| ^ (m - 2) := by
        have h1 := hr_lam hτ_rlam
        rw [norm_pow, norm_norm, Complex.norm_real, Real.norm_eq_abs,
          show (cumulant X m P : ℂ) / (m.factorial : ℂ) * (τ : ℂ) ^ (m - 3) =
              ((cumulant X m P / (m.factorial : ℝ) * τ ^ (m - 3) : ℝ) : ℂ) by
            push_cast; rfl] at h1
        have hre : (cramerSeries X P (τ : ℂ)).re - cumulant X m P / (m.factorial : ℝ) *
            τ ^ (m - 3) =
            (cramerSeries X P (τ : ℂ) -
              ((cumulant X m P / (m.factorial : ℝ) * τ ^ (m - 3) : ℝ) : ℂ)).re := by
          rw [Complex.sub_re, Complex.ofReal_re]
        rw [hre]
        exact (Complex.abs_re_le_norm _).trans h1
      have hmu_diff :
          |(richterMu X P (τ : ℂ)).re -
              cumulant X m P / (2 * ((m - 2).factorial : ℝ)) * τ ^ (m - 2)| ≤
            C_mu * |τ| ^ (m - 1) := by
        have h1 := hr_mu hτ_rmu
        rw [norm_pow, norm_norm, Complex.norm_real, Real.norm_eq_abs,
          show (cumulant X m P : ℂ) / (2 * ((m - 2).factorial : ℂ)) * (τ : ℂ) ^ (m - 2) =
              ((cumulant X m P / (2 * ((m - 2).factorial : ℝ)) * τ ^ (m - 2) : ℝ) : ℂ) by
            push_cast; rfl] at h1
        have hre : (richterMu X P (τ : ℂ)).re -
            cumulant X m P / (2 * ((m - 2).factorial : ℝ)) * τ ^ (m - 2) =
            (richterMu X P (τ : ℂ) -
              ((cumulant X m P / (2 * ((m - 2).factorial : ℝ)) * τ ^ (m - 2) : ℝ) : ℂ)).re := by
          rw [Complex.sub_re, Complex.ofReal_re]
        rw [hre]
        exact (Complex.abs_re_le_norm _).trans h1
      obtain ⟨k, hk⟩ := hm_even
      have hm_eq2 : m = 2 * k := by omega
      have hm2_eq : m - 2 = 2 * (k - 1) := by omega
      have hτ_m : τ ^ 3 * τ ^ (m - 3) = |τ| ^ m := by
        rw [← pow_add, show 3 + (m - 3) = m by omega, hm_eq2, even_pow_eq_abs_pow]
      have hτ_m2 : τ ^ (m - 2) = |τ| ^ (m - 2) := by
        rw [hm2_eq, even_pow_eq_abs_pow]
      have hterm_lam : (n : ℝ) * τ ^ 3 * (cramerSeries X P (τ : ℂ)).re ≤
          -((n : ℝ) * a * |τ| ^ m) + (n : ℝ) * C_lam * |τ| ^ (m + 1) := by
        have hdiff_mul :
            |(n : ℝ) * τ ^ 3 * ((cramerSeries X P (τ : ℂ)).re -
                cumulant X m P / (m.factorial : ℝ) * τ ^ (m - 3))| ≤
              (n : ℝ) * C_lam * |τ| ^ (m + 1) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hn_pos.le, abs_pow]
          calc (n : ℝ) * |τ| ^ 3 * |(cramerSeries X P (τ : ℂ)).re -
                  cumulant X m P / (m.factorial : ℝ) * τ ^ (m - 3)|
              ≤ (n : ℝ) * |τ| ^ 3 * (C_lam * |τ| ^ (m - 2)) :=
                mul_le_mul_of_nonneg_left hlam_diff (by positivity)
            _ = (n : ℝ) * C_lam * (|τ| ^ 3 * |τ| ^ (m - 2)) := by ring
            _ = (n : ℝ) * C_lam * |τ| ^ (m + 1) := by
                rw [← pow_add, show 3 + (m - 2) = m + 1 by omega]
        have hmain : (n : ℝ) * τ ^ 3 * (cumulant X m P / (m.factorial : ℝ) * τ ^ (m - 3)) =
            -((n : ℝ) * a * |τ| ^ m) := by
          calc (n : ℝ) * τ ^ 3 * (cumulant X m P / (m.factorial : ℝ) * τ ^ (m - 3))
              = (n : ℝ) * (cumulant X m P / (m.factorial : ℝ)) * (τ ^ 3 * τ ^ (m - 3)) := by ring
            _ = (n : ℝ) * (-a) * |τ| ^ m := by rw [hτ_m]; dsimp only [a]; ring
            _ = -((n : ℝ) * a * |τ| ^ m) := by ring
        have hle := le_abs_self ((n : ℝ) * τ ^ 3 * ((cramerSeries X P (τ : ℂ)).re -
          cumulant X m P / (m.factorial : ℝ) * τ ^ (m - 3)))
        linarith
      have hterm_mu : -(richterMu X P (τ : ℂ)).re ≤
          a * ((m : ℝ) * ((m : ℝ) - 1) / 2) * |τ| ^ (m - 2) + C_mu * |τ| ^ (m - 1) := by
        have hmain : -(cumulant X m P / (2 * ((m - 2).factorial : ℝ)) * τ ^ (m - 2)) =
            a * ((m : ℝ) * ((m : ℝ) - 1) / 2) * |τ| ^ (m - 2) := by
          rw [hτ_m2, div_eq_mul_inv (cumulant X m P), two_mul_sub_two_factorial_eq hm4]
          dsimp only [a]; ring
        have hle := neg_le_abs ((richterMu X P (τ : ℂ)).re -
          cumulant X m P / (2 * ((m - 2).factorial : ℝ)) * τ ^ (m - 2))
        linarith
      have hm_factor : |τ| ^ m = |τ| ^ (m - 2) * τ ^ 2 := by
        rw [← sq_abs τ, ← pow_add, show (m - 2) + 2 = m by omega]
      have hm1_factor : |τ| ^ (m + 1) = |τ| ^ (m - 2) * τ ^ 2 * |τ| := by
        rw [show m + 1 = (m - 2) + 2 + 1 by omega, pow_add, pow_add, pow_one, sq_abs]
      have hm_sub1_factor : |τ| ^ (m - 1) = |τ| ^ (m - 2) * |τ| := by
        rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]
      have hC_lam_le : C_lam * |τ| ≤ a / 4 := by
        calc C_lam * |τ| ≤ C_lam * (a / (4 * C_lam)) :=
              mul_le_mul_of_nonneg_left hτ_alam hC_lam_pos.le
          _ = a / 4 := by field_simp [hC_lam_pos.ne']
      have hC_mu_le : C_mu * |τ| ≤ a / 4 := by
        calc C_mu * |τ| ≤ C_mu * (a / (4 * C_mu)) :=
              mul_le_mul_of_nonneg_left hτ_amu hC_mu_pos.le
          _ = a / 4 := by field_simp [hC_mu_pos.ne']
      have hntau2 : (n : ℝ) * τ ^ 2 = x ^ 2 := by
        dsimp only [τ]
        rw [div_pow, Real.sq_sqrt hn_pos.le]
        field_simp [hn_pos.ne']
      have hx2_ge : (m : ℝ) ^ 2 ≤ x ^ 2 := by
        rw [← sq_abs x]
        exact pow_le_pow_left₀ (Nat.cast_nonneg m) hx_m.le 2
      have hquad_nonpos :
          -((n : ℝ) * a * τ ^ 2) + (n : ℝ) * C_lam * τ ^ 2 * |τ| +
              a * ((m : ℝ) * ((m : ℝ) - 1) / 2) + C_mu * |τ| ≤ 0 := by
        have hlam_nt : (n : ℝ) * C_lam * τ ^ 2 * |τ| ≤ (n : ℝ) * τ ^ 2 * (a / 4) := by
          calc (n : ℝ) * C_lam * τ ^ 2 * |τ| = ((n : ℝ) * τ ^ 2) * (C_lam * |τ|) := by ring
            _ ≤ ((n : ℝ) * τ ^ 2) * (a / 4) :=
                mul_le_mul_of_nonneg_left hC_lam_le (by positivity)
        have hinner :
            -(3 / 4 : ℝ) * x ^ 2 + (m : ℝ) * ((m : ℝ) - 1) / 2 + 1 / 4 ≤ 0 := by
          have hm4_cast : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
          nlinarith [hx2_ge, hm4_cast]
        calc -((n : ℝ) * a * τ ^ 2) + (n : ℝ) * C_lam * τ ^ 2 * |τ| +
                a * ((m : ℝ) * ((m : ℝ) - 1) / 2) + C_mu * |τ|
            ≤ -((n : ℝ) * a * τ ^ 2) + (n : ℝ) * τ ^ 2 * (a / 4) +
                a * ((m : ℝ) * ((m : ℝ) - 1) / 2) + a / 4 := by linarith
          _ = a * (-(3 / 4 : ℝ) * ((n : ℝ) * τ ^ 2) +
                (m : ℝ) * ((m : ℝ) - 1) / 2 + 1 / 4) := by ring
          _ = a * (-(3 / 4 : ℝ) * x ^ 2 + (m : ℝ) * ((m : ℝ) - 1) / 2 + 1 / 4) := by
              rw [hntau2]
          _ ≤ a * 0 := mul_le_mul_of_nonneg_left hinner ha_pos.le
          _ = 0 := mul_zero a
      have hexp_arg_nonpos :
          (n : ℝ) * τ ^ 3 * (cramerSeries X P (τ : ℂ)).re - (richterMu X P (τ : ℂ)).re ≤ 0 := by
        calc (n : ℝ) * τ ^ 3 * (cramerSeries X P (τ : ℂ)).re - (richterMu X P (τ : ℂ)).re
            ≤ -((n : ℝ) * a * |τ| ^ m) + (n : ℝ) * C_lam * |τ| ^ (m + 1) +
                (a * ((m : ℝ) * ((m : ℝ) - 1) / 2) * |τ| ^ (m - 2) + C_mu * |τ| ^ (m - 1)) := by
              linarith
          _ = |τ| ^ (m - 2) * (-((n : ℝ) * a * τ ^ 2) + (n : ℝ) * C_lam * τ ^ 2 * |τ| +
                a * ((m : ℝ) * ((m : ℝ) - 1) / 2) + C_mu * |τ|) := by
              rw [hm_factor, hm1_factor, hm_sub1_factor]; ring
          _ ≤ |τ| ^ (m - 2) * 0 := mul_le_mul_of_nonneg_left hquad_nonpos (by positivity)
          _ = 0 := mul_zero _
      set F : ℝ := Real.exp ((n : ℝ) * τ ^ 3 * (cramerSeries X P (τ : ℂ)).re -
        (richterMu X P (τ : ℂ)).re)
      have hF_pos : 0 < F := Real.exp_pos _
      have hF_le1 : F ≤ 1 := Real.exp_le_one_iff.mpr hexp_arg_nonpos
      have hT12_n := (hT12 hn hτ_thm).1
      have hdiv_le : (normalizedSumDensity X P n x / gaussianPDFReal 0 1 x) / F ≤
          1 + C₁₂ * (Real.log n) ^ 3 / (n : ℝ) := by
        linarith [(abs_le.mp hT12_n).2]
      have hrhs_nn : 0 ≤ 1 + C₁₂ * (Real.log n) ^ 3 / (n : ℝ) := by positivity
      have hratio_le : normalizedSumDensity X P n x / gaussianPDFReal 0 1 x ≤
          1 + c * (Real.log n) ^ 3 / (n : ℝ) := by
        calc normalizedSumDensity X P n x / gaussianPDFReal 0 1 x
            = F * ((normalizedSumDensity X P n x / gaussianPDFReal 0 1 x) / F) := by
              field_simp [hF_pos.ne']
          _ ≤ F * (1 + C₁₂ * (Real.log n) ^ 3 / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hdiv_le hF_pos.le
          _ ≤ 1 * (1 + C₁₂ * (Real.log n) ^ 3 / (n : ℝ)) :=
              mul_le_mul_of_nonneg_right hF_le1 hrhs_nn
          _ = 1 + C₁₂ * ((Real.log n) ^ 3 / (n : ℝ)) := by ring
          _ ≤ 1 + c * ((Real.log n) ^ 3 / (n : ℝ)) := by
              gcongr; exact le_max_left _ _
          _ = 1 + c * (Real.log n) ^ 3 / (n : ℝ) := by ring
      have hexcess : (normalizedSumDensity X P n x - gaussianPDFReal 0 1 x) /
          gaussianPDFReal 0 1 x = normalizedSumDensity X P n x / gaussianPDFReal 0 1 x - 1 := by
        field_simp [hφ_pos.ne']
      linarith
  refine ⟨fun {x} hx ↦ hpt hx, ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by have := hn₀; omega)
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  rw [restrictedTsallisSup_le_iff hX n (by positivity)]
  intro x hx
  apply hpt
  rw [abs_div, abs_of_pos hsn_pos, div_le_iff₀ hsn_pos]
  exact abs_le.mpr hx

/-- **Strong-subgaussian Corollary 1.3 (`main.tex` lines 329–343, Equation (1.8))**:
if $X$ is strongly subgaussian (`IsStronglySubgaussian X P`) with unit second moment
$\int X^2\,dP = 1$, non-Gaussian law $P.\mathrm{map}\,X \ne \mathcal{N}(0, 1)$, and bounded
$Z_{n_0}$ density, then the restricted Tsallis upper bound (1.7) holds automatically. -/
theorem isStronglySubgaussian_richter_local_limit_tsallis_upper {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {M : ℝ} {n₀ : ℕ}
    (hsub : IsStronglySubgaussian X P) (hsq : ∫ ω, X ω ^ 2 ∂P = 1)
    (hne : P.map X ≠ gaussianReal 0 1)
    (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M) :
    ∃ τ₀ > (0 : ℝ), ∃ c > (0 : ℝ), ∀ {n : ℕ}, 2 * n₀ ≤ n →
      (∀ {x : ℝ}, |x / Real.sqrt n| ≤ τ₀ →
        (normalizedSumDensity X P n x - gaussianPDFReal 0 1 x) / gaussianPDFReal 0 1 x ≤
          c * (Real.log n) ^ 3 / (n : ℝ)) ∧
      restrictedTsallisSup X P n (τ₀ * Real.sqrt n) ≤ c * (Real.log n) ^ 3 / (n : ℝ) := by
  obtain ⟨m, hm_even, hm4, hcm, hzero⟩ := hsub.exists_even_four_le_cumulant_neg hsq hne
  exact richter_local_limit_tsallis_upper hsub.aemeasurable
    ⟨1, zero_lt_one, hsub.integrable_exp_abs_mul 1⟩ hsub.integral_eq_zero hsq hM hm_even hm4
    hzero hcm

end Corollary13

/-! ### Joint non-vacuity instantiations on `stdUniformLaw` and `stdUniformIIDMeasure` -/

section JointNonVacuity

private lemma maxDensity_normalizedSumLaw_stdUniformLaw_one :
    (normalizedSumLaw (id : ℝ → ℝ) stdUniformLaw 1).maxDensity ≤
      ENNReal.ofReal (1 / (2 * Real.sqrt 3)) := by
  rw [normalizedSumLaw_def, Measure.map_id, Measure.convolutionPower_one, Nat.cast_one,
    Real.sqrt_one, inv_one]
  simp only [one_mul, Measure.map_id']
  refine (Measure.maxDensity_le_iff ENNReal.ofReal_ne_top).mpr
    ⟨by rw [stdUniformLaw_def]; exact withDensity_absolutelyContinuous volume _, ?_⟩
  have hrn : stdUniformLaw.rnDeriv volume =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (stdUniformDensity x) := by
    rw [stdUniformLaw_def]
    exact Measure.rnDeriv_withDensity volume measurable_stdUniformDensity.ennreal_ofReal
  exact hrn.mono fun y hy ↦ hy ▸ ENNReal.ofReal_le_ofReal (stdUniformDensity_le y)

/-- **Joint intended-domain non-vacuity witness** on `stdUniformLaw` (`n₀ = 1`,
`M = 1 / (2√3)`, `α = log 2 / √3`, `m = 4`, `γ_4 = -6 / 5 < 0`): verifies all hypotheses and
conclusions of Theorem 1.1, Theorem 1.2, Theorem 1.4, Equation (1.5), Corollary 1.3 (including
`restrictedTsallisSup`), finite KL divergence and `exp(D_∞) = 1 + T_∞`, and the compact-support
absolute-relative-error obstruction jointly on one genuine non-Gaussian probability law. -/
theorem stdUniformLaw_joint_local_limit_theorems :
    let X : ℝ → ℝ := id
    let P : Measure ℝ := stdUniformLaw
    let M : ℝ := 1 / (2 * Real.sqrt 3)
    let α : ℝ := Real.log 2 / Real.sqrt 3
    (normalizedSumLaw X P 1).maxDensity ≤ ENNReal.ofReal M ∧
      IsStronglySubgaussian X P ∧
      ∫ x, X x ∂P = 0 ∧
      ∫ x, X x ^ 2 ∂P = 1 ∧
      cumulant X 4 P = -6 / 5 ∧
      P.map X ≠ gaussianReal 0 1 ∧
      (∃ τ₀ > (0 : ℝ), ∃ C > (0 : ℝ),
        AnalyticOnNhd ℂ (cramerSeries X P) (Metric.closedBall 0 τ₀) ∧
        AnalyticOnNhd ℂ (richterMu X P) (Metric.closedBall 0 τ₀) ∧
        richterMu X P 0 = 0 ∧
        ∀ {n : ℕ}, 2 ≤ n → ∀ {x : ℝ}, |x / Real.sqrt n| ≤ τ₀ →
          let τ : ℝ := x / Real.sqrt n
          let F : ℝ := Real.exp ((n : ℝ) * τ ^ 3 * (cramerSeries X P (τ : ℂ)).re -
            (richterMu X P (τ : ℂ)).re)
          let G : ℝ := Real.exp (x ^ 3 / Real.sqrt n * (cramerSeries X P (τ : ℂ)).re)
          |(normalizedSumDensity X P n x / gaussianPDFReal 0 1 x) / F - 1| ≤
              C * (Real.log n) ^ 3 / (n : ℝ) ∧
            |(normalizedSumDensity X P n x / gaussianPDFReal 0 1 x) / G - 1| ≤
              C * ((1 + |x|) / Real.sqrt n) ∧
            (normalizedSumDensity X P n x - gaussianPDFReal 0 1 x) / gaussianPDFReal 0 1 x ≤
              C * (Real.log n) ^ 3 / (n : ℝ) ∧
            restrictedTsallisSup X P n (τ₀ * Real.sqrt n) ≤
              C * (Real.log n) ^ 3 / (n : ℝ)) ∧
      (∀ {n : ℕ}, (2 * 10 ^ 17 : ℝ) * M ^ 4 * (1 : ℝ) ^ 2 * α⁻¹ ^ 12 ≤ (n : ℝ) →
        ∀ {x : ℝ}, |x / Real.sqrt n| ≤ (1 / 1000000 : ℝ) * α ^ 3 / (M ^ 2 * 1) →
        ∃ B : ℝ, |B| ≤ (2 * 10 ^ 17 : ℝ) ∧
          normalizedSumDensity X P n x / gaussianPDFReal 0 1 x =
            Real.exp ((n : ℝ) * (x / Real.sqrt n) ^ 3 *
                (cramerSeries X P ((x / Real.sqrt n : ℝ) : ℂ)).re -
              (richterMu X P ((x / Real.sqrt n : ℝ) : ℂ)).re) *
              (1 + B * α⁻¹ ^ 6 * (Real.log n) ^ 3 / (n : ℝ))) ∧
      (∀ {ε : ℕ → ℝ}, Tendsto ε atTop (𝓝 0) →
        ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
          ∀ n : ℕ, 2 ≤ n → ∀ x : ℝ, |x| ≤ |ε n| * (n : ℝ) ^ (1 / 6 : ℝ) →
            |normalizedSumDensity X P n x / gaussianPDFReal 0 1 x - 1| ≤ δ n) ∧
      (∀ n : ℕ, 2 ≤ n →
        klDiv (normalizedSumLaw X P n) (gaussianReal 0 1) ≠ ∞ ∧
          0 ≤ tsallisDivInf X P n ∧
          (EReal.exp (maxDiv (normalizedSumLaw X P n) (gaussianReal 0 1) : EReal) : EReal) =
            1 + tsallisDivInf X P n ∧
          ∀ x : ℝ, Real.sqrt (3 * (n : ℝ)) < |x| →
            |normalizedSumDensity X P n x - gaussianPDFReal 0 1 x| /
              gaussianPDFReal 0 1 x = 1) := by
  intro X P M α
  have hM1 := maxDensity_normalizedSumLaw_stdUniformLaw_one
  have hne : P.map X ≠ gaussianReal 0 1 := by
    simpa [P, X] using stdUniformLaw_ne_gaussianReal_std
  have hexp_w : ∃ b > (0 : ℝ), Integrable (fun x : ℝ ↦ Real.exp (b * |X x|)) P :=
    ⟨α, log_two_div_sqrt_three_pos, integrable_exp_log_two_div_sqrt_three_abs_stdUniformLaw⟩
  obtain ⟨τ₁, hτ₁_pos, hA_lam, hA_mu, hmu0, C₁₂, hC₁₂_pos, hT12⟩ :=
    richter_local_limit_refined aemeasurable_id hexp_w integral_id_stdUniformLaw
      integral_sq_stdUniformLaw hM1
  obtain ⟨τ₂, hτ₂_pos, hA_lam2, C₁₁, hC₁₁_pos, hT11⟩ :=
    richter_local_limit aemeasurable_id hexp_w integral_id_stdUniformLaw
      integral_sq_stdUniformLaw hM1
  obtain ⟨τ₃, hτ₃_pos, c₃, hc₃_pos, hC13⟩ :=
    isStronglySubgaussian_richter_local_limit_tsallis_upper
      isStronglySubgaussian_id_stdUniformLaw integral_sq_stdUniformLaw hne hM1
  set τ₀ : ℝ := min τ₁ (min τ₂ τ₃)
  have hτ₀_pos : 0 < τ₀ := lt_min hτ₁_pos (lt_min hτ₂_pos hτ₃_pos)
  set C : ℝ := max C₁₂ (max C₁₁ c₃)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁₂_pos (le_max_left _ _)
  have hsub1 : AnalyticOnNhd ℂ (cramerSeries X P) (Metric.closedBall 0 τ₀) :=
    hA_lam.mono (Metric.closedBall_subset_closedBall (min_le_left _ _))
  have hsub2 : AnalyticOnNhd ℂ (richterMu X P) (Metric.closedBall 0 τ₀) :=
    hA_mu.mono (Metric.closedBall_subset_closedBall (min_le_left _ _))
  refine ⟨hM1, isStronglySubgaussian_id_stdUniformLaw, integral_id_stdUniformLaw,
    integral_sq_stdUniformLaw, cumulant_id_four_stdUniformLaw, hne, ?_, ?_, ?_, ?_⟩
  · refine ⟨τ₀, hτ₀_pos, C, hC_pos, hsub1, hsub2, hmu0, fun {n} hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn2 : 2 ≤ n := by omega
    have hlog_ge : Real.log 2 ≤ Real.log n := Real.log_le_log zero_lt_two (by exact_mod_cast hn2)
    have hlog_pos : 0 < Real.log n := lt_of_lt_of_le (Real.log_pos one_lt_two) hlog_ge
    have hc13_sup : restrictedTsallisSup X P n (τ₃ * Real.sqrt n) ≤
        c₃ * (Real.log n) ^ 3 / (n : ℝ) := (hC13 hn).2
    have hsup_le : restrictedTsallisSup X P n (τ₀ * Real.sqrt n) ≤
        C * (Real.log n) ^ 3 / (n : ℝ) := by
      rw [restrictedTsallisSup_le_iff aemeasurable_id n (by positivity)]
      intro x hx
      have hx3 : |x / Real.sqrt n| ≤ τ₃ := by
        have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
        rw [abs_div, abs_of_pos hsn_pos, div_le_iff₀ hsn_pos]
        exact (abs_le.mpr hx).trans (mul_le_mul_of_nonneg_right
          ((min_le_right _ _).trans (min_le_right _ _)) hsn_pos.le)
      refine ((hC13 hn).1 hx3).trans ?_
      have hc₃_le : c₃ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc₃_le (by positivity)) hn_pos.le
    refine fun {x} hx ↦ ?_
    have hx₁ : |x / Real.sqrt n| ≤ τ₁ := hx.trans (min_le_left _ _)
    have hx₂ : |x / Real.sqrt n| ≤ τ₂ :=
      hx.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hx₃ : |x / Real.sqrt n| ≤ τ₃ :=
      hx.trans ((min_le_right _ _).trans (min_le_right _ _))
    have ht12 := (hT12 hn hx₁).1
    have ht11 := (hT11 hn hx₂).1
    have ht13 := (hC13 hn).1 hx₃
    refine ⟨ht12.trans ?_, ht11.trans ?_, ht13.trans ?_, hsup_le⟩
    · refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity)) hn_pos.le
    · refine mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
        (by positivity)
    · refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)) hn_pos.le
  · exact stdUniformLaw_richter_local_limit_refined.2
  · intro ε hε
    exact tendsto_normalizedSumDensity_div_gaussianPDFReal_one_sixth aemeasurable_id hexp_w
      integral_id_stdUniformLaw integral_sq_stdUniformLaw hM1 hε
  · intro n hn
    have hmem : MemLp X 2 P := isStronglySubgaussian_id_stdUniformLaw.memLp 2
    have hkl := (integrable_llr_normalizedSumLaw_gaussianReal hmem hM1 hn).2
    obtain ⟨hts_nn, hexp_ts⟩ := exp_maxDiv_normalizedSumLaw_gaussianReal_eq aemeasurable_id hM1 hn
    exact ⟨hkl, hts_nn, hexp_ts, fun x hx ↦ (stdUniformLaw_abs_rel_err_eq_one hn hx).1⟩

/-- **Canonical i.i.d. process witness** on `stdUniformIIDMeasure` ($(\mathbb{N} \to \mathbb{R},
\mu^{\otimes \mathbb{N}})$ with coordinate sequence $X_k(\omega) = \omega(k)$): the normalized
partial sums $Z_n = (X_0 + \dots + X_{n-1}) / \sqrt{n}$ are distributed as `normalizedSumLaw id
stdUniformLaw n`, each $X_k$ satisfies `IsStronglySubgaussian`, and `restrictedTsallisSup` obeys
the $O((\log n)^3 / n)$ bound of Corollary 1.3 for all $n \ge 2$. -/
theorem stdUniformIIDMeasure_joint_tsallis_witness :
    let P' : Measure (ℕ → ℝ) := stdUniformIIDMeasure
    let Xseq : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
    iIndepFun Xseq P' ∧
      (∀ k : ℕ, HasLaw (Xseq k) stdUniformLaw P') ∧
      (∀ k : ℕ, IsStronglySubgaussian (Xseq k) P') ∧
      (∀ n : ℕ, HasLaw (normalizedSum Xseq n) (normalizedSumLaw id stdUniformLaw n) P') ∧
      ∃ τ₀ > (0 : ℝ), ∃ c > (0 : ℝ), ∀ {n : ℕ}, 2 ≤ n →
        restrictedTsallisSup (Xseq 0) P' n (τ₀ * Real.sqrt n) ≤
          c * (Real.log n) ^ 3 / (n : ℝ) := by
  intro P' Xseq
  have hident : ∀ k : ℕ, IdentDistrib (Xseq k) (id : ℝ → ℝ) P' stdUniformLaw := fun k ↦
    ⟨(hasLaw_eval_stdUniformIIDMeasure k).aemeasurable, aemeasurable_id,
      by rw [Measure.map_id, (hasLaw_eval_stdUniformIIDMeasure k).map_eq]⟩
  have hlaw0 := hasLaw_eval_stdUniformIIDMeasure 0
  have hne0 : P'.map (Xseq 0) ≠ gaussianReal 0 1 := by
    rw [hlaw0.map_eq]; exact stdUniformLaw_ne_gaussianReal_std
  have hsq0 : ∫ ω, (Xseq 0 ω) ^ 2 ∂P' = 1 := by
    rw [← integral_map hlaw0.aemeasurable (continuous_pow 2).aestronglyMeasurable, hlaw0.map_eq]
    exact integral_sq_stdUniformLaw
  have hM0 : (normalizedSumLaw (Xseq 0) P' 1).maxDensity ≤
      ENNReal.ofReal (1 / (2 * Real.sqrt 3)) := by
    have hmap0 : P'.map (Xseq 0) = stdUniformLaw.map id := by
      rw [Measure.map_id, hlaw0.map_eq]
    simpa [normalizedSumLaw_def, hmap0] using maxDensity_normalizedSumLaw_stdUniformLaw_one
  obtain ⟨τ₀, hτ₀_pos, c, hc_pos, hC13⟩ :=
    isStronglySubgaussian_richter_local_limit_tsallis_upper
      (isStronglySubgaussian_eval_stdUniformIIDMeasure 0) hsq0 hne0 hM0
  exact ⟨iIndepFun_eval_stdUniformIIDMeasure, hasLaw_eval_stdUniformIIDMeasure,
    isStronglySubgaussian_eval_stdUniformIIDMeasure,
    fun n ↦ hasLaw_normalizedSum iIndepFun_eval_stdUniformIIDMeasure hident n,
    τ₀, hτ₀_pos, c, hc_pos, fun {n} hn ↦ (hC13 hn).2⟩

end JointNonVacuity

end Papers.arxiv_2208_09534
