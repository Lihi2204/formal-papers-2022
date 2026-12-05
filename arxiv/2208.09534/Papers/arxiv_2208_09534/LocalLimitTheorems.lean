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

public import Papers.arxiv_2208_09534.LocalLimitContour

/-!
# Richter's Local Limit Theorems (Theorems 1.1 and 1.2)

Formalizes Theorems 1.2 and 1.1 (Equations (1.2)–(1.6)) of S. G. Bobkov, G. P. Chistyakov, and
F. Götze, *Richter's local limit theorem, its refinement, and related results*
(`arXiv:2208.09534v2`), under standard Lean axioms.

## Main declarations

- `richter_local_limit_refined_of_exp_le_two`, `richter_local_limit_refined`: **Theorem 1.2**
  (Equation (1.6)) for all $n \ge 2 n_0$, including analyticity of `cramerSeries` and `richterMu`
  on `Metric.closedBall 0 τ₀` and `richterMu X P 0 = 0`.
- `richter_local_limit`, `richter_local_limit_of_isLittleO`: **Theorem 1.1** (Equations (1.2)–(1.4))
  in both uniform $|\tau| \le \tau_0$ form with error $O((1 + |x|) / \sqrt{n})$ and sequential
  $x = o(\sqrt{n})$ Big-$O$ form.

## Source correspondence

- `main.tex`, Section 1:
  - Theorem 1.1, Equations (1.2)–(1.4) (lines 171–203): `richter_local_limit`,
    `richter_local_limit_of_isLittleO`.
  - Theorem 1.2, Equation (1.6) (lines 229–239) and Section 7 small-$n$ remark (lines 1732–1734):
    `richter_local_limit_refined_of_exp_le_two`, `richter_local_limit_refined`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_09534

open Asymptotics Complex Filter Function MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

/-! ### Arithmetic, logarithm, and saddle-point Jacobian helpers -/

section Helpers

private lemma nat_mul_div_sqrt_pow_three {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (n : ℝ) * (x / Real.sqrt n) ^ 3 = x ^ 3 / Real.sqrt n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  rw [div_pow, show Real.sqrt n ^ 3 = Real.sqrt n ^ 2 * Real.sqrt n by ring, hsq]
  field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']

/-- Upper bound $(\log n)^3 / n \le 216 / \sqrt{n}$ for every integer $n \ge 1$. -/
theorem log_pow_three_div_le_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    (Real.log n) ^ 3 / (n : ℝ) ≤ 216 / Real.sqrt n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg hn1
  set u : ℝ := (n : ℝ) ^ (1 / 6 : ℝ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hn_pos _
  have hu6 : u ^ 6 = (n : ℝ) := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hlog_le : Real.log n ≤ 6 * u := by
    calc Real.log n = Real.log (u ^ 6) := by rw [hu6]
      _ = 6 * Real.log u := by rw [Real.log_pow]; norm_num
      _ ≤ 6 * (u - 1) := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hu_pos) (by norm_num)
      _ ≤ 6 * u := by linarith
  have hu3 : u ^ 3 = Real.sqrt n := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, Real.sqrt_eq_rpow]
    norm_num
  have hlog3 : (Real.log n) ^ 3 ≤ 216 * Real.sqrt n := by
    calc (Real.log n) ^ 3 ≤ (6 * u) ^ 3 := pow_le_pow_left₀ hlog_nn hlog_le 3
      _ = 216 * u ^ 3 := by ring
      _ = 216 * Real.sqrt n := by rw [hu3]
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  calc (Real.log n) ^ 3 / (n : ℝ) ≤ (216 * Real.sqrt n) / (n : ℝ) :=
        div_le_div_of_nonneg_right hlog3 hn_pos.le
    _ = (216 * Real.sqrt n) / (Real.sqrt n * Real.sqrt n) := by
        rw [Real.mul_self_sqrt hn_pos.le]
    _ = 216 / Real.sqrt n := by field_simp [hsn_pos.ne']

/-- Monotone bound $\varphi(x)^{-1} \le \sqrt{2\pi} e^{R^2 / 2}$ on $|x| \le R$. -/
theorem one_div_gaussianPDFReal_le_of_abs_le {x R : ℝ} (hx : |x| ≤ R) :
    (gaussianPDFReal 0 1 x)⁻¹ ≤ Real.sqrt (2 * Real.pi) * Real.exp (R ^ 2 / 2) := by
  rw [gaussianPDFReal_def]
  simp only [sub_zero, NNReal.coe_one, mul_one]
  rw [mul_inv, inv_inv, show -x ^ 2 / (2 : ℝ) = -(x ^ 2 / 2) by ring, Real.exp_neg, inv_inv]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
  have hx2 : x ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  linarith

private lemma exp_neg_richterMu_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {α : ℝ} (hX : AEMeasurable X P) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) P)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂P ≤ 2) (hmean : ∫ ω, X ω ∂P = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂P = 1) {τ : ℝ} (hτ : |τ| ≤ α ^ 3 / 32) :
    1 / 2 ≤ Real.exp (-(richterMu X P (τ : ℂ)).re) ∧
      Real.exp (-(richterMu X P (τ : ℂ)).re) ≤ 2 ∧
      |Real.exp (-(richterMu X P (τ : ℂ)).re) - 1| ≤ 32 / α ^ 3 * |τ| := by
  have hτ_mem : τ ∈ Set.Icc (-(α ^ 3 / 32)) (α ^ 3 / 32) := abs_le.mp hτ
  have hid := one_div_sqrt_re_iteratedDeriv_two_eq_exp_neg_re_richterMu hX hα hint hbound hmean
    hsq hτ_mem
  obtain ⟨_, hre_mem⟩ :=
    iteratedDeriv_two_complexCGF_saddlePoint_ofReal hX hα hint hbound hmean hsq hτ_mem
  set ρ₂ : ℝ := (iteratedDeriv 2 (complexCGF X P) (saddlePoint X P (τ : ℂ))).re
  have hρ_lo : (1 / 2 : ℝ) ≤ ρ₂ := hre_mem.1
  have hρ_hi : ρ₂ ≤ 3 / 2 := hre_mem.2
  have hsρ_pos : 0 < Real.sqrt ρ₂ := Real.sqrt_pos.mpr (by linarith)
  have hsρ_lo : 1 / 2 ≤ Real.sqrt ρ₂ :=
    Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hsρ_hi : Real.sqrt ρ₂ ≤ 2 := Real.sqrt_le_iff.mpr ⟨zero_le_two, by linarith⟩
  have hlo : 1 / 2 ≤ Real.exp (-(richterMu X P (τ : ℂ)).re) := by
    rw [← hid, le_div_iff₀ hsρ_pos]; linarith
  have hhi : Real.exp (-(richterMu X P (τ : ℂ)).re) ≤ 2 := by
    rw [← hid, div_le_iff₀ hsρ_pos]; linarith
  have hτ_norm : ‖(τ : ℂ)‖ ≤ α ^ 3 / 32 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hτ
  have hz₀_pair : ‖saddlePoint X P (τ : ℂ)‖ ≤ 2 * |τ| ∧ 2 * |τ| ≤ α ^ 3 / 16 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using
      norm_saddlePoint_le_two_mul_norm hX hα hint hbound hmean hsq hτ_norm
  have hz₀_le :
      ‖saddlePoint X P (τ : ℂ)‖ ≤ 2 * |τ| ∧ ‖saddlePoint X P (τ : ℂ)‖ ≤ α ^ 3 / 16 :=
    ⟨hz₀_pair.1, hz₀_pair.1.trans hz₀_pair.2⟩
  have hK2 := norm_iteratedDeriv_two_complexCGF_sub_one_le_mul_norm hX hα hint hbound hmean hsq
    hz₀_le.2
  have hρ_diff : |ρ₂ - 1| ≤ 16 / α ^ 3 * |τ| := by
    have hre : |ρ₂ - 1| ≤ ‖iteratedDeriv 2 (complexCGF X P) (saddlePoint X P (τ : ℂ)) - 1‖ := by
      simpa [ρ₂] using
        Complex.abs_re_le_norm (iteratedDeriv 2 (complexCGF X P) (saddlePoint X P (τ : ℂ)) - 1)
    calc |ρ₂ - 1| ≤ 8 / α ^ 3 * ‖saddlePoint X P (τ : ℂ)‖ := hre.trans hK2
      _ ≤ 8 / α ^ 3 * (2 * |τ|) := mul_le_mul_of_nonneg_left hz₀_le.1 (by positivity)
      _ = 16 / α ^ 3 * |τ| := by ring
  have hden : 1 / 2 ≤ Real.sqrt ρ₂ * (1 + Real.sqrt ρ₂) := by nlinarith
  have hid_sub : 1 / Real.sqrt ρ₂ - 1 = (1 - ρ₂) / (Real.sqrt ρ₂ * (1 + Real.sqrt ρ₂)) := by
    have hsq : Real.sqrt ρ₂ * Real.sqrt ρ₂ = ρ₂ := Real.mul_self_sqrt (by linarith)
    have h1 : 1 + Real.sqrt ρ₂ ≠ 0 := by linarith
    field_simp [hsρ_pos.ne', h1]
    linarith
  refine ⟨hlo, hhi, ?_⟩
  rw [← hid, hid_sub, abs_div, abs_of_pos (by linarith : 0 < Real.sqrt ρ₂ * (1 + Real.sqrt ρ₂)),
    abs_sub_comm]
  calc |ρ₂ - 1| / (Real.sqrt ρ₂ * (1 + Real.sqrt ρ₂))
      ≤ |ρ₂ - 1| / (1 / 2) := div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden
    _ = 2 * |ρ₂ - 1| := by ring
    _ ≤ 2 * (16 / α ^ 3 * |τ|) := mul_le_mul_of_nonneg_left hρ_diff zero_le_two
    _ = 32 / α ^ 3 * |τ| := by ring

end Helpers

/-! ### Theorem 1.2: Refined Richter Local Limit Theorem for all $n \ge 2 n_0$ -/

section Theorem12

/-- **Theorem 1.2 (`main.tex` lines 229–239, Equation (1.6)) — normalized exponential-moment form**:
assuming $\int X\,dP = 0$, $\int X^2\,dP = 1$, $\int e^{\alpha |X|}\,dP \le 2$ ($\alpha > 0$), and
$(Z_{n_0})$ density bound $M$, there exist $\tau_0 > 0$ and $C > 0$ such that `cramerSeries` and
`richterMu` are analytic on `Metric.closedBall 0 τ₀` with `richterMu X P 0 = 0`, and for **all**
$n \ge 2 n_0$ and all $x$ with $|\tau| \le \tau_0$ ($\tau = x / \sqrt{n}$),
$$
\frac{p_n(x)}{\varphi(x)} = e^{n \tau^3 \lambda(\tau) - \mu(\tau)}
\Big(1 + B\,\frac{(\log n)^3}{n}\Big), \qquad |B| \le C.
$$
-/
theorem richter_local_limit_refined_of_exp_le_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {α M : ℝ} {n₀ : ℕ}
    (hX : AEMeasurable X P) (hα : 0 < α) (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) P)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂P ≤ 2) (hmean : ∫ ω, X ω ∂P = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂P = 1) (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M) :
    ∃ τ₀ > (0 : ℝ),
      AnalyticOnNhd ℂ (cramerSeries X P) (Metric.closedBall 0 τ₀) ∧
      AnalyticOnNhd ℂ (richterMu X P) (Metric.closedBall 0 τ₀) ∧
      richterMu X P 0 = 0 ∧
      ∃ C > (0 : ℝ), ∀ {n : ℕ}, 2 * n₀ ≤ n → ∀ {x : ℝ}, |x / Real.sqrt n| ≤ τ₀ →
        let τ : ℝ := x / Real.sqrt n
        let F : ℝ := Real.exp ((n : ℝ) * τ ^ 3 * (cramerSeries X P (τ : ℂ)).re -
          (richterMu X P (τ : ℂ)).re)
        |(normalizedSumDensity X P n x / gaussianPDFReal 0 1 x) / F - 1| ≤
            C * (Real.log n) ^ 3 / (n : ℝ) ∧
          ∃ B : ℝ, |B| ≤ C ∧
            normalizedSumDensity X P n x / gaussianPDFReal 0 1 x =
              F * (1 + B * (Real.log n) ^ 3 / (n : ℝ)) := by
  have hn₀ := pos_of_maxDensity_normalizedSumLaw_le hM
  have hmem : MemLp X 2 P := memLp_of_integrable_exp_abs hX hα hint 2
  have hvar : variance X P = 1 := by rw [variance_eq_sub hmem, hmean]; simp [hsq]
  have hM_lo := one_div_two_sqrt_three_le_of_maxDensity_normalizedSumLaw_le hmem hvar hM
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM_lo
  have hM12 : 1 / 12 ≤ M := by
    have hs3 : Real.sqrt 3 ≤ 6 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans hM_lo
  have hn₀1 : (1 : ℝ) ≤ n₀ := Nat.one_le_cast.mpr hn₀
  have hD : 1 / 144 ≤ M ^ 2 * (n₀ : ℝ) := by
    have hM2 : 1 / 144 ≤ M ^ 2 := by nlinarith
    nlinarith
  set τ₀ : ℝ := (1 / 1000000 : ℝ) * α ^ 3 / (M ^ 2 * (n₀ : ℝ))
  have hτ₀_pos : 0 < τ₀ := by positivity
  have hτ₀_64 : τ₀ ≤ α ^ 3 / 64 := by
    dsimp only [τ₀]
    rw [div_le_iff₀ (by positivity)]
    have hα3_pos : 0 < α ^ 3 := pow_pos hα 3
    nlinarith
  have hτ₀_32 : τ₀ ≤ α ^ 3 / 32 := hτ₀_64.trans (by linarith [pow_pos hα 3])
  have hsub_32 : Metric.closedBall (0 : ℂ) τ₀ ⊆ Metric.closedBall 0 (α ^ 3 / 32) :=
    Metric.closedBall_subset_closedBall hτ₀_32
  have hA_lam := (analyticOnNhd_cramerSeries_closedBall hX hα hint hbound hmean hsq).mono hsub_32
  have hA_mu := (analyticOnNhd_richterMu_closedBall hX hα hint hbound hmean hsq).mono hsub_32
  have hmu0 := richterMu_zero hX hα hint hmean hsq
  set R₁ : ℝ := (2 * 10 ^ 17 : ℝ) * M ^ 4 * (n₀ : ℝ) ^ 2 * α⁻¹ ^ 12
  set N₁ : ℕ := Nat.ceil R₁
  have hR₁_pos : 0 < R₁ := by positivity
  have hN₁_pos : 1 ≤ N₁ := Nat.ceil_pos.mpr hR₁_pos
  set E_small : ℝ := Real.sqrt 3 * M * (Real.sqrt (2 * Real.pi) *
    Real.exp ((τ₀ * Real.sqrt N₁) ^ 2 / 2)) *
    (2 * Real.exp ((N₁ : ℝ) * τ₀ ^ 3 * (700 * α⁻¹ ^ 3)))
  set K_small : ℝ := max E_small 1
  set C_small : ℝ := K_small * (N₁ : ℝ) / (Real.log 2) ^ 3
  set C : ℝ := max ((2 * 10 ^ 17 : ℝ) * α⁻¹ ^ 6) C_small
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨τ₀, hτ₀_pos, hA_lam, hA_mu, hmu0, C, hC_pos, fun {n} hn {x} hx ↦ ?_⟩
  intro τ F
  have hn_ge2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_ge : Real.log 2 ≤ Real.log n := Real.log_le_log zero_lt_two (by exact_mod_cast hn_ge2)
  have hlog_pos : 0 < Real.log n := lt_of_lt_of_le hlog2_pos hlog_ge
  have hF_pos : 0 < F := Real.exp_pos _
  have htotal : |normalizedSumDensity X P n x / gaussianPDFReal 0 1 x / F - 1| ≤
      C * (Real.log n) ^ 3 / (n : ℝ) := by
    by_cases hn_large : N₁ ≤ n
    · have hn_R₁ : R₁ ≤ (n : ℝ) := (Nat.le_ceil R₁).trans (by exact_mod_cast hn_large)
      have hbig := (normalizedSumDensity_div_gaussianPDFReal_eq_exp_mul_rem hX hα hint hbound hmean
        hsq hM hn_R₁ hx).1
      refine hbig.trans ?_
      have hC_le : (2 * 10 ^ 17 : ℝ) * α⁻¹ ^ 6 ≤ C := le_max_left _ _
      calc (2 * 10 ^ 17 : ℝ) * α⁻¹ ^ 6 * (Real.log n) ^ 3 / (n : ℝ)
          = ((2 * 10 ^ 17 : ℝ) * α⁻¹ ^ 6) * ((Real.log n) ^ 3 / (n : ℝ)) := by ring
        _ ≤ C * ((Real.log n) ^ 3 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hC_le (by positivity)
        _ = C * (Real.log n) ^ 3 / (n : ℝ) := by ring
    · push Not at hn_large
      have hn_le_N₁ : (n : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hn_large.le
      have hx_bd : |x| ≤ τ₀ * Real.sqrt N₁ := by
        have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
        have hx_mul : |x| ≤ τ₀ * Real.sqrt n := by
          rwa [abs_div, abs_of_pos hsn_pos, div_le_iff₀ hsn_pos] at hx
        exact hx_mul.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn_le_N₁) hτ₀_pos.le)
      have hp_nn : 0 ≤ normalizedSumDensity X P n x :=
        normalizedSumDensity_nonneg hX n x
      have hp_le : normalizedSumDensity X P n x ≤ Real.sqrt 3 * M :=
        normalizedSumDensity_le_sqrt_three_mul hX hM hn x
      have hφ_pos : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
      have hφ_inv : (gaussianPDFReal 0 1 x)⁻¹ ≤
          Real.sqrt (2 * Real.pi) * Real.exp ((τ₀ * Real.sqrt N₁) ^ 2 / 2) :=
        one_div_gaussianPDFReal_le_of_abs_le hx_bd
      have hτ_64 : ‖(τ : ℂ)‖ ≤ α ^ 3 / 64 := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hx.trans hτ₀_64
      have hcram : |(cramerSeries X P (τ : ℂ)).re| ≤ 700 * α⁻¹ ^ 3 :=
        (Complex.abs_re_le_norm _).trans
          (norm_cramerSeries_le hX hα hint hbound hmean hsq hτ_64)
      have hτ3c_lo : -((N₁ : ℝ) * τ₀ ^ 3 * (700 * α⁻¹ ^ 3)) ≤
          (n : ℝ) * τ ^ 3 * (cramerSeries X P (τ : ℂ)).re := by
        have habs : |(n : ℝ) * τ ^ 3 * (cramerSeries X P (τ : ℂ)).re| ≤
            (N₁ : ℝ) * τ₀ ^ 3 * (700 * α⁻¹ ^ 3) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hn_pos.le, abs_pow]
          refine mul_le_mul (mul_le_mul hn_le_N₁ (pow_le_pow_left₀ (abs_nonneg τ) hx 3)
            (by positivity) (by positivity)) hcram (abs_nonneg _) (by positivity)
        linarith [neg_abs_le ((n : ℝ) * τ ^ 3 * (cramerSeries X P (τ : ℂ)).re)]
      have hmu_lo : 1 / 2 ≤ Real.exp (-(richterMu X P (τ : ℂ)).re) :=
        (exp_neg_richterMu_bounds hX hα hint hbound hmean hsq (hx.trans hτ₀_32)).1
      have hF_lo : (Real.exp ((N₁ : ℝ) * τ₀ ^ 3 * (700 * α⁻¹ ^ 3)))⁻¹ * (1 / 2) ≤ F := by
        dsimp only [F]
        rw [sub_eq_add_neg, Real.exp_add, ← Real.exp_neg]
        exact mul_le_mul (Real.exp_le_exp.mpr hτ3c_lo) hmu_lo (by positivity) (Real.exp_pos _).le
      have hF_inv : F⁻¹ ≤ 2 * Real.exp ((N₁ : ℝ) * τ₀ ^ 3 * (700 * α⁻¹ ^ 3)) := by
        have hlo_pos : 0 < (Real.exp ((N₁ : ℝ) * τ₀ ^ 3 * (700 * α⁻¹ ^ 3)))⁻¹ * (1 / 2) := by
          positivity
        calc F⁻¹ ≤ ((Real.exp ((N₁ : ℝ) * τ₀ ^ 3 * (700 * α⁻¹ ^ 3)))⁻¹ * (1 / 2))⁻¹ :=
              (inv_le_inv₀ hF_pos hlo_pos).mpr hF_lo
          _ = 2 * Real.exp ((N₁ : ℝ) * τ₀ ^ 3 * (700 * α⁻¹ ^ 3)) := by rw [mul_inv, inv_inv]; ring
      have hratio_nn : 0 ≤ normalizedSumDensity X P n x / gaussianPDFReal 0 1 x / F :=
        div_nonneg (div_nonneg hp_nn hφ_pos.le) hF_pos.le
      have hratio_le : normalizedSumDensity X P n x / gaussianPDFReal 0 1 x / F ≤ E_small := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul (mul_le_mul hp_le hφ_inv (by positivity) (by positivity))
          hF_inv (by positivity) (by positivity)
      have habs_le_K :
          |normalizedSumDensity X P n x / gaussianPDFReal 0 1 x / F - 1| ≤ K_small := by
        rw [abs_le]
        have hK1 : (1 : ℝ) ≤ K_small := le_max_right _ _
        have hKE : E_small ≤ K_small := le_max_left _ _
        refine ⟨by linarith, by linarith⟩
      have hlog_inv : (Real.log 2) ^ 3 / (N₁ : ℝ) ≤ (Real.log n) ^ 3 / (n : ℝ) :=
        div_le_div₀ (by positivity) (pow_le_pow_left₀ hlog2_pos.le hlog_ge 3) hn_pos hn_le_N₁
      calc |normalizedSumDensity X P n x / gaussianPDFReal 0 1 x / F - 1|
          ≤ K_small := habs_le_K
        _ = C_small * ((Real.log 2) ^ 3 / (N₁ : ℝ)) := by
            dsimp only [C_small]
            have hN₁_ne : (N₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [hlog2_pos.ne', hN₁_ne]
        _ ≤ C_small * ((Real.log n) ^ 3 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_inv (by positivity)
        _ ≤ C * ((Real.log n) ^ 3 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ = C * (Real.log n) ^ 3 / (n : ℝ) := by ring
  refine ⟨htotal, ?_⟩
  set U : ℝ := (Real.log n) ^ 3 / (n : ℝ)
  have hU_pos : 0 < U := by positivity
  refine ⟨(normalizedSumDensity X P n x / gaussianPDFReal 0 1 x / F - 1) / U, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hU_pos, div_le_iff₀ hU_pos]
    exact htotal.trans_eq (by dsimp only [U]; ring)
  · rw [show (normalizedSumDensity X P n x / gaussianPDFReal 0 1 x / F - 1) / U *
        (Real.log n) ^ 3 / (n : ℝ) =
        normalizedSumDensity X P n x / gaussianPDFReal 0 1 x / F - 1 by
          dsimp only [U]; field_simp [hU_pos.ne', hn_pos.ne']]
    field_simp [hF_pos.ne']
    ring

/-- **Theorem 1.2 (`main.tex` lines 229–239, Equation (1.6))**:
if $X$ has mean $0$, variance $1$, finite exponential moment $\mathbb{E}[e^{b |X|}] < \infty$ for
some $b > 0$ (Equation (1.2)), and bounded density $p_{n_0} \le M$, then there exists $\tau_0 > 0$
such that Cramér's series $\lambda(\tau)$ and $\mu(\tau)$ are analytic on $|\tau| \le \tau_0$ with
$\mu(0) = 0$, and for all $n \ge 2 n_0$ and $|\tau| \le \tau_0$ ($\tau = x / \sqrt{n}$),
$$
\frac{p_n(x)}{\varphi(x)} = e^{n \tau^3 \lambda(\tau) - \mu(\tau)}
\Big(1 + B\,\frac{(\log n)^3}{n}\Big), \qquad |B| \le C.
$$
-/
theorem richter_local_limit_refined {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {M : ℝ} {n₀ : ℕ}
    (hX : AEMeasurable X P) (hexp : ∃ b > (0 : ℝ), Integrable (fun ω ↦ Real.exp (b * |X ω|)) P)
    (hmean : ∫ ω, X ω ∂P = 0) (hsq : ∫ ω, X ω ^ 2 ∂P = 1)
    (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M) :
    ∃ τ₀ > (0 : ℝ),
      AnalyticOnNhd ℂ (cramerSeries X P) (Metric.closedBall 0 τ₀) ∧
      AnalyticOnNhd ℂ (richterMu X P) (Metric.closedBall 0 τ₀) ∧
      richterMu X P 0 = 0 ∧
      ∃ C > (0 : ℝ), ∀ {n : ℕ}, 2 * n₀ ≤ n → ∀ {x : ℝ}, |x / Real.sqrt n| ≤ τ₀ →
        let τ : ℝ := x / Real.sqrt n
        let F : ℝ := Real.exp ((n : ℝ) * τ ^ 3 * (cramerSeries X P (τ : ℂ)).re -
          (richterMu X P (τ : ℂ)).re)
        |(normalizedSumDensity X P n x / gaussianPDFReal 0 1 x) / F - 1| ≤
            C * (Real.log n) ^ 3 / (n : ℝ) ∧
          ∃ B : ℝ, |B| ≤ C ∧
            normalizedSumDensity X P n x / gaussianPDFReal 0 1 x =
              F * (1 + B * (Real.log n) ^ 3 / (n : ℝ)) := by
  obtain ⟨b, hb_pos, hint_b⟩ := hexp
  obtain ⟨hα, hint_α, hbound_α⟩ := exp_abs_rescaled_le_two hX hb_pos hint_b
  exact richter_local_limit_refined_of_exp_le_two hX hα hint_α hbound_α hmean hsq hM

end Theorem12

/-! ### Theorem 1.1: Classical Richter Local Limit Theorem -/

section Theorem11

/-- **Theorem 1.1 (`main.tex` lines 171–184, Equations (1.2)–(1.4)) — uniform neighborhood form**:
assuming $\mathbb{E}[X] = 0$, $\mathbb{E}[X^2] = 1$, $\mathbb{E}[e^{b |X|}] < \infty$ ($b > 0$),
and $p_{n_0} \le M$, there exists $\tau_0 > 0$ such that Cramér's series $\lambda(\tau)$ is analytic
on `Metric.closedBall 0 τ₀`, and for all $n \ge 2 n_0$ and all $x$ with $|x / \sqrt{n}| \le \tau_0$,
$$
\frac{p_n(x)}{\varphi(x)} = \exp\Big\{\frac{x^3}{\sqrt{n}}\,
\lambda\Big(\frac{x}{\sqrt{n}}\Big)\Big\}
\Big(1 + B\,\frac{1 + |x|}{\sqrt{n}}\Big), \qquad |B| \le C.
$$
-/
theorem richter_local_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {M : ℝ} {n₀ : ℕ}
    (hX : AEMeasurable X P) (hexp : ∃ b > (0 : ℝ), Integrable (fun ω ↦ Real.exp (b * |X ω|)) P)
    (hmean : ∫ ω, X ω ∂P = 0) (hsq : ∫ ω, X ω ^ 2 ∂P = 1)
    (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M) :
    ∃ τ₀ > (0 : ℝ),
      AnalyticOnNhd ℂ (cramerSeries X P) (Metric.closedBall 0 τ₀) ∧
      ∃ C > (0 : ℝ), ∀ {n : ℕ}, 2 * n₀ ≤ n → ∀ {x : ℝ}, |x / Real.sqrt n| ≤ τ₀ →
        let τ : ℝ := x / Real.sqrt n
        let G : ℝ := Real.exp (x ^ 3 / Real.sqrt n * (cramerSeries X P (τ : ℂ)).re)
        |(normalizedSumDensity X P n x / gaussianPDFReal 0 1 x) / G - 1| ≤
            C * ((1 + |x|) / Real.sqrt n) ∧
          ∃ B : ℝ, |B| ≤ C ∧
            normalizedSumDensity X P n x / gaussianPDFReal 0 1 x =
              G * (1 + B * ((1 + |x|) / Real.sqrt n)) := by
  obtain ⟨b, hb_pos, hint_b⟩ := hexp
  obtain ⟨hα, hint_α, hbound_α⟩ := exp_abs_rescaled_le_two hX hb_pos hint_b
  set α : ℝ := b / Real.logb 2 (max (∫ ω, Real.exp (b * |X ω|) ∂P) 2)
  change 0 < α at hα
  change Integrable (fun ω ↦ Real.exp (α * |X ω|)) P at hint_α
  change ∫ ω, Real.exp (α * |X ω|) ∂P ≤ 2 at hbound_α
  obtain ⟨τ₁, hτ₁_pos, hA_lam, _, _, C₂, hC₂_pos, hT12⟩ :=
    richter_local_limit_refined_of_exp_le_two hX hα hint_α hbound_α hmean hsq hM
  have hn₀ := pos_of_maxDensity_normalizedSumLaw_le hM
  set τ₀ : ℝ := min τ₁ (α ^ 3 / 32)
  have hτ₀_pos : 0 < τ₀ := lt_min hτ₁_pos (by positivity)
  have hA_lam' : AnalyticOnNhd ℂ (cramerSeries X P) (Metric.closedBall 0 τ₀) :=
    hA_lam.mono (Metric.closedBall_subset_closedBall (min_le_left _ _))
  set C₁ : ℝ := 32 / α ^ 3 + 432 * C₂
  have hC₁_pos : 0 < C₁ := by positivity
  refine ⟨τ₀, hτ₀_pos, hA_lam', C₁, hC₁_pos, fun {n} hn {x} hx ↦ ?_⟩
  intro τ G
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hx₁ : |τ| ≤ τ₁ := hx.trans (min_le_left _ _)
  have hx₃₂ : |τ| ≤ α ^ 3 / 32 := hx.trans (min_le_right _ _)
  have h12 := (hT12 hn hx₁).1
  set c₃ : ℝ := (cramerSeries X P (τ : ℂ)).re
  set μ₀ : ℝ := (richterMu X P (τ : ℂ)).re
  set R : ℝ := normalizedSumDensity X P n x / gaussianPDFReal 0 1 x
  have hG_eq : G = Real.exp ((n : ℝ) * τ ^ 3 * c₃) := by
    dsimp only [G, τ, c₃]
    rw [nat_mul_div_sqrt_pow_three hn1 x]
  have hG_pos : 0 < G := Real.exp_pos _
  have hF_eq : Real.exp ((n : ℝ) * τ ^ 3 * c₃ - μ₀) = G * Real.exp (-μ₀) := by
    rw [hG_eq, sub_eq_add_neg, Real.exp_add]
  rw [hF_eq] at h12
  obtain ⟨_, hmu_hi, hmu_sub⟩ := exp_neg_richterMu_bounds hX hα hint_α hbound_α hmean hsq hx₃₂
  have hdiv_eq : R / G - 1 = Real.exp (-μ₀) * (R / (G * Real.exp (-μ₀)) - 1) +
      (Real.exp (-μ₀) - 1) := by
    have he_ne : Real.exp (-μ₀) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hG_pos.ne', he_ne]
    ring
  have hlog_err : (Real.log n) ^ 3 / (n : ℝ) ≤ 216 / Real.sqrt n :=
    log_pow_three_div_le_of_one_le hn1
  have htau_abs : |τ| = |x| / Real.sqrt n := by
    dsimp only [τ]; rw [abs_div, abs_of_pos hsn_pos]
  have h1_le : 1 / Real.sqrt n ≤ (1 + |x|) / Real.sqrt n :=
    div_le_div_of_nonneg_right (by linarith [abs_nonneg x]) hsn_pos.le
  have htau_le : |τ| ≤ (1 + |x|) / Real.sqrt n := by
    rw [htau_abs]; exact div_le_div_of_nonneg_right (by linarith) hsn_pos.le
  have herr1 : |Real.exp (-μ₀) * (R / (G * Real.exp (-μ₀)) - 1)| ≤
      (432 * C₂) * ((1 + |x|) / Real.sqrt n) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-μ₀) * |R / (G * Real.exp (-μ₀)) - 1|
        ≤ 2 * (C₂ * (Real.log n) ^ 3 / (n : ℝ)) :=
          mul_le_mul hmu_hi h12 (abs_nonneg _) zero_le_two
      _ = 2 * C₂ * ((Real.log n) ^ 3 / (n : ℝ)) := by ring
      _ ≤ 2 * C₂ * (216 / Real.sqrt n) := mul_le_mul_of_nonneg_left hlog_err (by positivity)
      _ = (432 * C₂) * (1 / Real.sqrt n) := by ring
      _ ≤ (432 * C₂) * ((1 + |x|) / Real.sqrt n) :=
          mul_le_mul_of_nonneg_left h1_le (by positivity)
  have herr2 : |Real.exp (-μ₀) - 1| ≤ (32 / α ^ 3) * ((1 + |x|) / Real.sqrt n) :=
    hmu_sub.trans (mul_le_mul_of_nonneg_left htau_le (by positivity))
  have hquot : |R / G - 1| ≤ C₁ * ((1 + |x|) / Real.sqrt n) := by
    rw [hdiv_eq]
    exact (abs_add_le _ _).trans (by dsimp only [C₁]; linarith)
  refine ⟨hquot, ?_⟩
  set V : ℝ := (1 + |x|) / Real.sqrt n
  have hV_pos : 0 < V := by positivity
  refine ⟨(R / G - 1) / V, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hV_pos, div_le_iff₀ hV_pos]
    exact hquot
  · rw [show (R / G - 1) / V * V = R / G - 1 by field_simp [hV_pos.ne']]
    field_simp [hG_pos.ne']
    ring

/-- **Theorem 1.1 (`main.tex` lines 171–184) — sequential $x = o(\sqrt{n})$ Big-$O$ form**:
for every sequence $(x_n)_{n \ge 0}$ with $x_n = o(\sqrt{n})$,
$$
\frac{p_n(x_n)}{\varphi(x_n)} = \exp\Big\{\frac{x_n^3}{\sqrt{n}}\,
\lambda\Big(\frac{x_n}{\sqrt{n}}\Big)\Big\}
\Big(1 + O\Big(\frac{1 + |x_n|}{\sqrt{n}}\Big)\Big).
$$
-/
theorem richter_local_limit_of_isLittleO {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {M : ℝ} {n₀ : ℕ}
    (hX : AEMeasurable X P) (hexp : ∃ b > (0 : ℝ), Integrable (fun ω ↦ Real.exp (b * |X ω|)) P)
    (hmean : ∫ ω, X ω ∂P = 0) (hsq : ∫ ω, X ω ^ 2 ∂P = 1)
    (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M)
    {x : ℕ → ℝ} (hx : x =o[atTop] fun n : ℕ ↦ Real.sqrt n) :
    (fun n : ℕ ↦ (normalizedSumDensity X P n (x n) / gaussianPDFReal 0 1 (x n)) /
        Real.exp ((x n) ^ 3 / Real.sqrt n * (cramerSeries X P ((x n / Real.sqrt n : ℝ) : ℂ)).re) -
        1) =O[atTop]
      fun n : ℕ ↦ (1 + |x n|) / Real.sqrt n := by
  obtain ⟨τ₀, hτ₀_pos, _, C, _, hT11⟩ := richter_local_limit hX hexp hmean hsq hM
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  have hτ_ev : ∀ᶠ n : ℕ in atTop, |x n / Real.sqrt n| ≤ τ₀ := by
    filter_upwards [eventually_ge_atTop 1, hx.def hτ₀_pos] with n hn hx_bd
    have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    rw [Real.norm_eq_abs] at hx_bd
    rw [abs_div, abs_of_pos hsn_pos, div_le_iff₀ hsn_pos]
    simpa [Real.norm_eq_abs, abs_of_pos hsn_pos] using hx_bd
  filter_upwards [eventually_ge_atTop (2 * n₀), hτ_ev] with n hn hτ_n
  have hn1 : 1 ≤ n := by
    have hn₀ := pos_of_maxDensity_normalizedSumLaw_le hM; omega
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hbound := (hT11 hn hτ_n).1
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (by positivity [abs_nonneg (x n)]) hsn_pos.le)]
  exact hbound

end Theorem11

end Papers.arxiv_2208_09534
