module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li-Chang Hung, "Generalization of
   Completely Monotone Conjecture for Tsallis entropy", arXiv:2212.09269v1,
   https://arxiv.org/abs/2212.09269. Original paper Copyright (c) 2022 Li-Chang Hung, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09269.HeatKernelDeriv

import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# Cheng–Geng Derivative Decay and Asymptotic Boundary Vanishing

Section 2 decay and asymptotic boundary estimates for Li-Chang Hung, *"Generalization of Completely
Monotone Conjecture for Tsallis entropy"* (`arXiv:2212.09269v1`): vanishing of `heatSolution g t x`
as `|x| → ∞`, the uniform-in-time Cheng–Geng derivative bound
`|∂ₓᵐ u(t, x)| ≤ C_m u(t, x) (√log(e + 1 / u(t, x)))ᵐ` on `[t₀, t₁] ⊂ (0, ∞)`, Lemma 2.1
(`u_x / u^k → 0` for `0 < k < 1`), and general vanishing of integration-by-parts boundary
monomials `u^α ∏ᵢ (u⁽ⁱ⁾ / u)^{pᵢ}` at `|x| → ∞` for every `α > 0`.

## Main declarations

* `log_le_rpow_div`, `tendsto_rpow_mul_sqrt_log_zero`
* `tendsto_heatSolution_cocompact`, `exists_abs_iteratedDeriv_heatSolution_le_on_Icc`
* `tendsto_deriv_div_rpow_heatSolution_cocompact`, `tendsto_rpow_mul_prod_logDeriv_cocompact`

## Source correspondence (`arXiv:2212.09269v1`)

* Lemma 2.1 (`\thlabel{thm: ux/u^k=0 as |x|tends to infty}`, `main.tex:452-488`):
  `tendsto_deriv_div_rpow_heatSolution_cocompact`.
* Boundary vanishing for all IBP monomials (`main.tex:540-559, 730-750`):
  `tendsto_rpow_mul_prod_logDeriv_cocompact`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2212_09269

open Filter MeasureTheory Polynomial Real Set
open scoped Topology

noncomputable section

section DecayAndLimits

/-- Elementary logarithm growth bound `log x ≤ x^δ / δ` for `x ≥ 1` and `δ > 0`. -/
theorem log_le_rpow_div {δ x : ℝ} (hδ : 0 < δ) (hx : 1 ≤ x) :
    Real.log x ≤ x ^ δ / δ := by
  have hx0 : 0 < x := by linarith
  have h1 : Real.log (x ^ δ) ≤ x ^ δ - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 δ)
  rw [Real.log_rpow hx0] at h1
  rw [le_div_iff₀ hδ]
  linarith

/-- For any integrable initial datum `g`, `heatSolution g t x → 0` as `|x| → ∞` (`t > 0`). -/
theorem tendsto_heatSolution_cocompact {g : ℝ → ℝ} (hg : Integrable g volume)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (heatSolution g t) (cocompact ℝ) (𝓝 0) := by
  have hmain : ∀ l : Filter ℝ, l ≤ cocompact ℝ → l.IsCountablyGenerated →
      Tendsto (heatSolution g t) l (𝓝 0) := by
    intro l hl hcg
    have hfun : heatSolution g t =
        fun x : ℝ ↦ ∫ y : ℝ, TauCeti.heatKernel (t / 2) (x - y) * g y := by
      funext x
      rw [heatSolution_eq_densityConv g ht x, InformationTheory.densityConv_apply]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [mul_comm, InformationTheory.isotropicGaussianPDF_of_pos ht]
    rw [hfun, show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) by simp]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y : ℝ ↦ (2 * π * t) ^ (-(1 : ℝ) / 2) * ‖g y‖) ?_ ?_ (hg.norm.const_mul _) ?_
    · refine Eventually.of_forall fun x ↦ ?_
      have hcont : Continuous (fun y : ℝ ↦ TauCeti.heatKernel (t / 2) (x - y)) :=
        ((TauCeti.contDiff_heatKernel (t / 2) (k := 0)).continuous).comp
          (continuous_const.sub continuous_id)
      exact hcont.aestronglyMeasurable.mul hg.aestronglyMeasurable
    · refine Eventually.of_forall fun x ↦ ae_of_all _ fun y ↦ ?_
      rw [norm_mul, Real.norm_of_nonneg (TauCeti.heatKernel_pos (half_pos ht) _).le,
        heatKernel_half_eq ht (x - y)]
      have hexp : Real.exp (-(((x - y) / √t) ^ 2 / 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      calc (2 * π * t) ^ (-(1 : ℝ) / 2) * Real.exp (-(((x - y) / √t) ^ 2 / 2)) * ‖g y‖
          ≤ (2 * π * t) ^ (-(1 : ℝ) / 2) * 1 * ‖g y‖ := by gcongr
        _ = (2 * π * t) ^ (-(1 : ℝ) / 2) * ‖g y‖ := by ring
    · refine ae_of_all _ fun y ↦ ?_
      have hx : Tendsto (fun x : ℝ ↦ TauCeti.heatKernel (t / 2) (x - y)) l (𝓝 0) := by
        have hgauss : Tendsto (fun z : ℝ ↦ Real.exp (-((1 / (2 * t)) * z ^ 2)))
            (cocompact ℝ) (𝓝 0) := by
          simpa using tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact
            (a := 1 / (2 * t)) (by positivity) (s := 0)
        have htrans : Tendsto (fun x : ℝ ↦ x - y) (cocompact ℝ) (cocompact ℝ) := by
          rw [cocompact_eq_atBot_atTop]
          exact tendsto_sup.2
            ⟨(tendsto_atBot_atBot.2 fun b ↦ ⟨b + y, fun _ hx ↦ by linarith⟩).mono_right
                le_sup_left,
              (tendsto_atTop_atTop.2 fun b ↦ ⟨b + y, fun _ hx ↦ by linarith⟩).mono_right
                le_sup_right⟩
        have hlim : Tendsto (fun x : ℝ ↦ (2 * π * t) ^ (-(1 : ℝ) / 2) *
            Real.exp (-((1 / (2 * t)) * (x - y) ^ 2))) (cocompact ℝ) (𝓝 0) := by
          simpa using (hgauss.comp htrans).const_mul ((2 * π * t) ^ (-(1 : ℝ) / 2))
        refine (hlim.mono_left hl).congr (fun x ↦ ?_)
        rw [heatKernel_half_eq ht (x - y)]
        congr 2; rw [div_pow, Real.sq_sqrt ht.le]; ring
      simpa using hx.mul_const (g y)
  have hcoc : cocompact ℝ = atBot ⊔ atTop := cocompact_eq_atBot_atTop
  have hbot : Tendsto (heatSolution g t) atBot (𝓝 0) :=
    hmain atBot (hcoc ▸ le_sup_left) inferInstance
  have htop : Tendsto (heatSolution g t) atTop (𝓝 0) :=
    hmain atTop (hcoc ▸ le_sup_right) inferInstance
  rw [hcoc, Filter.tendsto_sup]
  exact ⟨hbot, htop⟩

/-- Uniform-in-time Cheng–Geng pointwise derivative bound on `Icc t₀ t₁ ⊂ (0, ∞)`:
`|∂ₓᵐ u(t, x)| ≤ C * u(t, x) * (√(log(e + 1 / u(t, x))))^m`. -/
theorem exists_abs_iteratedDeriv_heatSolution_le_on_Icc {g : ℝ → ℝ} {M : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M)
    (hg : InformationTheory.IsProbabilityDensity g)
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₀₁ : t₀ ≤ t₁) (m : ℕ) :
    ∃ C > 0, ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ,
      |iteratedDeriv m (heatSolution g t) x| ≤
        C * heatSolution g t x *
          (√(Real.log (Real.exp 1 + (heatSolution g t x)⁻¹))) ^ m := by
  obtain ⟨Cp, hCp, hpoly⟩ := abs_eval_poly_le (TauCeti.hermiteℝ m)
  have ht₁_pos : 0 < t₁ := ht₀.trans_le ht₀₁
  let invSt : ℝ := (√t₀)⁻¹
  let d0 : ℝ := max 1 invSt
  let A1 : ℝ := invSt ^ m * Cp * d0 ^ (TauCeti.hermiteℝ m).natDegree
  obtain ⟨Ce, hCe, hexp⟩ := one_add_abs_pow_mul_exp_neg_le (a := (4 * t₁)⁻¹)
    (by positivity) (TauCeti.hermiteℝ m).natDegree
  let A2 : ℝ :=
    invSt ^ m * (2 * π * t₀) ^ (-(1 : ℝ) / 2) * Cp * d0 ^ (TauCeti.hermiteℝ m).natDegree * Ce
  let rad : ℝ := 1 + √(4 * t₁)
  let C : ℝ := A1 * rad ^ m + A2
  have hA1 : 0 < A1 := by positivity
  have hA2 : 0 < A2 := by positivity
  refine ⟨C, by positivity, fun t ht x ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht.1
  have hu_pos : 0 < heatSolution g t x := pos_heatSolution hgc hg ht_pos x
  let u : ℝ := heatSolution g t x
  let L : ℝ := Real.log (Real.exp 1 + u⁻¹)
  have hL_ge : 1 ≤ L := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [inv_pos.mpr hu_pos])
  have hL_nn : 0 ≤ L := by linarith
  have hsqrtL_ge : 1 ≤ √L := by simpa using Real.sqrt_le_sqrt hL_ge
  let R : ℝ := √(4 * t₁ * L)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hconv : iteratedDeriv m (heatSolution g t) x =
      ∫ y : ℝ, iteratedDeriv m (TauCeti.heatKernel (t / 2)) (x - y) * g y := by
    rw [iteratedDeriv_heatSolution hgc.aestronglyMeasurable (ae_of_all _ hM) ht_pos m x]
    have hsub := integral_sub_left_eq_self
      (fun z : ℝ ↦ iteratedDeriv m (TauCeti.heatKernel (t / 2)) z * g (x - z)) volume x
    simpa [sub_sub_cancel] using hsub.symm
  let F : ℝ → ℝ := fun y ↦ iteratedDeriv m (TauCeti.heatKernel (t / 2)) (x - y) * g y
  let G : ℝ → ℝ := fun y ↦
    A1 * (1 + R) ^ m * TauCeti.heatKernel (t / 2) (x - y) * g y + A2 * u * g y
  have hF_int : Integrable F volume := by
    have hK := (TauCeti.integrable_iteratedFDeriv_heatKernel (E := ℝ) (half_pos ht_pos) m).norm
    have hK_trans : Integrable
        (fun y : ℝ ↦ ‖iteratedFDeriv ℝ m (TauCeti.heatKernel (t / 2)) (x - y)‖) volume := by
      have hsub := (Measure.measurePreserving_sub_left (volume : Measure ℝ) x).integrable_comp_emb
        (Homeomorph.subLeft x).measurableEmbedding (g := fun z ↦
          ‖iteratedFDeriv ℝ m (TauCeti.heatKernel (t / 2)) z‖)
      exact hsub.mpr hK
    have hcont : Continuous (fun y : ℝ ↦ iteratedDeriv m (TauCeti.heatKernel (t / 2)) (x - y)) := by
      have hc : Continuous (fun z : ℝ ↦ iteratedDeriv m (TauCeti.heatKernel (t / 2)) z) := by
        simp_rw [iteratedDeriv_heatKernel_half m ht_pos]
        have hK_c : Continuous (TauCeti.heatKernel (t / 2) : ℝ → ℝ) :=
          (TauCeti.contDiff_heatKernel (t / 2) (k := 0)).continuous
        have hP_c : Continuous (fun z : ℝ ↦ (TauCeti.hermiteℝ m).eval (z / √t)) :=
          (TauCeti.hermiteℝ m).continuous.comp (continuous_id.div_const _)
        exact (continuous_const.mul hP_c).mul hK_c
      exact hc.comp (continuous_const.sub continuous_id)
    refine (hK_trans.mul_const M).mono' (hcont.aestronglyMeasurable.mul hgc.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs (g y), ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact mul_le_mul_of_nonneg_left (hM y) (norm_nonneg _)
  have hK_g_int : Integrable (fun y : ℝ ↦ TauCeti.heatKernel (t / 2) (x - y) * g y) volume := by
    have hcont : Continuous (fun y : ℝ ↦ TauCeti.heatKernel (t / 2) (x - y)) :=
      ((TauCeti.contDiff_heatKernel (t / 2) (k := 0)).continuous).comp
        (continuous_const.sub continuous_id)
    refine (hg.integrable.const_mul ((2 * π * t) ^ (-(1 : ℝ) / 2))).mono'
      (hcont.aestronglyMeasurable.mul hgc.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (TauCeti.heatKernel_pos (half_pos ht_pos) _).le,
      Real.norm_of_nonneg (hg.nonneg y), heatKernel_half_eq ht_pos (x - y)]
    have hexp1 : Real.exp (-(((x - y) / √t) ^ 2 / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    calc (2 * π * t) ^ (-(1 : ℝ) / 2) * Real.exp (-(((x - y) / √t) ^ 2 / 2)) * g y
        ≤ (2 * π * t) ^ (-(1 : ℝ) / 2) * 1 * g y := by gcongr; exact hg.nonneg y
      _ = _ := by ring
  have hG_int : Integrable G volume :=
    (hK_g_int.const_mul (A1 * (1 + R) ^ m)).congr (ae_of_all _ fun y ↦ by ring) |>.add
      (hg.integrable.const_mul (A2 * u))
  have hpt : ∀ y : ℝ, |F y| ≤ G y := fun y ↦ by
    have hgy : 0 ≤ g y := hg.nonneg y
    rw [show F y = iteratedDeriv m (TauCeti.heatKernel (t / 2)) (x - y) * g y from rfl,
      abs_mul, abs_of_nonneg hgy]
    by_cases hyR : |x - y| ≤ R
    · have hbd : |iteratedDeriv m (TauCeti.heatKernel (t / 2)) (x - y)| ≤
          A1 * (1 + R) ^ m * TauCeti.heatKernel (t / 2) (x - y) := by
        rw [iteratedDeriv_heatKernel_half m ht_pos (x - y), abs_mul, abs_mul, abs_mul, abs_pow,
          abs_neg, abs_one, one_pow, one_mul, abs_pow,
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
          abs_of_nonneg (TauCeti.heatKernel_pos (half_pos ht_pos) _).le]
        have hsqrt_le : (√t)⁻¹ ≤ invSt :=
          inv_anti₀ (Real.sqrt_pos.mpr ht₀) (Real.sqrt_le_sqrt ht.1)
        have hpow_le : (√t)⁻¹ ^ m ≤ invSt ^ m := pow_le_pow_left₀ (by positivity) hsqrt_le _
        have harg_le : 1 + |(x - y) / √t| ≤ d0 * (1 + R) := by
          rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr ht_pos), div_eq_mul_inv, mul_comm]
          have h1 : (√t)⁻¹ * |x - y| ≤ d0 * R :=
            mul_le_mul (hsqrt_le.trans (le_max_right _ _)) hyR (abs_nonneg _) (by positivity)
          have h2 : (1 : ℝ) ≤ d0 * 1 := by rw [mul_one]; exact le_max_left 1 invSt
          linarith
        have hpoly_le : |(TauCeti.hermiteℝ m).eval ((x - y) / √t)| ≤
            Cp * d0 ^ (TauCeti.hermiteℝ m).natDegree *
              (1 + R) ^ (TauCeti.hermiteℝ m).natDegree := by
          calc |(TauCeti.hermiteℝ m).eval ((x - y) / √t)|
              ≤ Cp * (1 + |(x - y) / √t|) ^ (TauCeti.hermiteℝ m).natDegree := hpoly _
            _ ≤ Cp * (d0 * (1 + R)) ^ (TauCeti.hermiteℝ m).natDegree :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) harg_le _) hCp.le
            _ = Cp * d0 ^ (TauCeti.hermiteℝ m).natDegree *
                  (1 + R) ^ (TauCeti.hermiteℝ m).natDegree := by
                rw [mul_pow, mul_assoc]
        have hdeg_le :
            (1 + R) ^ (TauCeti.hermiteℝ m).natDegree ≤ (1 + R) ^ m := by
          refine pow_le_pow_right₀ (by linarith) ?_
          simpa [TauCeti.degree_hermiteℝ] using
            (Polynomial.natDegree_le_of_degree_le (by simp [TauCeti.degree_hermiteℝ]))
        have hA_le : (√t)⁻¹ ^ m * |(TauCeti.hermiteℝ m).eval ((x - y) / √t)| ≤
            A1 * (1 + R) ^ m := by
          dsimp only [A1]
          calc (√t)⁻¹ ^ m * |(TauCeti.hermiteℝ m).eval ((x - y) / √t)|
              ≤ invSt ^ m * (Cp * d0 ^ (TauCeti.hermiteℝ m).natDegree *
                  (1 + R) ^ (TauCeti.hermiteℝ m).natDegree) :=
                mul_le_mul hpow_le hpoly_le (abs_nonneg _) (by positivity)
            _ ≤ invSt ^ m * (Cp * d0 ^ (TauCeti.hermiteℝ m).natDegree * (1 + R) ^ m) := by
                gcongr
            _ = _ := by ring
        exact mul_le_mul_of_nonneg_right hA_le (TauCeti.heatKernel_pos (half_pos ht_pos) _).le
      have hterm1 : |iteratedDeriv m (TauCeti.heatKernel (t / 2)) (x - y)| * g y ≤
          A1 * (1 + R) ^ m * TauCeti.heatKernel (t / 2) (x - y) * g y :=
        mul_le_mul_of_nonneg_right hbd hgy
      have hterm2 : 0 ≤ A2 * u * g y := mul_nonneg (mul_nonneg hA2.le hu_pos.le) hgy
      dsimp only [G]; linarith
    · push Not at hyR
      have hR2 : R ^ 2 = 4 * t₁ * L := Real.sq_sqrt (by positivity)
      have hexp_tail : Real.exp (-((x - y) ^ 2 / (4 * t₁))) ≤ u := by
        have hsq : R ^ 2 ≤ (x - y) ^ 2 := by nlinarith [abs_nonneg (x - y), sq_abs (x - y)]
        have hle1 : -((x - y) ^ 2 / (4 * t₁)) ≤ -(R ^ 2 / (4 * t₁)) :=
          neg_le_neg (div_le_div_of_nonneg_right hsq (by positivity))
        have hle2 : -(R ^ 2 / (4 * t₁)) = -L := by
          rw [hR2]; field_simp [ht₁_pos.ne']
        have he1 : Real.exp (-L) = (Real.exp 1 + u⁻¹)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]
        have he2 : (Real.exp 1 + u⁻¹)⁻¹ ≤ u := by
          rw [inv_le_iff_one_le_mul₀ (by positivity)]
          have : 1 = u * u⁻¹ := (mul_inv_cancel₀ hu_pos.ne').symm
          linarith [mul_pos hu_pos (Real.exp_pos 1)]
        exact (Real.exp_le_exp.mpr (hle1.trans_eq hle2)).trans (he1 ▸ he2)
      have hbd2 : |iteratedDeriv m (TauCeti.heatKernel (t / 2)) (x - y)| ≤ A2 * u := by
        rw [iteratedDeriv_heatKernel_half m ht_pos (x - y), heatKernel_half_eq ht_pos (x - y),
          abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
          abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le)]
        have hsqrt_le : (√t)⁻¹ ≤ invSt :=
          inv_anti₀ (Real.sqrt_pos.mpr ht₀) (Real.sqrt_le_sqrt ht.1)
        have hpow_le : (√t)⁻¹ ^ m ≤ invSt ^ m := pow_le_pow_left₀ (by positivity) hsqrt_le _
        have harg_le : 1 + |(x - y) / √t| ≤ d0 * (1 + |x - y|) := by
          rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr ht_pos), div_eq_mul_inv, mul_comm]
          have h1 : (√t)⁻¹ * |x - y| ≤ d0 * |x - y| :=
            mul_le_mul_of_nonneg_right (hsqrt_le.trans (le_max_right _ _)) (abs_nonneg _)
          have h2 : (1 : ℝ) ≤ d0 * 1 := by rw [mul_one]; exact le_max_left 1 invSt
          linarith
        have hpoly_le : |(TauCeti.hermiteℝ m).eval ((x - y) / √t)| ≤
            Cp * d0 ^ (TauCeti.hermiteℝ m).natDegree *
              (1 + |x - y|) ^ (TauCeti.hermiteℝ m).natDegree := by
          calc |(TauCeti.hermiteℝ m).eval ((x - y) / √t)|
              ≤ Cp * (1 + |(x - y) / √t|) ^ (TauCeti.hermiteℝ m).natDegree := hpoly _
            _ ≤ Cp * (d0 * (1 + |x - y|)) ^ (TauCeti.hermiteℝ m).natDegree :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) harg_le _) hCp.le
            _ = Cp * d0 ^ (TauCeti.hermiteℝ m).natDegree *
                  (1 + |x - y|) ^ (TauCeti.hermiteℝ m).natDegree := by
                rw [mul_pow, mul_assoc]
        have hc_le : (2 * π * t) ^ (-(1 : ℝ) / 2) ≤ (2 * π * t₀) ^ (-(1 : ℝ) / 2) := by
          rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by positivity),
            Real.rpow_neg (by positivity)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
            (Real.rpow_le_rpow (by positivity) (by nlinarith [Real.pi_pos, ht.1]) (by norm_num))
        have he_split : Real.exp (-(((x - y) / √t) ^ 2 / 2)) ≤
            Real.exp (-(4 * t₁)⁻¹ * (x - y) ^ 2) * Real.exp (-((x - y) ^ 2 / (4 * t₁))) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          rw [div_pow, Real.sq_sqrt ht_pos.le]
          have h4 : (4 * t₁)⁻¹ * (x - y) ^ 2 + (x - y) ^ 2 / (4 * t₁) ≤ (x - y) ^ 2 / t / 2 := by
            rw [div_div, mul_comm t 2, ← div_eq_inv_mul, ← add_div]
            have hsum : ((x - y) ^ 2 + (x - y) ^ 2) / (4 * t₁) =
                (x - y) ^ 2 / (2 * t₁) := by ring
            rw [hsum, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [sq_nonneg (x - y), ht.2]
          linarith
        have he_z := hexp (x - y)
        have he_z' : (1 + |x - y|) ^ (TauCeti.hermiteℝ m).natDegree *
            Real.exp (-(4 * t₁)⁻¹ * (x - y) ^ 2) ≤ Ce := by
          refine he_z.trans ?_
          have h1 : Real.exp (-((4 * t₁)⁻¹ / 2) * (x - y) ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _))
          exact (mul_le_mul_of_nonneg_left h1 hCe.le).trans_eq (mul_one Ce)
        calc (√t)⁻¹ ^ m * |(TauCeti.hermiteℝ m).eval ((x - y) / √t)| *
              ((2 * π * t) ^ (-(1 : ℝ) / 2) * Real.exp (-(((x - y) / √t) ^ 2 / 2)))
            ≤ invSt ^ m * (Cp * d0 ^ (TauCeti.hermiteℝ m).natDegree *
                (1 + |x - y|) ^ (TauCeti.hermiteℝ m).natDegree) *
                ((2 * π * t₀) ^ (-(1 : ℝ) / 2) *
                  (Real.exp (-(4 * t₁)⁻¹ * (x - y) ^ 2) *
                    Real.exp (-((x - y) ^ 2 / (4 * t₁))))) := by
              refine mul_le_mul (mul_le_mul hpow_le hpoly_le (abs_nonneg _) (by positivity))
                (mul_le_mul hc_le he_split (Real.exp_pos _).le (by positivity))
                (by positivity) (by positivity)
          _ = invSt ^ m * (2 * π * t₀) ^ (-(1 : ℝ) / 2) * Cp *
                d0 ^ (TauCeti.hermiteℝ m).natDegree *
                ((1 + |x - y|) ^ (TauCeti.hermiteℝ m).natDegree *
                  Real.exp (-(4 * t₁)⁻¹ * (x - y) ^ 2)) *
                Real.exp (-((x - y) ^ 2 / (4 * t₁))) := by ring
          _ ≤ invSt ^ m * (2 * π * t₀) ^ (-(1 : ℝ) / 2) * Cp *
                d0 ^ (TauCeti.hermiteℝ m).natDegree * Ce * u := by gcongr
          _ = A2 * u := by rfl
      have hterm1 : 0 ≤ A1 * (1 + R) ^ m * TauCeti.heatKernel (t / 2) (x - y) * g y :=
        mul_nonneg (mul_nonneg (by positivity) (TauCeti.heatKernel_pos (half_pos ht_pos) _).le) hgy
      have hterm2 : |iteratedDeriv m (TauCeti.heatKernel (t / 2)) (x - y)| * g y ≤ A2 * u * g y :=
        mul_le_mul_of_nonneg_right hbd2 hgy
      dsimp only [G]; linarith
  have hint_le : |∫ y : ℝ, F y| ≤ ∫ y : ℝ, G y :=
    abs_integral_le_integral_abs.trans (integral_mono hF_int.abs hG_int hpt)
  have hu_eq : (∫ y : ℝ, TauCeti.heatKernel (t / 2) (x - y) * g y) = u := by
    dsimp only [u]
    rw [heatSolution_eq_densityConv g ht_pos x, InformationTheory.densityConv_apply]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [mul_comm, InformationTheory.isotropicGaussianPDF_of_pos ht_pos]
  have hG_val : ∫ y : ℝ, G y = A1 * (1 + R) ^ m * u + A2 * u := by
    dsimp only [G]
    rw [integral_add ((hK_g_int.const_mul (A1 * (1 + R) ^ m)).congr
        (ae_of_all _ fun y ↦ by ring)) (hg.integrable.const_mul (A2 * u))]
    have ha : ∫ y : ℝ, A1 * (1 + R) ^ m * TauCeti.heatKernel (t / 2) (x - y) * g y =
        A1 * (1 + R) ^ m * u := by
      simp_rw [mul_assoc (A1 * (1 + R) ^ m)]
      rw [integral_const_mul, hu_eq]
    have hb : ∫ y : ℝ, A2 * u * g y = A2 * u := by
      rw [integral_const_mul, hg.integral_eq_one, mul_one]
    rw [ha, hb]
  have hR_bound : 1 + R ≤ rad * √L := by
    have : R = √(4 * t₁) * √L := Real.sqrt_mul (by positivity) L
    rw [this]; dsimp only [rad]; nlinarith
  have hm_bound : (1 + R) ^ m ≤ rad ^ m * (√L) ^ m := by
    calc (1 + R) ^ m ≤ (rad * √L) ^ m := pow_le_pow_left₀ (by positivity) hR_bound m
      _ = rad ^ m * (√L) ^ m := mul_pow rad (√L) m
  have h1_bound : (1 : ℝ) ≤ (√L) ^ m := one_le_pow₀ hsqrtL_ge
  rw [hconv]
  calc |∫ y : ℝ, F y| ≤ A1 * (1 + R) ^ m * u + A2 * u := hG_val ▸ hint_le
    _ ≤ A1 * (rad ^ m * (√L) ^ m) * u + A2 * (√L) ^ m * u := by
        have ha : A1 * (1 + R) ^ m * u ≤ A1 * (rad ^ m * (√L) ^ m) * u := by gcongr
        have hb : A2 * u ≤ A2 * (√L) ^ m * u := by
          calc A2 * u = A2 * 1 * u := by ring
            _ ≤ A2 * (√L) ^ m * u := by gcongr
        linarith
    _ = C * u * (√L) ^ m := by dsimp only [C]; ring

/-- Vanishing at zero `u → 0⁺` of `u^p * (√(log(e + 1/u)))^K` for `p > 0` and any `K : ℕ`. -/
theorem tendsto_rpow_mul_sqrt_log_zero {p : ℝ} (hp : 0 < p) (K : ℕ) :
    Tendsto (fun u : ℝ ↦ u ^ p * (√(Real.log (Real.exp 1 + u⁻¹))) ^ K) (𝓝[>] 0) (𝓝 0) := by
  rcases eq_or_lt_of_le (Nat.zero_le K) with hK0 | hK_pos
  · subst hK0
    simp only [pow_zero, mul_one]
    exact (continuousAt_rpow_const (0 : ℝ) p (Or.inr hp.le)).tendsto.mono_left nhdsWithin_le_nhds
      |>.trans_eq (by simp [Real.zero_rpow hp.ne'])
  have hK_real : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  let δ : ℝ := p / K
  have hδ : 0 < δ := by positivity
  refine squeeze_zero' (g := fun u : ℝ ↦
      u ^ p * ((Real.exp 1 + u⁻¹) ^ (δ / 2) * (√δ)⁻¹) ^ K) ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    positivity
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
    have hu_pos : 0 < u := hu.1
    have hlog_ge : 1 ≤ Real.exp 1 + u⁻¹ := by
      linarith [Real.one_le_exp zero_le_one, inv_pos.mpr hu_pos]
    have hlog_le : Real.log (Real.exp 1 + u⁻¹) ≤ (Real.exp 1 + u⁻¹) ^ δ / δ :=
      log_le_rpow_div hδ hlog_ge
    have hsqrt_le : √(Real.log (Real.exp 1 + u⁻¹)) ≤
        (Real.exp 1 + u⁻¹) ^ (δ / 2) * (√δ)⁻¹ := by
      have h1 := Real.sqrt_le_sqrt hlog_le
      rw [Real.sqrt_div (Real.rpow_nonneg (by linarith) _), div_eq_mul_inv] at h1
      have hpow_half : √((Real.exp 1 + u⁻¹) ^ δ) = (Real.exp 1 + u⁻¹) ^ (δ / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]
        congr 1; ring
      rwa [hpow_half] at h1
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le K) (Real.rpow_nonneg hu_pos.le _)
  · have hrw : ∀ᶠ u in 𝓝[>] (0 : ℝ),
        u ^ p * ((Real.exp 1 + u⁻¹) ^ (δ / 2) * (√δ)⁻¹) ^ K =
          (√δ)⁻¹ ^ K * (u * Real.exp 1 + 1) ^ (p / 2) * u ^ (p / 2) := by
      filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      have h1 : ((Real.exp 1 + u⁻¹) ^ (δ / 2)) ^ K =
          (Real.exp 1 + u⁻¹) ^ (p / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; dsimp only [δ]; field_simp [hK_real.ne']
      have h2 : u ^ (p / 2) * (Real.exp 1 + u⁻¹) ^ (p / 2) = (u * Real.exp 1 + 1) ^ (p / 2) := by
        rw [← Real.mul_rpow hu.le (by positivity), mul_add, mul_inv_cancel₀ hu.ne']
      have h3 : u ^ p = u ^ (p / 2) * u ^ (p / 2) := by
        rw [← Real.rpow_add hu]; congr 1; ring
      rw [mul_pow, h1]
      calc u ^ p * ((Real.exp 1 + u⁻¹) ^ (p / 2) * (√δ)⁻¹ ^ K)
          = (√δ)⁻¹ ^ K * (u ^ (p / 2) * (Real.exp 1 + u⁻¹) ^ (p / 2)) * u ^ (p / 2) := by
            rw [h3]; ring
        _ = (√δ)⁻¹ ^ K * (u * Real.exp 1 + 1) ^ (p / 2) * u ^ (p / 2) := by rw [h2]
    refine Tendsto.congr' (EventuallyEq.symm hrw) ?_
    have hlim : Tendsto (fun u : ℝ ↦
        (√δ)⁻¹ ^ K * (u * Real.exp 1 + 1) ^ (p / 2) * u ^ (p / 2)) (𝓝[>] 0)
        (𝓝 ((√δ)⁻¹ ^ K * (0 * Real.exp 1 + 1) ^ (p / 2) * (0 : ℝ) ^ (p / 2))) := by
      have hbase : ContinuousAt (fun u : ℝ ↦
          (√δ)⁻¹ ^ K * (u * Real.exp 1 + 1) ^ (p / 2) * u ^ (p / 2)) 0 := by
        refine (ContinuousAt.mul ?_ ?_).mul ?_
        · exact continuousAt_const
        · exact ((continuousAt_id.mul continuousAt_const).add continuousAt_const).rpow
            continuousAt_const (Or.inl (by norm_num))
        · exact continuousAt_rpow_const 0 (p / 2) (Or.inr (by positivity))
      exact hbase.tendsto.mono_left nhdsWithin_le_nhds
    simpa [Real.zero_rpow (by positivity : p / 2 ≠ 0)] using hlim

/-- For every `k < 1` and `t > 0`, the ratio `uₓ(t, x) / u(t, x)^k` tends to `0` as `|x| → ∞`. -/
theorem tendsto_deriv_div_rpow_heatSolution_cocompact {g : ℝ → ℝ} {M : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M)
    (hg : InformationTheory.IsProbabilityDensity g)
    {k t : ℝ} (hk₁ : k < 1) (ht : 0 < t) :
    Tendsto (fun x : ℝ ↦ deriv (heatSolution g t) x / (heatSolution g t x) ^ k)
      (cocompact ℝ) (𝓝 0) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_iteratedDeriv_heatSolution_le_on_Icc hgc hM hg ht le_rfl 1
  have hu_tend : Tendsto (heatSolution g t) (cocompact ℝ) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_heatSolution_cocompact hg.integrable ht)
      (Eventually.of_forall fun x ↦ pos_heatSolution hgc hg ht x)
  have hcomp := (tendsto_rpow_mul_sqrt_log_zero (p := 1 - k) (sub_pos.mpr hk₁) 1).comp hu_tend
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun x ↦ norm_nonneg _) (fun x ↦ ?_) (by simpa using hcomp.const_mul C)
  have hu_pos : 0 < heatSolution g t x := pos_heatSolution hgc hg ht x
  have h1 := hbd t ⟨le_rfl, le_rfl⟩ x
  rw [iteratedDeriv_one] at h1
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hu_pos k),
    div_le_iff₀ (Real.rpow_pos_of_pos hu_pos k)]
  have hpow : heatSolution g t x =
      (heatSolution g t x) ^ (1 - k) * (heatSolution g t x) ^ k := by
    rw [← Real.rpow_add hu_pos, sub_add_cancel, Real.rpow_one]
  calc |deriv (heatSolution g t) x|
      ≤ C * heatSolution g t x * √(Real.log (Real.exp 1 + (heatSolution g t x)⁻¹)) := by
        simpa using h1
    _ = C * ((heatSolution g t x) ^ (1 - k) * (heatSolution g t x) ^ k) *
          √(Real.log (Real.exp 1 + (heatSolution g t x)⁻¹)) := by
        conv_lhs => lhs; rhs; rw [hpow]
    _ = C * ((heatSolution g t x) ^ (1 - k) *
          √(Real.log (Real.exp 1 + (heatSolution g t x)⁻¹))) * (heatSolution g t x) ^ k := by
        ring

/-- General vanishing at `|x| → ∞` of IBP boundary terms `u^α ∏ᵢ (u⁽ⁱ⁾ / u)^{pᵢ}` for all
`α > 0`. -/
theorem tendsto_rpow_mul_prod_logDeriv_cocompact {g : ℝ → ℝ} {M : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M)
    (hg : InformationTheory.IsProbabilityDensity g)
    {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (s : Finset ℕ) (p : ℕ → ℕ) :
    Tendsto (fun x : ℝ ↦
        (heatSolution g t x) ^ α *
          ∏ i ∈ s, (iteratedDeriv i (heatSolution g t) x / heatSolution g t x) ^ (p i))
      (cocompact ℝ) (𝓝 0) := by
  let K : ℕ := ∑ i ∈ s, i * p i
  have hbound : ∃ C > 0, ∀ x : ℝ,
      ‖(heatSolution g t x) ^ α *
        ∏ i ∈ s, (iteratedDeriv i (heatSolution g t) x / heatSolution g t x) ^ (p i)‖ ≤
        C * ((heatSolution g t x) ^ α *
          (√(Real.log (Real.exp 1 + (heatSolution g t x)⁻¹))) ^ K) := by
    have hcoeff : ∀ i : ℕ, ∃ Cᵢ > 0, ∀ x : ℝ,
        |iteratedDeriv i (heatSolution g t) x / heatSolution g t x| ≤
          Cᵢ * (√(Real.log (Real.exp 1 + (heatSolution g t x)⁻¹))) ^ i := by
      intro i
      obtain ⟨Cᵢ, hCᵢ, hbi⟩ := exists_abs_iteratedDeriv_heatSolution_le_on_Icc hgc hM hg ht le_rfl i
      refine ⟨Cᵢ, hCᵢ, fun x ↦ ?_⟩
      have hu_pos : 0 < heatSolution g t x := pos_heatSolution hgc hg ht x
      rw [abs_div, abs_of_pos hu_pos, div_le_iff₀ hu_pos]
      simpa [mul_assoc, mul_comm, mul_left_comm] using hbi t ⟨le_rfl, le_rfl⟩ x
    choose Cf hCf_pos hCf using hcoeff
    let C : ℝ := ∏ i ∈ s, (Cf i) ^ (p i)
    refine ⟨C, Finset.prod_pos fun i _ ↦ pow_pos (hCf_pos i) _, fun x ↦ ?_⟩
    have hu_pos : 0 < heatSolution g t x := pos_heatSolution hgc hg ht x
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu_pos α), Finset.abs_prod]
    have hprod : ∏ i ∈ s, |iteratedDeriv i (heatSolution g t) x / heatSolution g t x| ^ (p i) ≤
        C * (√(Real.log (Real.exp 1 + (heatSolution g t x)⁻¹))) ^ K := by
      calc ∏ i ∈ s, |iteratedDeriv i (heatSolution g t) x / heatSolution g t x| ^ (p i)
          ≤ ∏ i ∈ s, (Cf i * (√(Real.log (Real.exp 1 + (heatSolution g t x)⁻¹))) ^ i) ^
              (p i) := by
            refine Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (abs_nonneg _) _) fun i _ ↦ ?_
            exact pow_le_pow_left₀ (abs_nonneg _) (hCf i x) _
        _ = ∏ i ∈ s, ((Cf i) ^ (p i) *
              (√(Real.log (Real.exp 1 + (heatSolution g t x)⁻¹))) ^ (i * p i)) := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [mul_pow, ← pow_mul]
        _ = C * (√(Real.log (Real.exp 1 + (heatSolution g t x)⁻¹))) ^ K := by
            rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    calc (heatSolution g t x) ^ α *
          ∏ i ∈ s, |(iteratedDeriv i (heatSolution g t) x / heatSolution g t x) ^ (p i)|
        = (heatSolution g t x) ^ α *
            ∏ i ∈ s, |iteratedDeriv i (heatSolution g t) x / heatSolution g t x| ^ (p i) := by
          simp_rw [abs_pow]
      _ ≤ (heatSolution g t x) ^ α *
            (C * (√(Real.log (Real.exp 1 + (heatSolution g t x)⁻¹))) ^ K) :=
          mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg hu_pos.le _)
      _ = _ := by ring
  obtain ⟨C, -, hC⟩ := hbound
  have hu_tend : Tendsto (heatSolution g t) (cocompact ℝ) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_heatSolution_cocompact hg.integrable ht)
      (Eventually.of_forall fun x ↦ pos_heatSolution hgc hg ht x)
  have hcomp := (tendsto_rpow_mul_sqrt_log_zero hα K).comp hu_tend
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun x ↦ norm_nonneg _) hC (by simpa using hcomp.const_mul C)

end DecayAndLimits

end
end Papers.arxiv_2212_09269
