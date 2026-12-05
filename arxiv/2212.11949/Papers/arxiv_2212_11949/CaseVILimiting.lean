module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khalfa Douak, Pascal Maroni, "On a new
   class of 2-orthogonal polynomials, II_The integral representations", arXiv:2212.11949,
   https://arxiv.org/abs/2212.11949. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_11949.CaseVITricomi

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Subcase VI.1 Limiting Cases (`1 + p + q = 0` and `2 + p + q = 0`)

Formalizes the two limiting cases of Subcase VI.1 in Douak–Maroni (`arXiv:2212.11949`, `main.tex`
ll. 1313–1356) under standard Lean axioms:

1. **`1 + p + q = 0` (`q = -1 - p`, `-1 < p < 0`)**: half-line Dirac impossibility
   (`caseVI1_dirac_Ioi_eq_zero_of_diff_eq`, `caseVI1_dirac_Ioi_ne_dualSeq_zero`), source
   discrepancies
   demonstrating divergence of `₂F₁(1, -p; 1 - p; δ₀^2)` and forcing `λ₀ = 0` on the paper's
   half-line boundary condition (`caseVI1_paper_dirac_1pq_erratum`), and the repaired full-line
   logarithmic-Tricomi representation (`caseVI1LogW0`, `caseVI1LogW1`, `caseVI1Log_eq_dualSeq`,
   `caseVI1Log_isDOrthogonal`, `caseVI1Log_rat_witness`).
2. **`2 + p + q = 0` (`p = q = -1`)**: repaired bilateral exponential representation on `ℝ`
   (`caseVI1ExpW0`, `caseVI1ExpW1`, `caseVI1Exp_eq_dualSeq`, `caseVI1Exp_isDOrthogonal`,
   `caseVI1Exp_rat_witness`), together with source discrepancies for the mis-signed ODE and
   normalization
   constant `c = -1 / (2 * r)` (`caseVI1Exp_paper_erratum`).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_11949

open Filter MeasureTheory Polynomial Real Set
open scoped Topology

/-! ### 1. Limiting Case `1 + p + q = 0`: Dirac Impossibility, Errata, and Full-Line Weight -/

section LimitingLogCase

private lemma gamma_one_sub_neg {x : ℝ} (hx : x ≠ 0) : Gamma (1 - x) = -x * Gamma (-x) := by
  simpa [show -x + 1 = 1 - x by ring] using Gamma_add_one (neg_ne_zero.mpr hx)

private lemma tendsto_mul_two_r_nhdsGT_lim {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x : ℝ ↦ 2 * r * x) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr
    ⟨?_, Eventually.mono self_mem_nhdsWithin fun _ (hx : 0 < _) ↦ mul_pos (mul_pos two_pos hr) hx⟩
  simpa using ((by fun_prop : Continuous (fun x : ℝ ↦ 2 * r * x)).tendsto 0).mono_left
    nhdsWithin_le_nhds

private lemma tendsto_const_mul_zero_lim {α : Type*} {l : Filter α} {f g : α → ℝ} (c : ℝ)
    (hf : Tendsto f l (𝓝 0)) (heq : ∀ᶠ x in l, c * f x = g x) : Tendsto g l (𝓝 0) := by
  simpa only [mul_zero] using (hf.const_mul c).congr' heq

/-- Half-line polynomial-moment integrability for `k * caseVI1Kernel r s p (-1 - p) x` on `(0, ∞)`
when `0 < r`, `-r < s`, and `-1 < p`. -/
theorem integrableOn_pow_mul_const_mul_caseVI1Kernel_Ioi {r s p : ℝ} (hr : 0 < r)
    (hs : -r < s) (hp : -1 < p) (k : ℝ) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * (k * caseVI1Kernel r s p (-1 - p) x)) (Ioi 0) :=
  IntegrableOn.congr_fun
    ((integrableOn_rpow_mul_exp_mul_scriptU_Ioi (c := r) (s := -s) (p := p) (q := -1 - p)
      hr (by linarith) hp (α := (n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (by linarith [Nat.cast_nonneg (α := ℝ) n])).const_mul k)
    (fun _ _ ↦ by rw [rpow_natCast, caseVI1Kernel_def]; ring) measurableSet_Ioi

/-- Half-line Dirac impossibility under standard Lean axioms in Subcase VI.1 (`1 + p + q = 0`):
for `0 < r`, `-r < s`, `r ^ 2 - s ^ 2 = 1`, and `-1 < p`, any
`u₀ = ∫_(0, ∞) (·) k caseVI1Kernel dx + λ₀ δ₀` solving `((φ u₀)'' + (ϑ u₀)' + χ u₀ = 0)`
vanishes (`lam₀ = 0 ∧ k = 0`). -/
theorem caseVI1_dirac_Ioi_eq_zero_of_diff_eq {r s p : ℝ} (hr : 0 < r) (hs1 : -r < s)
    (hunit : r ^ 2 - s ^ 2 = 1) (hp1 : -1 < p) (k lam₀ : ℝ)
    (hdiff :
      let δ₀ := deltaSeq r s 0; let δ₁ := deltaSeq r s 1
      let β₀ := δ₁ * p + δ₀ * (-1 - p); let α₁ := -(δ₁ ^ 2 * p + δ₀ ^ 2 * (-1 - p))
      let γ := -2 * r * δ₁ ^ 2 * p
      let u₀ := diracIntegralFunctional (Ioi 0) (fun x ↦ k * caseVI1Kernel r s p (-1 - p) x)
        (integrableOn_pow_mul_const_mul_caseVI1Kernel_Ioi hr hs1 hp1 k) lam₀
      distributionalDeriv (distributionalDeriv (leftMulFunctional (phiPoly r s β₀ α₁ γ) u₀)) +
        distributionalDeriv (leftMulFunctional (varthetaPoly s β₀ α₁) u₀) +
        leftMulFunctional (chiPoly β₀) u₀ = 0) : lam₀ = 0 ∧ k = 0 := by
  have hpar := caseVI1_params hunit p (-1 - p)
  dsimp only at hpar
  rcases hpar with ⟨_, _, hφ, hϑ, hχ, _⟩
  let δ₀ := deltaSeq r s 0
  let δ₁ := deltaSeq r s 1
  let β₀ := δ₁ * p + δ₀ * (-1 - p)
  let K := caseVI1Kernel r s p (-1 - p)
  let K' := caseVI1KernelDeriv r s p (-1 - p)
  have hvartheta : C (2 * s) * X + C (p + (-1 - p)) = C (2 * s) * X + C (-1) := by
    rw [show p + (-1 - p) = -1 by ring]
  have heval (f : ℝ[X]) :
      k * ((-1 / Gamma (1 + p)) * f.eval 0) + lam₀ * (f.derivative.eval 0 + β₀ * f.eval 0) = 0 := by
    have hf_eq := DFunLike.congr_fun hdiff f
    rw [LinearMap.zero_apply, system1_diff_eq_eval, diracIntegralFunctional_apply,
      hφ, hϑ, hvartheta, hχ] at hf_eq
    have hderiv_H : ∀ x ∈ Ioi (0 : ℝ),
        HasDerivAt (fun t : ℝ ↦ t * K t * f.derivative.eval t -
            (t * K' t + 2 * s * t * K t) * f.eval t)
          ((FPoly X (C (2 * s) * X + C (-1)) (-X + C β₀) f).eval x * K x) x := fun x hx ↦ by
      have hk := hasDerivAt_caseVI1Kernel (s := s) (q := -1 - p) hr hx hp1
      have hk' := hasDerivAt_caseVI1KernelDeriv (s := s) (q := -1 - p) hr hx hp1
      have ht1 := ((hasDerivAt_id' x).mul hk).mul (f.derivative.hasDerivAt x)
      have ht2 := ((((hasDerivAt_id' x).mul hk').add
        (((hasDerivAt_id' x).const_mul (2 * s)).mul hk))).mul (f.hasDerivAt x)
      convert ht1.sub ht2 using 1
      simp only [FPoly_eval, Pi.mul_apply, Pi.add_apply, eval_X, eval_C, eval_add, eval_mul,
        eval_neg, mul_one]
      have hode := caseVI1Kernel_ode (q := -1 - p) hr hunit hx hp1
      dsimp only [K, K', β₀]
      linear_combination f.eval x * hode
    have h0_K : Tendsto (fun t : ℝ ↦ t * K t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_mul_caseVI1Kernel_nhdsGT hr hp1 (by linarith)
    have h0_J : Tendsto (fun t : ℝ ↦ t * K' t + 2 * s * t * K t) (𝓝[>] 0)
        (𝓝 (-1 / Gamma (1 + p))) := by
      have hJ := tendsto_caseVI1Kernel_J_nhdsGT (s := s) (q := -1 - p) hr hp1 (by linarith)
      rw [show -Gamma (-p - (-1 - p)) / Gamma (-(-1 - p)) = -1 / Gamma (1 + p) by
        rw [show -p - (-1 - p) = 1 by ring, Gamma_one, show -(-1 - p) = 1 + p by ring]] at hJ
      exact hJ.congr fun t ↦ by dsimp only [K, K']; ring
    have h0R : Tendsto (fun t : ℝ ↦ t * K t * f.derivative.eval t -
          (t * K' t + 2 * s * t * K t) * f.eval t)
        (𝓝[>] 0) (𝓝 (0 * f.derivative.eval 0 - (-1 / Gamma (1 + p)) * f.eval 0)) :=
      (h0_K.mul ((continuousAt_poly_eval f.derivative 0).tendsto.mono_left
        nhdsWithin_le_nhds)).sub
        (h0_J.mul ((continuousAt_poly_eval f 0).tendsto.mono_left nhdsWithin_le_nhds))
    have htop_K : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * K x) atTop (𝓝 0) := fun n ↦ by
      simpa only [K, caseVI1Kernel_def, mul_assoc] using
        tendsto_pow_mul_exp_mul_scriptU_atTop hr (s := -s) (by linarith) hp1 (-1 - p) n
    have htop_K' : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * (x * K' x)) atTop (𝓝 0) := fun n ↦ by
      simpa only [one_mul, K'] using
        tendsto_pow_mul_caseVI1KernelDeriv_atTop (q := -1 - p) hr hs1 hp1 1 n
    have htopH : Tendsto (fun t : ℝ ↦ t * K t * f.derivative.eval t -
          (t * K' t + 2 * s * t * K t) * f.eval t) atTop (𝓝 0) := by
      simpa only [sub_zero] using
        ((tendsto_eval_mul_zero_of_pow htop_K (X * f.derivative - C (2 * s) * X * f)).sub
          (tendsto_eval_mul_zero_of_pow htop_K' f)).congr fun _ ↦ by
          simp only [eval_sub, eval_mul, eval_X, eval_C]; ring
    have hint_F := integrableOn_eval_mul (integrableOn_pow_mul_const_mul_caseVI1Kernel_Ioi
      hr hs1 hp1 1) (FPoly X (C (2 * s) * X + C (-1)) (-X + C β₀) f)
    have hint_F' : IntegrableOn
        (fun x ↦ (FPoly X (C (2 * s) * X + C (-1)) (-X + C β₀) f).eval x * K x) (Ioi 0) :=
      hint_F.congr_fun (fun _ _ ↦ by dsimp only [K]; rw [one_mul]) measurableSet_Ioi
    have hI := integral_Ioi_of_hasDerivAt_nhdsGT_zero hderiv_H hint_F' h0R htopH
    have hpull : (∫ x in Ioi (0 : ℝ), (FPoly X (C (2 * s) * X + C (-1)) (-X + C β₀) f).eval x *
        (k * K x)) =
        k * ∫ x in Ioi (0 : ℝ), (FPoly X (C (2 * s) * X + C (-1)) (-X + C β₀) f).eval x * K x := by
      simp_rw [mul_left_comm _ k]; exact integral_const_mul k _
    rw [hpull, hI] at hf_eq
    simp only [FPoly_eval, eval_X, eval_C, eval_add, eval_mul, eval_neg] at hf_eq
    linarith
  have hlam₀ : lam₀ = 0 := by
    have hX := heval X
    simp only [eval_X, derivative_X, eval_one, mul_zero, add_zero] at hX
    linarith
  refine ⟨hlam₀, ?_⟩
  have h1 := heval 1
  rw [hlam₀] at h1
  simp only [eval_one, derivative_one, eval_zero, mul_one, zero_mul, add_zero] at h1
  exact (mul_eq_zero.mp h1).resolve_right (div_ne_zero (by norm_num)
    (Gamma_pos_of_pos (by linarith : 0 < 1 + p)).ne')

/-- No half-line `k * caseVI1Kernel + λ₀ δ₀` functional equals `dualSeq r s β₀ α₁ γ 0` when
`1 + p + q = 0` (`q = -1 - p`), `0 < r`, `-r < s < r`, `r ^ 2 - s ^ 2 = 1`, `-1 < p < 0`. -/
theorem caseVI1_dirac_Ioi_ne_dualSeq_zero {r s p : ℝ} (hr : 0 < r) (hs1 : -r < s) (hs2 : s < r)
    (hunit : r ^ 2 - s ^ 2 = 1) (hp1 : -1 < p) (hp0 : p < 0) (k lam₀ : ℝ) :
    let δ₀ := deltaSeq r s 0; let δ₁ := deltaSeq r s 1
    let β₀ := δ₁ * p + δ₀ * (-1 - p); let α₁ := -(δ₁ ^ 2 * p + δ₀ ^ 2 * (-1 - p))
    let γ := -2 * r * δ₁ ^ 2 * p
    diracIntegralFunctional (Ioi 0) (fun x ↦ k * caseVI1Kernel r s p (-1 - p) x)
      (integrableOn_pow_mul_const_mul_caseVI1Kernel_Ioi hr hs1 hp1 k) lam₀ ≠
      dualSeq r s β₀ α₁ γ 0 := fun heq ↦ by
  set δ₀ := deltaSeq r s 0
  set δ₁ := deltaSeq r s 1
  set β₀ := δ₁ * p + δ₀ * (-1 - p)
  set α₁ := -(δ₁ ^ 2 * p + δ₀ ^ 2 * (-1 - p))
  set γ := -2 * r * δ₁ ^ 2 * p
  have hγ : γ ≠ 0 := by
    have hγ2 : gammaCoeff r s α₁ γ 1 ≠ 0 :=
      gammaCoeff_caseVI1_ne_zero (p := p) (q := -1 - p) hr hs1 hs2 hp0 (by linarith) 1 le_rfl
    rw [gammaCoeff_one] at hγ2
    exact right_ne_zero_of_mul hγ2
  have hδ₀ : δ₀ ≠ 0 := by dsimp [δ₀]; rw [deltaSeq_zero]; linarith
  have hsys := (system1_dualSeq r s β₀ α₁ γ hγ hδ₀).1
  rw [← heq] at hsys
  obtain ⟨rfl, rfl⟩ := caseVI1_dirac_Ioi_eq_zero_of_diff_eq hr hs1 hunit hp1 k lam₀ hsys
  have h1 := DFunLike.congr_fun heq 1
  have hd1 : dualSeq r s β₀ α₁ γ 0 1 = 1 := by
    simpa [polySeq_zero] using (isDualSeq_dualSeq r s β₀ α₁ γ).apply_self 0
  rw [diracIntegralFunctional_apply, hd1] at h1
  simp at h1

/-- **Source erratum** on Subcase VI.1 at `1 + p + q = 0` (`main.tex` ll. 1317–1332):
(1) for `0 < r`, `0 < s < r`, `r ^ 2 - s ^ 2 = 1`, `-1 < p < 0`, the series
`₂F₁(1, -p; 1 - p; δ₀ ^ 2)` in l. 1330 fails to converge (`1 < δ₀ ^ 2`);
(2) for `0 < r`, `-r < s < r`, `-1 < p < 0`, the boundary condition in l. 1325 evaluated at
`f = X` forces `λ₀ = 0`, contradicting l. 1331 (`λ₀ = -k / (β₀ Γ(-p))`) whenever `k ≠ 0` and
`β₀ ≠ 0`. Exhibited concretely at `r = 5 / 4`, `s = 3 / 4`, `p = -1 / 2`, `k = 1`. -/
theorem caseVI1_paper_dirac_1pq_erratum :
    (∀ {r s p : ℝ}, 0 < r → 0 < s → s < r → r ^ 2 - s ^ 2 = 1 → -1 < p → p < 0 →
      1 < deltaSeq r s 0 ^ 2 ∧
        ¬ Summable (fun n : ℕ ↦
          ordinaryHypergeometricCoefficient 1 (-p) (1 - p) n * (deltaSeq r s 0 ^ 2) ^ n)) ∧
    (∀ {r s p k lam₀ β₀ : ℝ}, 0 < r → -r < s → s < r → -1 < p → p < 0 →
      let w₀_pap : ℝ → ℝ :=
        fun x ↦ k * exp (deltaSeq r s 1 * x) * realKummerU (-p) 1 (2 * r * x)
      let B_X : ℝ → ℝ := fun x ↦ x * w₀_pap x * (derivative (X : ℝ[X])).eval x -
        x * (deriv w₀_pap x - 2 * s * w₀_pap x) * (X : ℝ[X]).eval x
      Tendsto B_X (𝓝[>] 0) (𝓝 0) ∧ Tendsto B_X atTop (𝓝 0) ∧
        (∀ Ltop L0 : ℝ, Tendsto B_X atTop (𝓝 Ltop) → Tendsto B_X (𝓝[>] 0) (𝓝 L0) →
          Ltop - L0 + lam₀ * ((derivative (X : ℝ[X])).eval 0 - β₀ * (X : ℝ[X]).eval 0) = 0 →
          lam₀ = 0) ∧
        (k ≠ 0 → β₀ ≠ 0 → -k / (β₀ * Gamma (-p)) ≠ 0)) ∧
    (let r : ℝ := 5 / 4; let s : ℝ := 3 / 4; let p : ℝ := -1 / 2
      let β₀ := deltaSeq r s 1 * p + deltaSeq r s 0 * (-1 - p)
      0 < r ∧ 0 < s ∧ s < r ∧ r ^ 2 - s ^ 2 = 1 ∧ deltaSeq r s 0 ^ 2 = 4 ∧
        β₀ = -3 / 4 ∧
        ¬ Summable (fun n : ℕ ↦
          ordinaryHypergeometricCoefficient 1 (-p) (1 - p) n * (deltaSeq r s 0 ^ 2) ^ n) ∧
        -1 / (β₀ * Gamma (-p)) ≠ 0) := by
  have hdiv : ∀ {r s p : ℝ}, 0 < r → 0 < s → s < r → r ^ 2 - s ^ 2 = 1 → -1 < p → p < 0 →
      1 < deltaSeq r s 0 ^ 2 ∧
        ¬ Summable (fun n : ℕ ↦
          ordinaryHypergeometricCoefficient 1 (-p) (1 - p) n * (deltaSeq r s 0 ^ 2) ^ n) := by
    intro r s p hr hs hs_lt hunit hp1 hp0
    have hsq := (caseVI1_delta_sign_erratum.2.2.2 r s hr (by linarith) hs_lt hunit).2 hs
    refine ⟨hsq, ?_⟩
    have hrad : (ordinaryHypergeometricSeries ℝ (1 : ℝ) (-p) (1 - p)).radius = 1 :=
      ordinaryHypergeometricSeries_radius_eq_one ℝ 1 (-p) (1 - p) fun kn ↦
        ⟨by linarith [Nat.cast_nonneg (α := ℝ) kn], by linarith [Nat.cast_nonneg (α := ℝ) kn],
          by linarith [Nat.cast_nonneg (α := ℝ) kn]⟩
    have hlt_nnnorm : (ordinaryHypergeometricSeries ℝ (1 : ℝ) (-p) (1 - p)).radius <
        ‖deltaSeq r s 0 ^ 2‖₊ := by
      rw [hrad, Real.nnNorm_of_nonneg (sq_nonneg _)]
      exact_mod_cast hsq
    have hnot := FormalMultilinearSeries.not_summable_norm_of_radius_lt_nnNorm _ hlt_nnnorm
    intro hsum
    apply hnot
    refine hsum.norm.congr fun n ↦ ?_
    rw [ordinaryHypergeometricSeries, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow]
  have hbd : ∀ {r s p k lam₀ β₀ : ℝ}, 0 < r → -r < s → s < r → -1 < p → p < 0 →
      let w₀_pap : ℝ → ℝ :=
        fun x ↦ k * exp (deltaSeq r s 1 * x) * realKummerU (-p) 1 (2 * r * x)
      let B_X : ℝ → ℝ := fun x ↦ x * w₀_pap x * (derivative (X : ℝ[X])).eval x -
        x * (deriv w₀_pap x - 2 * s * w₀_pap x) * (X : ℝ[X]).eval x
      Tendsto B_X (𝓝[>] 0) (𝓝 0) ∧ Tendsto B_X atTop (𝓝 0) ∧
        (∀ Ltop L0 : ℝ, Tendsto B_X atTop (𝓝 Ltop) → Tendsto B_X (𝓝[>] 0) (𝓝 L0) →
          Ltop - L0 + lam₀ * ((derivative (X : ℝ[X])).eval 0 - β₀ * (X : ℝ[X]).eval 0) = 0 →
          lam₀ = 0) ∧
        (k ≠ 0 → β₀ ≠ 0 → -k / (β₀ * Gamma (-p)) ≠ 0) := by
    intro r s p k lam₀ β₀ hr hs1 hs2 hp1 hp0 w₀_pap B_X
    have hδ₁ : deltaSeq r s 1 < 0 := by rw [deltaSeq_one]; linarith
    have hd_val : ∀ x : ℝ, 0 < x → deriv w₀_pap x =
        k * exp (deltaSeq r s 1 * x) * (deltaSeq r s 1 * realKummerU (-p) 1 (2 * r * x) +
          2 * r * p * realKummerU (1 - p) 2 (2 * r * x)) := fun x hx ↦ by
      have he : HasDerivAt (fun t : ℝ ↦ k * exp (deltaSeq r s 1 * t))
          (k * (deltaSeq r s 1 * exp (deltaSeq r s 1 * x))) x :=
        (((hasDerivAt_id' x).const_mul (deltaSeq r s 1)).exp.const_mul k).congr_deriv (by ring)
      have hu : HasDerivAt (fun t : ℝ ↦ realKummerU (-p) 1 (2 * r * t))
          (-(-p) * realKummerU (-p + 1) (1 + 1) (2 * r * x) * (2 * r)) x :=
        ((hasDerivAt_realKummerU (by linarith : 0 < -p) 1
          (mul_pos (mul_pos two_pos hr) hx)).comp x
          ((hasDerivAt_id' x).const_mul (2 * r))).congr_deriv (by ring)
      refine ((he.mul hu).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).deriv.trans ?_
      rw [show -p + 1 = 1 - p by ring, show (1 + 1 : ℝ) = 2 by norm_num]; ring
    have hxU : Tendsto (fun x : ℝ ↦ x * realKummerU (-p) 1 (2 * r * x)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_mul_zero_lim (2 * r)⁻¹
        ((tendsto_mul_realKummerU_one_nhdsGT (by linarith : 0 < -p)).comp
          (tendsto_mul_two_r_nhdsGT_lim hr))
        (Eventually.mono self_mem_nhdsWithin fun x _ ↦ by
          dsimp only [Function.comp_apply]; field_simp [hr.ne'])
    have hexp0 : Tendsto (fun x : ℝ ↦ exp (deltaSeq r s 1 * x)) (𝓝[>] 0) (𝓝 1) := by
      simpa using ((by fun_prop : Continuous (fun x : ℝ ↦ exp (deltaSeq r s 1 * x))).tendsto
        0).mono_left nhdsWithin_le_nhds
    have hxW0 : Tendsto (fun x : ℝ ↦ x * w₀_pap x) (𝓝[>] 0) (𝓝 0) := by
      have h := (hexp0.const_mul k).mul hxU
      rw [mul_zero] at h
      exact h.congr fun x ↦ by dsimp only [w₀_pap]; ring
    have h2rU : Tendsto (fun x : ℝ ↦ 2 * r * x * realKummerU (1 - p) 2 (2 * r * x))
        (𝓝[>] 0) (𝓝 (1 / Gamma (1 - p))) := by
      have h := (tendsto_rpow_mul_realKummerU_nhdsGT (a := 1 - p) (c := 2)
        (by linarith) one_lt_two).comp (tendsto_mul_two_r_nhdsGT_lim hr)
      rw [show (2 : ℝ) - 1 = 1 by ring, Gamma_one] at h
      exact h.congr fun x ↦ by dsimp only [Function.comp_apply]; rw [rpow_one]
    have hxdW0 : Tendsto (fun x : ℝ ↦ x * deriv w₀_pap x) (𝓝[>] 0)
        (𝓝 (-k / Gamma (-p))) := by
      have h1 := ((hexp0.const_mul (k * deltaSeq r s 1)).mul hxU)
      have h2 := (hexp0.const_mul (k * p)).mul h2rU
      have h12 := h1.add h2
      have hlim : k * deltaSeq r s 1 * 1 * 0 + k * p * 1 * (1 / Gamma (1 - p)) =
          -k / Gamma (-p) := by
        rw [gamma_one_sub_neg hp0.ne]
        field_simp [hp0.ne, (Gamma_pos_of_pos (neg_pos.mpr hp0)).ne']
        ring
      rw [hlim] at h12
      exact h12.congr' (Eventually.mono self_mem_nhdsWithin fun x (hx : 0 < x) ↦ by
        dsimp only; rw [hd_val x hx]; ring)
    have h0 : Tendsto B_X (𝓝[>] 0) (𝓝 0) := by
      have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) :=
        continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h := hxW0.sub (hid.mul (hxdW0.sub (hxW0.const_mul (2 * s))))
      simp only [mul_zero, sub_zero, zero_mul] at h
      exact h.congr fun x ↦ by
        simp only [B_X, derivative_X, eval_one, mul_one, eval_X]; ring
    have htop : Tendsto B_X atTop (𝓝 0) := by
      have hpow0 : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * w₀_pap x) atTop (𝓝 0) := fun n ↦ by
        simpa only [neg_neg, mul_zero] using
          ((tendsto_pow_mul_exp_neg_mul_realKummerU_atTop (δ := -deltaSeq r s 1)
            (neg_pos.mpr hδ₁) (by positivity : 0 < 2 * r) (by linarith : 0 < -p) 1 n).const_mul
            k).congr fun x ↦ by dsimp only [w₀_pap]; ring
      have hpow1 : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * deriv w₀_pap x) atTop (𝓝 0) := fun n ↦ by
        have ht1 := tendsto_pow_mul_exp_neg_mul_realKummerU_atTop (δ := -deltaSeq r s 1)
          (neg_pos.mpr hδ₁) (by positivity : 0 < 2 * r) (by linarith : 0 < -p) 1 n
        have ht2 := tendsto_pow_mul_exp_neg_mul_realKummerU_atTop (δ := -deltaSeq r s 1)
          (neg_pos.mpr hδ₁) (by positivity : 0 < 2 * r) (by linarith : 0 < 1 - p) 2 n
        have hcomb := ((ht1.const_mul (k * deltaSeq r s 1)).add
          (ht2.const_mul (2 * r * k * p)))
        rw [mul_zero, mul_zero, add_zero] at hcomb
        exact hcomb.congr' (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun x (hx : 0 < x) ↦ by
          dsimp only; rw [hd_val x hx, neg_neg]; ring)
      have h := ((hpow0 1).sub (hpow1 2)).add ((hpow0 2).const_mul (2 * s))
      rw [sub_zero, mul_zero, add_zero] at h
      exact h.congr fun x ↦ by
        simp only [B_X, derivative_X, eval_one, mul_one, eval_X, pow_one, pow_two]; ring
    refine ⟨h0, htop, fun Ltop L0 hLt hL0 heq ↦ ?_, fun hk hβ ↦ ?_⟩
    · rw [tendsto_nhds_unique hLt htop, tendsto_nhds_unique hL0 h0] at heq
      simp only [derivative_X, eval_one, eval_X, mul_zero, sub_zero, mul_one] at heq
      linarith
    · exact div_ne_zero (neg_ne_zero.mpr hk)
        (mul_ne_zero hβ (Gamma_pos_of_pos (neg_pos.mpr hp0)).ne')
  refine ⟨hdiv, hbd, ?_⟩
  have h1 : (5 / 4 : ℝ) ^ 2 - (3 / 4 : ℝ) ^ 2 = 1 := by norm_num
  have h2 : deltaSeq (5 / 4 : ℝ) (3 / 4) 0 ^ 2 = 4 := by simp [deltaSeq_zero]; norm_num
  have hβ : deltaSeq (5 / 4 : ℝ) (3 / 4) 1 * (-1 / 2) +
      deltaSeq (5 / 4 : ℝ) (3 / 4) 0 * (-1 - (-1 / 2)) = -3 / 4 := by
    simp [deltaSeq_one, deltaSeq_zero]; norm_num
  exact ⟨by norm_num, by norm_num, by norm_num, h1, h2, hβ,
    (hdiv (by norm_num) (by norm_num) (by norm_num) h1 (by norm_num) (by norm_num)).2,
    by rw [hβ]; exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num)
      (Gamma_pos_of_pos (by norm_num : (0 : ℝ) < -(-1 / 2))).ne')⟩

/-- Repaired full-line primary weight `w₀(x)` on `ℝ` for `1 + p + q = 0` (`q = -1 - p`). -/
def caseVI1LogW0 (r s p x : ℝ) : ℝ := caseVI1W0 r s p (-1 - p) x

/-- Definitional unfolding of `caseVI1LogW0`. -/
theorem caseVI1LogW0_def (r s p x : ℝ) :
    caseVI1LogW0 r s p x = caseVI1W0 r s p (-1 - p) x := by rfl

/-- Pointwise evaluation of `caseVI1LogW0`. -/
@[simp]
theorem caseVI1LogW0_apply (r s p x : ℝ) :
    caseVI1LogW0 r s p x = caseVI1W0 r s p (-1 - p) x := by rfl

/-- Repaired full-line companion weight `w₁(x)` on `ℝ` for `1 + p + q = 0` (`q = -1 - p`). -/
def caseVI1LogW1 (r s p x : ℝ) : ℝ := caseVI1W1 r s p (-1 - p) x

/-- Definitional unfolding of `caseVI1LogW1`. -/
theorem caseVI1LogW1_def (r s p x : ℝ) :
    caseVI1LogW1 r s p x = caseVI1W1 r s p (-1 - p) x := by rfl

/-- Pointwise evaluation of `caseVI1LogW1`. -/
@[simp]
theorem caseVI1LogW1_apply (r s p x : ℝ) :
    caseVI1LogW1 r s p x = caseVI1W1 r s p (-1 - p) x := by rfl

/-- Finite matching origin limits `-k₁ / Γ(1 + p)` of the Sturm–Liouville boundary term
`x * w₀'(x) + 2 * s * x * w₀(x)` at `0±` for `caseVI1LogW0 r s p`. -/
theorem tendsto_caseVI1LogW0_J_zero {r s p : ℝ} (hr : 0 < r) (hp1 : -1 < p) (hp0 : p < 0) :
    Tendsto (fun x : ℝ ↦ x * deriv (caseVI1LogW0 r s p) x + 2 * s * x * caseVI1LogW0 r s p x)
      (𝓝[>] 0) (𝓝 (-caseVI1K1 r s p (-1 - p) / Gamma (1 + p))) ∧
    Tendsto (fun x : ℝ ↦ x * deriv (caseVI1LogW0 r s p) x + 2 * s * x * caseVI1LogW0 r s p x)
      (𝓝[<] 0) (𝓝 (-caseVI1K1 r s p (-1 - p) / Gamma (1 + p))) := by
  have hJ := tendsto_caseVI1W0_J_zero (r := r) (s := s) (q := -1 - p) hr hp1 hp0
    (by linarith) (by linarith) (by linarith)
  have hcongr : ∀ x : ℝ, x * deriv (caseVI1W0 r s p (-1 - p)) x +
      (1 + 2 * s * x + p + (-1 - p)) * caseVI1W0 r s p (-1 - p) x =
      x * deriv (caseVI1LogW0 r s p) x + 2 * s * x * caseVI1LogW0 r s p x := fun x ↦ by
    rw [funext (caseVI1LogW0_def r s p), show 1 + 2 * s * x + p + (-1 - p) = 2 * s * x by ring]
  rw [show -(caseVI1K1 r s p (-1 - p) / Gamma (-(-1 - p))) * Gamma (-p - (-1 - p)) =
      -caseVI1K1 r s p (-1 - p) / Gamma (1 + p) by
    rw [show -p - (-1 - p) = 1 by ring, Gamma_one, show -(-1 - p) = 1 + p by ring]; ring] at hJ
  exact ⟨hJ.1.congr hcongr, hJ.2.congr hcongr⟩

/-- Polynomial-moment integrability of `caseVI1LogW0 r s p` on `ℝ`. -/
theorem integrable_pow_mul_caseVI1LogW0 {r s p : ℝ} (hr : 0 < r) (hs1 : -r < s) (hs2 : s < r)
    (hp1 : -1 < p) (hp0 : p < 0) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * caseVI1LogW0 r s p x) :=
  integrable_pow_mul_caseVI1W0 hr hs1 hs2 hp1 hp0 (by linarith) (by linarith) n

/-- Polynomial-moment integrability of `caseVI1LogW1 r s p` on `ℝ`. -/
theorem integrable_pow_mul_caseVI1LogW1 {r s p : ℝ} (hr : 0 < r) (hs1 : -r < s) (hs2 : s < r)
    (hp1 : -1 < p) (hp0 : p < 0) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * caseVI1LogW1 r s p x) :=
  integrable_pow_mul_caseVI1W1 hr hs1 hs2 hp1 hp0 (by linarith) (by linarith) n

/-- Unit total integral `∫ x : ℝ, caseVI1LogW0 r s p x = 1`. -/
theorem integral_caseVI1LogW0 {r s p : ℝ} (hr : 0 < r) (hs1 : -r < s) (hs2 : s < r)
    (hp1 : -1 < p) (hp0 : p < 0) : ∫ x : ℝ, caseVI1LogW0 r s p x = 1 :=
  integral_caseVI1W0 hr hs1 hs2 hp1 hp0 (by linarith) (by linarith)

/-- Dual-sequence match for `(caseVI1LogW0 r s p, caseVI1LogW1 r s p)` under standard Lean
axioms. -/
theorem caseVI1Log_eq_dualSeq {r s p : ℝ} (hr : 0 < r) (hs1 : -r < s) (hs2 : s < r)
    (hunit : r ^ 2 - s ^ 2 = 1) (hp1 : -1 < p) (hp0 : p < 0) :
    let δ₀ := deltaSeq r s 0; let δ₁ := deltaSeq r s 1
    let β₀ := δ₁ * p + δ₀ * (-1 - p); let α₁ := -(δ₁ ^ 2 * p + δ₀ ^ 2 * (-1 - p))
    let γ := -2 * r * δ₁ ^ 2 * p
    weightFunctional univ (caseVI1LogW0 r s p) (fun n ↦
      (integrable_pow_mul_caseVI1LogW0 hr hs1 hs2 hp1 hp0 n).integrableOn) =
      dualSeq r s β₀ α₁ γ 0 ∧
    weightFunctional univ (caseVI1LogW1 r s p) (fun n ↦
      (integrable_pow_mul_caseVI1LogW1 hr hs1 hs2 hp1 hp0 n).integrableOn) =
      dualSeq r s β₀ α₁ γ 1 := by
  simpa only [show caseVI1LogW0 r s p = caseVI1W0 r s p (-1 - p) from
      funext (caseVI1LogW0_def r s p),
    show caseVI1LogW1 r s p = caseVI1W1 r s p (-1 - p) from funext (caseVI1LogW1_def r s p)] using
    caseVI1_eq_dualSeq_of_le hr hs1 hs2 hunit hp1 hp0 (q := -1 - p) (by linarith) (by linarith)
      (by linarith)

/-- `2`-orthogonality for `(caseVI1LogW0 r s p, caseVI1LogW1 r s p)` under standard Lean
axioms. -/
theorem caseVI1Log_isDOrthogonal {r s p : ℝ} (hr : 0 < r) (hs1 : -r < s) (hs2 : s < r)
    (hunit : r ^ 2 - s ^ 2 = 1) (hp1 : -1 < p) (hp0 : p < 0) :
    let δ₀ := deltaSeq r s 0; let δ₁ := deltaSeq r s 1
    let β₀ := δ₁ * p + δ₀ * (-1 - p); let α₁ := -(δ₁ ^ 2 * p + δ₀ ^ 2 * (-1 - p))
    let γ := -2 * r * δ₁ ^ 2 * p
    IsDOrthogonal 2 (polySeq r s β₀ α₁ γ) ![
      weightFunctional univ (caseVI1LogW0 r s p) fun n ↦
        (integrable_pow_mul_caseVI1LogW0 hr hs1 hs2 hp1 hp0 n).integrableOn,
      weightFunctional univ (caseVI1LogW1 r s p) fun n ↦
        (integrable_pow_mul_caseVI1LogW1 hr hs1 hs2 hp1 hp0 n).integrableOn] :=
  let ⟨hu₀, hu₁⟩ := caseVI1Log_eq_dualSeq hr hs1 hs2 hunit hp1 hp0
  isDOrthogonal_of_eq_dualSeq hu₀ hu₁ (gammaCoeff_caseVI1_ne_zero hr hs1 hs2 hp0 (by linarith))

/-- Concrete rational parameter instantiation of `caseVI1Log_isDOrthogonal` at `r = 5 / 4`,
`s = 3 / 4`, `p = -1 / 2` (`β₀ = -3 / 4`, `α₁ = 17 / 8`, `γ = 5 / 16`). -/
theorem caseVI1Log_rat_witness :
    let r : ℝ := 5 / 4; let s : ℝ := 3 / 4; let p : ℝ := -1 / 2
    have hr : 0 < r := by norm_num
    have hs1 : -r < s := by norm_num
    have hs2 : s < r := by norm_num
    have hp1 : -1 < p := by norm_num
    have hp0 : p < 0 := by norm_num
    IsDOrthogonal 2 (polySeq (5 / 4 : ℝ) (3 / 4) (-3 / 4) (17 / 8) (5 / 16)) ![
      weightFunctional univ (caseVI1LogW0 r s p) fun n ↦
        (integrable_pow_mul_caseVI1LogW0 hr hs1 hs2 hp1 hp0 n).integrableOn,
      weightFunctional univ (caseVI1LogW1 r s p) fun n ↦
        (integrable_pow_mul_caseVI1LogW1 hr hs1 hs2 hp1 hp0 n).integrableOn] := by
  have h := caseVI1Log_isDOrthogonal (r := 5 / 4) (s := 3 / 4) (p := -1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa only [deltaSeq_zero, deltaSeq_one,
    show ((3 / 4 : ℝ) - 5 / 4) * (-1 / 2) + ((3 / 4 : ℝ) + 5 / 4) * (-1 - -1 / 2) =
      -3 / 4 by norm_num,
    show -(((3 / 4 : ℝ) - 5 / 4) ^ 2 * (-1 / 2) + ((3 / 4 : ℝ) + 5 / 4) ^ 2 * (-1 - -1 / 2)) =
      17 / 8 by norm_num,
    show -2 * (5 / 4 : ℝ) * ((3 / 4 : ℝ) - 5 / 4) ^ 2 * (-1 / 2) = 5 / 16 by norm_num] using h

end LimitingLogCase

/-! ### 2. Limiting Case `2 + p + q = 0`: Bilateral Exponential Representation and Errata -/

section BilateralExponentialCase

/-- Primary bilateral exponential weight `w₀(x) = (2 * r)⁻¹ * exp (-s * x - r * |x|)` on `ℝ` for
`2 + p + q = 0` (`p = q = -1`). -/
def caseVI1ExpW0 (r s x : ℝ) : ℝ := (2 * r)⁻¹ * exp (-s * x - r * |x|)

/-- Definitional unfolding of `caseVI1ExpW0`. -/
theorem caseVI1ExpW0_def (r s x : ℝ) :
    caseVI1ExpW0 r s x = (2 * r)⁻¹ * exp (-s * x - r * |x|) := by rfl

/-- Pointwise evaluation of `caseVI1ExpW0`. -/
@[simp]
theorem caseVI1ExpW0_apply (r s x : ℝ) :
    caseVI1ExpW0 r s x = (2 * r)⁻¹ * exp (-s * x - r * |x|) := by rfl

/-- Companion bilateral exponential weight `w₁(x)` on `ℝ` for `2 + p + q = 0` (`p = q = -1`). -/
def caseVI1ExpW1 (r s x : ℝ) : ℝ :=
  if 0 ≤ x then (2 * r)⁻¹ ^ 2 * exp ((-s - r) * x)
  else (2 * r)⁻¹ ^ 2 * (1 + 2 * r * (s - r) ^ 2 * x) * exp ((-s + r) * x)

/-- Definitional unfolding of `caseVI1ExpW1`. -/
theorem caseVI1ExpW1_def (r s x : ℝ) :
    caseVI1ExpW1 r s x =
      if 0 ≤ x then (2 * r)⁻¹ ^ 2 * exp ((-s - r) * x)
      else (2 * r)⁻¹ ^ 2 * (1 + 2 * r * (s - r) ^ 2 * x) * exp ((-s + r) * x) := by rfl

/-- Pointwise evaluation of `caseVI1ExpW1`. -/
@[simp]
theorem caseVI1ExpW1_apply (r s x : ℝ) :
    caseVI1ExpW1 r s x =
      if 0 ≤ x then (2 * r)⁻¹ ^ 2 * exp ((-s - r) * x)
      else (2 * r)⁻¹ ^ 2 * (1 + 2 * r * (s - r) ^ 2 * x) * exp ((-s + r) * x) := by rfl

private lemma hasDerivAt_expW0_Ioi {r s x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) :
    HasDerivAt (caseVI1ExpW0 r s) ((-s - r) * caseVI1ExpW0 r s x) x := by
  have he : HasDerivAt (fun t : ℝ ↦ (2 * r)⁻¹ * exp ((-s - r) * t))
      ((2 * r)⁻¹ * ((-s - r) * exp ((-s - r) * x))) x :=
    (((hasDerivAt_id' x).const_mul (-s - r)).exp.const_mul (2 * r)⁻¹).congr_deriv (by ring)
  refine (he.congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioi.mem_nhds hx)
    fun t (ht : 0 < t) ↦ by
      simp only [caseVI1ExpW0_apply, abs_of_pos ht]
      rw [show -s * t - r * t = (-s - r) * t by ring])).congr_deriv ?_
  simp only [caseVI1ExpW0_apply, abs_of_pos hx]
  rw [show -s * x - r * x = (-s - r) * x by ring]
  ring

private lemma hasDerivAt_expW0_Iio {r s x : ℝ} (hx : x ∈ Iio (0 : ℝ)) :
    HasDerivAt (caseVI1ExpW0 r s) ((-s + r) * caseVI1ExpW0 r s x) x := by
  have he : HasDerivAt (fun t : ℝ ↦ (2 * r)⁻¹ * exp ((-s + r) * t))
      ((2 * r)⁻¹ * ((-s + r) * exp ((-s + r) * x))) x :=
    (((hasDerivAt_id' x).const_mul (-s + r)).exp.const_mul (2 * r)⁻¹).congr_deriv (by ring)
  refine (he.congr_of_eventuallyEq (eventually_of_mem (isOpen_Iio.mem_nhds hx)
    fun t (ht : t < 0) ↦ by
      simp only [caseVI1ExpW0_apply, abs_of_neg ht]
      rw [show -s * t - r * -t = (-s + r) * t by ring])).congr_deriv ?_
  simp only [caseVI1ExpW0_apply, abs_of_neg hx]
  rw [show -s * x - r * -x = (-s + r) * x by ring]
  ring

private lemma hasDerivAt_deriv_expW0_Ioi {r s x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) :
    HasDerivAt (deriv (caseVI1ExpW0 r s)) ((-s - r) ^ 2 * caseVI1ExpW0 r s x) x :=
  (((hasDerivAt_expW0_Ioi (r := r) (s := s) hx).const_mul (-s - r)).congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun _ ht ↦
      (hasDerivAt_expW0_Ioi ht).deriv)).congr_deriv (by ring)

private lemma hasDerivAt_deriv_expW0_Iio {r s x : ℝ} (hx : x ∈ Iio (0 : ℝ)) :
    HasDerivAt (deriv (caseVI1ExpW0 r s)) ((-s + r) ^ 2 * caseVI1ExpW0 r s x) x :=
  (((hasDerivAt_expW0_Iio (r := r) (s := s) hx).const_mul (-s + r)).congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Iio.mem_nhds hx) fun _ ht ↦
      (hasDerivAt_expW0_Iio ht).deriv)).congr_deriv (by ring)

/-- Second-order ODE `w₀'' + 2 s w₀' - w₀ = 0` for `caseVI1ExpW0 r s` on `ℝ \ {0}` under
`r ^ 2 - s ^ 2 = 1`. -/
theorem caseVI1ExpW0_ode {r s x : ℝ} (hunit : r ^ 2 - s ^ 2 = 1) (hx : x ≠ 0) :
    deriv (deriv (caseVI1ExpW0 r s)) x + 2 * s * deriv (caseVI1ExpW0 r s) x -
      caseVI1ExpW0 r s x = 0 :=
  hx.lt_or_gt.elim
    (fun h ↦ by
      rw [(hasDerivAt_deriv_expW0_Iio h).deriv, (hasDerivAt_expW0_Iio h).deriv]
      have hid : (-s + r) ^ 2 + 2 * s * (-s + r) - 1 = r ^ 2 - s ^ 2 - 1 := by ring
      linear_combination caseVI1ExpW0 r s x * (hid + hunit))
    (fun h ↦ by
      rw [(hasDerivAt_deriv_expW0_Ioi h).deriv, (hasDerivAt_expW0_Ioi h).deriv]
      have hid : (-s - r) ^ 2 + 2 * s * (-s - r) - 1 = r ^ 2 - s ^ 2 - 1 := by ring
      linear_combination caseVI1ExpW0 r s x * (hid + hunit))

/-- First-order companion relation linking `caseVI1ExpW1 r s` and `caseVI1ExpW0 r s` on `ℝ \ {0}`
under `r ^ 2 - s ^ 2 = 1`. -/
theorem caseVI1Exp_relation {r s x : ℝ} (hr : 0 < r) (hunit : r ^ 2 - s ^ 2 = 1) (hx : x ≠ 0) :
    2 * r * deltaSeq r s 0 ^ 2 * caseVI1ExpW1 r s x =
      x * deriv (caseVI1ExpW0 r s) x +
        (deltaSeq r s 0 * x + 1 + 2 * s * deltaSeq r s 0) * caseVI1ExpW0 r s x := by
  have hδ₀2 : 1 + 2 * s * (s + r) = (s + r) ^ 2 := by linear_combination -hunit
  have hinv : 2 * r * (2 * r)⁻¹ ^ 2 = (2 * r)⁻¹ := by field_simp [hr.ne']
  rcases hx.lt_or_gt with hxlt | hxgt
  · rw [(hasDerivAt_expW0_Iio hxlt).deriv, caseVI1ExpW1_apply, caseVI1ExpW0_apply,
      abs_of_neg hxlt, ite_eq_right_iff.mpr fun h ↦ absurd hxlt (not_lt.mpr h), deltaSeq_zero,
      show -s * x - r * -x = (-s + r) * x by ring]
    have hprod2 : (s - r) ^ 2 * (s + r) ^ 2 = 1 := by
      have hsr : (s - r) * (s + r) = -1 := by linear_combination -hunit
      calc (s - r) ^ 2 * (s + r) ^ 2 = ((s - r) * (s + r)) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [hsr]
        _ = 1 := by norm_num
    calc 2 * r * (s + r) ^ 2 * ((2 * r)⁻¹ ^ 2 * (1 + 2 * r * (s - r) ^ 2 * x) *
            exp ((-s + r) * x))
        = (2 * r * (2 * r)⁻¹ ^ 2) * ((s + r) ^ 2 + 2 * r * ((s - r) ^ 2 * (s + r) ^ 2) * x) *
            exp ((-s + r) * x) := by ring
      _ = (2 * r)⁻¹ * ((s + r) ^ 2 + 2 * r * x) * exp ((-s + r) * x) := by rw [hinv, hprod2]; ring
      _ = (2 * r)⁻¹ * (1 + 2 * s * (s + r) + 2 * r * x) * exp ((-s + r) * x) := by
          rw [← hδ₀2]
      _ = x * ((-s + r) * ((2 * r)⁻¹ * exp ((-s + r) * x))) +
            ((s + r) * x + 1 + 2 * s * (s + r)) * ((2 * r)⁻¹ * exp ((-s + r) * x)) := by ring
  · rw [(hasDerivAt_expW0_Ioi hxgt).deriv, caseVI1ExpW1_apply, caseVI1ExpW0_apply,
      abs_of_pos hxgt, ite_eq_left_iff.mpr fun h ↦ absurd hxgt.le h, deltaSeq_zero,
      show -s * x - r * x = (-s - r) * x by ring]
    calc 2 * r * (s + r) ^ 2 * ((2 * r)⁻¹ ^ 2 * exp ((-s - r) * x))
        = (2 * r * (2 * r)⁻¹ ^ 2) * (s + r) ^ 2 * exp ((-s - r) * x) := by ring
      _ = (2 * r)⁻¹ * (1 + 2 * s * (s + r)) * exp ((-s - r) * x) := by rw [hinv, hδ₀2]
      _ = x * ((-s - r) * ((2 * r)⁻¹ * exp ((-s - r) * x))) +
            ((s + r) * x + 1 + 2 * s * (s + r)) * ((2 * r)⁻¹ * exp ((-s - r) * x)) := by ring

private lemma integrable_of_Iio_of_Ioi_lim {f : ℝ → ℝ} (hl : IntegrableOn f (Iio 0))
    (hr : IntegrableOn f (Ioi 0)) : Integrable f :=
  integrableOn_univ.mp ((Iic_union_Ioi (a := (0 : ℝ)) ▸ integrableOn_union).mpr
    ⟨by rwa [integrableOn_Iic_iff_integrableOn_Iio], hr⟩)

private lemma integrableOn_Iio_of_neg_lim {f : ℝ → ℝ}
    (h : IntegrableOn (fun x ↦ f (-x)) (Ioi 0)) : IntegrableOn f (Iio 0) := by
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simpa [Function.comp_def] using h

private lemma expW0_moment_props {r s : ℝ} (hs1 : -r < s) (hs2 : s < r) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * caseVI1ExpW0 r s x) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * caseVI1ExpW0 r s x) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * caseVI1ExpW0 r s x) atBot (𝓝 0) := by
  have hrs1 : 0 < r + s := by linarith
  have hrs2 : 0 < r - s := by linarith
  have hIoi : IntegrableOn (fun x : ℝ ↦ x ^ n * caseVI1ExpW0 r s x) (Ioi 0) :=
    IntegrableOn.congr_fun
      ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi n hrs1).const_mul (2 * r)⁻¹)
      (fun x (hx : 0 < x) ↦ by
        simp only [caseVI1ExpW0_apply, abs_of_pos hx]
        rw [show -((r + s) * x) = -s * x - r * x by ring]
        ring)
      measurableSet_Ioi
  have hIio : IntegrableOn (fun x : ℝ ↦ x ^ n * caseVI1ExpW0 r s x) (Iio 0) :=
    integrableOn_Iio_of_neg_lim (IntegrableOn.congr_fun
      ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi n hrs2).const_mul
        ((-1 : ℝ) ^ n * (2 * r)⁻¹))
      (fun x (hx : 0 < x) ↦ by
        simp only [caseVI1ExpW0_apply, abs_neg, abs_of_pos hx]
        rw [neg_eq_neg_one_mul x, mul_pow, show -((r - s) * x) = -s * (-1 * x) - r * x by ring]
        ring)
      measurableSet_Ioi)
  have htop : Tendsto (fun x : ℝ ↦ x ^ n * caseVI1ExpW0 r s x) atTop (𝓝 0) :=
    tendsto_const_mul_zero_lim (2 * r)⁻¹
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) (r + s) hrs1)
      (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun x (hx : 0 < x) ↦ by
        simp only [caseVI1ExpW0_apply, abs_of_pos hx, rpow_natCast]
        rw [show -(r + s) * x = -s * x - r * x by ring]
        ring)
  have hbot : Tendsto (fun x : ℝ ↦ x ^ n * caseVI1ExpW0 r s x) atBot (𝓝 0) :=
    tendsto_const_mul_zero_lim ((-1 : ℝ) ^ n * (2 * r)⁻¹)
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) (r - s) hrs2).comp
        tendsto_neg_atBot_atTop)
      (Eventually.mono (eventually_lt_atBot (0 : ℝ)) fun x (hx : x < 0) ↦ by
        simp only [Function.comp_apply, caseVI1ExpW0_apply, abs_of_neg hx, rpow_natCast]
        have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
          rw [← mul_pow]; norm_num
        rw [show -x = (-1 : ℝ) * x by ring, mul_pow,
          show -(r - s) * (-1 * x) = -s * x - r * (-1 * x) by ring]
        calc (-1 : ℝ) ^ n * (2 * r)⁻¹ * ((-1 : ℝ) ^ n * x ^ n * exp (-s * x - r * (-1 * x)))
            = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (x ^ n * ((2 * r)⁻¹ * exp (-s * x - r * (-1 * x)))) :=
              by ring
          _ = x ^ n * ((2 * r)⁻¹ * exp (-s * x - r * (-1 * x))) := by rw [hsq, one_mul])
  exact ⟨integrable_of_Iio_of_Ioi_lim hIio hIoi, htop, hbot⟩

/-- Polynomial-moment integrability of `caseVI1ExpW0 r s` on `ℝ` for `-r < s < r`. -/
theorem integrable_pow_mul_caseVI1ExpW0 {r s : ℝ} (hs1 : -r < s) (hs2 : s < r) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * caseVI1ExpW0 r s x) :=
  (expW0_moment_props hs1 hs2 n).1

/-- Polynomial-moment integrability of `caseVI1ExpW1 r s` on `ℝ` for `-r < s < r`. -/
theorem integrable_pow_mul_caseVI1ExpW1 {r s : ℝ} (hs1 : -r < s) (hs2 : s < r) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * caseVI1ExpW1 r s x) := by
  have hr : 0 < r := by linarith
  have hinv : (2 * r)⁻¹ ^ 2 * (2 * r) = (2 * r)⁻¹ := by field_simp [hr.ne']
  have hIoi : IntegrableOn (fun x : ℝ ↦ x ^ n * caseVI1ExpW1 r s x) (Ioi 0) :=
    IntegrableOn.congr_fun
      ((integrable_pow_mul_caseVI1ExpW0 hs1 hs2 n).integrableOn.const_mul (2 * r)⁻¹)
      (fun x (hx : 0 < x) ↦ by
        simp only [caseVI1ExpW1_apply, hx.le, ↓reduceIte, caseVI1ExpW0_apply, abs_of_pos hx]
        rw [show -s * x - r * x = (-s - r) * x by ring]; ring)
      measurableSet_Ioi
  have hIio : IntegrableOn (fun x : ℝ ↦ x ^ n * caseVI1ExpW1 r s x) (Iio 0) :=
    IntegrableOn.congr_fun
      (((integrable_pow_mul_caseVI1ExpW0 hs1 hs2 n).integrableOn.const_mul (2 * r)⁻¹).add
        ((integrable_pow_mul_caseVI1ExpW0 hs1 hs2 (n + 1)).integrableOn.const_mul ((s - r) ^ 2)))
      (fun x (hx : x < 0) ↦ by
        dsimp only [Pi.add_apply]
        simp only [caseVI1ExpW1_apply, not_le.mpr hx, ↓reduceIte, caseVI1ExpW0_apply,
          abs_of_neg hx, pow_succ]
        rw [show -s * x - r * -x = (-s + r) * x by ring]
        calc (2 * r)⁻¹ * (x ^ n * ((2 * r)⁻¹ * exp ((-s + r) * x))) +
              (s - r) ^ 2 * (x ^ n * x * ((2 * r)⁻¹ * exp ((-s + r) * x)))
            = x ^ n * ((2 * r)⁻¹ ^ 2 + (2 * r)⁻¹ * (s - r) ^ 2 * x) * exp ((-s + r) * x) := by
              ring
          _ = x ^ n * ((2 * r)⁻¹ ^ 2 + ((2 * r)⁻¹ ^ 2 * (2 * r)) * (s - r) ^ 2 * x) *
              exp ((-s + r) * x) := by rw [hinv]
          _ = x ^ n * ((2 * r)⁻¹ ^ 2 * (1 + 2 * r * (s - r) ^ 2 * x) *
              exp ((-s + r) * x)) := by ring)
      measurableSet_Iio
  exact integrable_of_Iio_of_Ioi_lim hIio hIoi

/-- Unit total integral `∫ x : ℝ, caseVI1ExpW0 r s x = 1` under `0 < r`, `-r < s < r`,
`r ^ 2 - s ^ 2 = 1`. -/
theorem integral_caseVI1ExpW0 {r s : ℝ} (hr : 0 < r) (hs1 : -r < s) (hs2 : s < r)
    (hunit : r ^ 2 - s ^ 2 = 1) : ∫ x : ℝ, caseVI1ExpW0 r s x = 1 := by
  have hint : Integrable (caseVI1ExpW0 r s) :=
    (integrable_pow_mul_caseVI1ExpW0 hs1 hs2 0).congr
      (Eventually.of_forall fun _ ↦ by simp only [pow_zero, one_mul])
  have hIoi : ∫ x in Ioi (0 : ℝ), caseVI1ExpW0 r s x = (2 * r)⁻¹ * (r + s)⁻¹ := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
        simp only [caseVI1ExpW0_apply, abs_of_pos hx]
        rw [show -s * x - r * x = -(r + s) * x by ring],
      integral_const_mul, integral_exp_mul_Ioi (by linarith) 0, mul_zero, exp_zero,
      neg_div_neg_eq, one_div]
  have hIio : ∫ x in Iio (0 : ℝ), caseVI1ExpW0 r s x = (2 * r)⁻¹ * (r - s)⁻¹ := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic,
      setIntegral_congr_fun measurableSet_Iic fun x (hx : x ≤ 0) ↦ by
        simp only [caseVI1ExpW0_apply, abs_of_nonpos hx]
        rw [show -s * x - r * -x = -(r - s) * (-x) by ring],
      integral_comp_neg_Iic 0 (fun u ↦ (2 * r)⁻¹ * exp (-(r - s) * u)), neg_zero,
      integral_const_mul, integral_exp_mul_Ioi (by linarith) 0, mul_zero, exp_zero,
      neg_div_neg_eq, one_div]
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn,
    ← setIntegral_congr_set Iio_ae_eq_Iic, hIio, hIoi]
  have hrs1 : r + s ≠ 0 := by linarith
  have hrs2 : r - s ≠ 0 := by linarith
  have hprod : (r + s) * (r - s) = 1 := by linear_combination hunit
  calc (2 * r)⁻¹ * (r - s)⁻¹ + (2 * r)⁻¹ * (r + s)⁻¹
      = (2 * r)⁻¹ * ((r + s) + (r - s)) / ((r + s) * (r - s)) := by
        field_simp [hr.ne', hrs1, hrs2]
    _ = (2 * r)⁻¹ * (2 * r) / 1 := by rw [hprod]; ring
    _ = 1 := by field_simp [hr.ne']

/-- Dual-sequence match for `(caseVI1ExpW0 r s, caseVI1ExpW1 r s)` under standard Lean axioms. -/
theorem caseVI1Exp_eq_dualSeq {r s : ℝ} (hr : 0 < r) (hs1 : -r < s) (hs2 : s < r)
    (hunit : r ^ 2 - s ^ 2 = 1) :
    let β₀ := -2 * s; let α₁ := 2 * (s ^ 2 + r ^ 2); let γ := 2 * r * deltaSeq r s 1 ^ 2
    weightFunctional univ (caseVI1ExpW0 r s) (fun n ↦
      (integrable_pow_mul_caseVI1ExpW0 hs1 hs2 n).integrableOn) = dualSeq r s β₀ α₁ γ 0 ∧
    weightFunctional univ (caseVI1ExpW1 r s) (fun n ↦
      (integrable_pow_mul_caseVI1ExpW1 hs1 hs2 n).integrableOn) = dualSeq r s β₀ α₁ γ 1 := by
  intro β₀ α₁ γ
  have hc : Continuous (caseVI1ExpW0 r s) := by
    simp only [show caseVI1ExpW0 r s = fun x ↦ (2 * r)⁻¹ * exp (-s * x - r * |x|) from
      funext (caseVI1ExpW0_def r s)]
    fun_prop
  have h0_lim (t : Set ℝ) : Tendsto (fun x ↦ x * caseVI1ExpW0 r s x) (𝓝[t] 0) (𝓝 0) := by
    have hmul : Continuous fun x : ℝ ↦ x * caseVI1ExpW0 r s x := by fun_prop
    simpa only [zero_mul] using (hmul.tendsto 0).mono_left nhdsWithin_le_nhds
  have hJp_cont : Continuous fun x : ℝ ↦ ((s - r) * x - 1) * caseVI1ExpW0 r s x := by fun_prop
  have hJm_cont : Continuous fun x : ℝ ↦ ((s + r) * x - 1) * caseVI1ExpW0 r s x := by fun_prop
  have hJp_0 : Tendsto (fun x : ℝ ↦ ((s - r) * x - 1) * caseVI1ExpW0 r s x)
      (𝓝[>] 0) (𝓝 (-(2 * r)⁻¹)) := by
    simpa [caseVI1ExpW0_apply, exp_zero] using (hJp_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hJm_0 : Tendsto (fun x : ℝ ↦ ((s + r) * x - 1) * caseVI1ExpW0 r s x)
      (𝓝[<] 0) (𝓝 (-(2 * r)⁻¹)) := by
    simpa [caseVI1ExpW0_apply, exp_zero] using (hJm_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have h := caseVI1_split_zero_eq_dualSeq (p := -1) (q := -1) (J₀ := -(2 * r)⁻¹) hr hs1 hs2
    hunit (by norm_num) (by norm_num)
    (fun _ hx ↦ hx.lt_or_gt.elim (fun h ↦ (hasDerivAt_expW0_Iio h).differentiableAt)
      (fun h ↦ (hasDerivAt_expW0_Ioi h).differentiableAt))
    (fun _ hx ↦ hx.lt_or_gt.elim (fun h ↦ (hasDerivAt_deriv_expW0_Iio h).differentiableAt)
      (fun h ↦ (hasDerivAt_deriv_expW0_Ioi h).differentiableAt))
    (integrable_pow_mul_caseVI1ExpW0 hs1 hs2)
    (integrable_pow_mul_caseVI1ExpW1 hs1 hs2)
    (integral_caseVI1ExpW0 hr hs1 hs2 hunit)
    ⟨h0_lim _, h0_lim _⟩
    ⟨hJp_0.congr' (Eventually.mono self_mem_nhdsWithin fun x hx ↦ by
        dsimp only; rw [(hasDerivAt_expW0_Ioi hx).deriv]; ring),
      hJm_0.congr' (Eventually.mono self_mem_nhdsWithin fun x hx ↦ by
        dsimp only; rw [(hasDerivAt_expW0_Iio hx).deriv]; ring)⟩
    (fun n ↦ (expW0_moment_props hs1 hs2 n).2.2)
    (fun n ↦ (expW0_moment_props hs1 hs2 n).2.1)
    (fun n ↦ by
      have ht := (expW0_moment_props hs1 hs2 (n + 1)).2.2.const_mul (-s + r)
      rw [mul_zero] at ht
      exact ht.congr' (Eventually.mono (eventually_lt_atBot 0) fun x hx ↦ by
        dsimp only
        rw [(hasDerivAt_expW0_Iio hx).deriv, pow_succ]
        ring))
    (fun n ↦ by
      have ht := (expW0_moment_props hs1 hs2 (n + 1)).2.1.const_mul (-s - r)
      rw [mul_zero] at ht
      exact ht.congr' (Eventually.mono (eventually_gt_atTop 0) fun x hx ↦ by
        dsimp only
        rw [(hasDerivAt_expW0_Ioi hx).deriv, pow_succ]
        ring))
    (fun x hx ↦ by
      simp only [deltaSeq_one, deltaSeq_zero]
      linear_combination x * caseVI1ExpW0_ode hunit hx)
    (fun x hx ↦ by
      have hrel := caseVI1Exp_relation hr hunit hx
      rw [deltaSeq_zero] at hrel ⊢
      simp only [deltaSeq_one]
      linear_combination hrel)
  dsimp only at h
  rw [deltaSeq_one, deltaSeq_zero] at h
  rw [show (s - r) * (-1 : ℝ) + (s + r) * (-1) = -2 * s by ring,
    show -((s - r) ^ 2 * (-1 : ℝ) + (s + r) ^ 2 * (-1)) = 2 * (s ^ 2 + r ^ 2) by ring,
    show -2 * r * (s - r) ^ 2 * (-1 : ℝ) = 2 * r * (s - r) ^ 2 by ring] at h
  dsimp only [β₀, α₁, γ]
  rw [deltaSeq_one]
  exact h

/-- `2`-orthogonality on `ℝ` for `(caseVI1ExpW0 r s, caseVI1ExpW1 r s)` under standard Lean
axioms. -/
theorem caseVI1Exp_isDOrthogonal {r s : ℝ} (hr : 0 < r) (hs1 : -r < s) (hs2 : s < r)
    (hunit : r ^ 2 - s ^ 2 = 1) :
    let β₀ := -2 * s; let α₁ := 2 * (s ^ 2 + r ^ 2); let γ := 2 * r * deltaSeq r s 1 ^ 2
    IsDOrthogonal 2 (polySeq r s β₀ α₁ γ) ![
      weightFunctional univ (caseVI1ExpW0 r s) fun n ↦
        (integrable_pow_mul_caseVI1ExpW0 hs1 hs2 n).integrableOn,
      weightFunctional univ (caseVI1ExpW1 r s) fun n ↦
        (integrable_pow_mul_caseVI1ExpW1 hs1 hs2 n).integrableOn] :=
  let ⟨hu₀, hu₁⟩ := caseVI1Exp_eq_dualSeq hr hs1 hs2 hunit
  isDOrthogonal_of_eq_dualSeq hu₀ hu₁ fun k hk ↦ by
    simpa only [deltaSeq_one, deltaSeq_zero,
      show -((s - r) ^ 2 * (-1 : ℝ) + (s + r) ^ 2 * (-1)) = 2 * (s ^ 2 + r ^ 2) by ring,
      show -2 * r * (s - r) ^ 2 * (-1 : ℝ) = 2 * r * (s - r) ^ 2 by ring] using
      gammaCoeff_caseVI1_ne_zero hr hs1 hs2 (p := -1) (q := -1) (by norm_num) (by norm_num) k hk

/-- Concrete rational parameter instantiation of `caseVI1Exp_isDOrthogonal` at `r = 5 / 4`,
`s = 3 / 4` (`β₀ = -3 / 2`, `α₁ = 17 / 4`, `γ = 5 / 8`). -/
theorem caseVI1Exp_rat_witness :
    let r : ℝ := 5 / 4; let s : ℝ := 3 / 4
    have hr : 0 < r := by norm_num
    have hs1 : -r < s := by norm_num
    have hs2 : s < r := by norm_num
    IsDOrthogonal 2 (polySeq (5 / 4 : ℝ) (3 / 4) (-3 / 2) (17 / 4) (5 / 8)) ![
      weightFunctional univ (caseVI1ExpW0 r s) fun n ↦
        (integrable_pow_mul_caseVI1ExpW0 hs1 hs2 n).integrableOn,
      weightFunctional univ (caseVI1ExpW1 r s) fun n ↦
        (integrable_pow_mul_caseVI1ExpW1 hs1 hs2 n).integrableOn] := by
  have h := caseVI1Exp_isDOrthogonal (r := 5 / 4) (s := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa only [deltaSeq_one,
    show -2 * (3 / 4 : ℝ) = -3 / 2 by norm_num,
    show 2 * ((3 / 4 : ℝ) ^ 2 + (5 / 4) ^ 2) = 17 / 4 by norm_num,
    show 2 * (5 / 4 : ℝ) * ((3 / 4 : ℝ) - 5 / 4) ^ 2 = 5 / 8 by norm_num] using h

private lemma hexp_ode_residual {s' δ x : ℝ} (hid : δ ^ 2 - 2 * s' * δ - 1 = 0) :
    deriv (deriv (fun t ↦ exp (δ * t))) x -
      2 * s' * deriv (fun t ↦ exp (δ * t)) x + exp (δ * x) = 2 * exp (δ * x) := by
  have hd1 : (fun t : ℝ ↦ deriv (fun u ↦ exp (δ * u)) t) = fun t ↦ δ * exp (δ * t) :=
    funext fun t ↦ (((hasDerivAt_id' t).const_mul δ).exp.congr_deriv (by ring)).deriv
  have hd2 : deriv (fun t ↦ deriv (fun u ↦ exp (δ * u)) t) x = δ ^ 2 * exp (δ * x) := by
    rw [hd1]
    exact ((((hasDerivAt_id' x).const_mul δ).exp.const_mul δ).congr_deriv
      (by ring)).deriv
  rw [hd2, congrFun hd1 x]
  linear_combination exp (δ * x) * hid

private lemma caseVI1Exp_paper_erratum_gen {r s : ℝ} (hr : 0 < r) (hs1 : -r < s) (hs2 : s < r)
    (hunit : r ^ 2 - s ^ 2 = 1) :
    let δ₀ := deltaSeq r s 0; let δ₁ := deltaSeq r s 1
    let c := -1 / (2 * r)
    let w₀_bad : ℝ → ℝ := fun x ↦ if 0 ≤ x then c * exp (δ₁ * x) else c * exp (δ₀ * x)
    (∀ x : ℝ, deriv (deriv (fun t ↦ exp (δ₁ * t))) x -
        2 * s * deriv (fun t ↦ exp (δ₁ * t)) x + exp (δ₁ * x) = 2 * exp (δ₁ * x) ∧
        deriv (deriv (fun t ↦ exp (δ₁ * t))) x -
          2 * s * deriv (fun t ↦ exp (δ₁ * t)) x + exp (δ₁ * x) ≠ 0) ∧
      (∀ x : ℝ, deriv (deriv (fun t ↦ exp (δ₀ * t))) x -
        2 * s * deriv (fun t ↦ exp (δ₀ * t)) x + exp (δ₀ * x) = 2 * exp (δ₀ * x) ∧
        deriv (deriv (fun t ↦ exp (δ₀ * t))) x -
          2 * s * deriv (fun t ↦ exp (δ₀ * t)) x + exp (δ₀ * x) ≠ 0) ∧
      (∀ x : ℝ, w₀_bad x = -caseVI1ExpW0 r (-s) x) ∧
      ∫ x : ℝ, w₀_bad x = -1 ∧ ∫ x : ℝ, w₀_bad x ≠ 1 ∧
      ∀ hint : ∀ n : ℕ, IntegrableOn (fun x ↦ x ^ n * w₀_bad x) univ,
        weightFunctional univ w₀_bad hint ≠
          dualSeq r s (-2 * s) (2 * (s ^ 2 + r ^ 2)) (2 * r * δ₁ ^ 2) 0 := by
  intro δ₀ δ₁ c w₀_bad
  have hid1 : δ₁ ^ 2 - 2 * s * δ₁ - 1 = 0 := by
    dsimp [δ₁]; rw [deltaSeq_one]; linear_combination hunit
  have hid0 : δ₀ ^ 2 - 2 * s * δ₀ - 1 = 0 := by
    dsimp [δ₀]; rw [deltaSeq_zero]; linear_combination hunit
  have hweq : ∀ x : ℝ, w₀_bad x = -caseVI1ExpW0 r (-s) x := fun x ↦ by
    dsimp only [w₀_bad, c]; rw [caseVI1ExpW0_apply]
    rcases le_or_gt 0 x with hx | hx
    · simp only [hx, ↓reduceIte, abs_of_nonneg hx]
      dsimp only [δ₁]; rw [deltaSeq_one]
      have h1 : -1 / (2 * r) = -((2 * r)⁻¹) := by ring
      have h2 : (s - r) * x = -(-s) * x - r * x := by ring
      rw [h1, h2, neg_mul]
    · simp only [hx.not_ge, ↓reduceIte, abs_of_neg hx]
      dsimp only [δ₀]; rw [deltaSeq_zero]
      have h1 : -1 / (2 * r) = -((2 * r)⁻¹) := by ring
      have h2 : (s + r) * x = -(-s) * x - r * -x := by ring
      rw [h1, h2, neg_mul]
  have hint_neg : ∫ x : ℝ, w₀_bad x = -1 := by
    rw [integral_congr_ae (Eventually.of_forall hweq), integral_neg,
      integral_caseVI1ExpW0 hr (by linarith) (by linarith) (by linear_combination hunit)]
  refine ⟨fun x ↦ ⟨hexp_ode_residual hid1, by rw [hexp_ode_residual hid1]; positivity⟩,
    fun x ↦ ⟨hexp_ode_residual hid0, by rw [hexp_ode_residual hid0]; positivity⟩,
    hweq, hint_neg, by rw [hint_neg]; norm_num, fun hint heq ↦ ?_⟩
  have h1 := DFunLike.congr_fun heq 1
  have hd1 : dualSeq r s (-2 * s) (2 * (s ^ 2 + r ^ 2)) (2 * r * δ₁ ^ 2) 0 1 = 1 := by
    simpa [polySeq_zero] using
      (isDualSeq_dualSeq r s (-2 * s) (2 * (s ^ 2 + r ^ 2)) (2 * r * δ₁ ^ 2)).apply_self 0
  simp only [weightFunctional_apply, eval_one, one_mul, setIntegral_univ, hint_neg, hd1] at h1
  norm_num at h1

/-- **Source erratum** on Subcase VI.1 at `2 + p + q = 0` (`main.tex` ll. 1335–1355):
(1) under `0 < r`, `-r < s < r`, `r ^ 2 - s ^ 2 = 1`, `exp (δ₁ * x)` and `exp (δ₀ * x)` satisfy
`y'' - 2 s y' - y = 0` rather than l. 1335's ODE `y'' - 2 s y' + y = 0` (leaving exact nonzero
residual `2 * exp (δᵢ * x) ≠ 0`, and failing the true `(S₁)` ODE `y'' + 2 s y' - y = 0` whenever
`s ≠ 0`);
(2) setting `c = -1 / (2 * r)` in l. 1355 gives total integral `∫ w₀_bad = -1 ≠ 1`, violating the
unit normalization `u₀(1) = 1` and `dualSeq ... 0`. Concrete witness at `r = 5 / 4, s = 3 / 4`. -/
theorem caseVI1Exp_paper_erratum :
    (∀ {r s : ℝ}, 0 < r → -r < s → s < r → r ^ 2 - s ^ 2 = 1 →
      let δ₀ := deltaSeq r s 0; let δ₁ := deltaSeq r s 1
      let c := -1 / (2 * r)
      let w₀_bad : ℝ → ℝ := fun x ↦ if 0 ≤ x then c * exp (δ₁ * x) else c * exp (δ₀ * x)
      (∀ x : ℝ, deriv (deriv (fun t ↦ exp (δ₁ * t))) x -
          2 * s * deriv (fun t ↦ exp (δ₁ * t)) x + exp (δ₁ * x) = 2 * exp (δ₁ * x) ∧
          deriv (deriv (fun t ↦ exp (δ₁ * t))) x -
            2 * s * deriv (fun t ↦ exp (δ₁ * t)) x + exp (δ₁ * x) ≠ 0) ∧
        (∀ x : ℝ, deriv (deriv (fun t ↦ exp (δ₀ * t))) x -
          2 * s * deriv (fun t ↦ exp (δ₀ * t)) x + exp (δ₀ * x) = 2 * exp (δ₀ * x) ∧
          deriv (deriv (fun t ↦ exp (δ₀ * t))) x -
            2 * s * deriv (fun t ↦ exp (δ₀ * t)) x + exp (δ₀ * x) ≠ 0) ∧
        (∀ x : ℝ, w₀_bad x = -caseVI1ExpW0 r (-s) x) ∧
        ∫ x : ℝ, w₀_bad x = -1 ∧ ∫ x : ℝ, w₀_bad x ≠ 1 ∧
        ∀ hint : ∀ n : ℕ, IntegrableOn (fun x ↦ x ^ n * w₀_bad x) univ,
          weightFunctional univ w₀_bad hint ≠
            dualSeq r s (-2 * s) (2 * (s ^ 2 + r ^ 2)) (2 * r * δ₁ ^ 2) 0) ∧
    (let r : ℝ := 5 / 4; let s : ℝ := 3 / 4
      let w₀_bad : ℝ → ℝ := fun x ↦ if 0 ≤ x then -1 / (2 * r) * exp (deltaSeq r s 1 * x)
        else -1 / (2 * r) * exp (deltaSeq r s 0 * x)
      deriv (deriv w₀_bad) 1 - 2 * s * deriv w₀_bad 1 + w₀_bad 1 = 2 * w₀_bad 1 ∧
        w₀_bad 1 ≠ 0 ∧ ∫ x : ℝ, w₀_bad x = -1) := by
  have hm := caseVI1Exp_paper_erratum_gen (r := 5 / 4) (s := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun hr hs1 hs2 hunit ↦ caseVI1Exp_paper_erratum_gen hr hs1 hs2 hunit, ?_⟩
  let r : ℝ := 5 / 4; let s : ℝ := 3 / 4
  let w₀_bad : ℝ → ℝ := fun x ↦ if 0 ≤ x then -1 / (2 * r) * exp (deltaSeq r s 1 * x)
    else -1 / (2 * r) * exp (deltaSeq r s 0 * x)
  have hev : w₀_bad =ᶠ[𝓝 (1 : ℝ)] fun t ↦ -1 / (2 * r) * exp (deltaSeq r s 1 * t) :=
    eventually_of_mem (isOpen_Ioi.mem_nhds zero_lt_one) fun t (ht : 0 < t) ↦
      ite_eq_left_iff.mpr fun h ↦ absurd ht.le h
  have hd_ev : deriv w₀_bad =ᶠ[𝓝 (1 : ℝ)] fun t ↦
      -1 / (2 * r) * deriv (fun u ↦ exp (deltaSeq r s 1 * u)) t :=
    (eventually_of_mem (isOpen_Ioi.mem_nhds zero_lt_one) fun t (ht : 0 < t) ↦ by
      have ht' : w₀_bad =ᶠ[𝓝 t] fun u ↦ -1 / (2 * r) * exp (deltaSeq r s 1 * u) :=
        eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun u (hu : 0 < u) ↦
          ite_eq_left_iff.mpr fun h ↦ absurd hu.le h
      rw [ht'.deriv_eq, deriv_const_mul_field])
  have hd1 : deriv w₀_bad 1 = -1 / (2 * r) * deriv (fun u ↦ exp (deltaSeq r s 1 * u)) 1 := by
    rw [hev.deriv_eq, deriv_const_mul_field]
  have hd2 : deriv (deriv w₀_bad) 1 =
      -1 / (2 * r) * deriv (deriv (fun u ↦ exp (deltaSeq r s 1 * u))) 1 := by
    rw [hd_ev.deriv_eq, deriv_const_mul_field]
  have h1 := (hm.1 1).1
  have hw1 : w₀_bad 1 = -1 / (2 * r) * exp (deltaSeq r s 1 * 1) :=
    ite_eq_left_iff.mpr fun h ↦ absurd zero_le_one h
  refine ⟨?_, ?_, hm.2.2.2.1⟩
  · change deriv (deriv w₀_bad) 1 - 2 * s * deriv w₀_bad 1 + w₀_bad 1 = 2 * w₀_bad 1
    rw [hd2, hd1, hw1]
    linear_combination (-1 / (2 * r)) * h1
  · change w₀_bad 1 ≠ 0
    rw [hw1]
    exact mul_ne_zero (by norm_num [r]) (exp_pos _).ne'

end BilateralExponentialCase

end Papers.arxiv_2212_11949

end
