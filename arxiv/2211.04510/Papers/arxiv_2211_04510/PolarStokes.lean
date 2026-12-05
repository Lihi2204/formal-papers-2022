module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruihua Fan, Pengfei Zhang, Yingfei Gu,
   "Generalized Real-space Chern Number Formula and Entanglement Hamiltonian", arXiv:2211.04510
   (v1), https://arxiv.org/abs/2211.04510, DOI: https://doi.org/10.21468/SciPostPhys.15.6.249.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04510.SlowVaryingDiag
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Bulk Jacobian Two-Form, Stokes Contour Reduction, and Blurred-Edge Beta Integral

Defines the Jacobian two-form integrand `jacobianForm` and angular contour integral
`angularContourIntegral`, proves Stokes/Green reduction from the bulk integral on a disk of radius
$R$ to the boundary contour $\oint_\Sigma f^m \, dg^n$ for functions with stable angular
asymptotics (Eqs. 2.10, B.1, B.7–B.8), and evaluates the blurred-edge Euler Beta integral
$\int_0^1 (1 - t)^m \, d(t^n) = m! n! / (m + n)!$ (Eqs. B.9–B.10).

## Main declarations

- `jacobianForm`, `angularContourIntegral`: bulk two-form and angular boundary integral.
- `integral_one_sub_pow_mul_deriv_pow_eq_factorial`, `blurred_edge_contour_eq_beta`:
  blurred-edge interpolation and Euler Beta evaluation (Eqs. B.9–B.10).
- `stokes_disk_jacobian_eq_angularContour`: Stokes reduction on the disk (Eqs. B.7–B.8).
-/

public section

noncomputable section

open Complex Filter Topology InnerProductSpace MeasureTheory
open scoped ENNReal NNReal InnerProductSpace lp

namespace Papers.arxiv_2211_04510

/-! ### Jacobian two-form and boundary contour integral -/

/-- Jacobian two-form integrand $f_0 \, df_1^m \wedge df_2^n / (dx \wedge dy) =
f_0 m f_1^{m-1} n f_2^{n-1} (\partial_x f_1 \partial_y f_2 - \partial_y f_1 \partial_x f_2)$
(Appendix B, Eq. B.3). -/
def jacobianForm (f₀ f₁ f₂ : ℝ × ℝ → ℝ) (m n : ℕ) (p : ℝ × ℝ) : ℝ :=
  f₀ p * (m : ℝ) * (f₁ p) ^ (m - 1) * (n : ℝ) * (f₂ p) ^ (n - 1) *
    (partialX f₁ p * partialY f₂ p - partialY f₁ p * partialX f₂ p)

theorem jacobianForm_def (f₀ f₁ f₂ : ℝ × ℝ → ℝ) (m n : ℕ) (p : ℝ × ℝ) :
    jacobianForm f₀ f₁ f₂ m n p =
      f₀ p * (m : ℝ) * (f₁ p) ^ (m - 1) * (n : ℝ) * (f₂ p) ^ (n - 1) *
        (partialX f₁ p * partialY f₂ p - partialY f₁ p * partialX f₂ p) := by
  rw [jacobianForm]

/-- Angular contour integral $\oint_\Sigma f^m \, dg^n =
\int_0^{2\pi} f(\theta)^m \cdot n g(\theta)^{n-1} g'(\theta) \, d\theta$
(Section 2.2 Eq. 2.10, Appendix B Eq. B.1). -/
def angularContourIntegral (f g : ℝ → ℝ) (m n : ℕ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    (f θ) ^ m * ((n : ℝ) * (g θ) ^ (n - 1) * deriv g θ)

theorem angularContourIntegral_def (f g : ℝ → ℝ) (m n : ℕ) :
    angularContourIntegral f g m n =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (f θ) ^ m * ((n : ℝ) * (g θ) ^ (n - 1) * deriv g θ) := by
  rw [angularContourIntegral]

/-! ### Blurred-edge interpolation and Euler Beta function integral (Eqs. 2.11–2.12, B.9–B.10) -/

private lemma beta_nat_add_one_eq_factorial (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (n : ℝ) * ProbabilityTheory.beta (m + 1 : ℝ) (n : ℝ) =
      (m.factorial : ℝ) * (n.factorial : ℝ) / ((m + n).factorial : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  induction m, hm using Nat.le_induction with
  | base =>
    rw [Nat.cast_one, ProbabilityTheory.beta_add_one_left one_ne_zero (by positivity),
      ProbabilityTheory.beta_one_left hn_pos]
    have h1n : (1 + n).factorial = (n + 1) * n.factorial := by
      rw [add_comm, Nat.factorial_succ]
    rw [h1n, Nat.factorial_one]
    push_cast
    field_simp [hn_pos.ne', (show (n : ℝ) + 1 ≠ 0 by positivity)]
    ring
  | succ k _ ih =>
    have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k + 1 : ℝ) + 1 := by push_cast; ring
    rw [hcast, ProbabilityTheory.beta_add_one_left (by positivity) (by positivity)]
    have hmul : (n : ℝ) * ((k + 1 : ℝ) / (k + 1 + (n : ℝ)) * ProbabilityTheory.beta (k + 1) n) =
        ((k + 1 : ℝ) / (k + 1 + (n : ℝ))) * ((n : ℝ) * ProbabilityTheory.beta (k + 1) n) := by
      ring
    rw [hmul, ih]
    have hfact_k : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hfact_kn : ((k + 1 + n).factorial : ℝ) =
        ((k + 1 + n : ℕ) : ℝ) * ((k + n).factorial : ℝ) := by
      have : k + 1 + n = (k + n) + 1 := by omega
      rw [this, Nat.factorial_succ, Nat.cast_mul]
    rw [hfact_k, hfact_kn]
    push_cast
    have hkn_fact_ne : ((k + n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hkn1_ne : (k : ℝ) + 1 + (n : ℝ) ≠ 0 := by positivity
    field_simp [hkn_fact_ne, hkn1_ne]

/-- **Euler Beta integral evaluation (Appendix B, Eq. B.10)**:
$\int_0^1 (1 - t)^m \cdot n t^{n-1} \, dt = \frac{m! \, n!}{(m + n)!}$ for $m, n \ge 1$. -/
theorem integral_one_sub_pow_mul_deriv_pow_eq_factorial {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∫ t in (0 : ℝ)..1, (1 - t) ^ m * ((n : ℝ) * t ^ (n - 1))) =
      (m.factorial : ℝ) * (n.factorial : ℝ) / ((m + n).factorial : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hcongr : (∫ t in (0 : ℝ)..1, (1 - t) ^ m * ((n : ℝ) * t ^ (n - 1))) =
      (n : ℝ) * ∫ t in (0 : ℝ)..1, t ^ ((n : ℝ) - 1) * (1 - t) ^ ((m + 1 : ℝ) - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have h1 : t ^ ((n : ℝ) - 1) = t ^ (n - 1) := by
      rw [← Real.rpow_natCast, Nat.cast_sub hn, Nat.cast_one]
    have h2 : (1 - t) ^ ((m + 1 : ℝ) - 1) = (1 - t) ^ m := by
      have : (m + 1 : ℝ) - 1 = (m : ℝ) := by ring
      rw [this, Real.rpow_natCast]
    rw [h1, h2]
    ring
  rw [hcongr, TauCeti.integral_rpow_mul_one_sub_rpow hn_pos hm1_pos,
    ProbabilityTheory.beta_comm, beta_nat_add_one_eq_factorial m n hm hn]

private lemma polynomial_antideriv_one_sub_pow_mul_pow (m n : ℕ) :
    ∃ P : ℝ → ℝ, (∀ t : ℝ, HasDerivAt P ((1 - t) ^ m * ((n : ℝ) * t ^ (n - 1))) t) ∧
      P 1 - P 0 = ∫ t in (0 : ℝ)..1, (1 - t) ^ m * ((n : ℝ) * t ^ (n - 1)) := by
  let P : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, (1 - t) ^ m * ((n : ℝ) * t ^ (n - 1))
  have hcont : Continuous fun t : ℝ ↦ (1 - t) ^ m * ((n : ℝ) * t ^ (n - 1)) := by fun_prop
  refine ⟨P, fun x ↦ ?_, ?_⟩
  · exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 x)) hcont.continuousAt
  · simp [P]

/-- **Blurred-edge contour integral identity (Section 2.2 Eq. 2.12, Appendix B Eqs. B.9–B.10)**:
When $f_{\mathrm{ang}}$ and $g_{\mathrm{ang}}$ are $C^1$ (periodic) blurred indicator functions on
$[0, 2\pi]$ satisfying $g_{\mathrm{ang}}(\theta) = 0$ on $[0, \theta_1]$,
$f_{\mathrm{ang}}(\theta) + g_{\mathrm{ang}}(\theta) = 1$ on the overlap interval
$[\theta_1, \theta_2]$, $g_{\mathrm{ang}}(\theta_2) = 1$, and $f_{\mathrm{ang}}(\theta) = 0$ on
$[\theta_2, 2\pi]$ (allowing $g_{\mathrm{ang}}$ to return smoothly from $1$ to $0$ on
$[\theta_2, 2\pi]$ so both functions are $2\pi$-periodic), the angular contour integral evaluates to
$\oint_\Sigma f_{\mathrm{ang}}^m \, dg_{\mathrm{ang}}^n = \int_0^1 (1 - t)^m \, d(t^n) =
\frac{m! \, n!}{(m + n)!}$. -/
theorem blurred_edge_contour_eq_beta {f_ang g_ang : ℝ → ℝ} {θ₁ θ₂ : ℝ}
    (hθ₀ : 0 ≤ θ₁) (hθ₁₂ : θ₁ ≤ θ₂) (hθ₂ : θ₂ ≤ 2 * Real.pi)
    (hf_cont : Continuous f_ang) (hg_diff : ContDiff ℝ 1 g_ang)
    (hg_left : ∀ θ ∈ Set.Icc (0 : ℝ) θ₁, g_ang θ = 0)
    (hf_right : ∀ θ ∈ Set.Icc θ₂ (2 * Real.pi), f_ang θ = 0)
    (hg_θ₂ : g_ang θ₂ = 1)
    (hsum : ∀ θ ∈ Set.Icc θ₁ θ₂, f_ang θ + g_ang θ = 1)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    angularContourIntegral f_ang g_ang m n =
      (m.factorial : ℝ) * (n.factorial : ℝ) / ((m + n).factorial : ℝ) := by
  rw [angularContourIntegral_def]
  let φ : ℝ → ℝ := fun θ ↦ (f_ang θ) ^ m * ((n : ℝ) * (g_ang θ) ^ (n - 1) * deriv g_ang θ)
  have hg_cont : Continuous g_ang := hg_diff.continuous
  have hdg_cont : Continuous (deriv g_ang) := hg_diff.continuous_deriv le_rfl
  have hφ_cont : Continuous φ := by
    dsimp only [φ]
    fun_prop
  have hφ_int : ∀ a b : ℝ, IntervalIntegrable φ volume a b :=
    fun a b ↦ hφ_cont.intervalIntegrable a b
  have hsplit : (∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ) =
      (∫ θ in (0 : ℝ)..θ₁, φ θ) + (∫ θ in θ₁..θ₂, φ θ) +
        (∫ θ in θ₂..(2 * Real.pi), φ θ) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hφ_int 0 θ₁) (hφ_int θ₁ θ₂),
      intervalIntegral.integral_add_adjacent_intervals
        ((hφ_int 0 θ₁).trans (hφ_int θ₁ θ₂)) (hφ_int θ₂ (2 * Real.pi))]
  have hleft_zero : (∫ θ in (0 : ℝ)..θ₁, φ θ) = 0 := by
    rcases eq_or_lt_of_le hθ₀ with rfl | hθ₀_pos
    · simp
    · rw [intervalIntegral.integral_of_le hθ₀, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun θ hθ ↦ ?_
      have hderiv0 : HasDerivWithinAt g_ang 0 (Set.Ioo 0 θ₁) θ :=
        (hasDerivWithinAt_const θ (Set.Ioo 0 θ₁) (0 : ℝ)).congr
          (fun y hy ↦ hg_left y ⟨hy.1.le, hy.2.le⟩) (hg_left θ ⟨hθ.1.le, hθ.2.le⟩)
      have hd0 : deriv g_ang θ = 0 := (hderiv0.hasDerivAt (isOpen_Ioo.mem_nhds hθ)).deriv
      simp [φ, hd0]
  have hright_zero : (∫ θ in θ₂..(2 * Real.pi), φ θ) = 0 := by
    rcases eq_or_lt_of_le hθ₂ with h_eq | hθ₂_lt
    · rw [h_eq]; simp
    · rw [intervalIntegral.integral_of_le hθ₂, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun θ hθ ↦ ?_
      have hf0 : f_ang θ = 0 := hf_right θ ⟨hθ.1.le, hθ.2.le⟩
      simp [φ, hf0, zero_pow (Nat.ne_of_gt hm)]
  obtain ⟨P, hP_deriv, hP_val⟩ := polynomial_antideriv_one_sub_pow_mul_pow m n
  have hmid : (∫ θ in θ₁..θ₂, φ θ) = P (g_ang θ₂) - P (g_ang θ₁) := by
    let ψ : ℝ → ℝ := fun θ ↦
      (1 - g_ang θ) ^ m * ((n : ℝ) * (g_ang θ) ^ (n - 1)) * deriv g_ang θ
    have hψ_cont : Continuous ψ := by
      dsimp only [ψ]
      fun_prop
    have hcongr : (∫ θ in θ₁..θ₂, φ θ) = ∫ θ in θ₁..θ₂, ψ θ := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [Set.uIcc_of_le hθ₁₂] at hθ
      have hf_eq : f_ang θ = 1 - g_ang θ := eq_sub_of_add_eq (hsum θ hθ)
      dsimp only [φ, ψ]
      rw [hf_eq]
      ring
    rw [hcongr]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ ↦ (hP_deriv (g_ang θ)).comp θ
        ((hg_diff.differentiable one_ne_zero).differentiableAt.hasDerivAt))
      (hψ_cont.intervalIntegrable θ₁ θ₂)
  rw [hsplit, hleft_zero, hright_zero, zero_add, add_zero, hmid,
    hg_θ₂, hg_left θ₁ ⟨hθ₀, le_rfl⟩, hP_val,
    integral_one_sub_pow_mul_deriv_pow_eq_factorial hm hn]

/-! ### Stokes / Green reduction to boundary contour integral (Eqs. 2.10, B.1, B.7–B.8) -/

section PolarStokes

private lemma partialX_pow {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (m : ℕ) (p : ℝ × ℝ) :
    partialX (fun q ↦ (f q) ^ m) p = (m : ℝ) * (f p) ^ (m - 1) * partialX f p := by
  rw [partialX_def, partialX_def]
  have h1 : HasDerivAt (fun x : ℝ ↦ f (x, p.2)) (deriv (fun x ↦ f (x, p.2)) p.1) p.1 :=
    (hf.comp (differentiable_id.prodMk (differentiable_const p.2))).differentiableAt.hasDerivAt
  change deriv ((fun x : ℝ ↦ f (x, p.2)) ^ m) p.1 = _
  simpa [mul_assoc] using (h1.pow m).deriv

private lemma partialY_pow {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (m : ℕ) (p : ℝ × ℝ) :
    partialY (fun q ↦ (f q) ^ m) p = (m : ℝ) * (f p) ^ (m - 1) * partialY f p := by
  rw [partialY_def, partialY_def]
  have h1 : HasDerivAt (fun y : ℝ ↦ f (p.1, y)) (deriv (fun y ↦ f (p.1, y)) p.2) p.2 :=
    (hf.comp ((differentiable_const p.1).prodMk differentiable_id)).differentiableAt.hasDerivAt
  change deriv ((fun y : ℝ ↦ f (p.1, y)) ^ m) p.2 = _
  simpa [mul_assoc] using (h1.pow m).deriv

private lemma jacobianForm_one_eq_det_pow {f g : ℝ × ℝ → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (m n : ℕ) (p : ℝ × ℝ) :
    jacobianForm (fun _ ↦ 1) f g m n p =
      partialX (fun q ↦ (f q) ^ m) p * partialY (fun q ↦ (g q) ^ n) p -
        partialY (fun q ↦ (f q) ^ m) p * partialX (fun q ↦ (g q) ^ n) p := by
  rw [jacobianForm_def, partialX_pow hf, partialY_pow hf, partialX_pow hg, partialY_pow hg]
  ring

private lemma hasDerivAt_polar_r {F : ℝ × ℝ → ℝ} (hF : Differentiable ℝ F) (r θ : ℝ) :
    HasDerivAt (fun ρ : ℝ ↦ F (ρ * Real.cos θ, ρ * Real.sin θ))
      (Real.cos θ * partialX F (r * Real.cos θ, r * Real.sin θ) +
        Real.sin θ * partialY F (r * Real.cos θ, r * Real.sin θ)) r := by
  have h1 : HasDerivAt (fun ρ : ℝ ↦ (ρ * Real.cos θ, ρ * Real.sin θ))
      (Real.cos θ, Real.sin θ) r := by
    simpa using ((hasDerivAt_id r).mul_const (Real.cos θ)).prodMk
      ((hasDerivAt_id r).mul_const (Real.sin θ))
  have h2 : HasDerivAt (fun ρ : ℝ ↦ F (ρ * Real.cos θ, ρ * Real.sin θ))
      (fderiv ℝ F (r * Real.cos θ, r * Real.sin θ) (Real.cos θ, Real.sin θ)) r :=
    hF.differentiableAt.hasFDerivAt.comp_hasDerivAt r h1
  refine h2.congr_deriv ?_
  have hvec : (Real.cos θ, Real.sin θ) =
      Real.cos θ • ((1 : ℝ), (0 : ℝ)) + Real.sin θ • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← partialX_eq_fderiv hF, ← partialY_eq_fderiv hF]

private lemma hasDerivAt_polar_theta {F : ℝ × ℝ → ℝ} (hF : Differentiable ℝ F) (r θ : ℝ) :
    HasDerivAt (fun φ : ℝ ↦ F (r * Real.cos φ, r * Real.sin φ))
      (-r * Real.sin θ * partialX F (r * Real.cos θ, r * Real.sin θ) +
        r * Real.cos θ * partialY F (r * Real.cos θ, r * Real.sin θ)) θ := by
  have h1 : HasDerivAt (fun φ : ℝ ↦ (r * Real.cos φ, r * Real.sin φ))
      (-r * Real.sin θ, r * Real.cos θ) θ := by
    have hc : HasDerivAt (fun φ : ℝ ↦ r * Real.cos φ) (-r * Real.sin θ) θ := by
      simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos θ).const_mul r
    have hs : HasDerivAt (fun φ : ℝ ↦ r * Real.sin φ) (r * Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).const_mul r
    exact hc.prodMk hs
  have h2 : HasDerivAt (fun φ : ℝ ↦ F (r * Real.cos φ, r * Real.sin φ))
      (fderiv ℝ F (r * Real.cos θ, r * Real.sin θ) (-r * Real.sin θ, r * Real.cos θ)) θ :=
    hF.differentiableAt.hasFDerivAt.comp_hasDerivAt θ h1
  refine h2.congr_deriv ?_
  have hvec : (-r * Real.sin θ, r * Real.cos θ) =
      (-r * Real.sin θ) • ((1 : ℝ), (0 : ℝ)) + (r * Real.cos θ) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← partialX_eq_fderiv hF, ← partialY_eq_fderiv hF]

private lemma polar_det_eq_r_mul_det {F G : ℝ × ℝ → ℝ}
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ G) (r θ : ℝ) :
    deriv (fun ρ ↦ F (ρ * Real.cos θ, ρ * Real.sin θ)) r *
        deriv (fun φ ↦ G (r * Real.cos φ, r * Real.sin φ)) θ -
      deriv (fun φ ↦ F (r * Real.cos φ, r * Real.sin φ)) θ *
        deriv (fun ρ ↦ G (ρ * Real.cos θ, ρ * Real.sin θ)) r =
      r * (partialX F (r * Real.cos θ, r * Real.sin θ) *
          partialY G (r * Real.cos θ, r * Real.sin θ) -
        partialY F (r * Real.cos θ, r * Real.sin θ) *
          partialX G (r * Real.cos θ, r * Real.sin θ)) := by
  rw [(hasDerivAt_polar_r hF r θ).deriv, (hasDerivAt_polar_theta hG r θ).deriv,
    (hasDerivAt_polar_theta hF r θ).deriv, (hasDerivAt_polar_r hG r θ).deriv]
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  calc
    (Real.cos θ * partialX F (r * Real.cos θ, r * Real.sin θ) +
        Real.sin θ * partialY F (r * Real.cos θ, r * Real.sin θ)) *
      (-r * Real.sin θ * partialX G (r * Real.cos θ, r * Real.sin θ) +
        r * Real.cos θ * partialY G (r * Real.cos θ, r * Real.sin θ)) -
    (-r * Real.sin θ * partialX F (r * Real.cos θ, r * Real.sin θ) +
        r * Real.cos θ * partialY F (r * Real.cos θ, r * Real.sin θ)) *
      (Real.cos θ * partialX G (r * Real.cos θ, r * Real.sin θ) +
        Real.sin θ * partialY G (r * Real.cos θ, r * Real.sin θ))
      = r * (Real.cos θ ^ 2 + Real.sin θ ^ 2) *
          (partialX F (r * Real.cos θ, r * Real.sin θ) *
              partialY G (r * Real.cos θ, r * Real.sin θ) -
            partialY F (r * Real.cos θ, r * Real.sin θ) *
              partialX G (r * Real.cos θ, r * Real.sin θ)) := by ring
    _ = r * (partialX F (r * Real.cos θ, r * Real.sin θ) *
          partialY G (r * Real.cos θ, r * Real.sin θ) -
        partialY F (r * Real.cos θ, r * Real.sin θ) *
          partialX G (r * Real.cos θ, r * Real.sin θ)) := by rw [hsc, mul_one]

private lemma jacobianForm_eq_zero_of_stable_polar {f₀ f g : ℝ × ℝ → ℝ}
    {f_ang g_ang : ℝ → ℝ} {R : ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hf_asymp : HasStableAngularAsymptotics f R f_ang)
    (hg_asymp : HasStableAngularAsymptotics g R g_ang)
    (m n : ℕ) {r θ : ℝ} (hr : R < r) :
    jacobianForm f₀ f g m n (r * Real.cos θ, r * Real.sin θ) = 0 := by
  have hfr : deriv (fun ρ ↦ f (ρ * Real.cos θ, ρ * Real.sin θ)) r = 0 := by
    have h1 : HasDerivWithinAt (fun ρ ↦ f (ρ * Real.cos θ, ρ * Real.sin θ)) 0 (Set.Ioi R) r :=
      (hasDerivWithinAt_const r (Set.Ioi R) (f_ang θ)).congr
        (fun ρ hρ ↦ hf_asymp.apply hρ) (hf_asymp.apply hr)
    exact (h1.hasDerivAt (isOpen_Ioi.mem_nhds hr)).deriv
  have hgr : deriv (fun ρ ↦ g (ρ * Real.cos θ, ρ * Real.sin θ)) r = 0 := by
    have h1 : HasDerivWithinAt (fun ρ ↦ g (ρ * Real.cos θ, ρ * Real.sin θ)) 0 (Set.Ioi R) r :=
      (hasDerivWithinAt_const r (Set.Ioi R) (g_ang θ)).congr
        (fun ρ hρ ↦ hg_asymp.apply hρ) (hg_asymp.apply hr)
    exact (h1.hasDerivAt (isOpen_Ioi.mem_nhds hr)).deriv
  rw [(hasDerivAt_polar_r hf r θ).deriv] at hfr
  rw [(hasDerivAt_polar_r hg r θ).deriv] at hgr
  set p := (r * Real.cos θ, r * Real.sin θ)
  have hdet : partialX f p * partialY g p - partialY f p * partialX g p = 0 := by
    by_cases hcos : Real.cos θ = 0
    · have hsin : Real.sin θ ≠ 0 := by
        intro hsin
        have := Real.cos_sq_add_sin_sq θ
        rw [hcos, hsin] at this
        norm_num at this
      rw [hcos, zero_mul, zero_add] at hfr hgr
      have hfy : partialY f p = 0 := (mul_eq_zero.mp hfr).resolve_left hsin
      have hgy : partialY g p = 0 := (mul_eq_zero.mp hgr).resolve_left hsin
      rw [hfy, hgy]
      ring
    · have hmul : Real.cos θ * (partialX f p * partialY g p - partialY f p * partialX g p) = 0 := by
        calc
          Real.cos θ * (partialX f p * partialY g p - partialY f p * partialX g p)
            = (Real.cos θ * partialX f p + Real.sin θ * partialY f p) * partialY g p -
                (Real.cos θ * partialX g p + Real.sin θ * partialY g p) * partialY f p := by ring
          _ = 0 * partialY g p - 0 * partialY f p := by rw [hfr, hgr]
          _ = 0 := by ring
      exact (mul_eq_zero.mp hmul).resolve_left hcos
  rw [jacobianForm_def, hdet, mul_zero]

private lemma jacobianForm_eq_zero_of_radius_gt {f₀ f g : ℝ × ℝ → ℝ}
    {f_ang g_ang : ℝ → ℝ} {R : ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hf_asymp : HasStableAngularAsymptotics f R f_ang)
    (hg_asymp : HasStableAngularAsymptotics g R g_ang)
    (m n : ℕ) {p : ℝ × ℝ} (hp : R < Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) :
    jacobianForm f₀ f g m n p = 0 := by
  set r := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
  set z : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  have hnorm : ‖z‖ = r := by
    rw [Complex.norm_def, Complex.normSq_add_mul_I]
  have hp1 : r * Real.cos (Complex.arg z) = p.1 := by
    have h := Complex.norm_mul_cos_arg z
    rw [hnorm] at h
    simpa [z] using h
  have hp2 : r * Real.sin (Complex.arg z) = p.2 := by
    have h := Complex.norm_mul_sin_arg z
    rw [hnorm] at h
    simpa [z] using h
  have hpeq : (r * Real.cos (Complex.arg z), r * Real.sin (Complex.arg z)) = p :=
    Prod.ext hp1 hp2
  rw [← hpeq]
  exact jacobianForm_eq_zero_of_stable_polar hf hg hf_asymp hg_asymp m n hp

private lemma continuous_partialX_of_contDiff_one {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (partialX f) := by
  have hf1 : Differentiable ℝ f := hf.differentiable one_ne_zero
  have heq : partialX f = fun p ↦ fderiv ℝ f p (1, 0) := funext (partialX_eq_fderiv hf1)
  rw [heq]
  have hf' : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  exact hf'.clm_apply continuous_const

private lemma continuous_partialY_of_contDiff_one {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (partialY f) := by
  have hf1 : Differentiable ℝ f := hf.differentiable one_ne_zero
  have heq : partialY f = fun p ↦ fderiv ℝ f p (0, 1) := funext (partialY_eq_fderiv hf1)
  rw [heq]
  have hf' : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  exact hf'.clm_apply continuous_const

private lemma polar_mixed_partial_identity {F G : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (R' : ℝ) (hR' : 0 < R') :
    (∫ p in Set.Ioo (0 : ℝ) R' ×ˢ Set.Ioo (-Real.pi) Real.pi,
        p.1 * (partialX F (p.1 * Real.cos p.2, p.1 * Real.sin p.2) *
            partialY G (p.1 * Real.cos p.2, p.1 * Real.sin p.2) -
          partialY F (p.1 * Real.cos p.2, p.1 * Real.sin p.2) *
            partialX G (p.1 * Real.cos p.2, p.1 * Real.sin p.2))) =
      ∫ θ in (-Real.pi)..Real.pi,
        F (R' * Real.cos θ, R' * Real.sin θ) *
          deriv (fun φ ↦ G (R' * Real.cos φ, R' * Real.sin φ)) θ := by
  have hF1 : Differentiable ℝ F := hF.differentiable (by decide)
  have hG1 : Differentiable ℝ G := hG.differentiable (by decide)
  let Fp : ℝ × ℝ → ℝ := fun p ↦ F (p.1 * Real.cos p.2, p.1 * Real.sin p.2)
  let Gp : ℝ × ℝ → ℝ := fun p ↦ G (p.1 * Real.cos p.2, p.1 * Real.sin p.2)
  have hFp : ContDiff ℝ 2 Fp :=
    hF.comp ((contDiff_fst.mul (Real.contDiff_cos.comp contDiff_snd)).prodMk
      (contDiff_fst.mul (Real.contDiff_sin.comp contDiff_snd)))
  have hGp : ContDiff ℝ 2 Gp :=
    hG.comp ((contDiff_fst.mul (Real.contDiff_cos.comp contDiff_snd)).prodMk
      (contDiff_fst.mul (Real.contDiff_sin.comp contDiff_snd)))
  let A : ℝ × ℝ → ℝ := fun p ↦ Fp p * partialY Gp p
  let B : ℝ × ℝ → ℝ := fun p ↦ Fp p * partialX Gp p
  have hA_cont : ContDiff ℝ 1 A :=
    (hFp.of_le (by decide)).mul (contDiff_partialY hGp)
  have hB_cont : ContDiff ℝ 1 B :=
    (hFp.of_le (by decide)).mul (contDiff_partialX hGp)
  have hidentity : ∀ p : ℝ × ℝ,
      p.1 * (partialX F (p.1 * Real.cos p.2, p.1 * Real.sin p.2) *
          partialY G (p.1 * Real.cos p.2, p.1 * Real.sin p.2) -
        partialY F (p.1 * Real.cos p.2, p.1 * Real.sin p.2) *
          partialX G (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) =
      partialX A p - partialY B p := by
    intro p
    rw [← polar_det_eq_r_mul_det hF1 hG1 p.1 p.2]
    have hFp1 : Differentiable ℝ Fp := hFp.differentiable (by decide)
    have hGp1 : Differentiable ℝ Gp := hGp.differentiable (by decide)
    have hGpX : Differentiable ℝ (partialX Gp) := (contDiff_partialX hGp).differentiable one_ne_zero
    have hGpY : Differentiable ℝ (partialY Gp) := (contDiff_partialY hGp).differentiable one_ne_zero
    have hAX : partialX A p = partialX Fp p * partialY Gp p + Fp p * partialX (partialY Gp) p := by
      rw [partialX_def]
      have h1 : HasDerivAt (fun r ↦ Fp (r, p.2)) (partialX Fp p) p.1 := by
        rw [partialX_def]
        exact (hFp1.comp
          (differentiable_id.prodMk (differentiable_const p.2))).differentiableAt.hasDerivAt
      have h2 : HasDerivAt (fun r ↦ partialY Gp (r, p.2)) (partialX (partialY Gp) p) p.1 := by
        rw [partialX_def]
        exact (hGpY.comp
          (differentiable_id.prodMk (differentiable_const p.2))).differentiableAt.hasDerivAt
      exact (h1.mul h2).deriv
    have hBY : partialY B p = partialY Fp p * partialX Gp p + Fp p * partialY (partialX Gp) p := by
      rw [partialY_def]
      have h1 : HasDerivAt (fun θ ↦ Fp (p.1, θ)) (partialY Fp p) p.2 := by
        rw [partialY_def]
        exact (hFp1.comp
          ((differentiable_const p.1).prodMk differentiable_id)).differentiableAt.hasDerivAt
      have h2 : HasDerivAt (fun θ ↦ partialX Gp (p.1, θ)) (partialY (partialX Gp) p) p.2 := by
        rw [partialY_def]
        exact (hGpX.comp
          ((differentiable_const p.1).prodMk differentiable_id)).differentiableAt.hasDerivAt
      exact (h1.mul h2).deriv
    rw [hAX, hBY, partialXY_eq_partialYX hGp p]
    simp only [partialX_def, partialY_def]
    dsimp only [Fp, Gp]
    ring
  let S := Set.Ioo (0 : ℝ) R' ×ˢ Set.Ioo (-Real.pi) Real.pi
  let K := Set.Icc (0 : ℝ) R' ×ˢ Set.Icc (-Real.pi) Real.pi
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hSK : S ⊆ K := Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
  have hpxA_int : IntegrableOn (partialX A) S :=
    ((continuous_partialX_of_contDiff_one hA_cont).continuousOn.integrableOn_compact
      hK_comp).mono_set hSK
  have hpyB_int : IntegrableOn (partialY B) S :=
    ((continuous_partialY_of_contDiff_one hB_cont).continuousOn.integrableOn_compact
      hK_comp).mono_set hSK
  have hcongr : (∫ p in S,
      p.1 * (partialX F (p.1 * Real.cos p.2, p.1 * Real.sin p.2) *
          partialY G (p.1 * Real.cos p.2, p.1 * Real.sin p.2) -
        partialY F (p.1 * Real.cos p.2, p.1 * Real.sin p.2) *
          partialX G (p.1 * Real.cos p.2, p.1 * Real.sin p.2))) =
      (∫ p in S, partialX A p) - (∫ p in S, partialY B p) := by
    rw [← MeasureTheory.integral_sub hpxA_int hpyB_int]
    exact MeasureTheory.setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
      fun p _ ↦ hidentity p
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hintA : (∫ p in S, partialX A p) =
      ∫ θ in (-Real.pi)..Real.pi,
        F (R' * Real.cos θ, R' * Real.sin θ) *
          deriv (fun φ ↦ G (R' * Real.cos φ, R' * Real.sin φ)) θ := by
    have h1 : (∫ p in S, partialX A p) =
        ∫ θ in Set.Ioo (-Real.pi) Real.pi, ∫ r in Set.Ioo (0 : ℝ) R', partialX A (r, θ) := by
      rw [MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict,
        MeasureTheory.integral_prod_symm (fun p ↦ partialX A p) (by
          rwa [MeasureTheory.Measure.prod_restrict, ← MeasureTheory.Measure.volume_eq_prod])]
    rw [h1, ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR'.le]
    have hcont_r : Continuous fun r : ℝ ↦ partialX A (r, θ) :=
      (continuous_partialX_of_contDiff_one hA_cont).comp (continuous_id.prodMk continuous_const)
    have hftc : (∫ r in (0 : ℝ)..R', partialX A (r, θ)) = A (R', θ) - A (0, θ) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r ↦ A (r, θ)) (fun r _ ↦ ?_)
        (hcont_r.intervalIntegrable 0 R')
      rw [partialX_def]
      exact ((hA_cont.differentiable one_ne_zero).comp
        (differentiable_id.prodMk (differentiable_const θ))).differentiableAt.hasDerivAt
    have hA0 : A (0, θ) = 0 := by
      have hg0 : partialY Gp (0, θ) = 0 := by
        rw [partialY_def]
        have hconst : (fun φ : ℝ ↦ Gp (0, φ)) = fun _ ↦ G (0, 0) := by
          ext φ; simp [Gp]
        rw [hconst, deriv_const]
      simp [A, hg0]
    rw [hftc, hA0, sub_zero]
    dsimp only [A, Fp, Gp]
    rw [partialY_def]
  have hintB : (∫ p in S, partialY B p) = 0 := by
    have h1 : (∫ p in S, partialY B p) =
        ∫ r in Set.Ioo (0 : ℝ) R', ∫ θ in Set.Ioo (-Real.pi) Real.pi, partialY B (r, θ) := by
      rw [MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict,
        MeasureTheory.integral_prod (fun p ↦ partialY B p) (by
          rwa [MeasureTheory.Measure.prod_restrict, ← MeasureTheory.Measure.volume_eq_prod])]
    rw [h1]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun r _ ↦ ?_
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi]
    have hcont_th : Continuous fun θ : ℝ ↦ partialY B (r, θ) :=
      (continuous_partialY_of_contDiff_one hB_cont).comp ((continuous_const).prodMk continuous_id)
    have hftc : (∫ θ in (-Real.pi)..Real.pi, partialY B (r, θ)) =
        B (r, Real.pi) - B (r, -Real.pi) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ ↦ B (r, θ)) (fun θ _ ↦ ?_)
        (hcont_th.intervalIntegrable (-Real.pi) Real.pi)
      rw [partialY_def]
      exact ((hB_cont.differentiable one_ne_zero).comp
        ((differentiable_const r).prodMk differentiable_id)).differentiableAt.hasDerivAt
    have hper : B (r, Real.pi) = B (r, -Real.pi) := by
      have hFp_per : Fp (r, Real.pi) = Fp (r, -Real.pi) := by
        simp [Fp, Real.cos_neg, Real.sin_neg]
      have hGpX_per : partialX Gp (r, Real.pi) = partialX Gp (r, -Real.pi) := by
        rw [partialX_def, partialX_def]
        have hfun : (fun ρ : ℝ ↦ Gp (ρ, Real.pi)) = fun ρ ↦ Gp (ρ, -Real.pi) := by
          ext ρ; simp [Gp, Real.cos_neg, Real.sin_neg]
        rw [hfun]
      simp [B, hFp_per, hGpX_per]
    rw [hftc, hper, sub_self]
  rw [hcongr, hintA, hintB, sub_zero]

/-- **Stokes / Green reduction of the bulk Jacobian integral to the boundary contour integral**
(Section 2.2 Eq. 2.10 & Appendix B Eqs. B.1, B.7–B.8):
For $C^2$ functions $f, g : \mathbb{R}^2 \to \mathbb{R}$ with stable angular asymptotics
$f(r \cos \theta, r \sin \theta) = f_{\mathrm{ang}}(\theta)$ and
$g(r \cos \theta, r \sin \theta) = g_{\mathrm{ang}}(\theta)$ outside radius $R$, the bulk
two-form integral over the disk of radius $R$ equals the angular contour integral
$\oint_\Sigma f_{\mathrm{ang}}^m \, dg_{\mathrm{ang}}^n$ for all $m, n \in \mathbb{N}$. -/
theorem stokes_disk_jacobian_eq_angularContour
    {f g : ℝ × ℝ → ℝ} {f_ang g_ang : ℝ → ℝ} {R : ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hgang : ContDiff ℝ 1 g_ang)
    (hf_asymp : HasStableAngularAsymptotics f R f_ang)
    (hg_asymp : HasStableAngularAsymptotics g R g_ang) (m n : ℕ) :
    (∫ p in Metric.closedBall (0 : ℝ × ℝ) R, jacobianForm (fun _ ↦ 1) f g m n p) =
      angularContourIntegral f_ang g_ang m n := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by decide)
  have hg1 : Differentiable ℝ g := hg.differentiable (by decide)
  let J : ℝ × ℝ → ℝ := jacobianForm (fun _ ↦ 1) f g m n
  have hJ_zero : ∀ p : ℝ × ℝ, R < Real.sqrt (p.1 ^ 2 + p.2 ^ 2) → J p = 0 :=
    fun p hp ↦ jacobianForm_eq_zero_of_radius_gt hf1 hg1 hf_asymp hg_asymp m n hp
  have hball_eq_univ : (∫ p in Metric.closedBall (0 : ℝ × ℝ) R, J p) = ∫ p : ℝ × ℝ, J p := by
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ ?_
    apply hJ_zero
    by_contra hle
    push Not at hle
    apply hp
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    constructor
    · calc |p.1| = Real.sqrt (p.1 ^ 2) := (Real.sqrt_sq_eq_abs p.1).symm
        _ ≤ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg p.2])
        _ ≤ R := hle
    · calc |p.2| = Real.sqrt (p.2 ^ 2) := (Real.sqrt_sq_eq_abs p.2).symm
        _ ≤ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg p.1])
        _ ≤ R := hle
  set R' : ℝ := max R 0 + 1
  have hR' : 0 < R' := by linarith [le_max_right R 0]
  have hRR' : R < R' := by linarith [le_max_left R 0]
  let S := Set.Ioo (0 : ℝ) R' ×ˢ Set.Ioo (-Real.pi) Real.pi
  have hpolar : (∫ p : ℝ × ℝ, J p) =
      ∫ q in S, q.1 * J (q.1 * Real.cos q.2, q.1 * Real.sin q.2) := by
    rw [← integral_comp_polarCoord_symm J, polarCoord_target]
    have hS_sub : S ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi :=
      Set.prod_mono Set.Ioo_subset_Ioi_self Set.Subset.rfl
    have hS_meas : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
    have hT_meas : MeasurableSet (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
      measurableSet_Ioi.prod measurableSet_Ioo
    rw [← MeasureTheory.integral_indicator hT_meas, ← MeasureTheory.integral_indicator hS_meas]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
    by_cases hqS : q ∈ S
    · rw [Set.indicator_of_mem hqS, Set.indicator_of_mem (hS_sub hqS), polarCoord_symm_apply,
        smul_eq_mul]
    · rw [Set.indicator_of_notMem hqS]
      by_cases hqT : q ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi
      · rw [Set.indicator_of_mem hqT, polarCoord_symm_apply, smul_eq_mul]
        have hr_gt : R < q.1 := by
          by_contra hr_le
          push Not at hr_le
          exact hqS ⟨⟨hqT.1, lt_of_le_of_lt hr_le hRR'⟩, hqT.2⟩
        dsimp only [J]
        rw [jacobianForm_eq_zero_of_stable_polar hf1 hg1 hf_asymp hg_asymp m n hr_gt, mul_zero]
      · rw [Set.indicator_of_notMem hqT]
  have hcongr_S :
      (∫ q in S, q.1 * J (q.1 * Real.cos q.2, q.1 * Real.sin q.2)) =
      ∫ θ in (-Real.pi)..Real.pi,
        ((f (R' * Real.cos θ, R' * Real.sin θ)) ^ m) *
          deriv (fun φ ↦ (g (R' * Real.cos φ, R' * Real.sin φ)) ^ n) θ := by
    have h1 : (∫ q in S, q.1 * J (q.1 * Real.cos q.2, q.1 * Real.sin q.2)) =
        ∫ q in S, q.1 *
          (partialX (fun p ↦ (f p) ^ m) (q.1 * Real.cos q.2, q.1 * Real.sin q.2) *
            partialY (fun p ↦ (g p) ^ n) (q.1 * Real.cos q.2, q.1 * Real.sin q.2) -
          partialY (fun p ↦ (f p) ^ m) (q.1 * Real.cos q.2, q.1 * Real.sin q.2) *
            partialX (fun p ↦ (g p) ^ n) (q.1 * Real.cos q.2, q.1 * Real.sin q.2)) := by
      refine MeasureTheory.setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
        fun q _ ↦ ?_
      dsimp only [J]
      rw [jacobianForm_one_eq_det_pow hf1 hg1]
    rw [h1]
    exact polar_mixed_partial_identity (hf.pow m) (hg.pow n) R' hR'
  have hbnd_congr :
      (∫ θ in (-Real.pi)..Real.pi,
        ((f (R' * Real.cos θ, R' * Real.sin θ)) ^ m) *
          deriv (fun φ ↦ (g (R' * Real.cos φ, R' * Real.sin φ)) ^ n) θ) =
      ∫ θ in (-Real.pi)..Real.pi,
        (f_ang θ) ^ m * ((n : ℝ) * (g_ang θ) ^ (n - 1) * deriv g_ang θ) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hfeq : f (R' * Real.cos θ, R' * Real.sin θ) = f_ang θ := hf_asymp.apply hRR'
    have hgeq : (fun φ ↦ (g (R' * Real.cos φ, R' * Real.sin φ)) ^ n) =
        fun φ ↦ (g_ang φ) ^ n := by
      ext φ; rw [hg_asymp.apply hRR']
    have hderiv_g : deriv (fun φ ↦ (g_ang φ) ^ n) θ =
        (n : ℝ) * (g_ang θ) ^ (n - 1) * deriv g_ang θ := by
      have hd : HasDerivAt (fun φ ↦ (g_ang φ) ^ n)
          ((n : ℝ) * (g_ang θ) ^ (n - 1) * deriv g_ang θ) θ :=
        ((hgang.differentiable one_ne_zero).differentiableAt.hasDerivAt).pow n
      exact hd.deriv
    rw [hfeq, hgeq, hderiv_g]
  have hper : Function.Periodic
      (fun θ ↦ (f_ang θ) ^ m * ((n : ℝ) * (g_ang θ) ^ (n - 1) * deriv g_ang θ))
      (2 * Real.pi) := by
    intro θ
    have hfp := hf_asymp.periodic θ
    have hgp := hg_asymp.periodic θ
    have hdgp : deriv g_ang (θ + 2 * Real.pi) = deriv g_ang θ := by
      have h1 : HasDerivAt (fun φ ↦ g_ang (φ + 2 * Real.pi)) (deriv g_ang (θ + 2 * Real.pi)) θ := by
        have hcomp := ((hgang.differentiable one_ne_zero).differentiableAt.hasDerivAt).comp θ
          ((hasDerivAt_id θ).add_const (2 * Real.pi))
        simpa [Function.comp_def] using hcomp
      have hfun : (fun φ ↦ g_ang (φ + 2 * Real.pi)) = g_ang := funext hg_asymp.periodic
      rw [hfun] at h1
      exact h1.unique ((hgang.differentiable one_ne_zero).differentiableAt.hasDerivAt)
    dsimp only
    rw [hfp, hgp, hdgp]
  have hshift :
      (∫ θ in (-Real.pi)..Real.pi,
        (f_ang θ) ^ m * ((n : ℝ) * (g_ang θ) ^ (n - 1) * deriv g_ang θ)) =
      angularContourIntegral f_ang g_ang m n := by
    rw [angularContourIntegral_def]
    have hpi2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
    have h02 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
    have h := hper.intervalIntegral_add_eq (-Real.pi) 0
    simpa [hpi2, h02] using h
  rw [hball_eq_univ, hpolar, hcongr_S, hbnd_congr, hshift]

end PolarStokes


end Papers.arxiv_2211_04510
