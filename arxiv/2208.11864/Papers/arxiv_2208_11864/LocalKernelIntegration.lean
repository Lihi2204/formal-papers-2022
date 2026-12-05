/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Navas, Ebner Pineda, Wilfredo O.
   Urbina, "Boundedness of the Gaussian Riesz Potentials on Gaussian variable Lebesgue spaces",
   arXiv:2208.11864, https://arxiv.org/abs/2208.11864. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11864.KernelRepresentation

/-!
# Integrated Local Hyperbolic-Ball Kernel Bound

Formalizes the local hyperbolic-ball kernel kernels $\mathcal{K}_2$ and $\mathcal{K}_3$ together
with the integrated local kernel bound from Section 2 (lines 382–476) of Navas, Pineda, and
Urbina (`arXiv:2208.11864`):

- `localKernelK2`, `localKernelK3`: the local convolution kernel $\mathcal{K}_2$ and singular
  majorant kernel $\mathcal{K}_3$, with nonnegativity `localKernelK2_nonneg` and
  `localKernelK3_nonneg`.
- `local_gaussianRieszKernel_bound`: for $d \ge 1$, $\beta > 0$, $y \in B_h(x)$, and $x \ne y$,
  $|N_{\beta/2}(x, y)| \le C (\mathcal{K}_3(x, y) + \mathcal{K}_2(x - y))$.

## Main declarations

- `Papers.«arxiv-2208.11864».localKernelK2`,
  `Papers.«arxiv-2208.11864».localKernelK3`,
  `Papers.«arxiv-2208.11864».localKernelK2_nonneg`,
  `Papers.«arxiv-2208.11864».localKernelK3_nonneg`,
  `Papers.«arxiv-2208.11864».local_gaussianRieszKernel_bound`.

## Source correspondence

- `main.tex`:
  - Lines 382–476: `localKernelK2`, `localKernelK3`, `localKernelK2_nonneg`,
    `localKernelK3_nonneg`, `local_gaussianRieszKernel_bound`.
-/

public section

namespace Papers.arxiv_2208_11864

open MeasureTheory Set Filter Topology

section LocalKernelIntegration

/-- Auxiliary local convolution kernel
$\mathcal{K}_2(z) = \int_0^1 (-\log\sqrt{1 - u})^{\beta/2 - 1}
\frac{e^{-\|z\|^2 / (2u)}}{u^{d/2}}\,du$ (Section 2, line 441). -/
@[expose] noncomputable def localKernelK2 (d : ℕ) (β : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ u in Set.Ioo (0 : ℝ) 1,
    (-Real.log (Real.sqrt (1 - u))) ^ (β / 2 - 1) *
      (Real.exp (-‖z‖ ^ 2 / (2 * u)) / u ^ ((d : ℝ) / 2))

/-- Definitional unfolding of `localKernelK2`. -/
lemma localKernelK2_def (d : ℕ) (β : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    localKernelK2 d β z =
      ∫ u in Set.Ioo (0 : ℝ) 1,
        (-Real.log (Real.sqrt (1 - u))) ^ (β / 2 - 1) *
          (Real.exp (-‖z‖ ^ 2 / (2 * u)) / u ^ ((d : ℝ) / 2)) := rfl

/-- Local singular majorant kernel $\mathcal{K}_3(x, y) = \frac{\|x\| + 1}{\|x - y\|^{d - 1}}$
(Section 2, line 476). -/
@[expose] noncomputable def localKernelK3 (d : ℕ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (‖x‖ + 1) / ‖x - y‖ ^ ((d : ℝ) - 1)

/-- Definitional unfolding of `localKernelK3`. -/
lemma localKernelK3_def (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    localKernelK3 d x y = (‖x‖ + 1) / ‖x - y‖ ^ ((d : ℝ) - 1) := rfl

/-- Nonnegativity of `localKernelK2`. -/
lemma localKernelK2_nonneg (d : ℕ) (β : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    0 ≤ localKernelK2 d β z := by
  rw [localKernelK2_def]
  exact setIntegral_nonneg measurableSet_Ioo fun u hu ↦
    mul_nonneg (Real.rpow_nonneg (log_sqrt_one_sub_pos hu.1 hu.2).le _)
      (div_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.1.le _))

/-- Nonnegativity of `localKernelK3`. -/
lemma localKernelK3_nonneg (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ localKernelK3 d x y := by
  rw [localKernelK3_def]
  exact div_nonneg (by linarith [norm_nonneg x]) (Real.rpow_nonneg (norm_nonneg _) _)

private lemma integrable_G2_weight {β : ℝ} (hβ : 0 < β) :
    Integrable (fun u : ℝ ↦ (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / Real.sqrt u)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have hint_gamma := integrable_gamma_neg_log_sqrt (γ := β / 2) (by linarith)
  have hsub_h1 : Set.Ioo ((1 : ℝ) / 2) 1 ⊆ Set.Ioo (0 : ℝ) 1 :=
    Set.Ioo_subset_Ioo (by norm_num) le_rfl
  refine integrable_Ioo_split_half
    ((continuousOn_neg_log_sqrt_rpow (β / 2)).div (continuous_id.sqrt).continuousOn
      fun u (hu : u ∈ Set.Ioo (0 : ℝ) 1) ↦ (Real.sqrt_pos.mpr hu.1).ne')
    (fun u hu ↦ div_nonneg (Real.rpow_nonneg (log_sqrt_one_sub_pos hu.1 hu.2).le _)
      (Real.sqrt_nonneg _))
    (lemma_log_sqrt_integral_zero_half hβ)
    ((hint_gamma.mono_measure (Measure.restrict_mono hsub_h1 le_rfl)).const_mul (Real.sqrt 2))
    (fun u hu ↦ by
      have hL := (log_sqrt_one_sub_pos hu.1 (hu.2.trans (by norm_num))).le
      have hu_le_sqrt : u ≤ Real.sqrt u := by
        calc u = Real.sqrt (u ^ 2) := (Real.sqrt_sq hu.1.le).symm
          _ ≤ Real.sqrt u := Real.sqrt_le_sqrt (by nlinarith [hu.1, hu.2])
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hL _) hu.1 hu_le_sqrt)
    (fun u hu ↦ by
      have hu1 : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le (by norm_num) hu.1, hu.2⟩
      have hL := (log_sqrt_one_sub_pos hu1.1 hu1.2).le
      have hsqrt_ge : 1 / Real.sqrt 2 ≤ Real.sqrt u := by
        rw [one_div, ← Real.sqrt_inv]; exact Real.sqrt_le_sqrt (by norm_num; linarith [hu.1])
      calc _ ≤ (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / (1 / Real.sqrt 2) :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hL _) (by positivity) hsqrt_ge
        _ = Real.sqrt 2 * (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) := by
            rw [one_div, div_inv_eq_mul, mul_comm])

private lemma local_exp_tail_rpow_half_bound {d : ℕ} [NeZero d] {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : EuclideanSpace ℝ (Fin d), z ≠ 0 →
      ∫ u in Set.Ioo (0 : ℝ) 1,
        (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) *
          (Real.exp (-‖z‖ ^ 2 / (2 * u)) / u ^ ((d : ℝ) / 2)) ≤
      C / ‖z‖ ^ ((d : ℝ) - 1) := by
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  obtain ⟨C₁, hC₁, hdec⟩ := exp_rpow_mul_exp_neg_sq_le (α := (d : ℝ) - 1) (c := 1 / 2)
    (sub_nonneg.mpr hd_ge1) (by norm_num)
  let I_g2 : ℝ :=
    ∫ u in Set.Ioo (0 : ℝ) 1, (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / Real.sqrt u
  have hint_w := integrable_G2_weight hβ
  have hI_nn : 0 ≤ I_g2 := setIntegral_nonneg measurableSet_Ioo fun u hu ↦
    div_nonneg (Real.rpow_nonneg (log_sqrt_one_sub_pos hu.1 hu.2).le _) (Real.sqrt_nonneg _)
  refine ⟨C₁ * max 1 I_g2, by positivity, fun z hz ↦ ?_⟩
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hpt : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) *
        (Real.exp (-‖z‖ ^ 2 / (2 * u)) / u ^ ((d : ℝ) / 2)) ≤
      (C₁ / ‖z‖ ^ ((d : ℝ) - 1)) * ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / Real.sqrt u) := by
    intro u hu; have hu0 : 0 < u := hu.1; have hsqrt_u := Real.sqrt_pos.mpr hu0
    have hL := (log_sqrt_one_sub_pos hu.1 hu.2).le
    have h2 := hdec (‖z‖ / Real.sqrt u) (by positivity)
    rw [div_pow, Real.sq_sqrt hu0.le,
      show -(1 / 2 : ℝ) * (‖z‖ ^ 2 / u) = -‖z‖ ^ 2 / (2 * u) by ring,
      Real.div_rpow hz_pos.le hsqrt_u.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hu0.le,
      show ((1 : ℝ) / 2) * ((d : ℝ) - 1) = ((d : ℝ) - 1) / 2 by ring] at h2
    have hupow : u ^ ((d : ℝ) / 2) = u ^ (((d : ℝ) - 1) / 2) * Real.sqrt u := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hu0]; congr 1; ring
    have hzpow : 0 < ‖z‖ ^ ((d : ℝ) - 1) := Real.rpow_pos_of_pos hz_pos _
    have hupow1 : 0 < u ^ (((d : ℝ) - 1) / 2) := Real.rpow_pos_of_pos hu0 _
    have hfrac : Real.exp (-‖z‖ ^ 2 / (2 * u)) / u ^ ((d : ℝ) / 2) ≤
        (C₁ / ‖z‖ ^ ((d : ℝ) - 1)) / Real.sqrt u := by
      calc Real.exp (-‖z‖ ^ 2 / (2 * u)) / u ^ ((d : ℝ) / 2)
          = ((‖z‖ ^ ((d : ℝ) - 1) / u ^ (((d : ℝ) - 1) / 2)) *
              Real.exp (-‖z‖ ^ 2 / (2 * u))) / (‖z‖ ^ ((d : ℝ) - 1) * Real.sqrt u) := by
            rw [hupow]; field_simp [hzpow.ne', hupow1.ne', hsqrt_u.ne']
        _ ≤ C₁ / (‖z‖ ^ ((d : ℝ) - 1) * Real.sqrt u) := by gcongr
        _ = (C₁ / ‖z‖ ^ ((d : ℝ) - 1)) / Real.sqrt u := by ring
    calc _ ≤ (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) *
            ((C₁ / ‖z‖ ^ ((d : ℝ) - 1)) / Real.sqrt u) :=
          mul_le_mul_of_nonneg_left hfrac (Real.rpow_nonneg hL _)
      _ = _ := by ring
  have hint_lhs : Integrable (fun u : ℝ ↦ (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) *
        (Real.exp (-‖z‖ ^ 2 / (2 * u)) / u ^ ((d : ℝ) / 2)))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    rw [show (fun u : ℝ ↦ (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) *
          (Real.exp (-‖z‖ ^ 2 / (2 * u)) / u ^ ((d : ℝ) / 2))) =
        (fun u : ℝ ↦ ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u ^ ((d : ℝ) / 2)) *
          Real.exp (-(‖z‖ ^ 2 / 2) / u)) from funext fun u ↦ by
      rw [show -‖z‖ ^ 2 / (2 * u) = -(‖z‖ ^ 2 / 2) / u by ring]; ring]
    exact integrable_neg_log_sqrt_mul_exp_div (by linarith) (by positivity) (by positivity)
  calc ∫ u in Set.Ioo (0 : ℝ) 1,
        (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) *
          (Real.exp (-‖z‖ ^ 2 / (2 * u)) / u ^ ((d : ℝ) / 2))
      ≤ ∫ u in Set.Ioo (0 : ℝ) 1, (C₁ / ‖z‖ ^ ((d : ℝ) - 1)) *
          ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / Real.sqrt u) :=
        setIntegral_mono_on hint_lhs (hint_w.const_mul _) measurableSet_Ioo hpt
    _ = (C₁ / ‖z‖ ^ ((d : ℝ) - 1)) * I_g2 := integral_const_mul _ _
    _ ≤ (C₁ / ‖z‖ ^ ((d : ℝ) - 1)) * max 1 I_g2 := by
        have : 0 ≤ ‖z‖ ^ ((d : ℝ) - 1) := Real.rpow_nonneg hz_pos.le _
        gcongr; exact le_max_right _ _
    _ = (C₁ * max 1 I_g2) / ‖z‖ ^ ((d : ℝ) - 1) := by ring

/-- **Integrated local kernel bound** (Section 2, lines 382–476):
for $d \ge 1$, $\beta > 0$, $y \in B_h(x)$, and $x \ne y$,
$|N_{\beta/2}(x, y)| \le C (\mathcal{K}_3(x, y) + \mathcal{K}_2(x - y))$. -/
theorem local_gaussianRieszKernel_bound (d : ℕ) [NeZero d] {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
      y ∈ hyperbolicBall d x → x ≠ y →
      |gaussianRieszKernel d β x y| ≤ C * (localKernelK3 d x y + localKernelK2 d β (x - y)) := by
  obtain ⟨C₀, hC₀, hle_terms⟩ := abs_gaussianRieszKernel_le_terms d hβ
  obtain ⟨C₁, hC₁, hlocI⟩ := local_integrand_I_bound (d := d) hβ
  obtain ⟨C₂, hC₂, hlocII⟩ := local_integrand_II_bound (d := d) hβ
  obtain ⟨C_tail, _, htail⟩ := local_exp_tail_rpow_half_bound (d := d) hβ
  have hint_half := lemma_log_sqrt_integral_half_one hβ
  have hint_zero := lemma_log_sqrt_integral_zero_half hβ
  have hsub_0h : Set.Ioo (0 : ℝ) (1 / 2) ⊆ Set.Ioo (0 : ℝ) 1 :=
    Set.Ioo_subset_Ioo le_rfl (by norm_num)
  have hsub_h1 : Set.Ioo ((1 : ℝ) / 2) 1 ⊆ Set.Ioo (0 : ℝ) 1 :=
    Set.Ioo_subset_Ioo (by norm_num) le_rfl
  let J₁ : ℝ := (∫ u in Set.Ioo (0 : ℝ) (1 / 2),
      (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u) * Real.sqrt 2 +
    (∫ u in Set.Ioo ((1 : ℝ) / 2) 1,
      (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / Real.sqrt (1 - u)) * 2
  have hJ₁_nn : 0 ≤ J₁ := by
    have h1 : 0 ≤ ∫ u in Set.Ioo (0 : ℝ) (1 / 2), (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u :=
      setIntegral_nonneg measurableSet_Ioo fun u hu ↦ div_nonneg
        (Real.rpow_nonneg (log_sqrt_one_sub_pos hu.1 (hu.2.trans (by norm_num))).le _) hu.1.le
    have h2 : 0 ≤ ∫ u in Set.Ioo ((1 : ℝ) / 2) 1,
        (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / Real.sqrt (1 - u) :=
      setIntegral_nonneg measurableSet_Ioo fun u hu ↦ div_nonneg (Real.rpow_nonneg
        (log_sqrt_one_sub_pos ((by norm_num : (0 : ℝ) < 1 / 2).trans hu.1) hu.2).le _)
        (Real.sqrt_nonneg _)
    positivity
  let C_III : ℝ := (d : ℝ) / 2 * Real.exp (2 * (d : ℝ))
  have hC_III_nn : 0 ≤ C_III := by positivity
  let C_II_III : ℝ := C₂ + C_III
  let C : ℝ := C₀ * max 1 (C₁ * J₁ + C_II_III * (2 * C_tail + 1))
  refine ⟨C, by positivity, fun x y hy hxy ↦ ?_⟩
  obtain ⟨hI_int, hII_int, hIII_int⟩ := integrableOn_kernelTerms_of_ne hβ hxy
  have hxy_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hc_xy : 0 < ‖x - y‖ ^ 2 / 2 := by positivity
  have hK2_int : Integrable (fun u : ℝ ↦ (-Real.log (Real.sqrt (1 - u))) ^ (β / 2 - 1) *
      (Real.exp (-‖x - y‖ ^ 2 / (2 * u)) / u ^ ((d : ℝ) / 2)))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    simpa [show ∀ u, (-Real.log (Real.sqrt (1 - u))) ^ (β / 2 - 1) *
        (Real.exp (-‖x - y‖ ^ 2 / (2 * u)) / u ^ ((d : ℝ) / 2)) =
        ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2 - 1) / u ^ ((d : ℝ) / 2)) *
          Real.exp (-(‖x - y‖ ^ 2 / 2) / u) from fun u ↦ by ring_nf] using
      integrable_neg_log_sqrt_mul_exp_div (γ := β / 2 - 1) (k := (d : ℝ) / 2) (by linarith)
        (by positivity) hc_xy
  have h_log_tail_int : Integrable (fun u : ℝ ↦ (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) *
      (Real.exp (-‖x - y‖ ^ 2 / (2 * u)) / u ^ ((d : ℝ) / 2)))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    simpa [show ∀ u, (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) *
        (Real.exp (-‖x - y‖ ^ 2 / (2 * u)) / u ^ ((d : ℝ) / 2)) =
        ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u ^ ((d : ℝ) / 2)) *
          Real.exp (-(‖x - y‖ ^ 2 / 2) / u) from fun u ↦ by ring_nf] using
      integrable_neg_log_sqrt_mul_exp_div (γ := β / 2) (k := (d : ℝ) / 2) (by linarith)
        (by positivity) hc_xy
  have hdom_scaled : Integrable (fun u : ℝ ↦
      ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u ^ ((d : ℝ) / 2 + 1)) *
        Real.exp (-‖x - y‖ ^ 2 / (2 * u))) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    simpa [show ∀ u, -‖x - y‖ ^ 2 / (2 * u) = -(‖x - y‖ ^ 2 / 2) / u from fun u ↦ by ring] using
      integrable_neg_log_sqrt_mul_exp_div (γ := β / 2) (k := (d : ℝ) / 2 + 1) (by linarith)
        (by positivity) hc_xy
  have hI_pt1 : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 2),
      (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / (u * Real.sqrt (1 - u)) ≤
        ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u) * Real.sqrt 2 := fun u hu ↦ by
    have hL := (log_sqrt_one_sub_pos hu.1 (hu.2.trans (by norm_num))).le
    have hu0 : 0 < u := hu.1
    have hsqrt_ge := one_div_sqrt_two_le_sqrt_one_sub hu.2.le
    calc _ ≤ (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / (u * (1 / Real.sqrt 2)) := by gcongr
      _ = ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u) * Real.sqrt 2 := by
          rw [one_div, div_mul_eq_div_div, div_inv_eq_mul]
  have hI_pt2 : ∀ u ∈ Set.Ico ((1 : ℝ) / 2) 1,
      (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / (u * Real.sqrt (1 - u)) ≤
        ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / Real.sqrt (1 - u)) * 2 := fun u hu ↦ by
    have hu1 : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le (by norm_num) hu.1, hu.2⟩
    have hL := (log_sqrt_one_sub_pos hu1.1 hu1.2).le
    have h1u : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr (by linarith [hu.2])
    calc _ ≤ (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / ((1 / 2) * Real.sqrt (1 - u)) := by
          gcongr; exact hu.1
      _ = ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / Real.sqrt (1 - u)) * 2 := by ring
  have hI_maj_int : Integrable (fun u : ℝ ↦
      (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / (u * Real.sqrt (1 - u)))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    integrable_Ioo_split_half
      ((continuousOn_neg_log_sqrt_rpow (β / 2)).div
        (continuous_id.continuousOn.mul ((continuous_const.sub continuous_id).sqrt).continuousOn)
        fun u (hu : u ∈ Set.Ioo (0 : ℝ) 1) ↦
          mul_ne_zero hu.1.ne' (Real.sqrt_pos.mpr (by linarith [hu.2])).ne')
      (fun u hu ↦ div_nonneg (Real.rpow_nonneg (log_sqrt_one_sub_pos hu.1 hu.2).le _)
        (mul_nonneg hu.1.le (Real.sqrt_nonneg _)))
      (hint_zero.mul_const (Real.sqrt 2)) (hint_half.mul_const 2) hI_pt1 hI_pt2
  have hI_maj_le : (∫ u in Set.Ioo (0 : ℝ) 1,
      (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / (u * Real.sqrt (1 - u))) ≤ J₁ := by
    have hsplit := split_Ioo_one_half_integral_mono hI_maj_int (hint_zero.mul_const (Real.sqrt 2))
      (hint_half.mul_const 2) hI_pt1 fun u hu ↦ hI_pt2 u ⟨hu.1.le, hu.2⟩
    simpa [J₁, integral_mul_const] using hsplit
  have hI_le : kernelTermI d β x y ≤ C₁ * J₁ * (‖x‖ / ‖x - y‖ ^ ((d : ℝ) - 1)) := by
    rw [kernelTermI_def]
    calc _ ≤ ∫ u in Set.Ioo (0 : ℝ) 1, C₁ * (‖x‖ / ‖x - y‖ ^ ((d : ℝ) - 1)) *
            ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / (u * Real.sqrt (1 - u))) :=
          setIntegral_mono_on hI_int (hI_maj_int.const_mul _) measurableSet_Ioo
            fun u hu ↦ hlocI x y hy hxy u hu.1 hu.2
      _ = C₁ * (‖x‖ / ‖x - y‖ ^ ((d : ℝ) - 1)) * ∫ u in Set.Ioo (0 : ℝ) 1,
            (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / (u * Real.sqrt (1 - u)) :=
          integral_const_mul _ _
      _ ≤ C₁ * (‖x‖ / ‖x - y‖ ^ ((d : ℝ) - 1)) * J₁ := by
          have : 0 < ‖x - y‖ := norm_pos_iff.mpr hxy_ne; gcongr
      _ = _ := by ring
  have h_common_tail_le :
      (∫ u in Set.Ioo (0 : ℝ) 1,
        ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u ^ ((d : ℝ) / 2 + 1)) *
          Real.exp (-‖x - y‖ ^ 2 / (2 * u))) ≤
      localKernelK2 d β (x - y) + 2 * (C_tail / ‖x - y‖ ^ ((d : ℝ) - 1)) := by
    have h_tail_res := Measure.restrict_mono hsub_h1 le_rfl (μ := volume)
    have hsplit := split_Ioo_one_half_integral_mono hdom_scaled
      (hK2_int.mono_measure (Measure.restrict_mono hsub_0h le_rfl))
      ((h_log_tail_int.mono_measure h_tail_res).const_mul 2)
      (fun u hu ↦ by
        have hu0 : 0 < u := hu.1
        have hL_pos := log_sqrt_one_sub_pos hu0 (hu.2.trans (by norm_num))
        have hratio := (div_le_one hu0).mpr (neg_log_sqrt_one_sub_le hu0.le hu.2.le)
        have hpow_sub : (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) =
            (-Real.log (Real.sqrt (1 - u))) ^ (β / 2 - 1) * (-Real.log (Real.sqrt (1 - u))) := by
          rw [← Real.rpow_add_one hL_pos.ne']; congr 1; ring
        have hdu : 0 < u ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hu0 _
        rw [show ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u ^ ((d : ℝ) / 2 + 1)) *
            Real.exp (-‖x - y‖ ^ 2 / (2 * u)) = (-Real.log (Real.sqrt (1 - u))) ^ (β / 2 - 1) *
            (Real.exp (-‖x - y‖ ^ 2 / (2 * u)) / u ^ ((d : ℝ) / 2)) *
            (-Real.log (Real.sqrt (1 - u)) / u) by
          rw [hpow_sub, Real.rpow_add_one hu0.ne']; field_simp [hdu.ne', hu0.ne']]
        exact mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg hL_pos.le _)
          (div_nonneg (Real.exp_pos _).le hdu.le)) hratio)
      (fun u hu ↦ by
        have hu0 : 0 < u := (by norm_num : (0 : ℝ) < 1 / 2).trans hu.1
        have hL := (log_sqrt_one_sub_pos hu0 hu.2).le
        have hdu : 0 < u ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hu0 _
        rw [Real.rpow_add_one hu0.ne',
          show ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / (u ^ ((d : ℝ) / 2) * u)) *
            Real.exp (-‖x - y‖ ^ 2 / (2 * u)) = (1 / u) *
            ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) *
              (Real.exp (-‖x - y‖ ^ 2 / (2 * u)) / u ^ ((d : ℝ) / 2))) by
          field_simp [hdu.ne', hu0.ne']]
        exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hu0).mpr (by linarith [hu.1]))
          (mul_nonneg (Real.rpow_nonneg hL _) (div_nonneg (Real.exp_pos _).le hdu.le)))
    have hK2_mono : (∫ u in Set.Ioo (0 : ℝ) (1 / 2),
          (-Real.log (Real.sqrt (1 - u))) ^ (β / 2 - 1) *
          (Real.exp (-‖x - y‖ ^ 2 / (2 * u)) / u ^ ((d : ℝ) / 2))) ≤
        localKernelK2 d β (x - y) := by
      rw [localKernelK2_def]
      exact setIntegral_mono_set hK2_int ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦
        mul_nonneg (Real.rpow_nonneg (log_sqrt_one_sub_pos hu.1 hu.2).le _)
          (div_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.1.le _)))
        (Filter.Eventually.of_forall hsub_0h)
    have htail_mono : (∫ u in Set.Ioo (1 / 2 : ℝ) 1, 2 *
          ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) *
          (Real.exp (-‖x - y‖ ^ 2 / (2 * u)) / u ^ ((d : ℝ) / 2)))) ≤
        2 * (C_tail / ‖x - y‖ ^ ((d : ℝ) - 1)) := by
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ((setIntegral_mono_set h_log_tail_int
        ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦
          mul_nonneg (Real.rpow_nonneg (log_sqrt_one_sub_pos hu.1 hu.2).le _)
            (div_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.1.le _)))
        (Filter.Eventually.of_forall hsub_h1)).trans (htail (x - y) hxy_ne))
        zero_le_two
    exact hsplit.trans (add_le_add hK2_mono htail_mono)
  have hII_le : kernelTermII d β x y ≤
      C₂ * (localKernelK2 d β (x - y) + 2 * (C_tail / ‖x - y‖ ^ ((d : ℝ) - 1))) := by
    rw [kernelTermII_def]
    calc _ ≤ ∫ u in Set.Ioo (0 : ℝ) 1, C₂ *
            (((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u ^ ((d : ℝ) / 2 + 1)) *
              Real.exp (-‖x - y‖ ^ 2 / (2 * u))) :=
          setIntegral_mono_on hII_int (hdom_scaled.const_mul C₂) measurableSet_Ioo fun u hu ↦ by
            linarith [hlocII x y hy u hu.1 hu.2]
      _ = C₂ * ∫ u in Set.Ioo (0 : ℝ) 1,
            ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u ^ ((d : ℝ) / 2 + 1)) *
              Real.exp (-‖x - y‖ ^ 2 / (2 * u)) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h_common_tail_le hC₂.le
  have hIII_le : kernelTermIII d β x y ≤
      C_III * (localKernelK2 d β (x - y) + 2 * (C_tail / ‖x - y‖ ^ ((d : ℝ) - 1))) := by
    rw [kernelTermIII_def]
    calc _ ≤ ∫ u in Set.Ioo (0 : ℝ) 1, C_III *
            (((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u ^ ((d : ℝ) / 2 + 1)) *
              Real.exp (-‖x - y‖ ^ 2 / (2 * u))) :=
          setIntegral_mono_on hIII_int (hdom_scaled.const_mul C_III) measurableSet_Ioo
            fun u hu ↦ by
              have hb := local_integrand_III_bound hβ hy hu.1 hu.2; dsimp [C_III]; linarith
      _ = C_III * ∫ u in Set.Ioo (0 : ℝ) 1,
            ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u ^ ((d : ℝ) / 2 + 1)) *
              Real.exp (-‖x - y‖ ^ 2 / (2 * u)) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h_common_tail_le hC_III_nn
  have hK2_nn : 0 ≤ localKernelK2 d β (x - y) := localKernelK2_nonneg d β (x - y)
  have hinv_nn : 0 ≤ (1 : ℝ) / ‖x - y‖ ^ ((d : ℝ) - 1) := by positivity
  have hK3_eq : localKernelK3 d x y =
      ‖x‖ / ‖x - y‖ ^ ((d : ℝ) - 1) + 1 / ‖x - y‖ ^ ((d : ℝ) - 1) := by
    rw [localKernelK3_def]; ring
  have h_sing1 : ‖x‖ / ‖x - y‖ ^ ((d : ℝ) - 1) ≤ localKernelK3 d x y := by
    rw [hK3_eq]; linarith [hinv_nn]
  have h_sing2 : 1 / ‖x - y‖ ^ ((d : ℝ) - 1) ≤ localKernelK3 d x y := by
    rw [hK3_eq]; linarith [show 0 ≤ ‖x‖ / ‖x - y‖ ^ ((d : ℝ) - 1) by positivity]
  have hII_III : kernelTermII d β x y + kernelTermIII d β x y ≤
      C_II_III * (2 * C_tail + 1) * (localKernelK3 d x y + localKernelK2 d β (x - y)) := by
    calc kernelTermII d β x y + kernelTermIII d β x y
        ≤ C_II_III * (localKernelK2 d β (x - y) + 2 * (C_tail / ‖x - y‖ ^ ((d : ℝ) - 1))) := by
          dsimp [C_II_III]; linarith
      _ ≤ C_II_III * (localKernelK2 d β (x - y) + 2 * C_tail * localKernelK3 d x y) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [show 2 * (C_tail / ‖x - y‖ ^ ((d : ℝ) - 1)) =
            2 * C_tail * (1 / ‖x - y‖ ^ ((d : ℝ) - 1)) by ring]; gcongr
      _ ≤ C_II_III * ((2 * C_tail + 1) * (localKernelK3 d x y + localKernelK2 d β (x - y))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [hK2_nn, hinv_nn, show 0 ≤ localKernelK3 d x y from hinv_nn.trans h_sing2]
      _ = _ := by ring
  have hsum_bound : kernelTermI d β x y + kernelTermII d β x y + kernelTermIII d β x y ≤
      (C₁ * J₁ + C_II_III * (2 * C_tail + 1)) *
        (localKernelK3 d x y + localKernelK2 d β (x - y)) := by
    have hI' := hI_le.trans (mul_le_mul_of_nonneg_left h_sing1 (by positivity))
    calc kernelTermI d β x y + kernelTermII d β x y + kernelTermIII d β x y
        ≤ C₁ * J₁ * localKernelK3 d x y +
            C_II_III * (2 * C_tail + 1) * (localKernelK3 d x y + localKernelK2 d β (x - y)) := by
          linarith
      _ ≤ C₁ * J₁ * (localKernelK3 d x y + localKernelK2 d β (x - y)) +
            C_II_III * (2 * C_tail + 1) * (localKernelK3 d x y + localKernelK2 d β (x - y)) := by
          gcongr; linarith
      _ = _ := by ring
  have hsum_nn : 0 ≤ localKernelK3 d x y + localKernelK2 d β (x - y) := by
    rw [localKernelK3_def]; positivity
  calc |gaussianRieszKernel d β x y|
      ≤ C₀ * (kernelTermI d β x y + kernelTermII d β x y + kernelTermIII d β x y) :=
        hle_terms x y hxy
    _ ≤ C₀ * ((C₁ * J₁ + C_II_III * (2 * C_tail + 1)) *
          (localKernelK3 d x y + localKernelK2 d β (x - y))) :=
        mul_le_mul_of_nonneg_left hsum_bound hC₀.le
    _ ≤ C₀ * (max 1 (C₁ * J₁ + C_II_III * (2 * C_tail + 1)) *
          (localKernelK3 d x y + localKernelK2 d β (x - y))) := by gcongr; exact le_max_right _ _
    _ = C * (localKernelK3 d x y + localKernelK2 d β (x - y)) := by dsimp [C]; ring

end LocalKernelIntegration

end Papers.arxiv_2208_11864
