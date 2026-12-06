module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Ju, Xiao Li, Zhonghua Qiao,
   "Stabilized Exponential-SAV Schemes Preserving Energy Dissipation Law and Maximum Bound
   Principle for The Allen–Cahn Type Equations", arXiv:2203.06829 (arXiv:2203.06829v2),
   https://arxiv.org/abs/2203.06829, DOI: https://doi.org/10.1007/s10915-022-01921-9. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_06829.FirstOrderTruncation
public import Papers.arxiv_2203_06829.SecondOrderStability

/-!
# Crank–Nicolson Truncation Error Analysis for `sESAV2`

Single-step and rollout-level Crank–Nicolson truncation residuals and uniform
$O(\tau^2 + h^2)$ consistency bounds for the second-order stabilized
exponential scalar auxiliary variable (`sESAV2`) scheme on $\Omega = (0, L)^2$, following
Ju–Li–Qiao (`arXiv:2203.06829v2`), proved under standard Lean axioms.

## Main declarations

* **Residuals and consistency equations**: `secondOrderStepTruncU`, `secondOrderStepTruncU_def`,
  `secondOrderStepTruncU_apply`, `secondOrderStep_exact_eqU`, `secondOrderStepTruncS`,
  `secondOrderStepTruncS_def`, `secondOrderStep_exact_eqS`, `sESAV2TruncU`, `sESAV2TruncU_def`,
  `sESAV2TruncU_apply`, `sESAV2TruncS`, `sESAV2TruncS_def`.
* **Uniform $O(\tau^2 + h^2)$ bounds and witness**:
  `exists_secondOrderStep_truncation_bound_on_open`, `exists_secondOrderStep_truncation_bound`,
  `exists_sESAV2_truncation_bound_on_open`, `exists_sESAV2_truncation_bound`,
  `exists_decayingMode_sESAV2_truncation_witness`.

## Source correspondence

* `sESAV_MBP_rev1.tex`: Section 3.2.2 (lines 1540–1567 and lines 1568–1573).

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2203_06829

/-! ### 1. Crank–Nicolson Truncation Residuals and Consistency Equations -/

/-- Single-step Crank–Nicolson phase-field truncation residual $R_{2u}$ of `sESAV2` over
$[t_0, t_0 + \tau]$ centered at $t_{\mathrm{mid}} = t_0 + \tau / 2$. -/
noncomputable def secondOrderStepTruncU (L ε κ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (uExact : ℝ → ℝ × ℝ → ℝ) (t0 τ : ℝ) : ZMod M × ZMod M → ℝ :=
  discreteTimeDiff τ (gridRestrict L M (uExact (t0 + τ))) (gridRestrict L M (uExact t0)) -
    (ε ^ 2 • discreteLaplacian L M
        (discreteMidpoint (gridRestrict L M (uExact (t0 + τ))) (gridRestrict L M (uExact t0))) +
      savWeight L M F (gridRestrict L M (uExact (t0 + τ / 2)))
        (allenCahnPotentialEnergy L F (uExact (t0 + τ / 2))) •
        (fun p ↦ f (uExact (t0 + τ / 2) (gridPoint L M p))) -
      (κ * savWeight L M F (gridRestrict L M (uExact (t0 + τ / 2)))
        (allenCahnPotentialEnergy L F (uExact (t0 + τ / 2)))) •
        (discreteMidpoint (gridRestrict L M (uExact (t0 + τ))) (gridRestrict L M (uExact t0)) -
          gridRestrict L M (uExact (t0 + τ / 2))))

/-- Definitional unfolding of `secondOrderStepTruncU`. -/
theorem secondOrderStepTruncU_def (L ε κ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (uExact : ℝ → ℝ × ℝ → ℝ) (t0 τ : ℝ) :
    secondOrderStepTruncU L ε κ M F f uExact t0 τ =
      discreteTimeDiff τ (gridRestrict L M (uExact (t0 + τ))) (gridRestrict L M (uExact t0)) -
        (ε ^ 2 • discreteLaplacian L M
            (discreteMidpoint (gridRestrict L M (uExact (t0 + τ))) (gridRestrict L M (uExact t0))) +
          savWeight L M F (gridRestrict L M (uExact (t0 + τ / 2)))
            (allenCahnPotentialEnergy L F (uExact (t0 + τ / 2))) •
            (fun p ↦ f (uExact (t0 + τ / 2) (gridPoint L M p))) -
          (κ * savWeight L M F (gridRestrict L M (uExact (t0 + τ / 2)))
            (allenCahnPotentialEnergy L F (uExact (t0 + τ / 2)))) •
            (discreteMidpoint (gridRestrict L M (uExact (t0 + τ))) (gridRestrict L M (uExact t0)) -
              gridRestrict L M (uExact (t0 + τ / 2)))) := by rfl

/-- Nodal evaluation of `secondOrderStepTruncU` at a grid point `p`. -/
@[simp, grind =]
theorem secondOrderStepTruncU_apply (L ε κ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (uExact : ℝ → ℝ × ℝ → ℝ) (t0 τ : ℝ) (p : ZMod M × ZMod M) :
    secondOrderStepTruncU L ε κ M F f uExact t0 τ p =
      (uExact (t0 + τ) (gridPoint L M p) - uExact t0 (gridPoint L M p)) / τ -
        (ε ^ 2 * discreteLaplacian L M
            (discreteMidpoint (gridRestrict L M (uExact (t0 + τ)))
              (gridRestrict L M (uExact t0))) p +
          savWeight L M F (gridRestrict L M (uExact (t0 + τ / 2)))
            (allenCahnPotentialEnergy L F (uExact (t0 + τ / 2))) *
            f (uExact (t0 + τ / 2) (gridPoint L M p)) -
          (κ * savWeight L M F (gridRestrict L M (uExact (t0 + τ / 2)))
            (allenCahnPotentialEnergy L F (uExact (t0 + τ / 2)))) *
            ((uExact (t0 + τ) (gridPoint L M p) + uExact t0 (gridPoint L M p)) / 2 -
              uExact (t0 + τ / 2) (gridPoint L M p))) := by
  simp only [secondOrderStepTruncU_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    discreteTimeDiff_apply, discreteMidpoint_apply, gridRestrict_apply, smul_eq_mul]

/-- Exact Crank–Nicolson phase-field consistency equation over $[t_0, t_0 + \tau]$. -/
theorem secondOrderStep_exact_eqU (L ε κ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (uExact : ℝ → ℝ × ℝ → ℝ) (t0 τ : ℝ) :
    discreteTimeDiff τ (gridRestrict L M (uExact (t0 + τ))) (gridRestrict L M (uExact t0)) =
      ε ^ 2 • discreteLaplacian L M
          (discreteMidpoint (gridRestrict L M (uExact (t0 + τ))) (gridRestrict L M (uExact t0))) +
        savWeight L M F (gridRestrict L M (uExact (t0 + τ / 2)))
          (allenCahnPotentialEnergy L F (uExact (t0 + τ / 2))) •
          (fun p ↦ f (uExact (t0 + τ / 2) (gridPoint L M p))) -
        (κ * savWeight L M F (gridRestrict L M (uExact (t0 + τ / 2)))
          (allenCahnPotentialEnergy L F (uExact (t0 + τ / 2)))) •
          (discreteMidpoint (gridRestrict L M (uExact (t0 + τ))) (gridRestrict L M (uExact t0)) -
            gridRestrict L M (uExact (t0 + τ / 2))) +
        secondOrderStepTruncU L ε κ M F f uExact t0 τ := by
  rw [secondOrderStepTruncU_def, add_sub_cancel]

/-- Single-step Crank–Nicolson auxiliary-variable truncation residual $R_{2s}$ of `sESAV2` over
$[t_0, t_0 + \tau]$. -/
noncomputable def secondOrderStepTruncS (L κ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (uExact : ℝ → ℝ × ℝ → ℝ) (t0 τ : ℝ) : ℝ :=
  (allenCahnPotentialEnergy L F (uExact (t0 + τ)) - allenCahnPotentialEnergy L F (uExact t0)) / τ +
    savWeight L M F (gridRestrict L M (uExact (t0 + τ / 2)))
      (allenCahnPotentialEnergy L F (uExact (t0 + τ / 2))) *
      discreteInner L M (fun p ↦ f (uExact (t0 + τ / 2) (gridPoint L M p)))
        (discreteTimeDiff τ (gridRestrict L M (uExact (t0 + τ))) (gridRestrict L M (uExact t0))) -
    κ * savWeight L M F (gridRestrict L M (uExact (t0 + τ / 2)))
      (allenCahnPotentialEnergy L F (uExact (t0 + τ / 2))) *
      discreteInner L M
        (discreteMidpoint (gridRestrict L M (uExact (t0 + τ))) (gridRestrict L M (uExact t0)) -
          gridRestrict L M (uExact (t0 + τ / 2)))
        (discreteTimeDiff τ (gridRestrict L M (uExact (t0 + τ))) (gridRestrict L M (uExact t0)))

/-- Definitional unfolding of `secondOrderStepTruncS`. -/
theorem secondOrderStepTruncS_def (L κ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (uExact : ℝ → ℝ × ℝ → ℝ) (t0 τ : ℝ) :
    secondOrderStepTruncS L κ M F f uExact t0 τ =
      (allenCahnPotentialEnergy L F (uExact (t0 + τ)) -
          allenCahnPotentialEnergy L F (uExact t0)) / τ +
        savWeight L M F (gridRestrict L M (uExact (t0 + τ / 2)))
          (allenCahnPotentialEnergy L F (uExact (t0 + τ / 2))) *
          discreteInner L M (fun p ↦ f (uExact (t0 + τ / 2) (gridPoint L M p)))
            (discreteTimeDiff τ (gridRestrict L M (uExact (t0 + τ)))
              (gridRestrict L M (uExact t0))) -
        κ * savWeight L M F (gridRestrict L M (uExact (t0 + τ / 2)))
          (allenCahnPotentialEnergy L F (uExact (t0 + τ / 2))) *
          discreteInner L M
            (discreteMidpoint (gridRestrict L M (uExact (t0 + τ))) (gridRestrict L M (uExact t0)) -
              gridRestrict L M (uExact (t0 + τ / 2)))
            (discreteTimeDiff τ (gridRestrict L M (uExact (t0 + τ)))
              (gridRestrict L M (uExact t0))) := by rfl

/-- Exact Crank–Nicolson consistency equation for $s_e(t) = E_1(u_e(t))$ over
$[t_0, t_0 + \tau]$. -/
theorem secondOrderStep_exact_eqS (L κ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (uExact : ℝ → ℝ × ℝ → ℝ) (t0 τ : ℝ) :
    (allenCahnPotentialEnergy L F (uExact (t0 + τ)) -
        allenCahnPotentialEnergy L F (uExact t0)) / τ =
      -savWeight L M F (gridRestrict L M (uExact (t0 + τ / 2)))
          (allenCahnPotentialEnergy L F (uExact (t0 + τ / 2))) *
        discreteInner L M (fun p ↦ f (uExact (t0 + τ / 2) (gridPoint L M p)))
          (discreteTimeDiff τ (gridRestrict L M (uExact (t0 + τ))) (gridRestrict L M (uExact t0))) +
      κ * savWeight L M F (gridRestrict L M (uExact (t0 + τ / 2)))
          (allenCahnPotentialEnergy L F (uExact (t0 + τ / 2))) *
        discreteInner L M
          (discreteMidpoint (gridRestrict L M (uExact (t0 + τ))) (gridRestrict L M (uExact t0)) -
            gridRestrict L M (uExact (t0 + τ / 2)))
          (discreteTimeDiff τ (gridRestrict L M (uExact (t0 + τ))) (gridRestrict L M (uExact t0))) +
      secondOrderStepTruncS L κ M F f uExact t0 τ := by
  rw [secondOrderStepTruncS_def]; ring

/-- Phase-field truncation residual $R_{2u}^n$ of `sESAV2` over $[n \tau, (n + 1)\tau]$. -/
noncomputable def sESAV2TruncU (L ε κ τ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (uExact : ℝ → ℝ × ℝ → ℝ) (n : ℕ) : ZMod M × ZMod M → ℝ :=
  secondOrderStepTruncU L ε κ M F f uExact ((n : ℝ) * τ) τ

/-- Definitional unfolding of `sESAV2TruncU`. -/
theorem sESAV2TruncU_def (L ε κ τ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (uExact : ℝ → ℝ × ℝ → ℝ) (n : ℕ) :
    sESAV2TruncU L ε κ τ M F f uExact n =
      secondOrderStepTruncU L ε κ M F f uExact ((n : ℝ) * τ) τ := by rfl

/-- Nodal evaluation of `sESAV2TruncU` at a grid point `p`. -/
@[simp, grind =]
theorem sESAV2TruncU_apply (L ε κ τ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (uExact : ℝ → ℝ × ℝ → ℝ) (n : ℕ) (p : ZMod M × ZMod M) :
    sESAV2TruncU L ε κ τ M F f uExact n p =
      secondOrderStepTruncU L ε κ M F f uExact ((n : ℝ) * τ) τ p := by rw [sESAV2TruncU_def]

/-- Auxiliary-variable truncation residual $R_{2s}^n$ of `sESAV2` over $[n \tau, (n + 1)\tau]$. -/
noncomputable def sESAV2TruncS (L κ τ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (uExact : ℝ → ℝ × ℝ → ℝ) (n : ℕ) : ℝ :=
  secondOrderStepTruncS L κ M F f uExact ((n : ℝ) * τ) τ

/-- Definitional unfolding of `sESAV2TruncS`. -/
theorem sESAV2TruncS_def (L κ τ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (uExact : ℝ → ℝ × ℝ → ℝ) (n : ℕ) :
    sESAV2TruncS L κ τ M F f uExact n =
      secondOrderStepTruncS L κ M F f uExact ((n : ℝ) * τ) τ := by rfl

/-! ### 2. Symmetric Midpoint Taylor Helpers and $O(\tau^2 + h^2)$ Truncation Bounds -/

private lemma abs_mul_le_of_le {a b A B : ℝ} (hA : 0 ≤ A) (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a * b| ≤ A * B := by rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg b) hA

private lemma discreteL2Norm_le_of_pt {L B : ℝ} {M : ℕ} [NeZero M] (hL : 0 ≤ L)
    {v : ZMod M × ZMod M → ℝ} (hv : ∀ p, |v p| ≤ B) : discreteL2Norm L M v ≤ L * B :=
  (discreteL2Norm_le_mul_norm hL v).trans (mul_le_mul_of_nonneg_left (norm_grid_le_iff.mpr hv) hL)

private lemma abs_discreteInner_le_of_pt {L A B : ℝ} {M : ℕ} [NeZero M] (hL : 0 ≤ L) (hA : 0 ≤ A)
    {v w : ZMod M × ZMod M → ℝ} (hv : ∀ p, |v p| ≤ A) (hw : ∀ p, |w p| ≤ B) :
    |discreteInner L M v w| ≤ L ^ 2 * A * B :=
  ((abs_discreteInner_le L M v w).trans (mul_le_mul (discreteL2Norm_le_of_pt hL hv)
    (discreteL2Norm_le_of_pt hL hw) (discreteL2Norm_nonneg L M w) (mul_nonneg hL hA))).trans_eq
    (by ring)

private lemma abs_sub_le_of_hasDerivAt_Icc {g g' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hd : ∀ r ∈ Set.Icc a b, HasDerivAt g (g' r) r) (hC : ∀ r ∈ Set.Icc a b, |g' r| ≤ C) :
    |g b - g a| ≤ C * (b - a) := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr ↦ (hd r hr).hasDerivWithinAt)
    (fun r hr ↦ by simpa only [Real.norm_eq_abs] using hC r hr)
    (convex_Icc a b) (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using h

private lemma abs_midpoint_avg_sub_le {g g₁ g₂ : ℝ → ℝ} {s η B2 : ℝ} (hη : 0 ≤ η)
    (h1 : ∀ r ∈ Set.Icc (s - η) (s + η), HasDerivAt g (g₁ r) r)
    (h2 : ∀ r ∈ Set.Icc (s - η) (s + η), HasDerivAt g₁ (g₂ r) r)
    (hB : ∀ r ∈ Set.Icc (s - η) (s + η), |g₂ r| ≤ B2) :
    |(g (s + η) + g (s - η)) / 2 - g s| ≤ B2 * η ^ 2 / 2 := by
  let G : ℝ → ℝ := fun r ↦ (g (s + r) + g (s - r)) / 2 - g s
  have hdG : ∀ r ∈ Set.Icc 0 η, HasDerivAt G ((g₁ (s + r) - g₁ (s - r)) / 2) r := fun r hr ↦ by
    have hp : HasDerivAt (fun t ↦ g (s + t)) (g₁ (s + r)) r :=
      ((h1 (s + r) ⟨by linarith [hr.1, hη], by linarith [hr.2]⟩).comp r
        ((hasDerivAt_id r).const_add s)).congr_deriv (mul_one _)
    have hm : HasDerivAt (fun t ↦ g (s - t)) (-g₁ (s - r)) r :=
      ((h1 (s - r) ⟨by linarith [hr.2], by linarith [hr.1, hη]⟩).comp r
        ((hasDerivAt_const r s).sub (hasDerivAt_id r))).congr_deriv (by ring)
    exact (((hp.add hm).div_const 2).sub_const (g s)).congr_deriv (by ring)
  have hbdG' : ∀ r ∈ Set.Icc 0 η, |(g₁ (s + r) - g₁ (s - r)) / 2| ≤ B2 * r := fun r hr ↦ by
    have hdiff := abs_sub_le_of_hasDerivAt_Icc (by linarith [hr.1] : s - r ≤ s + r)
      (fun u hu ↦ h2 u ⟨by linarith [hu.1, hr.2], by linarith [hu.2, hr.2]⟩)
      (fun u hu ↦ hB u ⟨by linarith [hu.1, hr.2], by linarith [hu.2, hr.2]⟩)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hGη := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (B := fun x ↦ B2 / 2 * x ^ 2) (B' := fun x ↦ B2 * x)
    (fun x hx ↦ (hdG x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hdG x (Set.Ico_subset_Icc_self hx)).hasDerivWithinAt) (by simp [G])
    (fun x ↦ ((hasDerivAt_pow 2 x).const_mul (B2 / 2)).congr_deriv (by push_cast; ring))
    (fun x hx ↦ by simpa only [Real.norm_eq_abs] using hbdG' x (Set.Ico_subset_Icc_self hx))
    ⟨hη, le_rfl⟩
  simpa only [Real.norm_eq_abs, G, div_mul_eq_mul_div] using hGη

private lemma abs_midpoint_avg_Icc {g g₁ g₂ : ℝ → ℝ} {t0 τ B2 : ℝ} (hτ : 0 ≤ τ)
    (h1 : ∀ r ∈ Set.Icc t0 (t0 + τ), HasDerivAt g (g₁ r) r)
    (h2 : ∀ r ∈ Set.Icc t0 (t0 + τ), HasDerivAt g₁ (g₂ r) r)
    (hB : ∀ r ∈ Set.Icc t0 (t0 + τ), |g₂ r| ≤ B2) :
    |(g (t0 + τ) + g t0) / 2 - g (t0 + τ / 2)| ≤ B2 * τ ^ 2 / 8 := by
  have h := abs_midpoint_avg_sub_le (s := t0 + τ / 2) (η := τ / 2) (by positivity)
    (fun r hr ↦ h1 r ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    (fun r hr ↦ h2 r ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    (fun r hr ↦ hB r ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  rw [show t0 + τ / 2 + τ / 2 = t0 + τ by ring, show t0 + τ / 2 - τ / 2 = t0 by ring] at h
  exact h.trans_eq (by ring)

private lemma abs_central_diff_sub_le {g g₁ g₂ g₃ : ℝ → ℝ} {s η B3 : ℝ} (hη : 0 < η)
    (h1 : ∀ r ∈ Set.Icc (s - η) (s + η), HasDerivAt g (g₁ r) r)
    (h2 : ∀ r ∈ Set.Icc (s - η) (s + η), HasDerivAt g₁ (g₂ r) r)
    (h3 : ∀ r ∈ Set.Icc (s - η) (s + η), HasDerivAt g₂ (g₃ r) r)
    (hB : ∀ r ∈ Set.Icc (s - η) (s + η), |g₃ r| ≤ B3) :
    |(g (s + η) - g (s - η)) / (2 * η) - g₁ s| ≤ B3 * η ^ 2 / 6 := by
  let H : ℝ → ℝ := fun r ↦ g (s + r) - g (s - r) - 2 * r * g₁ s
  have hdH : ∀ r ∈ Set.Icc 0 η, HasDerivAt H (g₁ (s + r) + g₁ (s - r) - 2 * g₁ s) r := fun r hr ↦ by
    have hp : HasDerivAt (fun t ↦ g (s + t)) (g₁ (s + r)) r :=
      ((h1 (s + r) ⟨by linarith [hr.1, hη], by linarith [hr.2]⟩).comp r
        ((hasDerivAt_id r).const_add s)).congr_deriv (mul_one _)
    have hm : HasDerivAt (fun t ↦ g (s - t)) (-g₁ (s - r)) r :=
      ((h1 (s - r) ⟨by linarith [hr.2], by linarith [hr.1, hη]⟩).comp r
        ((hasDerivAt_const r s).sub (hasDerivAt_id r))).congr_deriv (by ring)
    have hl : HasDerivAt (fun t ↦ 2 * t * g₁ s) (2 * g₁ s) r :=
      (((hasDerivAt_id r).const_mul 2).mul_const (g₁ s)).congr_deriv (by ring)
    exact ((hp.sub hm).sub hl).congr_deriv (by ring)
  have hbdH' : ∀ r ∈ Set.Icc 0 η, |g₁ (s + r) + g₁ (s - r) - 2 * g₁ s| ≤ B3 * r ^ 2 := fun r hr ↦ by
    have hmid := abs_midpoint_avg_sub_le hr.1
      (fun u hu ↦ h2 u ⟨by linarith [hu.1, hr.2], by linarith [hu.2, hr.2]⟩)
      (fun u hu ↦ h3 u ⟨by linarith [hu.1, hr.2], by linarith [hu.2, hr.2]⟩)
      (fun u hu ↦ hB u ⟨by linarith [hu.1, hr.2], by linarith [hu.2, hr.2]⟩)
    rw [show g₁ (s + r) + g₁ (s - r) - 2 * g₁ s = 2 * ((g₁ (s + r) + g₁ (s - r)) / 2 - g₁ s) by
      ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hHη := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (B := fun x ↦ B3 / 3 * x ^ 3) (B' := fun x ↦ B3 * x ^ 2)
    (fun x hx ↦ (hdH x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hdH x (Set.Ico_subset_Icc_self hx)).hasDerivWithinAt) (by simp [H])
    (fun x ↦ ((hasDerivAt_pow 3 x).const_mul (B3 / 3)).congr_deriv (by push_cast; ring))
    (fun x hx ↦ by simpa only [Real.norm_eq_abs] using hbdH' x (Set.Ico_subset_Icc_self hx))
    ⟨hη.le, le_rfl⟩
  rw [Real.norm_eq_abs] at hHη
  have h2η : (0 : ℝ) < 2 * η := by positivity
  rw [show (g (s + η) - g (s - η)) / (2 * η) - g₁ s = H η / (2 * η) by
    dsimp only [H]; field_simp [h2η.ne'], abs_div, abs_of_pos h2η]
  exact (div_le_div_of_nonneg_right hHη h2η.le).trans_eq (by field_simp [hη.ne']; ring)

private lemma abs_central_diff_Icc {g g₁ g₂ g₃ : ℝ → ℝ} {t0 τ B3 : ℝ} (hτ : 0 < τ)
    (h1 : ∀ r ∈ Set.Icc t0 (t0 + τ), HasDerivAt g (g₁ r) r)
    (h2 : ∀ r ∈ Set.Icc t0 (t0 + τ), HasDerivAt g₁ (g₂ r) r)
    (h3 : ∀ r ∈ Set.Icc t0 (t0 + τ), HasDerivAt g₂ (g₃ r) r)
    (hB : ∀ r ∈ Set.Icc t0 (t0 + τ), |g₃ r| ≤ B3) :
    |(g (t0 + τ) - g t0) / τ - g₁ (t0 + τ / 2)| ≤ B3 * τ ^ 2 / 24 := by
  have h := abs_central_diff_sub_le (s := t0 + τ / 2) (η := τ / 2) (half_pos hτ)
    (fun r hr ↦ h1 r ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    (fun r hr ↦ h2 r ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    (fun r hr ↦ h3 r ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    (fun r hr ↦ hB r ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  rw [show t0 + τ / 2 + τ / 2 = t0 + τ by ring, show t0 + τ / 2 - τ / 2 = t0 by ring,
    show 2 * (τ / 2) = τ by ring] at h
  exact h.trans_eq (by ring)

private lemma abs_exp_sub_one_le {R z : ℝ} (hz : |z| ≤ R) :
    Real.exp z ≤ Real.exp R ∧ |Real.exp z - 1| ≤ Real.exp R * |z| := by
  have hR0 : 0 ≤ R := (abs_nonneg z).trans hz
  refine ⟨Real.exp_le_exp.mpr ((le_abs_self z).trans hz), ?_⟩
  have hmvt := (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.exp) (f' := Real.exp) (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt)
    (fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]; exact Real.exp_le_exp.mpr hx.2)
    ⟨by linarith, hR0⟩ (abs_le.mp hz)
  simpa only [Real.exp_zero, sub_zero, Real.norm_eq_abs] using hmvt

private lemma abs_boxIntegral_le {L C : ℝ} {φ : ℝ × ℝ → ℝ} (hL : 0 ≤ L) (hφ : Continuous φ)
    (hbd : ∀ p, |φ p| ≤ C) : |boxIntegral L φ| ≤ L ^ 2 * C := by
  have hup := boxIntegral_mono hL hφ continuous_const fun p _ ↦ (le_abs_self _).trans (hbd p)
  have hlo := boxIntegral_mono hL (continuous_const : Continuous fun _ ↦ -C) hφ
    fun p _ ↦ neg_le_of_abs_le (hbd p)
  rw [boxIntegral_const] at hup hlo; exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma boxIntegral_div_sub_add (L τ : ℝ) {φ₁ φ₀ ψ : ℝ × ℝ → ℝ}
    (h1 : Continuous φ₁) (h0 : Continuous φ₀) (hψ : Continuous ψ) :
    (boxIntegral L φ₁ - boxIntegral L φ₀) / τ + boxIntegral L ψ =
      boxIntegral L (fun p ↦ (φ₁ p - φ₀ p) / τ + ψ p) := by
  have hsub : boxIntegral L φ₁ - boxIntegral L φ₀ = boxIntegral L (fun p ↦ φ₁ p - φ₀ p) := by
    simpa only [Pi.neg_apply, sub_eq_add_neg, boxIntegral_neg] using
      (boxIntegral_add L h1 h0.neg).symm
  rw [hsub, div_eq_inv_mul, (boxIntegral_const_mul L τ⁻¹ (fun p ↦ φ₁ p - φ₀ p)).symm,
    (boxIntegral_add L (φ := fun p ↦ τ⁻¹ * (φ₁ p - φ₀ p)) (ψ := ψ)
      (continuous_const.mul (h1.sub h0)) hψ).symm]
  congr 1; ext p; ring

private noncomputable abbrev stDirDeriv (v : ℝ × (ℝ × ℝ)) (ψ : ℝ × (ℝ × ℝ) → ℝ)
    (q : ℝ × (ℝ × ℝ)) : ℝ := fderiv ℝ ψ q v

private def IsSmoothPeriodicOnST (W : Set (ℝ × (ℝ × ℝ))) (L T : ℝ) (k : ℕ)
    (ψ : ℝ × (ℝ × ℝ) → ℝ) : Prop :=
  ContDiffOn ℝ (k : ℕ) ψ W ∧ ∀ t ∈ Set.Icc 0 T, IsPeriodic2D L (fun p ↦ ψ (t, p))

private lemma IsSmoothPeriodicOnST.add {W : Set (ℝ × (ℝ × ℝ))} {L T : ℝ} {k : ℕ}
    {φ ψ : ℝ × (ℝ × ℝ) → ℝ} (hφ : IsSmoothPeriodicOnST W L T k φ)
    (hψ : IsSmoothPeriodicOnST W L T k ψ) : IsSmoothPeriodicOnST W L T k (fun q ↦ φ q + ψ q) :=
  ⟨hφ.1.add hψ.1, fun t ht ↦ (hφ.2 t ht).add (hψ.2 t ht)⟩

private lemma hasFDerivAt_st_on {W : Set (ℝ × (ℝ × ℝ))} (hW : IsOpen W) {k : ℕ}
    {ψ : ℝ × (ℝ × ℝ) → ℝ} (hψ : ContDiffOn ℝ (k + 1 : ℕ) ψ W) {q : ℝ × (ℝ × ℝ)} (hq : q ∈ W) :
    HasFDerivAt ψ (fderiv ℝ ψ q) q :=
  (((hψ.contDiffAt (hW.mem_nhds hq)).of_le
    (by norm_cast; omega : (1 : WithTop ℕ∞) ≤ (k + 1 : ℕ))).differentiableAt (by simp)).hasFDerivAt

private lemma hasDerivAt_st_on_time {W : Set (ℝ × (ℝ × ℝ))} (hW : IsOpen W) {k : ℕ}
    {ψ : ℝ × (ℝ × ℝ) → ℝ} (hψ : ContDiffOn ℝ (k + 1 : ℕ) ψ W) {t : ℝ} {p : ℝ × ℝ}
    (hq : (t, p) ∈ W) : HasDerivAt (fun τ ↦ ψ (τ, p)) (stDirDeriv (1, (0, 0)) ψ (t, p)) t :=
  (hasFDerivAt_st_on hW hψ hq).comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t p))

private lemma hasDerivAt_st_on_fst {W : Set (ℝ × (ℝ × ℝ))} (hW : IsOpen W) {k : ℕ}
    {ψ : ℝ × (ℝ × ℝ) → ℝ} (hψ : ContDiffOn ℝ (k + 1 : ℕ) ψ W) {t x y : ℝ} (hq : (t, (x, y)) ∈ W) :
    HasDerivAt (fun r ↦ ψ (t, (r, y))) (stDirDeriv (0, (1, 0)) ψ (t, (x, y))) x :=
  (hasFDerivAt_st_on hW hψ hq).comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk ((hasDerivAt_id x).prodMk (hasDerivAt_const x y)))

private lemma hasDerivAt_st_on_snd {W : Set (ℝ × (ℝ × ℝ))} (hW : IsOpen W) {k : ℕ}
    {ψ : ℝ × (ℝ × ℝ) → ℝ} (hψ : ContDiffOn ℝ (k + 1 : ℕ) ψ W) {t x y : ℝ} (hq : (t, (x, y)) ∈ W) :
    HasDerivAt (fun r ↦ ψ (t, (x, r))) (stDirDeriv (0, (0, 1)) ψ (t, (x, y))) y :=
  (hasFDerivAt_st_on hW hψ hq).comp_hasDerivAt y
    ((hasDerivAt_const y t).prodMk ((hasDerivAt_const y x).prodMk (hasDerivAt_id y)))

private lemma isSmoothPeriodicOnST_space {W : Set (ℝ × (ℝ × ℝ))} (hW : IsOpen W) {L T : ℝ}
    (hsub : ∀ t ∈ Set.Icc 0 T, ∀ p : ℝ × ℝ, (t, p) ∈ W) {k : ℕ} {ψ : ℝ × (ℝ × ℝ) → ℝ}
    (h : IsSmoothPeriodicOnST W L T (k + 1) ψ) (v : ℝ × ℝ) :
    IsSmoothPeriodicOnST W L T k (stDirDeriv (0, v) ψ) := by
  refine ⟨fun q hq ↦ ?_, fun t ht x y ↦ ?_⟩
  · change ContDiffWithinAt ℝ (k : ℕ) ((ContinuousLinearMap.apply ℝ ℝ (0, v)) ∘ fderiv ℝ ψ) W q
    exact (((ContinuousLinearMap.apply ℝ ℝ (0, v)).contDiff.contDiffAt).comp q
      ((h.1.contDiffAt (hW.mem_nhds hq)).fderiv_right (m := (k : ℕ)) le_rfl)).contDiffWithinAt
  let ψt : ℝ × ℝ → ℝ := fun p ↦ ψ (t, p)
  have hval : ∀ p : ℝ × ℝ, fderiv ℝ ψt p v = stDirDeriv (0, v) ψ (t, p) := fun p ↦ by
    have hf : HasFDerivAt ψt
        ((fderiv ℝ ψ (t, p)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) p :=
      (hasFDerivAt_st_on hW h.1 (hsub t ht p)).comp p
        ((hasFDerivAt_const t p).prodMk (hasFDerivAt_id p))
    rw [hf.fderiv]; rfl
  have h1 : (fun z : ℝ × ℝ ↦ ψt (z + (L, 0))) = ψt := by
    ext ⟨a, b⟩; simpa only [ψt, Prod.mk_add_mk, add_zero] using (h.2 t ht a b).1
  have h2 : (fun z : ℝ × ℝ ↦ ψt (z + (0, L))) = ψt := by
    ext ⟨a, b⟩; simpa only [ψt, Prod.mk_add_mk, add_zero] using (h.2 t ht a b).2
  have hf1 : fderiv ℝ ψt ((x, y) + (L, 0)) = fderiv ℝ ψt (x, y) := by
    rw [← fderiv_comp_add_right (𝕜 := ℝ) (f := ψt) (x := (x, y)) (L, 0), h1]
  have hf2 : fderiv ℝ ψt ((x, y) + (0, L)) = fderiv ℝ ψt (x, y) := by
    rw [← fderiv_comp_add_right (𝕜 := ℝ) (f := ψt) (x := (x, y)) (0, L), h2]
  exact ⟨by dsimp only; rw [← hval (x + L, y), ← hval (x, y)]
            simpa only [Prod.mk_add_mk, add_zero] using congrArg (· v) hf1,
    by dsimp only; rw [← hval (x, y + L), ← hval (x, y)]
       simpa only [Prod.mk_add_mk, add_zero] using congrArg (· v) hf2⟩

private lemma isSmoothPeriodicOnST_time {W : Set (ℝ × (ℝ × ℝ))} (hW : IsOpen W) {L T : ℝ}
    (hT : 0 < T) (hsub : ∀ t ∈ Set.Icc 0 T, ∀ p : ℝ × ℝ, (t, p) ∈ W) {k : ℕ}
    {ψ : ℝ × (ℝ × ℝ) → ℝ} (h : IsSmoothPeriodicOnST W L T (k + 1) ψ) :
    IsSmoothPeriodicOnST W L T k (stDirDeriv (1, (0, 0)) ψ) := by
  refine ⟨fun q hq ↦ ?_, fun t ht x y ↦ ?_⟩
  · change ContDiffWithinAt ℝ (k : ℕ)
      ((ContinuousLinearMap.apply ℝ ℝ (1, (0, 0))) ∘ fderiv ℝ ψ) W q
    exact (((ContinuousLinearMap.apply ℝ ℝ (1, (0, 0))).contDiff.contDiffAt).comp q
      ((h.1.contDiffAt (hW.mem_nhds hq)).fderiv_right (m := (k : ℕ)) le_rfl)).contDiffWithinAt
  have huniq : UniqueDiffWithinAt ℝ (Set.Icc 0 T) t := uniqueDiffOn_Icc hT t ht
  have hd (p : ℝ × ℝ) := (hasDerivAt_st_on_time hW h.1 (hsub t ht p)).hasDerivWithinAt
    (s := Set.Icc 0 T)
  exact ⟨by dsimp only; rw [← (hd (x + L, y)).derivWithin huniq, ← (hd (x, y)).derivWithin huniq]
            exact derivWithin_congr (fun τ hτ ↦ (h.2 τ hτ x y).1) (h.2 t ht x y).1,
    by dsimp only; rw [← (hd (x, y + L)).derivWithin huniq, ← (hd (x, y)).derivWithin huniq]
       exact derivWithin_congr (fun τ hτ ↦ (h.2 τ hτ x y).2) (h.2 t ht x y).2⟩

private lemma exists_st_on_bound {W : Set (ℝ × (ℝ × ℝ))} {L T : ℝ} {k : ℕ}
    {ψ : ℝ × (ℝ × ℝ) → ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    (hsub : ∀ t ∈ Set.Icc 0 T, ∀ p : ℝ × ℝ, (t, p) ∈ W) (h : IsSmoothPeriodicOnST W L T k ψ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Icc 0 T, ∀ p : ℝ × ℝ, |ψ (t, p)| ≤ B := by
  have hK : Set.Icc 0 T ×ˢ (Set.Icc 0 L ×ˢ Set.Icc 0 L) ⊆ W := fun ⟨t, p⟩ ⟨ht, _⟩ ↦ hsub t ht p
  obtain ⟨q₀, _, hq₀⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_isMaxOn
    ⟨(0, (0, 0)), ⟨le_rfl, hT⟩, ⟨le_rfl, hL.le⟩, ⟨le_rfl, hL.le⟩⟩ ((h.1.continuousOn.mono hK).norm)
  refine ⟨|ψ q₀|, abs_nonneg _, fun t ht p ↦ ?_⟩
  obtain ⟨p', hp', heq⟩ := (h.2 t ht).exists_mem_Icc hL p
  simpa only [Real.norm_eq_abs, Function.comp_apply] using heq ▸ hq₀ ⟨ht, hp'⟩

private lemma exists_quadrature_on_bound {W : Set (ℝ × (ℝ × ℝ))} {L T : ℝ}
    {ψ : ℝ × (ℝ × ℝ) → ℝ} (hW : IsOpen W) (hL : 0 < L) (hT : 0 ≤ T)
    (hsub : ∀ t ∈ Set.Icc 0 T, ∀ p : ℝ × ℝ, (t, p) ∈ W) (hψ : IsSmoothPeriodicOnST W L T 2 ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ) [NeZero M], ∀ t ∈ Set.Icc 0 T,
      |discreteInner L M (gridRestrict L M (fun p ↦ ψ (t, p))) (fun _ ↦ 1) -
          boxIntegral L (fun p ↦ ψ (t, p))| ≤ C * (meshStep L M) ^ 2 := by
  have hψx := isSmoothPeriodicOnST_space hW hsub (k := 1) hψ (1, 0)
  have hψxx := isSmoothPeriodicOnST_space hW hsub (k := 0) hψx (1, 0)
  have hψy := isSmoothPeriodicOnST_space hW hsub (k := 1) hψ (0, 1)
  have hψyy := isSmoothPeriodicOnST_space hW hsub (k := 0) hψy (0, 1)
  obtain ⟨Bx, hBx0, hBx⟩ := exists_st_on_bound hL hT hsub hψxx
  obtain ⟨By, _, hBy⟩ := exists_st_on_bound hL hT hsub hψyy
  refine ⟨max Bx By * L ^ 2 / 6, by positivity, fun M _ t ht ↦ ?_⟩
  have hcont : Continuous (fun p ↦ ψ (t, p)) :=
    hψ.1.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) (hsub t ht)
  rw [boxIntegral_def]
  exact (abs_discreteInner_gridRestrict_one_sub_integral_le (L := L) (M := M) (B := max Bx By)
    (φ := fun z ↦ ψ (t, z))
    (φx := fun z ↦ stDirDeriv (0, (1, 0)) ψ (t, z))
    (φxx := fun z ↦ stDirDeriv (0, (1, 0)) (stDirDeriv (0, (1, 0)) ψ) (t, z))
    (φy := fun z ↦ stDirDeriv (0, (0, 1)) ψ (t, z))
    (φyy := fun z ↦ stDirDeriv (0, (0, 1)) (stDirDeriv (0, (0, 1)) ψ) (t, z))
    hL (fun x y ↦ hψ.2 t ht x y) hcont
    (fun x y ↦ hasDerivAt_st_on_fst hW (k := 1) hψ.1 (hsub t ht (x, y)))
    (fun x y ↦ hasDerivAt_st_on_fst hW (k := 0) hψx.1 (hsub t ht (x, y)))
    (fun x y ↦ hasDerivAt_st_on_snd hW (k := 1) hψ.1 (hsub t ht (x, y)))
    (fun x y ↦ hasDerivAt_st_on_snd hW (k := 0) hψy.1 (hsub t ht (x, y)))
    (fun x y ↦ (hBx t ht (x, y)).trans (le_max_left Bx By))
    (fun x y ↦ (hBy t ht (x, y)).trans (le_max_right Bx By))).trans_eq (by ring)

/-- **Uniform Crank–Nicolson step-level truncation error bound (open-domain version)**: if $0 < L$,
$0 < T$, $U \subseteq \mathbb{R}$ is open, $f \in C^2(U)$, $F' = -f$ on $U$, and $u_e$ is a $C^4$
classical $L$-periodic Allen–Cahn solution taking values in $U$ on $[0, T]$, then there exists
$C_e > 0$ such that $\|R_{2u}(t_0, \tau)\| \le C_e (\tau^2 + h^2)$ and
$|R_{2s}(t_0, \tau)| \le C_e (\tau^2 + h^2)$ for all $M \neq 0$, $t_0 \ge 0$, $\tau > 0$ with
$t_0 + \tau \le T$. -/
theorem exists_secondOrderStep_truncation_bound_on_open
    {L T ε κ : ℝ} {U : Set ℝ} {F f : ℝ → ℝ} {uInit : ℝ × ℝ → ℝ} {uExact : ℝ → ℝ × ℝ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hU_open : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (hFf : ∀ x ∈ U, HasDerivAt F (-f x) x)
    (hsol : IsClassicalAllenCahnSolution L T ε f uInit uExact)
    (hu_reg : ContDiff ℝ 4 (Function.uncurry uExact))
    (hu_mem : ∀ t ∈ Set.Icc 0 T, ∀ p : ℝ × ℝ, uExact t p ∈ U) :
    ∃ Ce > 0, ∀ (M : ℕ) [NeZero M], ∀ t0 τ : ℝ,
      0 ≤ t0 → 0 < τ → t0 + τ ≤ T →
        discreteL2Norm L M (secondOrderStepTruncU L ε κ M F f uExact t0 τ) ≤
          Ce * (τ ^ 2 + (meshStep L M) ^ 2) ∧
        |secondOrderStepTruncS L κ M F f uExact t0 τ| ≤
          Ce * (τ ^ 2 + (meshStep L M) ^ 2) := by
  let Ufn : ℝ × (ℝ × ℝ) → ℝ := Function.uncurry uExact
  let W : Set (ℝ × (ℝ × ℝ)) := Ufn ⁻¹' U
  have hW : IsOpen W := hU_open.preimage hu_reg.continuous
  have hsub : ∀ t ∈ Set.Icc 0 T, ∀ p : ℝ × ℝ, (t, p) ∈ W := hu_mem
  have hs_u : IsSmoothPeriodicOnST W L T 4 Ufn := ⟨hu_reg.contDiffOn, hsol.periodic⟩
  have hs_ut := isSmoothPeriodicOnST_time hW hT hsub (k := 3) hs_u
  have hs_utt := isSmoothPeriodicOnST_time hW hT hsub (k := 2) hs_ut
  have hs_ux := isSmoothPeriodicOnST_space hW hsub (k := 3) hs_u (1, 0)
  have hs_uxx := isSmoothPeriodicOnST_space hW hsub (k := 2) hs_ux (1, 0)
  have hs_uxxx := isSmoothPeriodicOnST_space hW hsub (k := 1) hs_uxx (1, 0)
  have hs_uy := isSmoothPeriodicOnST_space hW hsub (k := 3) hs_u (0, 1)
  have hs_uyy := isSmoothPeriodicOnST_space hW hsub (k := 2) hs_uy (0, 1)
  have hs_uyyy := isSmoothPeriodicOnST_space hW hsub (k := 1) hs_uyy (0, 1)
  have hs_lap := hs_uxx.add hs_uyy
  have hs_lapt := isSmoothPeriodicOnST_time hW hT hsub (k := 1) hs_lap
  have hF_c3 : ContDiffOn ℝ 3 F U := (contDiffOn_succ_iff_deriv_of_isOpen (n := 2) hU_open).mpr
    ⟨fun x hx ↦ (hFf x hx).differentiableAt.differentiableWithinAt, by simp,
      hf.neg.congr fun x hx ↦ (hFf x hx).deriv⟩
  have hs_F : IsSmoothPeriodicOnST W L T 3 (fun q ↦ F (Ufn q)) :=
    ⟨hF_c3.comp (hu_reg.contDiffOn.of_le (by norm_num)) (fun _ hq ↦ hq),
      fun t ht ↦ (hsol.periodic t ht).comp F⟩
  have hs_Ft := isSmoothPeriodicOnST_time hW hT hsub (k := 2) hs_F
  have hs_Ftt := isSmoothPeriodicOnST_time hW hT hsub (k := 1) hs_Ft
  have hs_f : IsSmoothPeriodicOnST W L T 2 (fun q ↦ f (Ufn q)) :=
    ⟨hf.comp (hu_reg.contDiffOn.of_le (by norm_num)) (fun _ hq ↦ hq),
      fun t ht ↦ (hsol.periodic t ht).comp f⟩
  have hs_ψ : IsSmoothPeriodicOnST W L T 2 (fun q ↦ f (Ufn q) * stDirDeriv (1, (0, 0)) Ufn q) :=
    ⟨hs_f.1.mul (hs_ut.1.of_le (by norm_num)), fun t ht ↦ (hs_f.2 t ht).mul (hs_ut.2 t ht)⟩
  obtain ⟨B_ut, hB_ut0, hB_ut⟩ := exists_st_on_bound hL hT.le hsub hs_ut
  obtain ⟨B_utt, hB_utt0, hB_utt⟩ := exists_st_on_bound hL hT.le hsub hs_utt
  obtain ⟨B_uttt, hB_uttt0, hB_uttt⟩ := exists_st_on_bound hL hT.le hsub
    (isSmoothPeriodicOnST_time hW hT hsub (k := 1) hs_utt)
  obtain ⟨B_ux4, hB_ux40, hB_ux4⟩ := exists_st_on_bound hL hT.le hsub
    (isSmoothPeriodicOnST_space hW hsub (k := 0) hs_uxxx (1, 0))
  obtain ⟨B_uy4, _, hB_uy4⟩ := exists_st_on_bound hL hT.le hsub
    (isSmoothPeriodicOnST_space hW hsub (k := 0) hs_uyyy (0, 1))
  obtain ⟨B_laptt, hB_laptt0, hB_laptt⟩ := exists_st_on_bound hL hT.le hsub
    (isSmoothPeriodicOnST_time hW hT hsub (k := 0) hs_lapt)
  obtain ⟨B_Ft3, hB_Ft30, hB_Ft3⟩ := exists_st_on_bound hL hT.le hsub
    (isSmoothPeriodicOnST_time hW hT hsub (k := 0) hs_Ftt)
  obtain ⟨M_f, hM_f_nn, habs_f⟩ := exists_st_on_bound hL hT.le hsub hs_f
  obtain ⟨C_F, hCF0, hquad_F⟩ := exists_quadrature_on_bound hW hL hT.le hsub
    ⟨hs_F.1.of_le (by norm_num), hs_F.2⟩
  obtain ⟨C_ψ, hCψ0, hquad_ψ⟩ := exists_quadrature_on_bound hW hL hT.le hsub hs_ψ
  let B_u4 : ℝ := max B_ux4 B_uy4
  have hB_u40 : 0 ≤ B_u4 := le_max_of_le_left hB_ux40
  let G_e : ℝ := Real.exp (C_F * L ^ 2); let C_ge : ℝ := G_e * C_F
  let B_u_τ : ℝ := B_uttt / 24 + ε ^ 2 * (B_laptt / 8) + |κ| * G_e * (B_utt / 8)
  let B_u_h : ℝ := ε ^ 2 * (B_u4 / 6) + M_f * C_ge
  let C_s_τ : ℝ := L ^ 2 * (B_Ft3 / 24) + G_e * L ^ 2 * M_f * (B_uttt / 24) +
    |κ| * G_e * L ^ 2 * B_ut * (B_utt / 8)
  let C_s_h : ℝ := C_ψ + C_ge * L ^ 2 * M_f * B_ut
  let Ce : ℝ := max (max (L * B_u_τ) (L * B_u_h)) (max C_s_τ C_s_h) + 1
  have hCe_pos : 0 < Ce := by have h0 : 0 ≤ L * B_u_τ := by { positivity }; positivity
  refine ⟨Ce, hCe_pos, fun M _ t0 τ ht0 hτ ht1_le ↦ ?_⟩
  let tMid : ℝ := t0 + τ / 2; let t1 : ℝ := t0 + τ
  have ht0_mem : t0 ∈ Set.Icc 0 T := ⟨ht0, by linarith⟩
  have htMid_mem : tMid ∈ Set.Icc 0 T := ⟨by dsimp [tMid]; linarith, by dsimp [tMid]; linarith⟩
  have htMid_ioc : tMid ∈ Set.Ioc 0 T := ⟨by dsimp [tMid]; linarith, by dsimp [tMid]; linarith⟩
  have ht1_mem : t1 ∈ Set.Icc 0 T := ⟨by linarith, ht1_le⟩
  let h : ℝ := meshStep L M
  have hh_pos : 0 < h := meshStep_pos hL
  have hh_le_L : h ≤ L := by
    rw [show h = L / (M : ℝ) from meshStep_def L M]
    exact div_le_self hL.le (by exact_mod_cast NeZero.one_le)
  let ut := stDirDeriv (1, (0, 0)) Ufn; let ux := stDirDeriv (0, (1, 0)) Ufn
  let uxx := stDirDeriv (0, (1, 0)) ux; let uy := stDirDeriv (0, (0, 1)) Ufn
  let uyy := stDirDeriv (0, (0, 1)) uy; let lapU : ℝ × (ℝ × ℝ) → ℝ := fun q ↦ uxx q + uyy q
  let gMid : ℝ := savWeight L M F (gridRestrict L M (uExact tMid))
    (allenCahnPotentialEnergy L F (uExact tMid))
  have hgMid_pos : 0 < gMid := savWeight_pos L M F _ _
  have hgMid_bounds : gMid ≤ G_e ∧ |gMid - 1| ≤ C_ge * h ^ 2 := by
    have hΔE_h : |allenCahnPotentialEnergy L F (uExact tMid) -
        discretePotentialEnergy L M F (gridRestrict L M (uExact tMid))| ≤ C_F * h ^ 2 := by
      have heq : allenCahnPotentialEnergy L F (uExact tMid) -
            discretePotentialEnergy L M F (gridRestrict L M (uExact tMid)) =
          -(discreteInner L M (gridRestrict L M (fun p ↦ F (Ufn (tMid, p)))) (fun _ ↦ 1) -
            boxIntegral L (fun p ↦ F (Ufn (tMid, p)))) := by
        simp only [Ufn, Function.uncurry_apply_pair, allenCahnPotentialEnergy_def,
          discretePotentialEnergy_def, gridRestrict_comp L M F (uExact tMid)]; ring
      rw [heq, abs_neg]; exact hquad_F M tMid htMid_mem
    obtain ⟨hexp_le, hexp_sub⟩ := abs_exp_sub_one_le
      (hΔE_h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh_pos.le hh_le_L 2) hCF0))
    rw [show gMid = Real.exp (allenCahnPotentialEnergy L F (uExact tMid) -
      discretePotentialEnergy L M F (gridRestrict L M (uExact tMid))) from
      savWeight_eq_exp_sub L M F _ _]
    exact ⟨hexp_le, (hexp_sub.trans (mul_le_mul_of_nonneg_left hΔE_h (Real.exp_pos _).le)).trans_eq
      (by dsimp only [C_ge]; ring)⟩
  have hr_mem {r : ℝ} (hr : r ∈ Set.Icc t0 (t0 + τ)) : r ∈ Set.Icc 0 T :=
    ⟨ht0.trans hr.1, hr.2.trans ht1_le⟩
  have hmid_u_err (p : ZMod M × ZMod M) :
      |(uExact t1 (gridPoint L M p) + uExact t0 (gridPoint L M p)) / 2 -
        uExact tMid (gridPoint L M p)| ≤ B_utt * τ ^ 2 / 8 :=
    abs_midpoint_avg_Icc hτ.le
      (fun r hr ↦ hasDerivAt_st_on_time hW (k := 3) hs_u.1 (hsub r (hr_mem hr) (gridPoint L M p)))
      (fun r hr ↦ hasDerivAt_st_on_time hW (k := 2) hs_ut.1 (hsub r (hr_mem hr) (gridPoint L M p)))
      (fun r hr ↦ hB_utt r (hr_mem hr) (gridPoint L M p))
  have hcd_u_err (p : ZMod M × ZMod M) :
      |(uExact t1 (gridPoint L M p) - uExact t0 (gridPoint L M p)) / τ -
        ut (tMid, gridPoint L M p)| ≤ B_uttt * τ ^ 2 / 24 :=
    abs_central_diff_Icc hτ
      (fun r hr ↦ hasDerivAt_st_on_time hW (k := 3) hs_u.1 (hsub r (hr_mem hr) (gridPoint L M p)))
      (fun r hr ↦ hasDerivAt_st_on_time hW (k := 2) hs_ut.1 (hsub r (hr_mem hr) (gridPoint L M p)))
      (fun r hr ↦ hasDerivAt_st_on_time hW (k := 1) hs_utt.1 (hsub r (hr_mem hr) (gridPoint L M p)))
      (fun r hr ↦ hB_uttt r (hr_mem hr) (gridPoint L M p))
  have htruncU : discreteL2Norm L M (secondOrderStepTruncU L ε κ M F f uExact t0 τ) ≤
      Ce * (τ ^ 2 + h ^ 2) := by
    have hlap_eq (p : ℝ × ℝ) : continuousLaplacian (uExact tMid) p = lapU (tMid, p) := by
      have hpx (q : ℝ × ℝ) : partialX (uExact tMid) q = ux (tMid, q) :=
        (partialX_def _ q).trans
          (hasDerivAt_st_on_fst hW (k := 3) hs_u.1 (hsub tMid htMid_mem q)).deriv
      have hpy (q : ℝ × ℝ) : partialY (uExact tMid) q = uy (tMid, q) :=
        (partialY_def _ q).trans
          (hasDerivAt_st_on_snd hW (k := 3) hs_u.1 (hsub tMid htMid_mem q)).deriv
      rw [continuousLaplacian_def, partialXX_def, partialYY_def,
        show (fun x ↦ partialX (uExact tMid) (x, p.2)) = fun x ↦ ux (tMid, (x, p.2)) from
          funext fun x ↦ hpx (x, p.2),
        show (fun y ↦ partialY (uExact tMid) (p.1, y)) = fun y ↦ uy (tMid, (p.1, y)) from
          funext fun y ↦ hpy (p.1, y),
        (hasDerivAt_st_on_fst hW (k := 2) hs_ux.1 (hsub tMid htMid_mem p)).deriv,
        (hasDerivAt_st_on_snd hW (k := 2) hs_uy.1 (hsub tMid htMid_mem p)).deriv]
    have hlap_at {t : ℝ} (ht : t ∈ Set.Icc 0 T) (p : ZMod M × ZMod M) :
        |discreteLaplacian L M (gridRestrict L M (uExact t)) p - lapU (t, gridPoint L M p)| ≤
          B_u4 * h ^ 2 / 6 := by
      have hnorm := norm_discreteLaplacian_gridRestrict_sub_le (L := L) (M := M)
        (B := max B_ux4 B_uy4) (φ := fun z ↦ Ufn (t, z)) (φx := fun z ↦ ux (t, z))
        (φxx := fun z ↦ uxx (t, z))
        (φxxx := fun z ↦ stDirDeriv (0, (1, 0)) uxx (t, z))
        (φxxxx := fun z ↦ stDirDeriv (0, (1, 0)) (stDirDeriv (0, (1, 0)) uxx) (t, z))
        (φy := fun z ↦ uy (t, z)) (φyy := fun z ↦ uyy (t, z))
        (φyyy := fun z ↦ stDirDeriv (0, (0, 1)) uyy (t, z))
        (φyyyy := fun z ↦ stDirDeriv (0, (0, 1)) (stDirDeriv (0, (0, 1)) uyy) (t, z))
        hL (fun x y ↦ hsol.periodic t ht x y)
        (fun x y ↦ hasDerivAt_st_on_fst hW (k := 3) hs_u.1 (hsub t ht (x, y)))
        (fun x y ↦ hasDerivAt_st_on_fst hW (k := 2) hs_ux.1 (hsub t ht (x, y)))
        (fun x y ↦ hasDerivAt_st_on_fst hW (k := 1) hs_uxx.1 (hsub t ht (x, y)))
        (fun x y ↦ hasDerivAt_st_on_fst hW (k := 0) hs_uxxx.1 (hsub t ht (x, y)))
        (fun x y ↦ hasDerivAt_st_on_snd hW (k := 3) hs_u.1 (hsub t ht (x, y)))
        (fun x y ↦ hasDerivAt_st_on_snd hW (k := 2) hs_uy.1 (hsub t ht (x, y)))
        (fun x y ↦ hasDerivAt_st_on_snd hW (k := 1) hs_uyy.1 (hsub t ht (x, y)))
        (fun x y ↦ hasDerivAt_st_on_snd hW (k := 0) hs_uyyy.1 (hsub t ht (x, y)))
        (fun x y ↦ (hB_ux4 t ht (x, y)).trans (le_max_left B_ux4 B_uy4))
        (fun x y ↦ (hB_uy4 t ht (x, y)).trans (le_max_right B_ux4 B_uy4))
      simpa only [Pi.sub_apply, gridRestrict_apply, Ufn, Function.uncurry_apply_pair, B_u4, h,
        lapU] using (abs_apply_le_norm _ p).trans hnorm
    have hl2 : discreteL2Norm L M (secondOrderStepTruncU L ε κ M F f uExact t0 τ) ≤
        L * B_u_τ * τ ^ 2 + L * B_u_h * h ^ 2 := by
      refine (discreteL2Norm_le_of_pt (B := B_u_τ * τ ^ 2 + B_u_h * h ^ 2) hL.le fun p ↦
        ?_).trans_eq (by ring)
      let xp := gridPoint L M p
      have hpde := hsol.pde tMid htMid_ioc xp
      have hut_tMid : deriv (fun s ↦ uExact s xp) tMid = ut (tMid, xp) :=
        (hasDerivAt_st_on_time hW (k := 3) hs_u.1 (hsub tMid htMid_mem xp)).deriv
      rw [hut_tMid, hlap_eq xp] at hpde
      have hlap_mid : discreteLaplacian L M
          (discreteMidpoint (gridRestrict L M (uExact t1)) (gridRestrict L M (uExact t0))) p =
          (discreteLaplacian L M (gridRestrict L M (uExact t1)) p +
            discreteLaplacian L M (gridRestrict L M (uExact t0)) p) / 2 := by
        rw [discreteMidpoint_def, discreteLaplacian_smul, discreteLaplacian_add]
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
      have hlap_t_mid := abs_midpoint_avg_Icc hτ.le
        (fun r hr ↦ hasDerivAt_st_on_time hW (k := 1) hs_lap.1 (hsub r (hr_mem hr) xp))
        (fun r hr ↦ hasDerivAt_st_on_time hW (k := 0) hs_lapt.1 (hsub r (hr_mem hr) xp))
        (fun r hr ↦ hB_laptt r (hr_mem hr) xp)
      let lapDiff := discreteLaplacian L M
        (discreteMidpoint (gridRestrict L M (uExact t1)) (gridRestrict L M (uExact t0))) p -
        lapU (tMid, xp)
      have hlap_diff : |lapDiff| ≤ (B_laptt / 8) * τ ^ 2 + (B_u4 / 6) * h ^ 2 := by
        let d1 := discreteLaplacian L M (gridRestrict L M (uExact t1)) p - lapU (t1, xp)
        let d0 := discreteLaplacian L M (gridRestrict L M (uExact t0)) p - lapU (t0, xp)
        let ml := (lapU (t1, xp) + lapU (t0, xp)) / 2 - lapU (tMid, xp)
        have hd1 := abs_mul_le_of_le (by norm_num)
          (le_of_eq (abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2))) (hlap_at ht1_mem p)
        have hd0 := abs_mul_le_of_le (by norm_num)
          (le_of_eq (abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2))) (hlap_at ht0_mem p)
        rw [show lapDiff = (1 / 2) * d1 + (1 / 2) * d0 + ml by
          dsimp only [lapDiff, d1, d0, ml]; rw [hlap_mid]; ring]
        linarith [abs_add_le ((1 / 2) * d1 + (1 / 2) * d0) ml,
          abs_add_le ((1 / 2) * d1) ((1 / 2) * d0), hlap_t_mid]
      have hT2 := (abs_mul_le_of_le (sq_nonneg ε) (le_of_eq (abs_of_nonneg (sq_nonneg ε)))
        hlap_diff).trans_eq (by ring :
          ε ^ 2 * ((B_laptt / 8) * τ ^ 2 + (B_u4 / 6) * h ^ 2) =
            ε ^ 2 * (B_laptt / 8) * τ ^ 2 + ε ^ 2 * (B_u4 / 6) * h ^ 2)
      have hT3 : |(1 - gMid) * f (uExact tMid xp)| ≤ M_f * C_ge * h ^ 2 := by
        rw [abs_mul, abs_sub_comm]
        exact (mul_le_mul hgMid_bounds.2 (habs_f tMid htMid_mem xp) (abs_nonneg _)
          (by dsimp only [C_ge, G_e]; positivity)).trans_eq (by ring)
      have hT4 : |κ * gMid * ((uExact t1 xp + uExact t0 xp) / 2 - uExact tMid xp)| ≤
          |κ| * G_e * (B_utt / 8) * τ ^ 2 :=
        (abs_mul_le_of_le (mul_nonneg (abs_nonneg κ) (Real.exp_pos _).le)
          (abs_mul_le_of_le (abs_nonneg κ) le_rfl ((abs_of_pos hgMid_pos).trans_le hgMid_bounds.1))
          (hmid_u_err p)).trans_eq (by ring)
      let c1 := (uExact t1 xp - uExact t0 xp) / τ - ut (tMid, xp)
      let c3 := (1 - gMid) * f (uExact tMid xp)
      let c4 := κ * gMid * ((uExact t1 xp + uExact t0 xp) / 2 - uExact tMid xp)
      rw [show secondOrderStepTruncU L ε κ M F f uExact t0 τ p = c1 - ε ^ 2 * lapDiff + c3 + c4 by
        rw [secondOrderStepTruncU_apply]
        dsimp only [c1, c3, c4, lapDiff, lapU, t1, tMid, xp, gMid] at hpde ⊢; linarith]
      dsimp only [B_u_τ, B_u_h]
      linarith [abs_add_le (c1 - ε ^ 2 * lapDiff + c3) c4, abs_add_le (c1 - ε ^ 2 * lapDiff) c3,
        abs_sub c1 (ε ^ 2 * lapDiff), hcd_u_err p, hT2, hT3, hT4]
    have hCe1 : L * B_u_τ ≤ Ce :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans (by dsimp only [Ce]; linarith)
    have hCe2 : L * B_u_h ≤ Ce :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans (by dsimp only [Ce]; linarith)
    nlinarith [sq_nonneg τ, sq_nonneg h]
  have htruncS : |secondOrderStepTruncS L κ M F f uExact t0 τ| ≤ Ce * (τ ^ 2 + h ^ 2) := by
    let ψ : ℝ × ℝ → ℝ := fun p ↦ f (uExact tMid p) * ut (tMid, p)
    have hψ_cont : Continuous ψ :=
      hs_ψ.1.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        (hsub tMid htMid_mem)
    let term1 := (allenCahnPotentialEnergy L F (uExact t1) -
      allenCahnPotentialEnergy L F (uExact t0)) / τ + boxIntegral L ψ
    have hS1 : |term1| ≤ L ^ 2 * (B_Ft3 / 24) * τ ^ 2 := by
      let rem : ℝ × ℝ → ℝ := fun p ↦ (F (uExact t1 p) - F (uExact t0 p)) / τ + ψ p
      have hF_cont (t : ℝ) (ht : t ∈ Set.Icc 0 T) : Continuous (fun p ↦ F (uExact t p)) :=
        hs_F.1.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) (hsub t ht)
      have hrem_cont : Continuous rem :=
        (((hF_cont t1 ht1_mem).sub (hF_cont t0 ht0_mem)).div_const τ).add hψ_cont
      have hrem_pt (p : ℝ × ℝ) : |rem p| ≤ B_Ft3 * τ ^ 2 / 24 := by
        let FU : ℝ × (ℝ × ℝ) → ℝ := fun q ↦ F (Ufn q)
        have hcd := abs_central_diff_Icc hτ
          (fun r hr ↦ hasDerivAt_st_on_time hW (k := 2) hs_F.1 (hsub r (hr_mem hr) p))
          (fun r hr ↦ hasDerivAt_st_on_time hW (k := 1) hs_Ft.1 (hsub r (hr_mem hr) p))
          (fun r hr ↦ hasDerivAt_st_on_time hW (k := 0) hs_Ftt.1 (hsub r (hr_mem hr) p))
          (fun r hr ↦ hB_Ft3 r (hr_mem hr) p)
        have hd1 := hasDerivAt_st_on_time hW (k := 2) hs_F.1 (hsub tMid htMid_mem p)
        have hd2 : HasDerivAt (fun r ↦ FU (r, p)) (-f (uExact tMid p) * ut (tMid, p)) tMid :=
          (hFf _ (hu_mem tMid htMid_mem p)).comp tMid
            (hasDerivAt_st_on_time hW (k := 3) hs_u.1 (hsub tMid htMid_mem p))
        rw [hd1.unique hd2] at hcd
        simpa only [rem, ψ, FU, Ufn, Function.uncurry_apply_pair, t1, tMid, neg_mul,
          sub_neg_eq_add] using hcd
      dsimp only [term1]; rw [allenCahnPotentialEnergy_def, allenCahnPotentialEnergy_def,
        boxIntegral_div_sub_add L τ (hF_cont t1 ht1_mem) (hF_cont t0 ht0_mem) hψ_cont]
      exact (abs_boxIntegral_le hL.le hrem_cont hrem_pt).trans_eq (by ring)
    let Q := discreteInner L M (fun p ↦ f (uExact tMid (gridPoint L M p)))
      (gridRestrict L M (fun p ↦ ut (tMid, p)))
    have hS2 : |Q - boxIntegral L ψ| ≤ C_ψ * h ^ 2 := by
      rw [show Q = discreteInner L M (gridRestrict L M ψ) (fun _ ↦ 1) by
        simp only [Q, discreteInner_def, gridRestrict_apply, ψ, mul_one]]
      exact hquad_ψ M tMid htMid_mem
    have hQ_abs : |Q| ≤ L ^ 2 * M_f * B_ut := abs_discreteInner_le_of_pt hL.le hM_f_nn
      (fun p ↦ habs_f tMid htMid_mem (gridPoint L M p))
      (fun p ↦ hB_ut tMid htMid_mem (gridPoint L M p))
    have hS3 : |(gMid - 1) * Q| ≤ C_ge * L ^ 2 * M_f * B_ut * h ^ 2 :=
      (abs_mul_le_of_le (by dsimp only [C_ge, G_e]; positivity) hgMid_bounds.2 hQ_abs).trans_eq
        (by ring)
    let term4 := gMid * discreteInner L M (fun p ↦ f (uExact tMid (gridPoint L M p)))
      (discreteTimeDiff τ (gridRestrict L M (uExact t1)) (gridRestrict L M (uExact t0)) -
        gridRestrict L M (fun p ↦ ut (tMid, p)))
    have hS4 : |term4| ≤ G_e * L ^ 2 * M_f * (B_uttt / 24) * τ ^ 2 :=
      (abs_mul_le_of_le (Real.exp_pos _).le ((abs_of_pos hgMid_pos).trans_le hgMid_bounds.1)
        (abs_discreteInner_le_of_pt hL.le hM_f_nn (fun p ↦ habs_f tMid htMid_mem (gridPoint L M p))
          fun p ↦ by simpa only [Pi.sub_apply, discreteTimeDiff_apply, gridRestrict_apply] using
            hcd_u_err p)).trans_eq (by ring)
    let term5 := κ * gMid * discreteInner L M
      (discreteMidpoint (gridRestrict L M (uExact t1)) (gridRestrict L M (uExact t0)) -
        gridRestrict L M (uExact tMid))
      (discreteTimeDiff τ (gridRestrict L M (uExact t1)) (gridRestrict L M (uExact t0)))
    have hS5 : |term5| ≤ |κ| * G_e * L ^ 2 * B_ut * (B_utt / 8) * τ ^ 2 := by
      have htd_pt (p : ZMod M × ZMod M) :
          |discreteTimeDiff τ (gridRestrict L M (uExact t1)) (gridRestrict L M (uExact t0)) p| ≤
            B_ut := by
        rw [discreteTimeDiff_apply, gridRestrict_apply, gridRestrict_apply, abs_div, abs_of_pos hτ]
        have hmvt := abs_sub_le_of_hasDerivAt_Icc (by linarith : t0 ≤ t0 + τ)
          (fun r hr ↦ hasDerivAt_st_on_time hW (k := 3) hs_u.1
            (hsub r (hr_mem hr) (gridPoint L M p)))
          (fun r hr ↦ hB_ut r (hr_mem hr) (gridPoint L M p))
        rw [add_sub_cancel_left] at hmvt; exact (div_le_iff₀ hτ).mpr hmvt
      exact (abs_mul_le_of_le (mul_nonneg (abs_nonneg κ) (Real.exp_pos _).le)
        (abs_mul_le_of_le (abs_nonneg κ) le_rfl ((abs_of_pos hgMid_pos).trans_le hgMid_bounds.1))
        (abs_discreteInner_le_of_pt (A := B_utt * τ ^ 2 / 8) (B := B_ut) hL.le (by positivity)
          (fun p ↦ by simpa only [Pi.sub_apply, discreteMidpoint_apply, gridRestrict_apply] using
            hmid_u_err p) htd_pt)).trans_eq (by ring)
    have htot : |secondOrderStepTruncS L κ M F f uExact t0 τ| ≤
        C_s_τ * τ ^ 2 + C_s_h * h ^ 2 := by
      rw [show secondOrderStepTruncS L κ M F f uExact t0 τ =
          term1 + (Q - boxIntegral L ψ) + (gMid - 1) * Q + term4 - term5 by
        rw [secondOrderStepTruncS_def]; dsimp only [term1, term4, term5, t1, tMid, gMid, Q]
        rw [discreteInner_sub_right]; ring]
      dsimp only [C_s_τ, C_s_h]
      linarith [abs_sub (term1 + (Q - boxIntegral L ψ) + (gMid - 1) * Q + term4) term5,
        abs_add_le (term1 + (Q - boxIntegral L ψ) + (gMid - 1) * Q) term4,
        abs_add_le (term1 + (Q - boxIntegral L ψ)) ((gMid - 1) * Q),
        abs_add_le term1 (Q - boxIntegral L ψ), hS1, hS2, hS3, hS4, hS5]
    have hCe_s1 : C_s_τ ≤ Ce :=
      ((le_max_left C_s_τ C_s_h).trans (le_max_right _ _)).trans (by dsimp only [Ce]; linarith)
    have hCe_s2 : C_s_h ≤ Ce :=
      ((le_max_right C_s_τ C_s_h).trans (le_max_right _ _)).trans (by dsimp only [Ce]; linarith)
    nlinarith [sq_nonneg τ, sq_nonneg h]
  exact ⟨htruncU, htruncS⟩

/-- **Uniform Crank–Nicolson step-level truncation error bound** for globally $C^2$ reactions $f$
with $F' = -f$ on $\mathbb{R}$. -/
theorem exists_secondOrderStep_truncation_bound
    {L T ε κ : ℝ} {F f : ℝ → ℝ} {uInit : ℝ × ℝ → ℝ} {uExact : ℝ → ℝ × ℝ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hf : ContDiff ℝ 2 f) (hFf : ∀ x : ℝ, HasDerivAt F (-f x) x)
    (hsol : IsClassicalAllenCahnSolution L T ε f uInit uExact)
    (hu_reg : ContDiff ℝ 4 (Function.uncurry uExact)) :
    ∃ Ce > 0, ∀ (M : ℕ) [NeZero M], ∀ t0 τ : ℝ,
      0 ≤ t0 → 0 < τ → t0 + τ ≤ T →
        discreteL2Norm L M (secondOrderStepTruncU L ε κ M F f uExact t0 τ) ≤
          Ce * (τ ^ 2 + (meshStep L M) ^ 2) ∧
        |secondOrderStepTruncS L κ M F f uExact t0 τ| ≤
          Ce * (τ ^ 2 + (meshStep L M) ^ 2) :=
  exists_secondOrderStep_truncation_bound_on_open hL hT isOpen_univ hf.contDiffOn
    (fun x _ ↦ hFf x) hsol hu_reg (fun _ _ _ ↦ trivial)

/-- **Rollout-level truncation error bound for `sESAV2` (open-domain version)**: for all
$M \neq 0$, $\tau > 0$, and $n \in \mathbb{N}$ with $(n + 1)\tau \le T$,
$\|R_{2u}^n\| \le C_e (\tau^2 + h^2)$ and $|R_{2s}^n| \le C_e (\tau^2 + h^2)$. -/
theorem exists_sESAV2_truncation_bound_on_open
    {L T ε κ : ℝ} {U : Set ℝ} {F f : ℝ → ℝ} {uInit : ℝ × ℝ → ℝ} {uExact : ℝ → ℝ × ℝ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hU_open : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (hFf : ∀ x ∈ U, HasDerivAt F (-f x) x)
    (hsol : IsClassicalAllenCahnSolution L T ε f uInit uExact)
    (hu_reg : ContDiff ℝ 4 (Function.uncurry uExact))
    (hu_mem : ∀ t ∈ Set.Icc 0 T, ∀ p : ℝ × ℝ, uExact t p ∈ U) :
    ∃ Ce > 0, ∀ (M : ℕ) [NeZero M], ∀ τ : ℝ, 0 < τ → ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * τ ≤ T →
      discreteL2Norm L M (sESAV2TruncU L ε κ τ M F f uExact n) ≤
        Ce * (τ ^ 2 + (meshStep L M) ^ 2) ∧
      |sESAV2TruncS L κ τ M F f uExact n| ≤ Ce * (τ ^ 2 + (meshStep L M) ^ 2) := by
  obtain ⟨Ce, hCe, hstep⟩ :=
    exists_secondOrderStep_truncation_bound_on_open (κ := κ) hL hT hU_open hf hFf hsol hu_reg hu_mem
  refine ⟨Ce, hCe, fun M _ τ hτ n hn ↦ ?_⟩
  rw [sESAV2TruncU_def, sESAV2TruncS_def]
  exact hstep M ((n : ℝ) * τ) τ (by positivity) hτ (by push_cast at hn; linarith)

/-- **Rollout-level truncation error bound for `sESAV2`** for globally $C^2$ reactions $f$ with
$F' = -f$ on $\mathbb{R}$. -/
theorem exists_sESAV2_truncation_bound
    {L T ε κ : ℝ} {F f : ℝ → ℝ} {uInit : ℝ × ℝ → ℝ} {uExact : ℝ → ℝ × ℝ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hf : ContDiff ℝ 2 f) (hFf : ∀ x : ℝ, HasDerivAt F (-f x) x)
    (hsol : IsClassicalAllenCahnSolution L T ε f uInit uExact)
    (hu_reg : ContDiff ℝ 4 (Function.uncurry uExact)) :
    ∃ Ce > 0, ∀ (M : ℕ) [NeZero M], ∀ τ : ℝ, 0 < τ → ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * τ ≤ T →
      discreteL2Norm L M (sESAV2TruncU L ε κ τ M F f uExact n) ≤
        Ce * (τ ^ 2 + (meshStep L M) ^ 2) ∧
      |sESAV2TruncS L κ τ M F f uExact n| ≤ Ce * (τ ^ 2 + (meshStep L M) ^ 2) :=
  exists_sESAV2_truncation_bound_on_open hL hT isOpen_univ hf.contDiffOn
    (fun x _ ↦ hFf x) hsol hu_reg (fun _ _ _ ↦ trivial)

/-! ### 3. Non-Degenerate Intended-Domain Joint Witness -/

/-- **Non-degenerate intended-domain joint witness for `exists_sESAV2_truncation_bound_on_open`**:
on the spatially non-constant 2D periodic solution `decayingMode2D 1 1` ($L = 1$, $T = 1$,
$\varepsilon = 1$, $\kappa = 2$, $U = (-2, 2)$), all hypotheses hold jointly and yield an explicit
$O(\tau^2 + h^2)$ truncation bound across all meshes `M ≠ 0` and steps `(n + 1) * τ ≤ 1`. -/
theorem exists_decayingMode_sESAV2_truncation_witness :
    let uInit : ℝ × ℝ → ℝ := decayingMode2D 1 1 0
    let uExact : ℝ → ℝ × ℝ → ℝ := decayingMode2D 1 1
    uInit (0, 0) ≠ uInit (1 / 2, 0) ∧
    IsClassicalAllenCahnSolution 1 1 1 (fun _ ↦ 0) uInit uExact ∧
    (∀ t ∈ Set.Icc 0 1, ∀ p : ℝ × ℝ, uExact t p ∈ Set.Ioo (-2 : ℝ) 2) ∧
    ∃ Ce > 0, ∀ (M : ℕ) [NeZero M], ∀ τ : ℝ, 0 < τ → ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * τ ≤ 1 →
      discreteL2Norm 1 M (sESAV2TruncU 1 1 2 τ M (fun _ ↦ 1) (fun _ ↦ 0) uExact n) ≤
        Ce * (τ ^ 2 + (meshStep 1 M) ^ 2) ∧
      |sESAV2TruncS 1 2 τ M (fun _ ↦ 1) (fun _ ↦ 0) uExact n| ≤
        Ce * (τ ^ 2 + (meshStep 1 M) ^ 2) := by
  dsimp only
  have hL : (0 : ℝ) < 1 := zero_lt_one
  let uInit : ℝ × ℝ → ℝ := decayingMode2D 1 1 0
  let uExact : ℝ → ℝ × ℝ → ℝ := decayingMode2D 1 1
  have hsol : IsClassicalAllenCahnSolution 1 1 1 (fun _ ↦ 0) uInit uExact :=
    isClassicalAllenCahnSolution_decayingMode2D hL 1 1
  have hu_reg : ContDiff ℝ 4 (Function.uncurry uExact) := by
    have heq : Function.uncurry uExact = fun q : ℝ × (ℝ × ℝ) ↦
        (1 / 2) * Real.exp (-8 * Real.pi ^ 2 * q.1) *
          Real.cos (2 * Real.pi * q.2.1) * Real.cos (2 * Real.pi * q.2.2) := by
      ext ⟨t, x, y⟩; simp [uExact, decayingMode2D_def]
    rw [heq]; fun_prop
  have hu_mem : ∀ t ∈ Set.Icc 0 1, ∀ p : ℝ × ℝ, uExact t p ∈ Set.Ioo (-2 : ℝ) 2 := fun t ht p ↦ by
    have hbd := (decayingMode2D_energy_and_mbp (ε := 1) hL zero_le_one).2.2 t ht p
    rw [abs_le] at hbd; exact ⟨by linarith, by linarith⟩
  exact ⟨(decayingMode2D_energy_and_mbp (ε := 1) hL zero_le_one).1, hsol, hu_mem,
    exists_sESAV2_truncation_bound_on_open (κ := 2) (F := fun _ ↦ 1) hL hL isOpen_Ioo
      contDiffOn_const (fun _ _ ↦ (hasDerivAt_const _ (1 : ℝ)).congr_deriv (by ring))
      hsol hu_reg hu_mem⟩

end Papers.arxiv_2203_06829
