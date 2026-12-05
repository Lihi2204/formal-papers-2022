module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Correa, Andreas Fring, Takanobu
   Taira, "Moduli spaces for PT-regularized solitons", arXiv:2208.03199 (v1),
   https://arxiv.org/abs/2208.03199, DOI: https://doi.org/10.1007/JHEP10(2022)109. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03199.CollectiveCoordinates
public import Papers.arxiv_2208_03199.HirotaTwoSoliton
public import Papers.arxiv_2208_03199.TwoSolitonContour
public import Papers.arxiv_2208_03199.TwoSolitonIntegrals

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Two-Soliton Moduli Metric, Reduced Potential, Global Bounds, and Dynamics

Formalization of Section 3.4 of `arXiv:2208.03199v1` (`NHModuli.tex:253-305`, Figs. `Vred2.pdf`,
`gred2.pdf`, `compare3.pdf`) under standard Lean axioms: general-`\beta` (`\sin \beta \neq 0`)
closed-form contour evaluations on `phiTwoSuperposPlus` and `phiTwoSuperposMinus`, parity, exact
`k`-decomposition `V_{\mathrm{red}} = k A(u) + B(u)/k` (`A = -12 - \frac{1}{2} k g`), `u \to 0`
and `u \to \pm\infty` limits, global bounds `-12/k < g(u, k) < 0` and `V_{\mathrm{red}}(u, k) < 0`,
scattering-binding crossover, and reduced Euler–Lagrange / energy conservation for `u(0) =
\mathrm{arcosh}(P(\kappa))`.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_03199

open Complex Filter MeasureTheory Set
open scoped Real Topology

/-! ### General-`\beta` contour reduction and closed-form moduli functionals -/

private lemma periodic_add_int_mul {α : Type*} (f : ℝ → α) (p : ℝ)
    (hp : ∀ x, f (x + p) = f x) (m : ℤ) (x : ℝ) : f (x + (m : ℝ) * p) = f x := by
  have hnat : ∀ n : ℕ, ∀ y : ℝ, f (y + (n : ℝ) * p) = f y := fun n y ↦ by
    induction n generalizing y with
    | zero => simp
    | succ n ih => rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, hp, ih]
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · exact hnat n x
  · have h := hnat n (x + ((-(n : ℤ) : ℤ) : ℝ) * p)
    rw [show x + ((-(n : ℤ) : ℤ) : ℝ) * p + (n : ℝ) * p = x by push_cast; ring] at h
    exact h.symm

private lemma beta_reduce_Ioo_aux (F : ℝ → ℝ → ℂ)
    (hper : ∀ β x, F (β + 2 * Real.pi) x = F β x)
    (heven : ∀ β, ∫ x : ℝ, F (-β) x = ∫ x : ℝ, F β x) {β : ℝ} (hβ : Real.sin β ≠ 0) :
    ∃ β₀ ∈ Ioo 0 Real.pi, ∫ x : ℝ, F β x = ∫ x : ℝ, F β₀ x := by
  let m : ℤ := ⌊β / (2 * Real.pi)⌋; let r : ℝ := β - (m : ℝ) * (2 * Real.pi)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hr0 : 0 ≤ r := by
    dsimp [r]; nlinarith [(le_div_iff₀ h2pi).mp (Int.floor_le (β / (2 * Real.pi)))]
  have hr2pi : r < 2 * Real.pi := by
    dsimp [r]; nlinarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (β / (2 * Real.pi)))]
  have hβ_eq : β = r + (m : ℝ) * (2 * Real.pi) := by dsimp [r]; ring
  have hr_eq : ∫ x : ℝ, F β x = ∫ x : ℝ, F r x := by
    congr 1; ext x; rw [hβ_eq]
    exact periodic_add_int_mul (fun b ↦ F b x) (2 * Real.pi) (fun b ↦ hper b x) m r
  have hsin_r : Real.sin r ≠ 0 := by
    rw [hβ_eq, periodic_add_int_mul Real.sin (2 * Real.pi) Real.sin_add_two_pi m r] at hβ; exact hβ
  have hr_ne0 : r ≠ 0 := fun h0 ↦ hsin_r (by simp [h0])
  have hr_ne_pi : r ≠ Real.pi := fun hpi ↦ hsin_r (by simp [hpi])
  rcases lt_or_gt_of_ne hr_ne_pi with hlt | hgt
  · exact ⟨r, ⟨lt_of_le_of_ne hr0 hr_ne0.symm, hlt⟩, hr_eq⟩
  · refine ⟨2 * Real.pi - r, ⟨sub_pos.mpr hr2pi, by linarith⟩, ?_⟩
    rw [hr_eq, ← heven r]; congr 1; ext x
    rw [← hper (-r) x, show -r + 2 * Real.pi = 2 * Real.pi - r by ring]

/-- Closed-form contour integral `\int_{-\infty}^{\infty} G(x)\,dx = g(u, k)`. -/
theorem integral_twoSolitonMetricIntegrand_eq_closed {u k β : ℝ}
    (hk : 0 < k) (hu0 : u ≠ 0) (hua : |u| ≠ Real.arcosh 2) (hβ : Real.sin β ≠ 0) :
    ∫ x : ℝ, twoSolitonMetricIntegrand u k β (x : ℂ) = (twoSolitonMetricClosed u k : ℂ) := by
  obtain ⟨β₀, hβ₀, hint⟩ := beta_reduce_Ioo_aux
    (fun b x ↦ twoSolitonMetricIntegrand u k b (x : ℂ))
    (fun b x ↦ twoSolitonMetricIntegrand_add_two_pi_beta u k b (x : ℂ))
    (fun b ↦ integral_twoSolitonMetricIntegrand_neg_beta u k b) hβ
  rw [hint, integral_twoSolitonMetricIntegrand_eq_neg_mul_sum_residue hk hu0 hua hβ₀,
    neg_mul_sum_residue_twoSolitonMetricIntegrand hk.ne' hu0 hua β₀]

/-- Closed-form contour integral `\int_{-\infty}^{\infty} W(x)\,dx = V_{\mathrm{red}}(u, k)`. -/
theorem integral_twoSolitonPotentialIntegrand_eq_closed {u k β : ℝ}
    (hk : 0 < k) (hu0 : u ≠ 0) (hua : |u| ≠ Real.arcosh 2) (hβ : Real.sin β ≠ 0) :
    ∫ x : ℝ, twoSolitonPotentialIntegrand u k β (x : ℂ) =
      (twoSolitonPotentialClosed u k : ℂ) := by
  obtain ⟨β₀, hβ₀, hint⟩ := beta_reduce_Ioo_aux
    (fun b x ↦ twoSolitonPotentialIntegrand u k b (x : ℂ))
    (fun b x ↦ twoSolitonPotentialIntegrand_add_two_pi_beta u k b (x : ℂ))
    (fun b ↦ integral_twoSolitonPotentialIntegrand_neg_beta u k b) hβ
  rw [hint, integral_twoSolitonPotentialIntegrand_eq_neg_mul_sum_residue hk hu0 hua hβ₀,
    neg_mul_sum_residue_twoSolitonPotentialIntegrand hk.ne' hu0 hua β₀]

/-- Closed-form moduli metric `g(u, k)` on `\phi_+^{(2)}` (, `NHModuli.tex:255-259`). -/
theorem moduliMetric1D_phiTwoSuperposPlus_eq_closed {u k β : ℝ}
    (hk : 0 < k) (hu0 : u ≠ 0) (hua : |u| ≠ Real.arcosh 2) (hβ : Real.sin β ≠ 0) :
    moduliMetric1D (phiTwoSuperposPlus k β) u = (twoSolitonMetricClosed u k : ℂ) := by
  rw [moduliMetric1D_phiTwoSuperposPlus hk hβ,
    integral_twoSolitonMetricIntegrand_eq_closed hk hu0 hua hβ]

private lemma deriv_even_zero {f : ℝ → ℂ} (hf : ∀ v : ℝ, f (-v) = f v) : deriv f 0 = 0 := by
  by_cases hdiff : DifferentiableAt ℝ f 0
  · have hd := ((by simpa using hdiff.hasDerivAt : HasDerivAt f (deriv f 0) (-0)).scomp 0
      (hasDerivAt_neg (0 : ℝ)))
    rw [show (f ∘ fun v : ℝ ↦ -v) = f from funext hf] at hd
    have heq := hdiff.hasDerivAt.unique hd
    simp only [neg_smul, one_smul] at heq; linear_combination heq / 2
  · exact deriv_zero_of_not_differentiableAt hdiff

/-- Vanishing of the moduli metric at the origin `g_+(0) = 0` for `phiTwoSuperposPlus`. -/
theorem moduliMetric1D_phiTwoSuperposPlus_zero (k β : ℝ) :
    moduliMetric1D (phiTwoSuperposPlus k β) 0 = 0 := by
  rw [moduliMetric1D_apply]
  have hz : (fun x : ℝ ↦ (deriv (fun v ↦ phiTwoSuperposPlus k β x v) 0) ^ 2) = fun _ ↦ 0 := by
    ext x; rw [deriv_even_zero fun v ↦ by simp only [phiTwoSuperposPlus_apply, Real.cosh_neg],
      sq, mul_zero]
  rw [hz, integral_zero]

/-- Closed-form reduced potential `V_{\mathrm{red}}(u, k)` on `\phi_+^{(2)}` (,
, `NHModuli.tex:263-277`). -/
theorem reducedPotential1D_phiTwoSuperposPlus_eq_closed {u k β : ℝ}
    (hk : 0 < k) (hu0 : u ≠ 0) (hua : |u| ≠ Real.arcosh 2) (hβ : Real.sin β ≠ 0) :
    reducedPotential1D bulloughDoddPotential (phiTwoSuperposPlus k β) u =
      (twoSolitonPotentialClosed u k : ℂ) := by
  rw [reducedPotential1D_phiTwoSuperposPlus hk hβ,
    integral_twoSolitonPotentialIntegrand_eq_closed hk hu0 hua hβ]

private lemma phiTwoSuperposMinus_eq_plus_sub_pi (k β : ℝ) :
    phiTwoSuperposMinus k β = phiTwoSuperposPlus k (β - Real.pi) := by
  ext x u; simpa only [sub_add_cancel] using phiTwoSuperposMinus_add_pi k (β - Real.pi) x u

/-- Closed-form moduli metric `g(u, k)` on `\phi_-^{(2)}`. -/
theorem moduliMetric1D_phiTwoSuperposMinus_eq_closed {u k β : ℝ}
    (hk : 0 < k) (hu0 : u ≠ 0) (hua : |u| ≠ Real.arcosh 2) (hβ : Real.sin β ≠ 0) :
    moduliMetric1D (phiTwoSuperposMinus k β) u = (twoSolitonMetricClosed u k : ℂ) := by
  rw [phiTwoSuperposMinus_eq_plus_sub_pi]
  exact moduliMetric1D_phiTwoSuperposPlus_eq_closed hk hu0 hua (by simpa [Real.sin_sub_pi] using hβ)

/-- Vanishing of the moduli metric at the origin `g_-(0) = 0` for `phiTwoSuperposMinus`. -/
theorem moduliMetric1D_phiTwoSuperposMinus_zero (k β : ℝ) :
    moduliMetric1D (phiTwoSuperposMinus k β) 0 = 0 := by
  rw [phiTwoSuperposMinus_eq_plus_sub_pi]; exact moduliMetric1D_phiTwoSuperposPlus_zero k _

/-- Closed-form reduced potential `V_{\mathrm{red}}(u, k)` on `\phi_-^{(2)}`. -/
theorem reducedPotential1D_phiTwoSuperposMinus_eq_closed {u k β : ℝ}
    (hk : 0 < k) (hu0 : u ≠ 0) (hua : |u| ≠ Real.arcosh 2) (hβ : Real.sin β ≠ 0) :
    reducedPotential1D bulloughDoddPotential (phiTwoSuperposMinus k β) u =
      (twoSolitonPotentialClosed u k : ℂ) := by
  rw [phiTwoSuperposMinus_eq_plus_sub_pi]
  exact reducedPotential1D_phiTwoSuperposPlus_eq_closed hk hu0 hua
    (by simpa [Real.sin_sub_pi] using hβ)

/-! ### Parity, exact `k`-decomposition, and `x = \sinh^2 u` algebra -/

/-- Evenness `g(-u, k) = g(u, k)` of the closed-form two-soliton moduli metric. -/
theorem twoSolitonMetricClosed_neg (u k : ℝ) :
    twoSolitonMetricClosed (-u) k = twoSolitonMetricClosed u k := by
  simp only [twoSolitonMetricClosed_apply, mul_neg, Real.cosh_neg, Real.sinh_neg, neg_sq,
    div_neg, neg_mul, neg_neg]

/-- Coefficient of `k` in the closed-form two-soliton reduced potential `V_{\mathrm{red}}(u, k)`. -/
def twoSolitonPotentialLeading (u : ℝ) : ℝ :=
  2 * ((4 * √3 * Real.arcosh 2 - u * Real.sinh (2 * u)) / (Real.cosh (2 * u) - 7) +
      2 * (2 * u * Real.sinh (2 * u) + √3 * Real.arcosh 2) / (Real.cosh (2 * u) + 2) - 3) -
    6 * u * (Real.cosh u / Real.sinh u)

theorem twoSolitonPotentialLeading_def :
    twoSolitonPotentialLeading = fun u : ℝ ↦
      2 * ((4 * √3 * Real.arcosh 2 - u * Real.sinh (2 * u)) / (Real.cosh (2 * u) - 7) +
          2 * (2 * u * Real.sinh (2 * u) + √3 * Real.arcosh 2) / (Real.cosh (2 * u) + 2) - 3) -
        6 * u * (Real.cosh u / Real.sinh u) := by rfl

@[simp]
theorem twoSolitonPotentialLeading_apply (u : ℝ) :
    twoSolitonPotentialLeading u =
      2 * ((4 * √3 * Real.arcosh 2 - u * Real.sinh (2 * u)) / (Real.cosh (2 * u) - 7) +
          2 * (2 * u * Real.sinh (2 * u) + √3 * Real.arcosh 2) / (Real.cosh (2 * u) + 2) - 3) -
        6 * u * (Real.cosh u / Real.sinh u) := by rfl

/-- Coefficient of `1 / k` in `V_{\mathrm{red}}(u, k)`. -/
def twoSolitonPotentialSubleading (u : ℝ) : ℝ :=
  (Real.cosh u / Real.sinh u) * (45 * u * (Real.sinh u ^ 2)⁻¹ / 2) +
    9 / (2 * (Real.cosh (2 * u) - 7) ^ 3) *
      (118 - 291 * Real.cosh (2 * u) + 30 * Real.cosh (4 * u) -
        4 * √3 * Real.arcosh 2 * (14 * Real.cosh (2 * u) + Real.cosh (4 * u) - 3) -
        Real.cosh (6 * u) + 1080 * (Real.sinh u ^ 2)⁻¹ +
        94 * u * Real.sinh (2 * u) + 7 * u * Real.sinh (4 * u))

theorem twoSolitonPotentialSubleading_def :
    twoSolitonPotentialSubleading = fun u : ℝ ↦
      (Real.cosh u / Real.sinh u) * (45 * u * (Real.sinh u ^ 2)⁻¹ / 2) +
        9 / (2 * (Real.cosh (2 * u) - 7) ^ 3) *
          (118 - 291 * Real.cosh (2 * u) + 30 * Real.cosh (4 * u) -
            4 * √3 * Real.arcosh 2 * (14 * Real.cosh (2 * u) + Real.cosh (4 * u) - 3) -
            Real.cosh (6 * u) + 1080 * (Real.sinh u ^ 2)⁻¹ +
            94 * u * Real.sinh (2 * u) + 7 * u * Real.sinh (4 * u)) := by rfl

@[simp]
theorem twoSolitonPotentialSubleading_apply (u : ℝ) :
    twoSolitonPotentialSubleading u =
      (Real.cosh u / Real.sinh u) * (45 * u * (Real.sinh u ^ 2)⁻¹ / 2) +
        9 / (2 * (Real.cosh (2 * u) - 7) ^ 3) *
          (118 - 291 * Real.cosh (2 * u) + 30 * Real.cosh (4 * u) -
            4 * √3 * Real.arcosh 2 * (14 * Real.cosh (2 * u) + Real.cosh (4 * u) - 3) -
            Real.cosh (6 * u) + 1080 * (Real.sinh u ^ 2)⁻¹ +
            94 * u * Real.sinh (2 * u) + 7 * u * Real.sinh (4 * u)) := by rfl

/-- Evenness `A(-u) = A(u)` of the leading `k`-coefficient. -/
theorem twoSolitonPotentialLeading_neg (u : ℝ) :
    twoSolitonPotentialLeading (-u) = twoSolitonPotentialLeading u := by
  simp only [twoSolitonPotentialLeading_apply, mul_neg, Real.cosh_neg, Real.sinh_neg,
    neg_mul, div_neg, neg_neg]

/-- Evenness `B(-u) = B(u)` of the subleading `1 / k`-coefficient. -/
theorem twoSolitonPotentialSubleading_neg (u : ℝ) :
    twoSolitonPotentialSubleading (-u) = twoSolitonPotentialSubleading u := by
  simp only [twoSolitonPotentialSubleading_apply, mul_neg, Real.cosh_neg, Real.sinh_neg,
    neg_sq, div_neg, neg_mul, neg_neg]; ring

/-- Exact `k`-decomposition `V_{\mathrm{red}}(u, k) = k A(u) + B(u) / k` for all `k \neq 0`. -/
theorem twoSolitonPotentialClosed_eq_leading_add_subleading (u : ℝ) {k : ℝ} (hk : k ≠ 0) :
    twoSolitonPotentialClosed u k =
      k * twoSolitonPotentialLeading u + twoSolitonPotentialSubleading u / k := by
  apply mul_left_cancel₀ hk
  rw [twoSolitonPotentialClosed_apply, twoSolitonPotentialLeading_apply,
    twoSolitonPotentialSubleading_apply,
    show 45 * u * (Real.sinh u ^ 2)⁻¹ / (2 * k) =
      (45 * u * (Real.sinh u ^ 2)⁻¹ / 2) / k by rw [div_div, mul_comm 2 k],
    show 9 / (2 * k * (Real.cosh (2 * u) - 7) ^ 3) =
      (9 / (2 * (Real.cosh (2 * u) - 7) ^ 3)) / k by rw [div_div]; congr 1; ring]
  ring

/-- Evenness `V_{\mathrm{red}}(-u, k) = V_{\mathrm{red}}(u, k)` of the reduced potential. -/
theorem twoSolitonPotentialClosed_neg (u k : ℝ) :
    twoSolitonPotentialClosed (-u) k = twoSolitonPotentialClosed u k := by
  by_cases hk : k = 0
  · subst hk; simp [twoSolitonPotentialClosed_apply]
  · rw [twoSolitonPotentialClosed_eq_leading_add_subleading (-u) hk,
      twoSolitonPotentialClosed_eq_leading_add_subleading u hk,
      twoSolitonPotentialLeading_neg, twoSolitonPotentialSubleading_neg]

private lemma sinh_pos_of_pos {u : ℝ} (hu : 0 < u) : 0 < Real.sinh u := by
  simpa [Real.sinh_zero] using Real.sinh_strictMono hu

private lemma sinh_ne_zero_of_ne_zero {u : ℝ} (hu0 : u ≠ 0) : Real.sinh u ≠ 0 :=
  fun h0 ↦ hu0 (Real.sinh_eq_zero.mp h0)

private lemma cosh_arcosh_two : Real.cosh (Real.arcosh 2) = 2 := Real.cosh_arcosh (by norm_num)

private lemma sinh_arcosh_two_sq : Real.sinh (Real.arcosh 2) ^ 2 = 3 := by
  have h := Real.cosh_sq_sub_sinh_sq (Real.arcosh 2); rw [cosh_arcosh_two] at h; linarith

private lemma sinh_arcosh_two : Real.sinh (Real.arcosh 2) = √3 := by
  rw [← Real.sqrt_sq (sinh_pos_of_pos Real.arcosh_two_pos).le, sinh_arcosh_two_sq]

private lemma abs_eq_arcosh_two_iff (u : ℝ) : |u| = Real.arcosh 2 ↔ Real.cosh u = 2 :=
  ⟨fun h ↦ by rw [← Real.cosh_abs, h, cosh_arcosh_two],
   fun h ↦ by rw [← Real.arcosh_cosh_eq_abs, h]⟩

private lemma sinh_sq_ne_three_of_abs_ne {u : ℝ} (hua : |u| ≠ Real.arcosh 2) :
    Real.sinh u ^ 2 ≠ 3 := fun h3 ↦ by
  have hc2 : Real.cosh u ^ 2 = 4 := by linarith [Real.cosh_sq_sub_sinh_sq u]
  exact hua ((abs_eq_arcosh_two_iff u).mpr (by nlinarith [Real.cosh_pos u]))

private lemma cosh_two_eq (u : ℝ) : Real.cosh (2 * u) = 2 * Real.sinh u ^ 2 + 1 := by
  rw [two_mul, Real.cosh_add]; linarith [Real.cosh_sq_sub_sinh_sq u]

private lemma sinh_two_eq (u : ℝ) : Real.sinh (2 * u) = 2 * Real.sinh u * Real.cosh u := by
  rw [two_mul, Real.sinh_add]; ring

private lemma cosh_two_sub_seven_ne_zero {u : ℝ} (hua : |u| ≠ Real.arcosh 2) :
    Real.cosh (2 * u) - 7 ≠ 0 := by
  rw [cosh_two_eq]; intro h0; exact sinh_sq_ne_three_of_abs_ne hua (by linarith)

private lemma cosh_two_add_two_pos (u : ℝ) : 0 < Real.cosh (2 * u) + 2 := by
  linarith [Real.cosh_pos (2 * u)]

private lemma cosh_four_six_eq (u : ℝ) :
    Real.cosh (4 * u) = 8 * Real.sinh u ^ 4 + 8 * Real.sinh u ^ 2 + 1 ∧
    Real.sinh (4 * u) = 4 * Real.sinh u * Real.cosh u * (2 * Real.sinh u ^ 2 + 1) ∧
    Real.cosh (6 * u) = 32 * Real.sinh u ^ 6 + 48 * Real.sinh u ^ 4 + 18 * Real.sinh u ^ 2 + 1 := by
  have hc2 := cosh_two_eq u; have hs2 := sinh_two_eq u
  have hcs : Real.cosh u ^ 2 = Real.sinh u ^ 2 + 1 := by linarith [Real.cosh_sq_sub_sinh_sq u]
  have hc4 : Real.cosh (4 * u) = 8 * Real.sinh u ^ 4 + 8 * Real.sinh u ^ 2 + 1 := by
    rw [show (4 * u : ℝ) = 2 * u + 2 * u by ring, Real.cosh_add, hc2, hs2]
    linear_combination 4 * Real.sinh u ^ 2 * hcs
  have hs4 : Real.sinh (4 * u) = 4 * Real.sinh u * Real.cosh u * (2 * Real.sinh u ^ 2 + 1) := by
    rw [show (4 * u : ℝ) = 2 * u + 2 * u by ring, Real.sinh_add, hc2, hs2]; ring
  refine ⟨hc4, hs4, ?_⟩
  rw [show (6 * u : ℝ) = 4 * u + 2 * u by ring, Real.cosh_add, hc4, hs4, hc2, hs2]
  linear_combination (16 * Real.sinh u ^ 4 + 8 * Real.sinh u ^ 2) * hcs

/-- Exact relation `A(u) = -12 - \frac{1}{2} k\,g(u, k)`. -/
theorem twoSolitonPotentialLeading_eq_metric {u k : ℝ}
    (hk : k ≠ 0) (hu0 : u ≠ 0) (hua : |u| ≠ Real.arcosh 2) :
    twoSolitonPotentialLeading u = -12 - (1 / 2 : ℝ) * (k * twoSolitonMetricClosed u k) := by
  rw [twoSolitonPotentialLeading_apply, twoSolitonMetricClosed_apply]
  have hS := sinh_ne_zero_of_ne_zero hu0
  have hd1 := cosh_two_sub_seven_ne_zero hua; have hd2 := (cosh_two_add_two_pos u).ne'
  rw [cosh_two_eq] at hd1 hd2; rw [cosh_two_eq, sinh_two_eq]
  field_simp [hk, hS, hd1, hd2]; ring

private def polyPu (x : ℝ) : ℝ := 96 * x ^ 3 - 144 * x ^ 2 + 1080 * x - 1080

private def polyPc (x : ℝ) : ℝ :=
  -32 * x ^ 4 + 192 * x ^ 3 - 360 * x ^ 2 - 144 * x + 1080 -
    4 * (4 * √3 * Real.arcosh 2) * x * (2 * x ^ 2 + 9 * x + 3)

private lemma twoSolitonPotentialSubleading_eq_poly {u : ℝ} (hu0 : u ≠ 0)
    (hua : |u| ≠ Real.arcosh 2) :
    let x := Real.sinh u ^ 2
    twoSolitonPotentialSubleading u = (9 / (16 * x * (x - 3) ^ 3)) *
      (polyPu x * (u * Real.cosh u / Real.sinh u) + polyPc x) := by
  intro x; have hS := sinh_ne_zero_of_ne_zero hu0
  have hx0 : x ≠ 0 := pow_ne_zero 2 hS
  have hx3 : x - 3 ≠ 0 := sub_ne_zero.mpr (sinh_sq_ne_three_of_abs_ne hua)
  obtain ⟨hc4, hs4, hc6⟩ := cosh_four_six_eq u
  rw [twoSolitonPotentialSubleading_apply, cosh_two_eq, sinh_two_eq, hc4, hs4, hc6]
  dsimp only [polyPu, polyPc]
  rw [show 2 * Real.sinh u ^ 2 + 1 - 7 = 2 * (x - 3) by dsimp [x]; ring]
  change (Real.cosh u / Real.sinh u) * (45 * u * x⁻¹ / 2) + 9 / (2 * (2 * (x - 3)) ^ 3) * _ = _
  field_simp [hS, hx0, hx3]; ring

/-! ### Exact `u \to 0` and `u \to \pm\infty` asymptotic limits -/

private lemma tendsto_nhdsWithin_ne_zero {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto f (𝓝[≠] 0) (𝓝 (f 0)) := hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_sinh_div_zero : Tendsto (fun u : ℝ ↦ Real.sinh u / u) (𝓝[≠] 0) (𝓝 1) :=
  (by simpa using Real.hasDerivAt_sinh 0 : HasDerivAt Real.sinh 1 0).tendsto_slope_zero.congr
    fun t ↦ by simp only [Real.sinh_zero, sub_zero, zero_add, smul_eq_mul, inv_mul_eq_div]

private lemma tendsto_div_sinh_zero : Tendsto (fun u : ℝ ↦ u / Real.sinh u) (𝓝[≠] 0) (𝓝 1) := by
  simpa [inv_div] using tendsto_sinh_div_zero.inv₀ one_ne_zero

/-- Zero-separation limit `\lim_{u \to 0} g(u, k) = 0` (`NHModuli.tex:259`, Fig. `gred2.pdf`). -/
theorem tendsto_twoSolitonMetricClosed_zero (k : ℝ) :
    Tendsto (fun u ↦ twoSolitonMetricClosed u k) (𝓝[≠] 0) (𝓝 0) := by
  have hc : Tendsto Real.cosh (𝓝[≠] 0) (𝓝 1) := by
    simpa [Real.cosh_zero] using tendsto_nhdsWithin_ne_zero Real.continuous_cosh
  have hs : Tendsto Real.sinh (𝓝[≠] 0) (𝓝 0) := by
    simpa [Real.sinh_zero] using tendsto_nhdsWithin_ne_zero Real.continuous_sinh
  have hc2 : Tendsto (fun u : ℝ ↦ Real.cosh (2 * u)) (𝓝[≠] 0) (𝓝 1) := by
    simpa [Real.cosh_zero] using tendsto_nhdsWithin_ne_zero
      (by fun_prop : Continuous fun u : ℝ ↦ Real.cosh (2 * u))
  have hnum := (((tendsto_div_sinh_zero.const_mul 6).mul hc).mul (hc2.sub_const 4)).sub
    ((hs.pow 2).const_mul (4 * √3 * Real.arcosh 2))
  have hden := (hc2.sub_const 7).mul (hc2.add_const 2)
  have hmain := ((hnum.div hden (by norm_num)).sub_const 1).const_mul (12 / k)
  rw [show 12 / k * ((6 * 1 * 1 * (1 - 4) - 4 * √3 * Real.arcosh 2 * 0 ^ 2) /
    ((1 - 7) * (1 + 2)) - 1) = 0 by ring] at hmain
  exact hmain.congr fun u ↦ by
    dsimp only [Pi.mul_apply, Pi.sub_apply, Pi.div_apply, Pi.pow_apply]
    rw [twoSolitonMetricClosed_apply]; ring

private lemma tendsto_exp_neg_two_atTop :
    Tendsto (fun u : ℝ ↦ Real.exp (-2 * u)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))

private lemma exp_neg_two_mul (u : ℝ) : Real.exp (-2 * u) = (Real.exp u)⁻¹ * (Real.exp u)⁻¹ := by
  rw [← Real.exp_neg, ← Real.exp_add]; ring_nf

private lemma tendsto_div_sinh_atTop : Tendsto (fun u : ℝ ↦ u / Real.sinh u) atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 : Tendsto (fun u : ℝ ↦ (1 - Real.exp (-2 * u)) / 2) atTop (𝓝 (1 / 2)) := by
    simpa using (tendsto_exp_neg_two_atTop.const_sub 1).div_const 2
  have hdiv := h1.div h2 (by norm_num); rw [zero_div] at hdiv
  refine hdiv.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  dsimp only [Pi.div_apply]; rw [Real.sinh_eq, exp_neg_two_mul, Real.exp_neg]
  have hne : Real.exp u - (Real.exp u)⁻¹ ≠ 0 := by
    linarith [inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr hu), Real.one_lt_exp_iff.mpr hu]
  field_simp [(Real.exp_pos u).ne', hne]

private lemma tendsto_cosh_div_sinh_atTop :
    Tendsto (fun u : ℝ ↦ Real.cosh u / Real.sinh u) atTop (𝓝 1) := by
  have hdiv := (tendsto_exp_neg_two_atTop.const_add 1).div
    (tendsto_exp_neg_two_atTop.const_sub 1) (by norm_num)
  rw [add_zero, sub_zero, div_one] at hdiv
  refine hdiv.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with u _
  dsimp only [Pi.div_apply]; rw [Real.cosh_eq, Real.sinh_eq, exp_neg_two_mul, Real.exp_neg]
  field_simp [(Real.exp_pos u).ne']

private lemma tendsto_sinh_atTop : Tendsto Real.sinh atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (Real.tendsto_exp_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
  have h2 : (2 : ℝ) ≤ Real.exp u :=
    le_trans (by linarith [Real.exp_one_gt_d9]) (Real.exp_le_exp.mpr hu)
  have hexp2 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [Real.sinh_eq]; linarith

private lemma tendsto_sinh_sq_atTop : Tendsto (fun u : ℝ ↦ Real.sinh u ^ 2) atTop atTop := by
  simpa [sq] using tendsto_sinh_atTop.atTop_mul_atTop₀ tendsto_sinh_atTop

private lemma tendsto_div_sinh_sq_atTop :
    Tendsto (fun u : ℝ ↦ u / Real.sinh u ^ 2) atTop (𝓝 0) := by
  have h0 := tendsto_div_sinh_atTop.mul (tendsto_inv_atTop_zero.comp tendsto_sinh_atTop)
  rw [mul_zero] at h0
  exact h0.congr fun u ↦ by dsimp only [Pi.mul_apply, Function.comp_def]; rw [sq]; ring

/-- Asymptotic limit `\lim_{u \to +\infty} g(u, k) = -12 / k` (`NHModuli.tex:259`,
Fig. `gred2.pdf`). -/
theorem tendsto_twoSolitonMetricClosed_atTop (k : ℝ) :
    Tendsto (fun u ↦ twoSolitonMetricClosed u k) atTop (𝓝 (-12 / k)) := by
  let invx : ℝ → ℝ := fun u ↦ (Real.sinh u ^ 2)⁻¹
  have hxinv : Tendsto invx atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_sinh_sq_atTop
  have hnum := ((((tendsto_div_sinh_sq_atTop.const_mul 6).mul tendsto_cosh_div_sinh_atTop).mul
    ((hxinv.const_mul 3).const_sub 2)).sub (hxinv.const_mul (4 * √3 * Real.arcosh 2)))
  have hden := ((hxinv.const_mul 6).const_sub 4).sub ((hxinv.pow 2).const_mul 18)
  have hmain := ((hnum.div hden (by norm_num)).sub_const 1).const_mul (12 / k)
  rw [show (12 / k) * ((6 * 0 * 1 * (2 - 3 * 0) - 4 * √3 * Real.arcosh 2 * 0) /
    (4 - 6 * 0 - 18 * 0 ^ 2) - 1) = -12 / k by ring] at hmain
  refine hmain.congr' ?_
  filter_upwards [tendsto_sinh_sq_atTop.eventually_gt_atTop (3 : ℝ)] with u hx
  dsimp only [invx, Pi.mul_apply, Pi.sub_apply, Pi.div_apply, Pi.pow_apply]
  have hx0 : Real.sinh u ^ 2 ≠ 0 := by linarith
  have hS0 : Real.sinh u ≠ 0 := fun h0 ↦ hx0 (by rw [h0, sq, zero_mul])
  rw [twoSolitonMetricClosed_apply, cosh_two_eq, show 4 - 6 * (Real.sinh u ^ 2)⁻¹ -
      18 * (Real.sinh u ^ 2)⁻¹ ^ 2 = (2 * Real.sinh u ^ 2 + 1 - 7) *
        (2 * Real.sinh u ^ 2 + 1 + 2) / Real.sinh u ^ 4 by field_simp [hx0]; ring]
  field_simp [hx0, hS0, show 2 * Real.sinh u ^ 2 + 1 - 7 ≠ 0 by linarith,
    show 2 * Real.sinh u ^ 2 + 1 + 2 ≠ 0 by linarith]; ring

/-- Asymptotic limit `\lim_{u \to -\infty} g(u, k) = -12 / k`. -/
theorem tendsto_twoSolitonMetricClosed_atBot (k : ℝ) :
    Tendsto (fun u ↦ twoSolitonMetricClosed u k) atBot (𝓝 (-12 / k)) := by
  rw [show (fun u ↦ twoSolitonMetricClosed u k) = fun u ↦ twoSolitonMetricClosed (-u) k from
    funext fun u ↦ (twoSolitonMetricClosed_neg u k).symm]
  exact (tendsto_twoSolitonMetricClosed_atTop k).comp tendsto_neg_atBot_atTop

private lemma exp_symm_div_tendsto_zero (s : ℝ) {p : ℕ} (hp3 : p ≤ 3) :
    Tendsto (fun u : ℝ ↦ ((Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6)) +
      s * (Real.exp (-u) - (1 + (-u) + (-u) ^ 2 / 2 + (-u) ^ 3 / 6))) / (2 * u ^ p))
      (𝓝[≠] 0) (𝓝 0) := by
  have hb : ∀ x : ℝ, |x| ≤ 1 → |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)| ≤
      |x| ^ 4 * (5 / 96) := fun x hx ↦ by
    have h := Real.exp_bound hx (n := 4) (by decide)
    rw [show ∑ m ∈ Finset.range 4, x ^ m / (m.factorial : ℝ) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 by simp [Finset.sum_range_succ, Nat.factorial]] at h
    exact h.trans_eq (by norm_num)
  refine squeeze_zero_norm' ?_ (by
    simpa [zero_pow (by omega : 4 - p ≠ 0)] using
      ((tendsto_nhdsWithin_ne_zero continuous_abs).pow (4 - p)).const_mul ((1 + |s|) * (5 / 192)))
  filter_upwards [nhdsWithin_le_nhds (Icc_mem_nhds (by norm_num) (by norm_num) :
    Icc (-1 : ℝ) 1 ∈ 𝓝 0), self_mem_nhdsWithin] with u huI hu0
  have hu_ne : u ≠ 0 := hu0
  have b1 := hb u (abs_le.mpr huI)
  have b2 := hb (-u) (by simpa [abs_neg] using abs_le.mpr huI); rw [abs_neg] at b2
  have hnum : |(Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6)) +
      s * (Real.exp (-u) - (1 + (-u) + (-u) ^ 2 / 2 + (-u) ^ 3 / 6))| ≤
      (1 + |s|) * (5 / 96) * |u| ^ 4 := by
    have hs0 : 0 ≤ |s| := abs_nonneg s
    calc _ ≤ _ + |s * _| := abs_add_le _ _
      _ = _ + |s| * _ := by rw [abs_mul]
      _ ≤ _ := by nlinarith
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
  have hpow : |u| ^ 4 = |u| ^ (4 - p) * |u| ^ p := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hab : 0 < |u| ^ p := pow_pos (abs_pos.mpr hu_ne) p
  calc _ ≤ ((1 + |s|) * (5 / 96) * |u| ^ 4) / (2 * |u| ^ p) := by gcongr
    _ = ((1 + |s|) * (5 / 192)) * |u| ^ (4 - p) := by rw [hpow]; field_simp [hab.ne']; ring

private lemma tendsto_u_coth_sub_one_div_sq_zero :
    Tendsto (fun u : ℝ ↦ (u * Real.cosh u / Real.sinh u - 1) / u ^ 2) (𝓝[≠] 0) (𝓝 (1 / 3)) := by
  have hc : Tendsto (fun u : ℝ ↦ (Real.cosh u - 1) / u ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
    have h := (exp_symm_div_tendsto_zero 1 (p := 2) (by decide)).const_add (1 / 2 : ℝ)
    rw [add_zero] at h; refine h.congr' ?_; filter_upwards [self_mem_nhdsWithin] with u hu0
    have hne : u ≠ 0 := hu0; rw [Real.cosh_eq]; field_simp [hne]; ring
  have hs : Tendsto (fun u : ℝ ↦ (Real.sinh u - u) / u ^ 3) (𝓝[≠] 0) (𝓝 (1 / 6)) := by
    have h := (exp_symm_div_tendsto_zero (-1) (p := 3) (by decide)).const_add (1 / 6 : ℝ)
    rw [add_zero] at h; refine h.congr' ?_; filter_upwards [self_mem_nhdsWithin] with u hu0
    have hne : u ≠ 0 := hu0; rw [Real.sinh_eq]; field_simp [hne]; ring
  have hlim := (hc.sub hs).mul tendsto_div_sinh_zero
  rw [show ((1 / 2 : ℝ) - 1 / 6) * 1 = 1 / 3 by norm_num] at hlim
  refine hlim.congr' ?_; filter_upwards [self_mem_nhdsWithin] with u hu0
  have hne : u ≠ 0 := hu0; field_simp [hne, sinh_ne_zero_of_ne_zero hne]; ring

private lemma tendsto_twoSolitonPotentialLeading_zero :
    Tendsto twoSolitonPotentialLeading (𝓝[≠] 0) (𝓝 (-12)) := by
  have hlim := (((tendsto_twoSolitonMetricClosed_zero 1).const_mul 1).const_mul
    (1 / 2 : ℝ)).const_sub (-12 : ℝ)
  rw [show -12 - (1 / 2 : ℝ) * (1 * 0) = -12 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr Real.arcosh_two_pos)
    Real.arcosh_two_pos), self_mem_nhdsWithin] with u huI hu0
  exact (twoSolitonPotentialLeading_eq_metric (k := 1) one_ne_zero hu0 (abs_lt.mpr huI).ne).symm

private lemma tendsto_twoSolitonPotentialSubleading_zero :
    Tendsto twoSolitonPotentialSubleading (𝓝[≠] 0) (𝓝 (-12 + √3 * Real.arcosh 2)) := by
  let K : ℝ := 4 * √3 * Real.arcosh 2
  have hx_div : Tendsto (fun u : ℝ ↦ Real.sinh u ^ 2 / u ^ 2) (𝓝[≠] 0) (𝓝 1) := by
    simpa [div_pow] using tendsto_sinh_div_zero.pow 2
  have hx0 : Tendsto (fun u : ℝ ↦ Real.sinh u ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    simpa [Real.sinh_zero] using tendsto_nhdsWithin_ne_zero
      (by fun_prop : Continuous fun u : ℝ ↦ Real.sinh u ^ 2)
  have hp : Continuous polyPu := by
    change Continuous fun t : ℝ ↦ 96 * t ^ 3 - 144 * t ^ 2 + 1080 * t - 1080; fun_prop
  have hPu0 : Tendsto (fun u : ℝ ↦ polyPu (Real.sinh u ^ 2)) (𝓝[≠] 0) (𝓝 (-1080)) := by
    rw [show (-1080 : ℝ) = polyPu 0 by norm_num [polyPu]]; exact (hp.tendsto 0).comp hx0
  let Qsum : ℝ → ℝ := fun x ↦ -32 * x ^ 3 + 288 * x ^ 2 - 504 * x + (936 - 12 * K) -
    4 * K * (2 * x ^ 2 + 9 * x)
  have hT2 : Tendsto (fun u : ℝ ↦ (Real.sinh u ^ 2 / u ^ 2) * Qsum (Real.sinh u ^ 2))
      (𝓝[≠] 0) (𝓝 (1 * (936 - 12 * K))) := by
    rw [show 1 * (936 - 12 * K) = 1 * Qsum 0 by dsimp only [Qsum]; ring]
    exact hx_div.mul (((by fun_prop : Continuous Qsum).tendsto 0).comp hx0)
  have hnum := (hPu0.mul tendsto_u_coth_sub_one_div_sq_zero).add hT2
  have hden := (hx_div.const_mul (16 / 9 : ℝ)).mul ((hx0.sub_const 3).pow 3)
  have hrat := hnum.div hden (by norm_num)
  rw [show ((-1080 : ℝ) * (1 / 3) + 1 * (936 - 12 * K)) / (16 / 9 * 1 * (0 - 3) ^ 3) =
    -12 + √3 * Real.arcosh 2 by dsimp [K]; ring] at hrat
  refine hrat.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr Real.arcosh_two_pos)
    Real.arcosh_two_pos), self_mem_nhdsWithin] with u huI hu0
  have hu_ne : u ≠ 0 := hu0; have hua : |u| ≠ Real.arcosh 2 := (abs_lt.mpr huI).ne
  have hS := sinh_ne_zero_of_ne_zero hu_ne; set x := Real.sinh u ^ 2
  have hx_ne : x ≠ 0 := pow_ne_zero 2 hS
  have hx3 : x - 3 ≠ 0 := sub_ne_zero.mpr (sinh_sq_ne_three_of_abs_ne hua)
  dsimp only [Pi.div_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
  rw [twoSolitonPotentialSubleading_eq_poly hu_ne hua,
    show polyPu x * (u * Real.cosh u / Real.sinh u) + polyPc x =
      polyPu x * (u * Real.cosh u / Real.sinh u - 1) + x * Qsum x by
    dsimp only [polyPu, polyPc, Qsum, K]; ring]
  dsimp only [x] at hx_ne hx3 ⊢; field_simp [hu_ne, hS, hx_ne, hx3]

/-- Zero-separation limit `\lim_{u \to 0} V_{\mathrm{red}}(u, k) = -12 k + (-12 + \sqrt{3}
\mathrm{arcosh}\,2) / k` (`NHModuli.tex:271-277`, Fig. `Vred2.pdf`). -/
theorem tendsto_twoSolitonPotentialClosed_zero {k : ℝ} (hk : k ≠ 0) :
    Tendsto (fun u ↦ twoSolitonPotentialClosed u k) (𝓝[≠] 0)
      (𝓝 (-12 * k + (-12 + √3 * Real.arcosh 2) / k)) := by
  have hlim := (tendsto_twoSolitonPotentialLeading_zero.const_mul k).add
    (tendsto_twoSolitonPotentialSubleading_zero.div_const k)
  rw [show k * (-12) = -12 * k by ring] at hlim
  exact hlim.congr fun u ↦ (twoSolitonPotentialClosed_eq_leading_add_subleading u hk).symm

private lemma tendsto_twoSolitonPotentialLeading_atTop :
    Tendsto twoSolitonPotentialLeading atTop (𝓝 (-6)) := by
  have hlim := (((tendsto_twoSolitonMetricClosed_atTop 1).const_mul 1).const_mul
    (1 / 2 : ℝ)).const_sub (-12 : ℝ)
  rw [show -12 - (1 / 2 : ℝ) * (1 * (-12 / 1)) = -6 by norm_num] at hlim
  refine hlim.congr' ?_; filter_upwards [eventually_gt_atTop (Real.arcosh 2)] with u hu
  have hua : |u| ≠ Real.arcosh 2 := by
    rw [abs_of_pos (Real.arcosh_two_pos.trans hu)]; exact hu.ne'
  exact (twoSolitonPotentialLeading_eq_metric (k := 1) one_ne_zero
    (Real.arcosh_two_pos.trans hu).ne' hua).symm

private lemma tendsto_twoSolitonPotentialSubleading_atTop :
    Tendsto twoSolitonPotentialSubleading atTop (𝓝 (-18)) := by
  let K : ℝ := 4 * √3 * Real.arcosh 2; let invx : ℝ → ℝ := fun u ↦ (Real.sinh u ^ 2)⁻¹
  have hxinv : Tendsto invx atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_sinh_sq_atTop
  have hT1 := ((((hxinv.const_mul 144).const_sub 96).add ((hxinv.pow 2).const_mul 1080)).sub
    ((hxinv.pow 3).const_mul 1080)).mul (tendsto_div_sinh_sq_atTop.mul tendsto_cosh_div_sinh_atTop)
  have hA := ((((hxinv.const_mul 192).const_add (-32)).sub ((hxinv.pow 2).const_mul 360)).sub
    ((hxinv.pow 3).const_mul 144)).add ((hxinv.pow 4).const_mul 1080)
  have hB := (((hxinv.const_mul 2).add ((hxinv.pow 2).const_mul 9)).add
    ((hxinv.pow 3).const_mul 3)).const_mul (4 * K)
  have hden := (((hxinv.const_mul 3).const_sub 1).pow 3).const_mul (16 / 9 : ℝ)
  have hrat := (hT1.add (hA.sub hB)).div hden (by norm_num)
  rw [show ((96 - 144 * 0 + 1080 * 0 ^ 2 - 1080 * 0 ^ 3) * (0 * 1) +
    ((-32 + 192 * 0 - 360 * 0 ^ 2 - 144 * 0 ^ 3 + 1080 * 0 ^ 4) -
      4 * K * (2 * 0 + 9 * 0 ^ 2 + 3 * 0 ^ 3))) / (16 / 9 * (1 - 3 * 0) ^ 3) = -18 by ring]
    at hrat
  refine hrat.congr' ?_
  filter_upwards [eventually_gt_atTop (Real.arcosh 2),
    tendsto_sinh_sq_atTop.eventually_gt_atTop (3 : ℝ)] with u hu hx
  have hu0 : u ≠ 0 := (Real.arcosh_two_pos.trans hu).ne'
  have hua : |u| ≠ Real.arcosh 2 := by
    rw [abs_of_pos (Real.arcosh_two_pos.trans hu)]; exact hu.ne'
  have hx_ne : Real.sinh u ^ 2 ≠ 0 := by linarith
  have hx3 : Real.sinh u ^ 2 - 3 ≠ 0 := by linarith
  have h13 : 1 - 3 * (Real.sinh u ^ 2)⁻¹ ≠ 0 := by
    rw [show 1 - 3 * (Real.sinh u ^ 2)⁻¹ = (Real.sinh u ^ 2 - 3) / Real.sinh u ^ 2 by
      field_simp [hx_ne]]
    exact div_ne_zero hx3 hx_ne
  dsimp only [invx, Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  rw [twoSolitonPotentialSubleading_eq_poly hu0 hua]
  dsimp only [polyPu, polyPc, K]; field_simp [hx_ne, hx3, h13, sinh_ne_zero_of_ne_zero hu0]

/-- Asymptotic limit `\lim_{u \to +\infty} V_{\mathrm{red}}(u, k) = -6 k - 18 / k`
(`NHModuli.tex:271-277`, Fig. `Vred2.pdf`). -/
theorem tendsto_twoSolitonPotentialClosed_atTop {k : ℝ} (hk : k ≠ 0) :
    Tendsto (fun u ↦ twoSolitonPotentialClosed u k) atTop (𝓝 (-6 * k - 18 / k)) := by
  have hlim := (tendsto_twoSolitonPotentialLeading_atTop.const_mul k).add
    (tendsto_twoSolitonPotentialSubleading_atTop.div_const k)
  rw [show k * (-6) + (-18) / k = -6 * k - 18 / k by ring] at hlim
  exact hlim.congr fun u ↦ (twoSolitonPotentialClosed_eq_leading_add_subleading u hk).symm

/-- Asymptotic limit `\lim_{u \to -\infty} V_{\mathrm{red}}(u, k) = -6 k - 18 / k`. -/
theorem tendsto_twoSolitonPotentialClosed_atBot {k : ℝ} (hk : k ≠ 0) :
    Tendsto (fun u ↦ twoSolitonPotentialClosed u k) atBot (𝓝 (-6 * k - 18 / k)) := by
  rw [show (fun u ↦ twoSolitonPotentialClosed u k) = fun u ↦ twoSolitonPotentialClosed (-u) k from
    funext fun u ↦ (twoSolitonPotentialClosed_neg u k).symm]
  exact (tendsto_twoSolitonPotentialClosed_atTop hk).comp tendsto_neg_atBot_atTop

/-! ### Global bounds, negativity, crossover, and reduced ODE connection -/

private lemma four_sqrt_three_arcosh_two_lt_ten : 4 * √3 * Real.arcosh 2 < 10 := by
  have he1 : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he7 : (4 : ℝ) ^ 5 < (Real.exp (7 / 5)) ^ 5 := by
    rw [← Real.exp_nat_mul, show ((5 : ℕ) : ℝ) * (7 / 5) = ((7 : ℕ) : ℝ) * 1 by norm_num,
      Real.exp_nat_mul]
    exact lt_trans (by norm_num) (pow_lt_pow_left₀ he1 (by norm_num) (by norm_num))
  have hcosh_gt : (2 : ℝ) < Real.cosh (7 / 5) := by
    rw [Real.cosh_eq]
    linarith [lt_of_pow_lt_pow_left₀ 5 (Real.exp_pos _).le he7, Real.exp_pos (-(7 / 5 : ℝ))]
  have ha_lt : Real.arcosh 2 < 7 / 5 := by
    rw [← Real.arcosh_cosh (by norm_num : (0 : ℝ) ≤ 7 / 5)]
    exact (Real.arcosh_lt_arcosh_iff (by norm_num) (Real.one_le_cosh _)).mpr hcosh_gt
  have hpos : 0 < 4 * √3 * Real.arcosh 2 := by positivity [Real.arcosh_two_pos]
  have hsq : (4 * √3 * Real.arcosh 2) ^ 2 < 10 ^ 2 := by
    have h1 := pow_lt_pow_left₀ ha_lt Real.arcosh_two_pos.le (by norm_num : 2 ≠ 0)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith
  nlinarith

private lemma pos_of_deriv_pos_Ici {f : ℝ → ℝ} (h0 : 0 ≤ f 0) (hc : Continuous f)
    (hpos : ∀ w ∈ Ioi (0 : ℝ), ∃ d : ℝ, HasDerivAt f d w ∧ 0 < d) {u : ℝ} (hu : 0 < u) :
    0 < f u := by
  have hm : StrictMonoOn f (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hc.continuousOn fun w hw ↦ by
      rw [interior_Ici] at hw; obtain ⟨d, hd, hdp⟩ := hpos w hw; rwa [hd.deriv]
  exact h0.trans_lt (hm (le_refl 0) hu.le hu)

private lemma id_lt_sinh_of_pos {u : ℝ} (hu : 0 < u) : u < Real.sinh u := by
  have h := pos_of_deriv_pos_Ici (f := fun v ↦ Real.sinh v - v) (by simp [Real.sinh_zero])
    (by fun_prop) (fun w hw ↦ ⟨Real.cosh w - 1,
      (Real.hasDerivAt_sinh w).fun_sub (hasDerivAt_id w), by
      have h1 : 1 < Real.cosh w := by
        simpa [Real.cosh_zero] using Real.strictMonoOn_cosh_Ici (le_refl 0) hw.out.le hw.out
      linarith⟩) hu
  linarith

private lemma u_coth_lt_linear {u : ℝ} (hu : 0 < u) :
    u * Real.cosh u / Real.sinh u < 1 + Real.sinh u ^ 2 / 3 := by
  let p : ℝ → ℝ := fun v ↦ Real.sinh (2 * v) + Real.sinh v - 3 * v * Real.cosh v
  let p1 : ℝ → ℝ := fun v ↦ 2 * Real.cosh (2 * v) - 2 * Real.cosh v - 3 * v * Real.sinh v
  let p2 : ℝ → ℝ := fun v ↦ 4 * Real.sinh (2 * v) - 5 * Real.sinh v - 3 * v * Real.cosh v
  have hp2 : ∀ v ∈ Ioi (0 : ℝ), 0 < p2 v := fun v hv ↦
    pos_of_deriv_pos_Ici (by simp [Real.sinh_zero]) (by fun_prop) (fun w hw ↦
      ⟨8 * Real.cosh (2 * w) - 8 * Real.cosh w - 3 * w * Real.sinh w,
        ((((Real.hasDerivAt_sinh (2 * w)).comp w ((hasDerivAt_id w).const_mul 2)).const_mul
            4).fun_sub ((Real.hasDerivAt_sinh w).const_mul 5)).fun_sub
          (((hasDerivAt_id w).const_mul 3).fun_mul (Real.hasDerivAt_cosh w)) |>.congr_deriv
          (by simp only [id_eq, mul_one]; ring), by
        have hS := sinh_pos_of_pos hw.out
        have hC : 1 < Real.cosh w := by
          simpa [Real.cosh_zero] using Real.strictMonoOn_cosh_Ici (le_refl 0) hw.out.le hw.out
        have hwS : w * Real.sinh w < Real.sinh w ^ 2 := by
          rw [sq]; exact mul_lt_mul_of_pos_right (id_lt_sinh_of_pos hw.out) hS
        have hcs : Real.sinh w ^ 2 = Real.cosh w ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq w]
        rw [cosh_two_eq]; nlinarith⟩) hv.out
  have hp1 : ∀ v ∈ Ioi (0 : ℝ), 0 < p1 v := fun v hv ↦
    pos_of_deriv_pos_Ici (by simp [Real.cosh_zero]) (by fun_prop) (fun w hw ↦ ⟨p2 w,
      ((((Real.hasDerivAt_cosh (2 * w)).comp w ((hasDerivAt_id w).const_mul 2)).const_mul
          2).fun_sub ((Real.hasDerivAt_cosh w).const_mul 2)).fun_sub
        (((hasDerivAt_id w).const_mul 3).fun_mul (Real.hasDerivAt_sinh w)) |>.congr_deriv
        (by simp only [id_eq, mul_one]; ring), hp2 w hw⟩) hv.out
  have hp : 0 < p u :=
    pos_of_deriv_pos_Ici (by simp [Real.sinh_zero]) (by fun_prop) (fun w hw ↦ ⟨p1 w,
      (((Real.hasDerivAt_sinh (2 * w)).comp w ((hasDerivAt_id w).const_mul 2)).fun_add
        (Real.hasDerivAt_sinh w)).fun_sub
        (((hasDerivAt_id w).const_mul 3).fun_mul (Real.hasDerivAt_cosh w)) |>.congr_deriv
        (by simp only [id_eq, mul_one]; ring), hp1 w hw⟩) hu
  have h1 : u * Real.cosh u / Real.sinh u < (2 * Real.cosh u + 1) / 3 := by
    rw [div_lt_div_iff₀ (sinh_pos_of_pos hu) (by norm_num)]
    dsimp [p] at hp; rw [sinh_two_eq] at hp; linarith
  have hC_le : Real.cosh u ≤ 1 + Real.sinh u ^ 2 / 2 := by
    have hcs : Real.cosh u ^ 2 = 1 + Real.sinh u ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq u]
    nlinarith [Real.cosh_pos u, sq_nonneg (Real.sinh u ^ 2 / 2)]
  linarith

private lemma hasDerivAt_sinh_sq (v : ℝ) :
    HasDerivAt (fun w : ℝ ↦ Real.sinh w ^ 2) (2 * Real.sinh v * Real.cosh v) v := by
  simpa [Nat.cast_ofNat, pow_one] using (Real.hasDerivAt_sinh v).fun_pow 2

private lemma hasDerivAt_u_coth {v : ℝ} (hv : Real.sinh v ≠ 0) :
    HasDerivAt (fun w : ℝ ↦ w * Real.cosh w / Real.sinh w)
      ((Real.cosh v * Real.sinh v - v) / Real.sinh v ^ 2) v := by
  have hnum : HasDerivAt (fun w : ℝ ↦ w * Real.cosh w) (Real.cosh v + v * Real.sinh v) v := by
    simpa using (hasDerivAt_id v).fun_mul (Real.hasDerivAt_cosh v)
  refine (hnum.fun_div (Real.hasDerivAt_sinh v) hv).congr_deriv ?_
  congr 1; linear_combination -v * Real.cosh_sq_sub_sinh_sq v

private lemma strictMonoOn_u_coth :
    StrictMonoOn (fun v : ℝ ↦ v * Real.cosh v / Real.sinh v) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ fun v hv ↦ ?_
  · refine ContinuousOn.div (continuous_id.continuousOn.mul Real.continuous_cosh.continuousOn)
      Real.continuous_sinh.continuousOn fun v hv ↦ (sinh_pos_of_pos hv.out).ne'
  · rw [interior_Ioi] at hv
    have hS := sinh_ne_zero_of_ne_zero hv.out.ne'; rw [(hasDerivAt_u_coth hS).deriv]
    have h := id_lt_sinh_of_pos (by linarith [hv.out] : 0 < 2 * v); rw [sinh_two_eq] at h
    exact div_pos (by linarith) (sq_pos_of_ne_zero hS)

private lemma sinh_sq_lt_iff_of_pos {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.sinh u ^ 2 < Real.sinh v ^ 2 ↔ u < v := by
  have hsu : 0 ≤ Real.sinh u := by simpa [Real.sinh_zero] using Real.sinh_strictMono.monotone hu
  have hsv : 0 ≤ Real.sinh v := by simpa [Real.sinh_zero] using Real.sinh_strictMono.monotone hv
  rw [sq_lt_sq, abs_of_nonneg hsu, abs_of_nonneg hsv, Real.sinh_lt_sinh]

private lemma sinh_sq_lt_three_iff {u : ℝ} (hu : 0 ≤ u) :
    Real.sinh u ^ 2 < 3 ↔ u < Real.arcosh 2 := by
  rw [← sinh_arcosh_two_sq]; exact sinh_sq_lt_iff_of_pos hu Real.arcosh_two_pos.le

private lemma three_lt_sinh_sq_iff {u : ℝ} (hu : 0 ≤ u) :
    3 < Real.sinh u ^ 2 ↔ Real.arcosh 2 < u := by
  rw [← sinh_arcosh_two_sq]; exact sinh_sq_lt_iff_of_pos Real.arcosh_two_pos.le hu

private lemma even_lt_zero_of_pos {f : ℝ → ℝ} (heven : ∀ x, f (-x) = f x)
    (hpos : ∀ x, 0 < x → |x| ≠ Real.arcosh 2 → f x < 0)
    {u : ℝ} (hu0 : u ≠ 0) (hua : |u| ≠ Real.arcosh 2) : f u < 0 := by
  rcases lt_trichotomy u 0 with hlt | rfl | hgt
  · rw [← heven u]; exact hpos (-u) (neg_pos.mpr hlt) (by simpa [abs_neg] using hua)
  · exact absurd rfl hu0
  · exact hpos u hgt hua

/-- Strict global lower bound `-12 / k < g(u, k)` for all `0 < k`, `u \neq 0`,
`|u| \neq \mathrm{arcosh}\,2` (`NHModuli.tex:259, 279`, Fig. `gred2.pdf`). -/
theorem neg_twelve_div_lt_twoSolitonMetricClosed {u k : ℝ}
    (hk : 0 < k) (hu0 : u ≠ 0) (hua : |u| ≠ Real.arcosh 2) :
    -12 / k < twoSolitonMetricClosed u k := by
  wlog hu : 0 < u generalizing u
  · rw [← twoSolitonMetricClosed_neg u k]
    exact this (neg_ne_zero.mpr hu0) (by simpa [abs_neg] using hua)
      (neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hu) hu0))
  clear hu0
  set S := Real.sinh u; set C := Real.cosh u; set x := S ^ 2
  set R := u * C / S; set K := 4 * √3 * Real.arcosh 2
  have hS := sinh_pos_of_pos hu; have hx_pos : 0 < x := sq_pos_of_ne_zero hS.ne'
  have hx3 : x ≠ 3 := sinh_sq_ne_three_of_abs_ne hua
  have hR_pos : 0 < R := div_pos (mul_pos hu (Real.cosh_pos u)) hS
  have hden : 0 < 2 * x + 3 := by positivity
  rw [twoSolitonMetricClosed_apply, cosh_two_eq,
    show (12 / k) * ((6 * u * (2 * x + 1 - 4) * (C / S) - K * x) /
      ((2 * x + 1 - 7) * (2 * x + 1 + 2)) - 1) =
      -12 / k + (12 / k) * ((6 * R * (2 * x - 3) - K * x) / (2 * (x - 3) * (2 * x + 3))) by
    dsimp [R, K]; ring, lt_add_iff_pos_right]
  refine mul_pos (div_pos (by norm_num) hk) ?_
  by_cases hx_le : x ≤ 3 / 2
  · have hK : 0 < K := by positivity [Real.arcosh_two_pos]
    have h1 : 6 * R * (2 * x - 3) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos (by norm_num) hR_pos).le (by linarith)
    exact div_pos_of_neg_of_neg (by nlinarith)
      (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (by linarith)) hden)
  · have hx_gt : 3 / 2 < x := lt_of_not_ge hx_le; set a := Real.arcosh 2
    have hKa : 6 * (a * Real.cosh a / Real.sinh a) * (2 - 3 / Real.sinh a ^ 2) = K := by
      rw [cosh_arcosh_two, sinh_arcosh_two_sq, sinh_arcosh_two]
      have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      dsimp [K]; field_simp [show (√3 : ℝ) ≠ 0 by positivity]; rw [h3]; ring
    rw [show 6 * R * (2 * x - 3) - K * x = x * (6 * R * (2 - 3 / x) - K) by field_simp [hx_pos.ne']]
    rcases lt_or_gt_of_ne hx3 with hx_lt | hx_gt3
    · have hprod : 6 * R * (2 - 3 / x) < K := by
        rw [← hKa]; exact mul_lt_mul'' (mul_lt_mul_of_pos_left
          (strictMonoOn_u_coth hu Real.arcosh_two_pos ((sinh_sq_lt_three_iff hu.le).mp hx_lt))
          (by norm_num)) (by rw [sinh_arcosh_two_sq]; gcongr)
          (mul_pos (by norm_num) hR_pos).le (by rw [sub_nonneg, div_le_iff₀ hx_pos]; linarith)
      exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hx_pos (sub_neg.mpr hprod))
        (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (by linarith)) hden)
    · have hRa : 0 < a * Real.cosh a / Real.sinh a := by
        rw [cosh_arcosh_two, sinh_arcosh_two]; positivity [Real.arcosh_two_pos]
      have hprod : K < 6 * R * (2 - 3 / x) := by
        rw [← hKa]; exact mul_lt_mul'' (mul_lt_mul_of_pos_left
          (strictMonoOn_u_coth Real.arcosh_two_pos hu ((three_lt_sinh_sq_iff hu.le).mp hx_gt3))
          (by norm_num)) (by rw [sinh_arcosh_two_sq]; gcongr)
          (mul_pos (by norm_num) hRa).le (by rw [sinh_arcosh_two_sq]; norm_num)
      exact div_pos (mul_pos hx_pos (sub_pos.mpr hprod))
        (mul_pos (mul_pos (by norm_num) (by linarith)) hden)

/-- Global strict negativity `g(u, k) < 0` for all `0 < k`, `u \neq 0`,
`|u| \neq \mathrm{arcosh}\,2` (`NHModuli.tex:279`, Fig. `gred2.pdf`). -/
theorem twoSolitonMetricClosed_lt_zero {u k : ℝ}
    (hk : 0 < k) (hu0 : u ≠ 0) (hua : |u| ≠ Real.arcosh 2) :
    twoSolitonMetricClosed u k < 0 := by
  refine even_lt_zero_of_pos (f := fun v ↦ twoSolitonMetricClosed v k)
    (fun x ↦ twoSolitonMetricClosed_neg x k) (fun u hu hua ↦ ?_) hu0 hua
  set S := Real.sinh u; set C := Real.cosh u; set x := S ^ 2
  set R := u * C / S; set K := 4 * √3 * Real.arcosh 2
  have hx_pos : 0 < x := sq_pos_of_ne_zero (sinh_pos_of_pos hu).ne'
  have hx3 : x ≠ 3 := sinh_sq_ne_three_of_abs_ne hua
  have hK_lt : K < 12 := lt_trans four_sqrt_three_arcosh_two_lt_ten (by norm_num)
  rw [twoSolitonMetricClosed_apply, cosh_two_eq]
  refine mul_neg_of_pos_of_neg (div_pos (by norm_num) hk) ?_; rw [sub_neg]
  set Num := 6 * R * (2 * x - 3) - K * x; set Den := (2 * x + 1 - 7) * (2 * x + 1 + 2)
  have hDen_eq : Den = 4 * x ^ 2 - 6 * x - 18 := by dsimp [Den]; ring
  rw [show (6 * u * (2 * x + 1 - 4) * (C / S) - K * x) / Den = Num / Den by dsimp [Num, R, K]; ring]
  by_cases hx_le : x ≤ 3 / 2
  · have hDen_neg : Den < 0 := mul_neg_of_neg_of_pos (by linarith) (by positivity)
    have hR := u_coth_lt_linear hu
    have hmul : 6 * (1 + x / 3) * (2 * x - 3) ≤ 6 * R * (2 * x - 3) := by
      nlinarith [show 2 * x - 3 ≤ 0 by linarith]
    have halg : 6 * (1 + x / 3) * (2 * x - 3) - K * x - Den = (12 - K) * x := by rw [hDen_eq]; ring
    exact (div_lt_one_of_neg hDen_neg).mpr (by nlinarith [mul_pos (sub_pos.mpr hK_lt) hx_pos])
  · have hx_gt : 3 / 2 < x := lt_of_not_ge hx_le
    let f : ℝ → ℝ := fun v ↦
      (4 * Real.sinh v ^ 4 + (K - 6) * Real.sinh v ^ 2 - 18) / (2 * Real.sinh v ^ 2 - 3) -
        6 * (v * Real.cosh v / Real.sinh v)
    set v₀ := Real.arcosh √(5 / 2)
    have hv0_nonneg : 0 ≤ v₀ := Real.arcosh_nonneg (Real.one_le_sqrt.mpr (by norm_num))
    have hv0_sinh_sq : Real.sinh v₀ ^ 2 = 3 / 2 := by
      have hcs := Real.cosh_sq_sub_sinh_sq v₀
      rw [Real.cosh_arcosh (Real.one_le_sqrt.mpr (by norm_num)),
        Real.sq_sqrt (by norm_num)] at hcs; linarith
    have hu_gt_v0 : v₀ < u := (sinh_sq_lt_iff_of_pos hv0_nonneg hu.le).mp (by rwa [hv0_sinh_sq])
    set a := Real.arcosh 2
    have ha_gt_v0 : v₀ < a := (sinh_sq_lt_iff_of_pos hv0_nonneg Real.arcosh_two_pos.le).mp
      (by rw [hv0_sinh_sq, sinh_arcosh_two_sq]; norm_num)
    have ha_eq : f a = 0 := by
      dsimp only [f, K, a]; rw [show Real.sinh (Real.arcosh 2) ^ 4 =
          (Real.sinh (Real.arcosh 2) ^ 2) ^ 2 by ring,
        sinh_arcosh_two_sq, cosh_arcosh_two, sinh_arcosh_two]
      field_simp [show (√3 : ℝ) ≠ 0 by positivity]
      ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
    have hf_mono : StrictMonoOn f (Ioi v₀) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioi v₀) ?_ fun v hv ↦ ?_
      · refine (ContinuousOn.div (by fun_prop) (by fun_prop) fun v hv ↦ ?_).sub
          (continuousOn_const.mul ((continuousOn_id.mul Real.continuous_cosh.continuousOn).div
            Real.continuous_sinh.continuousOn fun v hv ↦
              (sinh_pos_of_pos (lt_of_le_of_lt hv0_nonneg hv.out)).ne'))
        have := (sinh_sq_lt_iff_of_pos hv0_nonneg (hv0_nonneg.trans hv.out.le)).mpr hv.out
        linarith [hv0_sinh_sq]
      · rw [interior_Ioi] at hv
        have hv_pos : 0 < v := lt_of_le_of_lt hv0_nonneg hv.out
        have hSv := sinh_pos_of_pos hv_pos; have hCv := Real.cosh_pos v; set xv := Real.sinh v ^ 2
        have hxv : 3 / 2 < xv := by
          rw [← hv0_sinh_sq]; exact (sinh_sq_lt_iff_of_pos hv0_nonneg hv_pos.le).mpr hv.out
        have h2x3 : 2 * xv - 3 ≠ 0 := by linarith
        have hx_d := hasDerivAt_sinh_sq v
        have hnum_d : HasDerivAt (fun w : ℝ ↦ 4 * Real.sinh w ^ 4 + (K - 6) * Real.sinh w ^ 2 - 18)
            ((8 * xv + (K - 6)) * (2 * Real.sinh v * Real.cosh v)) v := by
          have h4 : HasDerivAt (fun w : ℝ ↦ Real.sinh w ^ 4) (4 * Real.sinh v ^ 3 * Real.cosh v)
              v := by simpa [Nat.cast_ofNat] using (Real.hasDerivAt_sinh v).fun_pow 4
          exact (((h4.const_mul 4).fun_add (hx_d.const_mul (K - 6))).sub_const 18).congr_deriv
            (by dsimp [xv]; ring)
        have h1_d : HasDerivAt (fun w : ℝ ↦
              (4 * Real.sinh w ^ 4 + (K - 6) * Real.sinh w ^ 2 - 18) / (2 * Real.sinh w ^ 2 - 3))
            ((2 + (36 - 3 * K) / (2 * xv - 3) ^ 2) * (2 * Real.sinh v * Real.cosh v)) v := by
          refine (hnum_d.fun_div ((hx_d.const_mul 2).sub_const 3) h2x3).congr_deriv ?_
          dsimp only [xv]
          have hden : (2 * Real.sinh v ^ 2 - 3) ^ 2 ≠ 0 := pow_ne_zero 2 h2x3
          rw [show 2 + (36 - 3 * K) / (2 * Real.sinh v ^ 2 - 3) ^ 2 =
              (2 * (2 * Real.sinh v ^ 2 - 3) ^ 2 + (36 - 3 * K)) /
                (2 * Real.sinh v ^ 2 - 3) ^ 2 by rw [add_div' _ _ _ hden],
            div_mul_eq_mul_div]
          congr 1; ring
        change deriv f v > 0
        rw [show f = _ from rfl, (h1_d.fun_sub ((hasDerivAt_u_coth hSv.ne').const_mul 6)).deriv]
        have hK36 : 0 < 36 - 3 * K := by linarith
        have hxv23 : 0 < 2 * xv - 3 := by linarith
        have hid : (2 + (36 - 3 * K) / (2 * xv - 3) ^ 2) * (2 * Real.sinh v * Real.cosh v) -
            6 * ((Real.cosh v * Real.sinh v - v) / Real.sinh v ^ 2) =
            (36 - 3 * K) / (2 * xv - 3) ^ 2 * (2 * Real.sinh v * Real.cosh v) +
              6 * v / Real.sinh v ^ 2 + (2 * Real.cosh v / Real.sinh v) * (2 * xv - 3) := by
          dsimp [xv]; field_simp [hSv.ne']; ring
        rw [hid]; positivity
    have hrel : (2 * x - 3) * f u = Den - Num := by
      dsimp only [f, x, S, C, Num, R, K]; rw [hDen_eq]
      field_simp [show 2 * Real.sinh u ^ 2 - 3 ≠ 0 by linarith, (sinh_pos_of_pos hu).ne']; ring
    rcases lt_or_gt_of_ne hx3 with hx_lt | hx_gt3
    · have hfu : f u < 0 := by
        rw [← ha_eq]; exact hf_mono hu_gt_v0 ha_gt_v0 ((sinh_sq_lt_three_iff hu.le).mp hx_lt)
      exact (div_lt_one_of_neg (mul_neg_of_neg_of_pos (by linarith) (by positivity))).mpr
        (by nlinarith)
    · have hfu : 0 < f u := by
        rw [← ha_eq]; exact hf_mono ha_gt_v0 hu_gt_v0 ((three_lt_sinh_sq_iff hu.le).mp hx_gt3)
      exact (div_lt_one (mul_pos (by linarith) (by positivity))).mpr (by nlinarith)

/-- Uniform bounds `-12 < A(u) < -6` on the leading `k`-coefficient of `V_{\mathrm{red}}` for all
`u \neq 0`, `|u| \neq \mathrm{arcosh}\,2` (`NHModuli.tex:271-279`). -/
theorem twoSolitonPotentialLeading_bounds {u : ℝ} (hu0 : u ≠ 0) (hua : |u| ≠ Real.arcosh 2) :
    -12 < twoSolitonPotentialLeading u ∧ twoSolitonPotentialLeading u < -6 := by
  rw [twoSolitonPotentialLeading_eq_metric (k := 1) one_ne_zero hu0 hua]
  have hlo := neg_twelve_div_lt_twoSolitonMetricClosed (k := 1) one_pos hu0 hua
  have hhi := twoSolitonMetricClosed_lt_zero (k := 1) one_pos hu0 hua
  rw [div_one] at hlo; exact ⟨by linarith, by linarith⟩

private lemma polyPu_hasDerivAt (t : ℝ) :
    HasDerivAt polyPu (24 * (12 * t ^ 2 - 12 * t + 45)) t := by
  change HasDerivAt (fun s : ℝ ↦ 96 * s ^ 3 - 144 * s ^ 2 + 1080 * s - 1080) _ t
  exact (((((hasDerivAt_pow 3 t).const_mul 96).sub
    ((hasDerivAt_pow 2 t).const_mul 144)).add ((hasDerivAt_id t).const_mul 1080)).sub_const
    1080).congr_deriv (by ring)

private lemma polyPc_hasDerivAt (t : ℝ) :
    HasDerivAt polyPc (-128 * t ^ 3 + 576 * t ^ 2 - 720 * t - 144 -
      4 * (4 * √3 * Real.arcosh 2) * (6 * t ^ 2 + 18 * t + 3)) t := by
  change HasDerivAt (fun s : ℝ ↦ -32 * s ^ 4 + 192 * s ^ 3 - 360 * s ^ 2 - 144 * s + 1080 -
    4 * (4 * √3 * Real.arcosh 2) * s * (2 * s ^ 2 + 9 * s + 3)) _ t
  exact ((((((hasDerivAt_pow 4 t).const_mul (-32)).add
    ((hasDerivAt_pow 3 t).const_mul 192)).sub ((hasDerivAt_pow 2 t).const_mul 360)).sub
    ((hasDerivAt_id t).const_mul 144)).add_const 1080 |>.sub
    (((hasDerivAt_id t).const_mul (4 * (4 * √3 * Real.arcosh 2))).fun_mul
      ((((hasDerivAt_pow 2 t).const_mul 2).fun_add ((hasDerivAt_id t).const_mul 9)).add_const
        3))).congr_deriv (by simp only [id_eq, mul_one]; ring)

private lemma polyPu_strictMono : StrictMono polyPu :=
  strictMono_of_deriv_pos fun t ↦ by
    rw [(polyPu_hasDerivAt t).deriv]; nlinarith [sq_nonneg (t - 1 / 2)]

/-- Global strict negativity `B(u) < 0` of the subleading `1 / k`-coefficient for all `u \neq 0`,
`|u| \neq \mathrm{arcosh}\,2`. -/
theorem twoSolitonPotentialSubleading_lt_zero {u : ℝ} (hu0 : u ≠ 0) (hua : |u| ≠ Real.arcosh 2) :
    twoSolitonPotentialSubleading u < 0 := by
  refine even_lt_zero_of_pos twoSolitonPotentialSubleading_neg (fun u hu hua ↦ ?_) hu0 hua
  set S := Real.sinh u; set C := Real.cosh u; set x := S ^ 2
  set R := u * C / S; set K := 4 * √3 * Real.arcosh 2
  have hS := sinh_pos_of_pos hu; have hC := Real.cosh_pos u
  have hx_pos : 0 < x := sq_pos_of_ne_zero hS.ne'
  have hx3 : x ≠ 3 := sinh_sq_ne_three_of_abs_ne hua
  have hK_lt : K < 10 := four_sqrt_three_arcosh_two_lt_ten
  rw [twoSolitonPotentialSubleading_eq_poly hu.ne' hua]
  by_cases hPu : polyPu x ≤ 0
  · have hx_lt3 : x < 3 := by
      by_contra hge; have : 0 < polyPu x := by
        dsimp [polyPu]
        nlinarith [mul_nonneg (sq_nonneg x) (by linarith [not_lt.mp hge] : 0 ≤ 2 * x - 3)]
      linarith
    have hpref : 9 / (16 * x * (x - 3) ^ 3) < 0 := by
      rw [show (x - 3) ^ 3 = (x - 3) ^ 2 * (x - 3) by ring]
      exact div_neg_of_pos_of_neg (by norm_num) (mul_neg_of_pos_of_neg (by positivity)
        (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (by linarith)) (by linarith)))
    have hR := u_coth_lt_linear hu
    have hid : polyPu x * (1 + x / 3) + polyPc x =
        x * ((240 - 8 * K) * x ^ 2 - (144 + 36 * K) * x + (576 - 12 * K)) := by
      dsimp only [polyPu, polyPc, K]; ring
    have hq : 0 < (240 - 8 * K) * x ^ 2 - (144 + 36 * K) * x + (576 - 12 * K) := by
      have hdiff : 0 ≤ (10 - K) * (8 * x ^ 2 + 36 * x + 12) :=
        mul_nonneg (by linarith) (by positivity)
      nlinarith [sq_nonneg (x - 63 / 40)]
    have hpos : 0 < polyPu x * (1 + x / 3) + polyPc x := by rw [hid]; exact mul_pos hx_pos hq
    exact mul_neg_of_neg_of_pos hpref (lt_of_lt_of_le hpos (by nlinarith))
  · have hPu_pos : 0 < polyPu x := lt_of_not_ge hPu
    set a := Real.arcosh 2; set u₁ := min u a
    have hu₁_pos : 0 < u₁ := lt_min hu Real.arcosh_two_pos
    have hPu_u₁ : 0 < polyPu (Real.sinh u₁ ^ 2) := by
      rcases le_total u a with h | h
      · simpa [u₁, min_eq_left h] using hPu_pos
      · dsimp only [u₁]; rw [min_eq_right h, sinh_arcosh_two_sq]; norm_num [polyPu]
    have hPu_ge : ∀ v : ℝ, u₁ ≤ v → 0 < polyPu (Real.sinh v ^ 2) := fun v hv ↦
      lt_of_lt_of_le hPu_u₁ (polyPu_strictMono.monotone (by
        rcases eq_or_lt_of_le hv with rfl | hlt
        · exact le_rfl
        · exact ((sinh_sq_lt_iff_of_pos hu₁_pos.le (hu₁_pos.le.trans hv)).mpr hlt).le))
    let g : ℝ → ℝ := fun v ↦
      v + (Real.sinh v / Real.cosh v) * polyPc (Real.sinh v ^ 2) / polyPu (Real.sinh v ^ 2)
    have hga : g a = 0 := by
      dsimp only [g, polyPu, polyPc, K, a]
      rw [sinh_arcosh_two_sq, cosh_arcosh_two, sinh_arcosh_two]
      field_simp [show (√3 : ℝ) ≠ 0 by positivity]
      ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
    have hg_cont : ContinuousOn g (Ici u₁) :=
      continuousOn_id.add (ContinuousOn.div
        ((ContinuousOn.div Real.continuous_sinh.continuousOn Real.continuous_cosh.continuousOn
          fun v _ ↦ (Real.cosh_pos v).ne').mul
          (by dsimp only [polyPc]
              fun_prop : Continuous fun v ↦ polyPc (Real.sinh v ^ 2)).continuousOn)
        (by dsimp only [polyPu]
            fun_prop : Continuous fun v ↦ polyPu (Real.sinh v ^ 2)).continuousOn
        fun v hv ↦ (hPu_ge v hv).ne')
    have hg_deriv_neg : ∀ v : ℝ, u₁ ≤ v → Real.sinh v ^ 2 ≠ 3 → deriv g v < 0 := by
      intro v hv hv3
      have hCv := Real.cosh_pos v; set xv := Real.sinh v ^ 2
      have hPu_v : 0 < polyPu xv := hPu_ge v hv
      have hxv_gt1 : 1 < xv := by
        by_contra hle
        have hle1 : polyPu xv ≤ polyPu 1 := polyPu_strictMono.monotone (not_lt.mp hle)
        have h1 : polyPu 1 = -48 := by norm_num [polyPu]
        linarith
      let dPu : ℝ := 24 * (12 * xv ^ 2 - 12 * xv + 45)
      let dPc : ℝ := -128 * xv ^ 3 + 576 * xv ^ 2 - 720 * xv - 144 -
        4 * K * (6 * xv ^ 2 + 18 * xv + 3)
      have hx_d := hasDerivAt_sinh_sq v
      have hPu_d : HasDerivAt (fun w : ℝ ↦ polyPu (Real.sinh w ^ 2))
          (dPu * (2 * Real.sinh v * Real.cosh v)) v := by
        simpa [Function.comp_def, dPu] using (polyPu_hasDerivAt xv).comp v hx_d
      have hPc_d : HasDerivAt (fun w : ℝ ↦ polyPc (Real.sinh w ^ 2))
          (dPc * (2 * Real.sinh v * Real.cosh v)) v := by
        simpa [Function.comp_def, dPc, K] using (polyPc_hasDerivAt xv).comp v hx_d
      have hth_d : HasDerivAt (fun w : ℝ ↦ Real.sinh w / Real.cosh w) (1 / (1 + xv)) v := by
        refine ((Real.hasDerivAt_sinh v).fun_div (Real.hasDerivAt_cosh v) hCv.ne').congr_deriv ?_
        have hcs : Real.cosh v ^ 2 = 1 + xv := by dsimp [xv]; linarith [Real.cosh_sq_sub_sinh_sq v]
        rw [← hcs]; field_simp [hCv.ne']; linarith [Real.cosh_sq_sub_sinh_sq v]
      let dg : ℝ := 1 + ((1 / (1 + xv) * polyPc xv +
          Real.sinh v / Real.cosh v * (dPc * (2 * Real.sinh v * Real.cosh v))) * polyPu xv -
        Real.sinh v / Real.cosh v * polyPc xv *
          (dPu * (2 * Real.sinh v * Real.cosh v))) / polyPu xv ^ 2
      have hg_d : HasDerivAt g dg v :=
        (hasDerivAt_id v).fun_add ((hth_d.fun_mul hPc_d).fun_div hPu_d hPu_v.ne')
      rw [hg_d.deriv]
      have hdenom_pos : 0 < (1 + xv) * polyPu xv ^ 2 :=
        mul_pos (by linarith) (sq_pos_of_ne_zero hPu_v.ne')
      set y := xv - 1; have hy_pos : 0 < y := sub_pos.mpr hxv_gt1
      set Q0 : ℝ := -782592 - 2006784 * y - 2191104 * y ^ 2 - 1327872 * y ^ 3 -
        410112 * y ^ 4 - 55296 * y ^ 5 - 6144 * y ^ 6
      set Q1 : ℝ := 66336 + 172896 * y + 159552 * y ^ 2 + 61440 * y ^ 3 + 8448 * y ^ 4
      have hQ_comb : Q0 + K * Q1 < 0 := by
        have hQ1 : 0 < Q1 := by dsimp [Q1]; positivity
        have h10 : Q0 + 10 * Q1 = -119232 - 277824 * y - 595584 * y ^ 2 - 713472 * y ^ 3 -
            325632 * y ^ 4 - 55296 * y ^ 5 - 6144 * y ^ 6 := by dsimp [Q0, Q1]; ring
        nlinarith
      have hneg_num : (1 + xv) * polyPu xv ^ 2 * dg < 0 := by
        rw [show (1 + xv) * polyPu xv ^ 2 * dg = (xv - 3) ^ 2 * (Q0 + K * Q1) by
          have h1xv : 1 + xv ≠ 0 := by linarith
          dsimp only [dg]; field_simp [hCv.ne', hPu_v.ne', h1xv]
          dsimp only [xv, polyPu, polyPc, dPu, dPc, Q0, Q1, y, K]; ring]
        exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (sub_ne_zero.mpr hv3)) hQ_comb
      exact (mul_neg_iff.mp hneg_num).elim (fun h ↦ h.2) (fun h ↦ absurd h.1 hdenom_pos.not_gt)
    have hPux : polyPu (Real.sinh u ^ 2) ≠ 0 := hPu_pos.ne'
    have hsplit : polyPu x * R + polyPc x = (polyPu x * C / S) * g u := by
      dsimp only [g, R, x, S, C]; field_simp [hPux, hC.ne', hS.ne']
    rw [hsplit, show 9 / (16 * x * (x - 3) ^ 3) * ((polyPu x * C / S) * g u) =
        (9 * polyPu x * C / (16 * x * S)) * (g u / (x - 3) ^ 3) by
      field_simp [hx_pos.ne', sub_ne_zero.mpr hx3, hS.ne']]
    refine mul_neg_of_pos_of_neg (by positivity) ?_
    have hg_anti : ∀ ⦃c d : ℝ⦄, u₁ ≤ c → c < d →
        (∀ w ∈ Ioo c d, Real.sinh w ^ 2 ≠ 3) → g d < g c :=
      fun c d hc hcd hne ↦ strictAntiOn_of_deriv_neg (convex_Icc c d)
        (hg_cont.mono ((Icc_subset_Ici_iff hcd.le).mpr hc))
        (fun w hw ↦ hg_deriv_neg w (hc.trans (interior_subset hw).1)
          (hne w (by rwa [interior_Icc] at hw)))
        (left_mem_Icc.mpr hcd.le) (right_mem_Icc.mpr hcd.le) hcd
    rcases lt_or_gt_of_ne hx3 with hx_lt3 | hx_gt3
    · have hgu : 0 < g u := by
        rw [← hga]; exact hg_anti (min_le_left u a) ((sinh_sq_lt_three_iff hu.le).mp hx_lt3)
          fun w hw ↦ ((sinh_sq_lt_three_iff (hu.le.trans hw.1.le)).mpr hw.2).ne
      rw [show (x - 3) ^ 3 = (x - 3) ^ 2 * (x - 3) by ring]
      exact div_neg_of_pos_of_neg hgu (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (by linarith))
        (by linarith))
    · have hgu : g u < 0 := by
        rw [← hga]; exact hg_anti (min_le_right u a) ((three_lt_sinh_sq_iff hu.le).mp hx_gt3)
          fun w hw ↦ ((three_lt_sinh_sq_iff (Real.arcosh_two_pos.le.trans hw.1.le)).mpr hw.1).ne'
      exact div_neg_of_neg_of_pos hgu (pow_pos (by linarith) 3)

/-- Global strict negativity `V_{\mathrm{red}}(u, k) < 0` for all `0 < k`, `u \neq 0`,
`|u| \neq \mathrm{arcosh}\,2` (`NHModuli.tex:279`, Fig. `Vred2.pdf`). -/
theorem twoSolitonPotentialClosed_lt_zero {u k : ℝ}
    (hk : 0 < k) (hu0 : u ≠ 0) (hua : |u| ≠ Real.arcosh 2) :
    twoSolitonPotentialClosed u k < 0 := by
  rw [twoSolitonPotentialClosed_eq_leading_add_subleading u hk.ne']
  have hlead := (twoSolitonPotentialLeading_bounds hu0 hua).2
  have hsub := twoSolitonPotentialSubleading_lt_zero hu0 hua
  nlinarith [div_neg_of_neg_of_pos hsub hk]

/-- Scattering-to-binding crossover (`NHModuli.tex:279-280`, Fig. `Vred2.pdf`): for `0 < k`,
`V_\infty = -6k - 18/k` satisfies `V_\infty < V_0 \iff k^2 < 1 + \sqrt{3}\mathrm{arcosh}\,2 / 6`
and `V_0 < V_\infty \iff 1 + \sqrt{3}\mathrm{arcosh}\,2 / 6 < k^2`. -/
theorem scattering_binding_crossover_iff {k : ℝ} (hk : 0 < k) :
    let V₀ := -12 * k + (-12 + √3 * Real.arcosh 2) / k
    let Vinf := -6 * k - 18 / k
    (Vinf < V₀ ↔ k ^ 2 < 1 + √3 * Real.arcosh 2 / 6) ∧
      (V₀ < Vinf ↔ 1 + √3 * Real.arcosh 2 / 6 < k ^ 2) := by
  intro V₀ Vinf
  have hdiff : V₀ - Vinf = (6 / k) * ((1 + √3 * Real.arcosh 2 / 6) - k ^ 2) := by
    dsimp [V₀, Vinf]; field_simp [hk.ne']; ring
  have hk6 : 0 < 6 / k := div_pos (by norm_num) hk
  refine ⟨by rw [← sub_pos, hdiff, mul_pos_iff_of_pos_left hk6, sub_pos], ?_⟩
  rw [← sub_neg, hdiff]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hk6 (by linarith)⟩

/-- Bounds `1 < 1 + \sqrt{3}\mathrm{arcosh}\,2 / 6 < (7 / 5)^2 < 3` on the crossover threshold. -/
theorem crossover_threshold_bounds :
    1 < 1 + √3 * Real.arcosh 2 / 6 ∧
      1 + √3 * Real.arcosh 2 / 6 < (7 / 5 : ℝ) ^ 2 ∧
      1 + √3 * Real.arcosh 2 / 6 < 3 := by
  have hK_pos : 0 < √3 * Real.arcosh 2 := mul_pos (by positivity) Real.arcosh_two_pos
  have hK_lt := four_sqrt_three_arcosh_two_lt_ten
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Concrete scattering witness (`k = 1`): `V_\infty(1) < V_0(1)` (`Vred2.pdf`, red curve). -/
theorem scattering_witness_one :
    (-6 * 1 - 18 / 1 : ℝ) < -12 * 1 + (-12 + √3 * Real.arcosh 2) / 1 :=
  (scattering_binding_crossover_iff (k := 1) one_pos).1.mpr
    (by simpa using crossover_threshold_bounds.1)

/-- Concrete binding witness (`k = 7/5 = 1.4`): `V_0(7/5) < V_\infty(7/5)` (`Vred2.pdf`,
brown curve). -/
theorem binding_witness_seven_fifths :
    (-12 * (7 / 5 : ℝ) + (-12 + √3 * Real.arcosh 2) / (7 / 5)) <
      -6 * (7 / 5 : ℝ) - 18 / (7 / 5) :=
  (scattering_binding_crossover_iff (k := 7 / 5) (by norm_num)).2.mpr
    crossover_threshold_bounds.2.1

/-- Nonvanishing `g(u, k) \neq 0` away from `0` and `\pm\mathrm{arcosh}\,2`. -/
theorem twoSolitonMetricClosed_ne_zero {u k : ℝ}
    (hk : 0 < k) (hu0 : u ≠ 0) (hua : |u| ≠ Real.arcosh 2) :
    twoSolitonMetricClosed u k ≠ 0 := (twoSolitonMetricClosed_lt_zero hk hu0 hua).ne

/-- Differentiability of `u \mapsto g(u, k)` on
`{u | u \neq 0 \land |u| \neq \mathrm{arcosh}\,2}`. -/
theorem differentiableAt_twoSolitonMetricClosed {u k : ℝ}
    (hu0 : u ≠ 0) (hua : |u| ≠ Real.arcosh 2) :
    DifferentiableAt ℝ (fun v ↦ twoSolitonMetricClosed v k) u := by
  have hS := sinh_ne_zero_of_ne_zero hu0
  have hd1 := cosh_two_sub_seven_ne_zero hua; have hd2 := (cosh_two_add_two_pos u).ne'
  simp_rw [twoSolitonMetricClosed_def]; fun_prop (disch := simp [hd1, hd2])

/-- Differentiability of `u \mapsto V_{\mathrm{red}}(u, k)` on
`{u | u \neq 0 \land |u| \neq \mathrm{arcosh}\,2}`. -/
theorem differentiableAt_twoSolitonPotentialClosed {u k : ℝ}
    (hu0 : u ≠ 0) (hua : |u| ≠ Real.arcosh 2) :
    DifferentiableAt ℝ (fun v ↦ twoSolitonPotentialClosed v k) u := by
  have hS := sinh_ne_zero_of_ne_zero hu0
  have hd1 := cosh_two_sub_seven_ne_zero hua; have hd2 := (cosh_two_add_two_pos u).ne'
  simp_rw [twoSolitonPotentialClosed_def]
  by_cases hk : k = 0
  · subst hk; simp
  · fun_prop (disch := simp [hS, hd1, hk])

/-- Exact 1D reduced Euler–Lagrange equation equivalence for `(g, V_{\mathrm{red}})` away from
`{0, \pm\mathrm{arcosh}\,2}` (, `NHModuli.tex:292`). -/
theorem eulerLagrange1D_twoSoliton_eq_zero_iff {k : ℝ} (hk : 0 < k) {u : ℝ → ℝ} {t : ℝ}
    (hu0 : u t ≠ 0) (hua : |u t| ≠ Real.arcosh 2) (hu : ContDiffAt ℝ 2 u t) :
    TauCeti.eulerLagrange1D
        (reducedLagrangian1D (fun v ↦ twoSolitonMetricClosed v k)
          (fun v ↦ twoSolitonPotentialClosed v k)) u t = 0 ↔
      deriv (deriv u) t = repairedReducedAccel1D (fun v ↦ twoSolitonMetricClosed v k)
        (fun v ↦ twoSolitonPotentialClosed v k) (deriv u t) (u t) :=
  eulerLagrange1D_reducedLagrangian1D_eq_zero_iff
    (differentiableAt_twoSolitonMetricClosed hu0 hua)
    (differentiableAt_twoSolitonPotentialClosed hu0 hua)
    hu (twoSolitonMetricClosed_ne_zero hk hu0 hua)

/-- Conservation of the reduced mechanical energy `\frac{1}{2} g(u)\dot{u}^2 + V_{\mathrm{red}}(u)`
along any `C^2` Euler–Lagrange trajectory remaining in `{u | u \neq 0 \land |u| \neq
\mathrm{arcosh}\,2}` (, , `NHModuli.tex:292-293`). -/
theorem reducedEnergy1D_twoSoliton_conserved {k : ℝ} {u : ℝ → ℝ}
    (hu_dom : ∀ s : ℝ, u s ≠ 0 ∧ |u s| ≠ Real.arcosh 2) (hu : ContDiff ℝ 2 u)
    (hEL : ∀ s : ℝ, TauCeti.eulerLagrange1D
      (reducedLagrangian1D (fun v ↦ twoSolitonMetricClosed v k)
        (fun v ↦ twoSolitonPotentialClosed v k)) u s = 0) (t t₀ : ℝ) :
    reducedEnergy1D (fun v ↦ twoSolitonMetricClosed v k)
        (fun v ↦ twoSolitonPotentialClosed v k) (deriv u t) (u t) =
      reducedEnergy1D (fun v ↦ twoSolitonMetricClosed v k)
        (fun v ↦ twoSolitonPotentialClosed v k) (deriv u t₀) (u t₀) := by
  let E : ℝ → ℝ := fun s ↦ reducedEnergy1D (fun v ↦ twoSolitonMetricClosed v k)
    (fun v ↦ twoSolitonPotentialClosed v k) (deriv u s) (u s)
  have hEd : ∀ s : ℝ, HasDerivAt E 0 s := fun s ↦ by
    have h := hasDerivAt_reducedEnergy1D_along
      (g := fun v ↦ twoSolitonMetricClosed v k) (V := fun v ↦ twoSolitonPotentialClosed v k)
      (differentiableAt_twoSolitonMetricClosed (hu_dom s).1 (hu_dom s).2)
      (differentiableAt_twoSolitonPotentialClosed (hu_dom s).1 (hu_dom s).2) hu.contDiffAt
    rw [hEL s, mul_zero] at h; exact h
  exact is_const_of_deriv_eq_zero (fun s ↦ (hEd s).differentiableAt) (fun s ↦ (hEd s).deriv) t t₀

/-- On `\sqrt{3} < \kappa \le 7/2` (covering `\kappa \in [1.8, 3.5]`, Fig. `compare3.pdf`),
`P(\kappa) > 2`. -/
theorem two_lt_paramP_of_sqrt_three_lt_le {κ : ℝ} (hκ_lo : √3 < κ) (hκ_hi : κ ≤ 7 / 2) :
    2 < paramP κ := by
  have hκ_pos : 0 < κ := lt_trans (by positivity) hκ_lo
  have hx_lo : 3 < κ ^ 2 := by
    have h3 : √3 ^ 2 < κ ^ 2 := pow_lt_pow_left₀ hκ_lo (Real.sqrt_nonneg 3) (by decide)
    rwa [Real.sq_sqrt (by norm_num)] at h3
  have hx_hi : κ ^ 2 ≤ 49 / 4 := by nlinarith
  set x := κ ^ 2
  have hP_pos : 0 < paramP κ := by
    rw [paramP_apply]; have h1 : 0 < x - 3 := by linarith
    have h2 := Real.sqrt_pos.mpr (kappa_quartic_add_pos κ)
    have h3 := Real.sqrt_pos.mpr (kappa_quartic_sub_pos κ); positivity
  have hP2_sub : paramP κ ^ 2 - 4 =
      (-3 * x ^ 4 + 45 * x ^ 3 - 108 * x ^ 2 + 405 * x - 243) /
        ((x - 3) ^ 2 * (x ^ 2 - 3 * x + 9)) := by
    rw [show paramP κ ^ 2 - 4 = (paramP κ ^ 2 - 1) - 3 by ring, paramP_sq_sub_one (by linarith)]
    have hq : κ ^ 4 - 3 * κ ^ 2 + 9 ≠ 0 := (kappa_quartic_sub_pos κ).ne'
    rw [div_sub' (mul_ne_zero (pow_ne_zero 2 (by linarith)) hq)]; dsimp only [x]; congr 1 <;> ring
  have hnum_pos : 0 < -3 * x ^ 4 + 45 * x ^ 3 - 108 * x ^ 2 + 405 * x - 243 := by
    set a := 4 * x - 12; set b := 49 - 4 * x
    have ha : 0 < a := by dsimp [a]; linarith
    have hb : 0 ≤ b := by dsimp [b]; linarith
    have hid : 256 * 37 ^ 4 * (-3 * x ^ 4 + 45 * x ^ 3 - 108 * x ^ 2 + 405 * x - 243) =
        248832 * b ^ 4 + 2529792 * a * b ^ 3 + 9053424 * a ^ 2 * b ^ 2 +
          13336308 * a ^ 3 * b + 941361 * a ^ 4 := by dsimp only [a, b]; ring
    linarith [show 0 < 248832 * b ^ 4 + 2529792 * a * b ^ 3 + 9053424 * a ^ 2 * b ^ 2 +
      13336308 * a ^ 3 * b + 941361 * a ^ 4 by positivity]
  have hden_pos : 0 < (x - 3) ^ 2 * (x ^ 2 - 3 * x + 9) :=
    mul_pos (sq_pos_of_ne_zero (by linarith))
      (by have := kappa_quartic_sub_pos κ; dsimp [x]; linarith)
  have h4 : 4 < paramP κ ^ 2 := by rw [← sub_pos, hP2_sub]; exact div_pos hnum_pos hden_pos
  nlinarith

/-- For `\sqrt{3} < \kappa \le 7/2`, `\mathrm{arcosh}\,2 < u(t)` for all `t \in \mathbb{R}`
(`compare3.pdf`). -/
theorem arcosh_two_lt_exactModulus {κ : ℝ} (hκ_lo : √3 < κ) (hκ_hi : κ ≤ 7 / 2) (t : ℝ) :
    Real.arcosh 2 < exactModulus κ t := by
  have hP := two_lt_paramP_of_sqrt_three_lt_le hκ_lo hκ_hi
  have harg : 2 < paramP κ * Real.cosh ((3 / (2 * κ) - κ / 2) * t) := by
    nlinarith [Real.one_le_cosh ((3 / (2 * κ) - κ / 2) * t)]
  rw [exactModulus_apply]
  exact (Real.arcosh_lt_arcosh_iff (by norm_num) (by linarith)).mpr harg

/-- Initial-condition and reduced-ODE regime summary for `\sqrt{3} < \kappa \le 7/2`
(`NHModuli.tex:292-304`, Fig. `compare3.pdf`). -/
theorem exactModulus_initial_regime {κ : ℝ} (hκ_lo : √3 < κ) (hκ_hi : κ ≤ 7 / 2) :
    let k := waveNumberFromKappa κ
    exactModulus κ 0 = Real.arcosh (paramP κ) ∧
      deriv (exactModulus κ) 0 = 0 ∧
      Real.arcosh 2 < exactModulus κ 0 ∧
      0 < k ∧
      twoSolitonMetricClosed (exactModulus κ 0) k < 0 ∧
      twoSolitonPotentialClosed (exactModulus κ 0) k < 0 ∧
      reducedEnergy1D (fun v ↦ twoSolitonMetricClosed v k)
        (fun v ↦ twoSolitonPotentialClosed v k) (deriv (exactModulus κ) 0)
        (exactModulus κ 0) =
        twoSolitonPotentialClosed (exactModulus κ 0) k := by
  intro k
  have hκ_pos : 0 < κ := lt_trans (by positivity) hκ_lo
  have hk_pos : 0 < k := by dsimp [k]; rw [waveNumberFromKappa_apply]; positivity
  have hgt : Real.arcosh 2 < exactModulus κ 0 := arcosh_two_lt_exactModulus hκ_lo hκ_hi 0
  have hu0 : exactModulus κ 0 ≠ 0 := (Real.arcosh_two_pos.trans hgt).ne'
  have hua : |exactModulus κ 0| ≠ Real.arcosh 2 := by
    rw [abs_of_pos (Real.arcosh_two_pos.trans hgt)]; exact hgt.ne'
  have hderiv0 := deriv_exactModulus_zero (by rwa [abs_of_pos hκ_pos])
  refine ⟨exactModulus_zero κ, hderiv0, hgt, hk_pos,
    twoSolitonMetricClosed_lt_zero hk_pos hu0 hua,
    twoSolitonPotentialClosed_lt_zero hk_pos hu0 hua, ?_⟩
  rw [reducedEnergy1D_apply, hderiv0]; ring

end Papers.arxiv_2208_03199
