module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minoru Wakimoto, "Mock theta functions and
   indefinite modular forms II", arXiv:2210.02280, https://arxiv.org/abs/2210.02280. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import Papers.arxiv_2210_02280.ExampleM1Cusp

import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.NumberTheory.Modular
import Papers.arxiv_2210_02280.IndefiniteModularHolo
import Papers.arxiv_2210_02280.ThetaCuspFourier
import Papers.arxiv_2210_02280.UnitaryModularZero
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

/-!
# The Case $m = 1$: Theta Quotient Identities (Section 11, Lemmas 11.1--11.2 and Prop. 11.1)

This module completes the formalization of Section 11 of Minoru Wakimoto, *Mock theta functions
and indefinite modular forms II* (`arXiv:2210.02280v2`):

- **Equations `(11.3)` and `(11.4)`**: `fM1` ($f_0, f_1, f_2, f_3$) and
  `hM1` ($h_0, h_1, h_2, h_3$).
- **Lemma 11.1**: $S$-transformation laws (`lemma_11_1_part1_zero`..
  `lemma_11_1_part1_three`) and sharp $i\infty$ cusp asymptotics (`lemma_11_1_part2_zero`..
  `lemma_11_1_part2_three`).
- **Lemma 11.2**: $S$-transformation laws (`lemma_11_2_part1_zero`..
  `lemma_11_2_part1_three`) and sharp $i\infty$ cusp asymptotics (`lemma_11_2_part2_zero`..
  `lemma_11_2_part2_three`).
- **Uniqueness (`f_i = h_i`)**: `fM1_eq_hM1`, proved via `eq_of_wakimotoM1_pair`.
- **Proposition 11.1**: `prop_11_1_i`, `prop_11_1_ii`,
  `prop_11_1_iii`, `prop_11_1_iv`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.02280v2`), Section 11,
lines 5756--6015.

## Formalization Notes

None.
-/

public section

open Complex Filter
open scoped BigOperators Manifold Modular Real Topology UpperHalfPlane

namespace Papers.arxiv_2210_02280

/-! ### Equations `(11.3)` and `(11.4)`: definitions of $f_i$ and $h_j$ -/

/-- **Equation `(11.3)`**: the normalized mock-theta tuple
$(f_0, f_1, f_2, f_3)$ on $\mathbb{H}$, given by $-2 g_1^{[1,1]\,\ast}/\eta^2$,
$-g_0^{[1,0]\,\ast}/\eta^2$, $g_1^{[1,0]\,\ast}/\eta^2$, and $2 g_0^{[1,1]\,\ast}/\eta^2$. -/
noncomputable def fM1 (i : Fin 4) (τ : ℂ) : ℂ :=
  match i with
  | 0 => -2 * g_j 1 1 1 τ / ModularForm.eta τ ^ 2
  | 1 => -(g_j 1 0 0 τ) / ModularForm.eta τ ^ 2
  | 2 => g_j 1 0 1 τ / ModularForm.eta τ ^ 2
  | 3 => 2 * g_j 1 1 0 τ / ModularForm.eta τ ^ 2

@[simp]
theorem fM1_zero (τ : ℂ) : fM1 0 τ = -2 * g_j 1 1 1 τ / ModularForm.eta τ ^ 2 := by rfl

@[simp]
theorem fM1_one (τ : ℂ) : fM1 1 τ = -(g_j 1 0 0 τ) / ModularForm.eta τ ^ 2 := by rfl

@[simp]
theorem fM1_two (τ : ℂ) : fM1 2 τ = g_j 1 0 1 τ / ModularForm.eta τ ^ 2 := by rfl

@[simp]
theorem fM1_three (τ : ℂ) : fM1 3 τ = 2 * g_j 1 1 0 τ / ModularForm.eta τ ^ 2 := by rfl

/-- **Equation `(11.4)`**: the theta-quotient tuple
$h_j(\tau) := \theta_{j, 3}(\tau, 0) / \eta(\tau)$ ($j = 0, 1, 2, 3$). -/
noncomputable def hM1 (i : Fin 4) (τ : ℂ) : ℂ :=
  thetaPlus ((i : ℕ) : ℝ) 3 τ 0 / ModularForm.eta τ

@[simp]
theorem hM1_zero (τ : ℂ) : hM1 0 τ = thetaPlus 0 3 τ 0 / ModularForm.eta τ := by
  simp [hM1]

@[simp]
theorem hM1_one (τ : ℂ) : hM1 1 τ = thetaPlus 1 3 τ 0 / ModularForm.eta τ := by
  simp [hM1]

@[simp]
theorem hM1_two (τ : ℂ) : hM1 2 τ = thetaPlus 2 3 τ 0 / ModularForm.eta τ := by
  simp [hM1]

@[simp]
theorem hM1_three (τ : ℂ) : hM1 3 τ = thetaPlus 3 3 τ 0 / ModularForm.eta τ := by
  simp [hM1]

/-! ### Modular helper lemmas for $\eta$ and holomorphy on $\mathbb{H}$ -/

private lemma cexp_eq_cexp_of_add_int {a b : ℂ} (k : ℤ) (h : a = b + (k : ℂ) * (2 * π * I)) :
    cexp a = cexp b := by
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma eta_add_one (τ : ℂ) :
    ModularForm.eta (τ + 1) = cexp (π * I / 12) * ModularForm.eta τ := by
  rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod (τ + 1),
    TauCeti.ModularForm.eta_eq_exp_mul_tprod τ]
  have hq : cexp (2 * π * I * (τ + 1)) = cexp (2 * π * I * τ) := by
    rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hexp : cexp (2 * π * I * (τ + 1) / 24) =
      cexp (π * I / 12) * cexp (2 * π * I * τ / 24) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hq, hexp, mul_assoc]

private lemma mdiff_eta : MDiff (fun τ : ℍ ↦ ModularForm.eta (τ : ℂ)) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine DifferentiableOn.congr (fun z hz ↦
      (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz).differentiableWithinAt)
    fun z hz ↦ ?_
  change ModularForm.eta ((UpperHalfPlane.ofComplex z : ℍ) : ℂ) = ModularForm.eta z
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz]

private lemma mdiff_g_j_1 (p j : ℕ) (hj : j ≤ 1) :
    MDiff (fun τ : ℍ ↦ g_j 1 p j (τ : ℂ)) := by
  simpa only [g_j_def] using mdiff_g1_k one_pos p j hj

private lemma mdiff_fM1 (i : Fin 4) : MDiff (fun τ : ℍ ↦ fM1 i (τ : ℂ)) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have heta : DifferentiableOn ℂ (fun z ↦ ModularForm.eta ((UpperHalfPlane.ofComplex z : ℍ) : ℂ))
      UpperHalfPlane.upperHalfPlaneSet := UpperHalfPlane.mdifferentiable_iff.mp mdiff_eta
  have heta2 : DifferentiableOn ℂ
      (fun z ↦ ModularForm.eta ((UpperHalfPlane.ofComplex z : ℍ) : ℂ) ^ 2)
      UpperHalfPlane.upperHalfPlaneSet := heta.pow 2
  have hnz : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      ModularForm.eta ((UpperHalfPlane.ofComplex z : ℍ) : ℂ) ^ 2 ≠ 0 := fun z hz ↦ by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz]
    exact pow_ne_zero 2 (ModularForm.eta_ne_zero hz)
  fin_cases i
  · have hg := UpperHalfPlane.mdifferentiable_iff.mp (mdiff_g_j_1 1 1 le_rfl)
    exact ((differentiableOn_const (-2 : ℂ)).mul hg).div heta2 hnz
  · have hg := UpperHalfPlane.mdifferentiable_iff.mp (mdiff_g_j_1 0 0 (by omega))
    exact hg.neg.div heta2 hnz
  · have hg := UpperHalfPlane.mdifferentiable_iff.mp (mdiff_g_j_1 0 1 le_rfl)
    exact hg.div heta2 hnz
  · have hg := UpperHalfPlane.mdifferentiable_iff.mp (mdiff_g_j_1 1 0 (by omega))
    exact ((differentiableOn_const (2 : ℂ)).mul hg).div heta2 hnz

private lemma mdiff_hM1 (i : Fin 4) : MDiff (fun τ : ℍ ↦ hM1 i (τ : ℂ)) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have heta : DifferentiableOn ℂ (fun z ↦ ModularForm.eta ((UpperHalfPlane.ofComplex z : ℍ) : ℂ))
      UpperHalfPlane.upperHalfPlaneSet := UpperHalfPlane.mdifferentiable_iff.mp mdiff_eta
  have hth : DifferentiableOn ℂ
      (fun z ↦ thetaPlus ((i : ℕ) : ℝ) 3 ((UpperHalfPlane.ofComplex z : ℍ) : ℂ) 0)
      UpperHalfPlane.upperHalfPlaneSet :=
    (differentiableOn_thetaPlus_tau ((i : ℕ) : ℝ) (m := 3) (by norm_num) 0).congr fun z hz ↦ by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := z) hz]
  exact hth.div heta fun z hz ↦ by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := z) hz]
    exact ModularForm.eta_ne_zero hz

private lemma div_eta_S_sq {τ : ℂ} (hτ : 0 < τ.im) (a b : ℂ)
    (h : a = (-I * τ) / (Real.sqrt 6 : ℂ) * b) :
    a / ModularForm.eta (-1 / τ) ^ 2 = (1 / Real.sqrt 6 : ℂ) * (b / ModularForm.eta τ ^ 2) := by
  have heta_ne : ModularForm.eta τ ≠ 0 := ModularForm.eta_ne_zero hτ
  have hτ0 : τ ≠ 0 := UpperHalfPlane.ne_zero ⟨τ, hτ⟩
  have hIτ : (-I * τ : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hτ0
  have hsqrt : (Real.sqrt 6 : ℂ) ≠ 0 :=
    mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne'
  rw [TauCeti.ModularForm.eta_neg_one_div_sq hτ, h]
  field_simp [heta_ne, hIτ, hsqrt]

private lemma div_eta_S_sqrt6 {τ : ℂ} (hτ : 0 < τ.im) (a b : ℂ)
    (h : a = (-I * τ) ^ (1 / 2 : ℂ) / (Real.sqrt 6 : ℂ) * b) :
    a / ModularForm.eta (-1 / τ) = (1 / Real.sqrt 6 : ℂ) * (b / ModularForm.eta τ) := by
  have heta_ne : ModularForm.eta τ ≠ 0 := ModularForm.eta_ne_zero hτ
  have hcp_ne : (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 := cpow_neg_I_mul_half_ne_zero hτ
  have hcp_ne' : (-(I * τ)) ^ (1 / 2 : ℂ) ≠ 0 := by rwa [← neg_mul]
  have hsqrt : (Real.sqrt 6 : ℂ) ≠ 0 :=
    mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne'
  rw [eta_S_transform hτ, h]
  field_simp [heta_ne, hcp_ne, hcp_ne', hsqrt]

/-! ### Lemma 11.1: $S$-laws & cusp asymptotics of $f_i$ -/

/-- **Lemma 11.1, part 1(0)**:
$f_0(-1/\tau) = \frac{1}{\sqrt{6}} (f_0(\tau) + 2 f_1(\tau) + 2 f_2(\tau) + f_3(\tau))$. -/
theorem lemma_11_1_part1_zero {τ : ℂ} (hτ : 0 < τ.im) :
    fM1 0 (-1 / τ) =
      (1 / Real.sqrt 6 : ℂ) * (fM1 0 τ + 2 * fM1 1 τ + 2 * fM1 2 τ + fM1 3 τ) := by
  have heta_ne : ModularForm.eta τ ≠ 0 := ModularForm.eta_ne_zero hτ
  simp only [fM1_zero, fM1_one, fM1_two, fM1_three]
  have h := div_eta_S_sq hτ (-2 * g_j 1 1 1 (-1 / τ))
    ((-2 * g_j 1 1 1 τ) + 2 * (-(g_j 1 0 0 τ)) + 2 * g_j 1 0 1 τ + 2 * g_j 1 1 0 τ)
    (by rw [note_11_2_part4 hτ]; ring)
  rw [h]; field_simp [heta_ne]

/-- **Lemma 11.1, part 1(i)**:
$f_1(-1/\tau) = \frac{1}{\sqrt{6}} (f_0(\tau) + f_1(\tau) - f_2(\tau) - f_3(\tau))$. -/
theorem lemma_11_1_part1_one {τ : ℂ} (hτ : 0 < τ.im) :
    fM1 1 (-1 / τ) =
      (1 / Real.sqrt 6 : ℂ) * (fM1 0 τ + fM1 1 τ - fM1 2 τ - fM1 3 τ) := by
  have heta_ne : ModularForm.eta τ ≠ 0 := ModularForm.eta_ne_zero hτ
  simp only [fM1_zero, fM1_one, fM1_two, fM1_three]
  have h := div_eta_S_sq hτ (-(g_j 1 0 0 (-1 / τ)))
    ((-2 * g_j 1 1 1 τ) + (-(g_j 1 0 0 τ)) - g_j 1 0 1 τ - 2 * g_j 1 1 0 τ)
    (by rw [note_11_2_part1 hτ]; ring)
  rw [h]; field_simp [heta_ne]

/-- **Lemma 11.1, part 1(ii)**:
$f_2(-1/\tau) = \frac{1}{\sqrt{6}} (f_0(\tau) - f_1(\tau) - f_2(\tau) + f_3(\tau))$. -/
theorem lemma_11_1_part1_two {τ : ℂ} (hτ : 0 < τ.im) :
    fM1 2 (-1 / τ) =
      (1 / Real.sqrt 6 : ℂ) * (fM1 0 τ - fM1 1 τ - fM1 2 τ + fM1 3 τ) := by
  have heta_ne : ModularForm.eta τ ≠ 0 := ModularForm.eta_ne_zero hτ
  simp only [fM1_zero, fM1_one, fM1_two, fM1_three]
  have h := div_eta_S_sq hτ (g_j 1 0 1 (-1 / τ))
    ((-2 * g_j 1 1 1 τ) - (-(g_j 1 0 0 τ)) - g_j 1 0 1 τ + 2 * g_j 1 1 0 τ)
    (by rw [note_11_2_part2 hτ]; ring)
  rw [h]; field_simp [heta_ne]

/-- **Lemma 11.1, part 1(iii)**:
$f_3(-1/\tau) = \frac{1}{\sqrt{6}} (f_0(\tau) - 2 f_1(\tau) + 2 f_2(\tau) - f_3(\tau))$. -/
theorem lemma_11_1_part1_three {τ : ℂ} (hτ : 0 < τ.im) :
    fM1 3 (-1 / τ) =
      (1 / Real.sqrt 6 : ℂ) * (fM1 0 τ - 2 * fM1 1 τ + 2 * fM1 2 τ - fM1 3 τ) := by
  have heta_ne : ModularForm.eta τ ≠ 0 := ModularForm.eta_ne_zero hτ
  simp only [fM1_zero, fM1_one, fM1_two, fM1_three]
  have h := div_eta_S_sq hτ (2 * g_j 1 1 0 (-1 / τ))
    ((-2 * g_j 1 1 1 τ) - 2 * (-(g_j 1 0 0 τ)) + 2 * g_j 1 0 1 τ - 2 * g_j 1 1 0 τ)
    (by rw [note_11_2_part3 hτ]; ring)
  rw [h]; field_simp [heta_ne]

/-- **Lemma 11.1, part 2(0)**:
$f_0(\tau) - q^{-1/24} \to 0$ as $\mathrm{Im}\,\tau \to +\infty$. -/
theorem lemma_11_1_part2_zero :
    Filter.Tendsto (fun τ : ℍ ↦ fM1 0 (τ : ℂ) - cexp (-2 * π * I * (τ : ℂ) / 24))
      UpperHalfPlane.atImInfty (nhds 0) := by
  simpa only [fM1_zero] using cusp_f0_sub_qinv24

/-- **Lemma 11.1, part 2(i)**:
$q^{-1/24} f_1(\tau) \to 1$ as $\mathrm{Im}\,\tau \to +\infty$. -/
theorem lemma_11_1_part2_one :
    Filter.Tendsto (fun τ : ℍ ↦ cexp (-2 * π * I * (τ : ℂ) / 24) * fM1 1 (τ : ℂ))
      UpperHalfPlane.atImInfty (nhds 1) := by
  simpa only [fM1_one] using cusp_f1

/-- **Lemma 11.1, part 2(ii)**:
$q^{-7/24} f_2(\tau) \to 1$ as $\mathrm{Im}\,\tau \to +\infty$. -/
theorem lemma_11_1_part2_two :
    Filter.Tendsto (fun τ : ℍ ↦ cexp (-2 * π * I * (τ : ℂ) * ((7 / 24 : ℝ) : ℂ)) * fM1 2 (τ : ℂ))
      UpperHalfPlane.atImInfty (nhds 1) := by
  simpa only [fM1_two] using cusp_f2

/-- **Lemma 11.1, part 2(iii)**:
$q^{-17/24} f_3(\tau) \to 2$ as $\mathrm{Im}\,\tau \to +\infty$. -/
theorem lemma_11_1_part2_three :
    Filter.Tendsto (fun τ : ℍ ↦
        cexp (-2 * π * I * (τ : ℂ) * ((17 / 24 : ℝ) : ℂ)) * fM1 3 (τ : ℂ))
      UpperHalfPlane.atImInfty (nhds 2) := by
  simpa only [fM1_three] using cusp_f3

/-! ### Lemma 11.2: $S$-laws & cusp asymptotics of $h_j$ -/

/-- **Lemma 11.2, part 1(0)**:
$h_0(-1/\tau) = \frac{1}{\sqrt{6}} (h_0(\tau) + 2 h_1(\tau) + 2 h_2(\tau) + h_3(\tau))$. -/
theorem lemma_11_2_part1_zero {τ : ℂ} (hτ : 0 < τ.im) :
    hM1 0 (-1 / τ) =
      (1 / Real.sqrt 6 : ℂ) * (hM1 0 τ + 2 * hM1 1 τ + 2 * hM1 2 τ + hM1 3 τ) := by
  have heta_ne : ModularForm.eta τ ≠ 0 := ModularForm.eta_ne_zero hτ
  simp only [hM1_zero, hM1_one, hM1_two, hM1_three]
  have h := div_eta_S_sqrt6 hτ (thetaPlus 0 3 (-1 / τ) 0)
    (thetaPlus 0 3 τ 0 + 2 * thetaPlus 1 3 τ 0 + 2 * thetaPlus 2 3 τ 0 + thetaPlus 3 3 τ 0)
    (thetaPlus_three_S_zero hτ)
  rw [h]; field_simp [heta_ne]

/-- **Lemma 11.2, part 1(i)**:
$h_1(-1/\tau) = \frac{1}{\sqrt{6}} (h_0(\tau) + h_1(\tau) - h_2(\tau) - h_3(\tau))$. -/
theorem lemma_11_2_part1_one {τ : ℂ} (hτ : 0 < τ.im) :
    hM1 1 (-1 / τ) =
      (1 / Real.sqrt 6 : ℂ) * (hM1 0 τ + hM1 1 τ - hM1 2 τ - hM1 3 τ) := by
  have heta_ne : ModularForm.eta τ ≠ 0 := ModularForm.eta_ne_zero hτ
  simp only [hM1_zero, hM1_one, hM1_two, hM1_three]
  have h := div_eta_S_sqrt6 hτ (thetaPlus 1 3 (-1 / τ) 0)
    (thetaPlus 0 3 τ 0 + thetaPlus 1 3 τ 0 - thetaPlus 2 3 τ 0 - thetaPlus 3 3 τ 0)
    (thetaPlus_three_S_one hτ)
  rw [h]; field_simp [heta_ne]

/-- **Lemma 11.2, part 1(ii)**:
$h_2(-1/\tau) = \frac{1}{\sqrt{6}} (h_0(\tau) - h_1(\tau) - h_2(\tau) + h_3(\tau))$. -/
theorem lemma_11_2_part1_two {τ : ℂ} (hτ : 0 < τ.im) :
    hM1 2 (-1 / τ) =
      (1 / Real.sqrt 6 : ℂ) * (hM1 0 τ - hM1 1 τ - hM1 2 τ + hM1 3 τ) := by
  have heta_ne : ModularForm.eta τ ≠ 0 := ModularForm.eta_ne_zero hτ
  simp only [hM1_zero, hM1_one, hM1_two, hM1_three]
  have h := div_eta_S_sqrt6 hτ (thetaPlus 2 3 (-1 / τ) 0)
    (thetaPlus 0 3 τ 0 - thetaPlus 1 3 τ 0 - thetaPlus 2 3 τ 0 + thetaPlus 3 3 τ 0)
    (thetaPlus_three_S_two hτ)
  rw [h]; field_simp [heta_ne]

/-- **Lemma 11.2, part 1(iii)**:
$h_3(-1/\tau) = \frac{1}{\sqrt{6}} (h_0(\tau) - 2 h_1(\tau) + 2 h_2(\tau) - h_3(\tau))$. -/
theorem lemma_11_2_part1_three {τ : ℂ} (hτ : 0 < τ.im) :
    hM1 3 (-1 / τ) =
      (1 / Real.sqrt 6 : ℂ) * (hM1 0 τ - 2 * hM1 1 τ + 2 * hM1 2 τ - hM1 3 τ) := by
  have heta_ne : ModularForm.eta τ ≠ 0 := ModularForm.eta_ne_zero hτ
  simp only [hM1_zero, hM1_one, hM1_two, hM1_three]
  have h := div_eta_S_sqrt6 hτ (thetaPlus 3 3 (-1 / τ) 0)
    (thetaPlus 0 3 τ 0 - 2 * thetaPlus 1 3 τ 0 + 2 * thetaPlus 2 3 τ 0 - thetaPlus 3 3 τ 0)
    (thetaPlus_three_S_three hτ)
  rw [h]; field_simp [heta_ne]

/-- **Lemma 11.2, part 2(0)**:
$h_0(\tau) - q^{-1/24} \to 0$ as $\mathrm{Im}\,\tau \to +\infty$. -/
theorem lemma_11_2_part2_zero :
    Filter.Tendsto (fun τ : ℍ ↦ hM1 0 (τ : ℂ) - cexp (-2 * π * I * (τ : ℂ) / 24))
      UpperHalfPlane.atImInfty (nhds 0) := by
  simpa only [hM1_zero] using tendsto_thetaPlus_zero_three_div_eta_sub_atImInfty

/-- **Lemma 11.2, part 2(i)**:
$q^{-1/24} h_1(\tau) \to 1$ as $\mathrm{Im}\,\tau \to +\infty$. -/
theorem lemma_11_2_part2_one :
    Filter.Tendsto (fun τ : ℍ ↦ cexp (-2 * π * I * (τ : ℂ) / 24) * hM1 1 (τ : ℂ))
      UpperHalfPlane.atImInfty (nhds 1) := by
  simpa only [hM1_one] using cusp_h1

/-- **Lemma 11.2, part 2(ii)**:
$q^{-7/24} h_2(\tau) \to 1$ as $\mathrm{Im}\,\tau \to +\infty$. -/
theorem lemma_11_2_part2_two :
    Filter.Tendsto (fun τ : ℍ ↦ cexp (-2 * π * I * (τ : ℂ) * ((7 / 24 : ℝ) : ℂ)) * hM1 2 (τ : ℂ))
      UpperHalfPlane.atImInfty (nhds 1) := by
  simpa only [hM1_two] using cusp_h2

/-- **Lemma 11.2, part 2(iii)**:
$q^{-17/24} h_3(\tau) \to 2$ as $\mathrm{Im}\,\tau \to +\infty$. -/
theorem lemma_11_2_part2_three :
    Filter.Tendsto (fun τ : ℍ ↦
        cexp (-2 * π * I * (τ : ℂ) * ((17 / 24 : ℝ) : ℂ)) * hM1 3 (τ : ℂ))
      UpperHalfPlane.atImInfty (nhds 2) := by
  simpa only [hM1_three] using cusp_h3

/-! ### Unitary $T$-multipliers and uniqueness $f_i = h_i$ -/

private noncomputable def wakimotoM1Zeta (i : Fin 4) : ℂ :=
  match i with
  | 0 => cexp (-π * I / 12)
  | 1 => cexp (π * I / 12)
  | 2 => cexp (7 * π * I / 12)
  | 3 => cexp (17 * π * I / 12)

private lemma norm_wakimotoM1Zeta (i : Fin 4) : ‖wakimotoM1Zeta i‖ = 1 := by
  fin_cases i <;> simp only [wakimotoM1Zeta, Complex.norm_exp]
  · rw [show -π * I / 12 = (((-(Real.pi / 12) : ℝ) : ℂ) * I) by push_cast; ring,
      Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero]
  · rw [show π * I / 12 = (((Real.pi / 12 : ℝ) : ℂ) * I) by push_cast; ring,
      Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero]
  · rw [show 7 * π * I / 12 = (((7 * Real.pi / 12 : ℝ) : ℂ) * I) by push_cast; ring,
      Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero]
  · rw [show 17 * π * I / 12 = (((17 * Real.pi / 12 : ℝ) : ℂ) * I) by push_cast; ring,
      Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero]

private lemma cexp_div_cexp_sq_eq {a b c : ℂ} (k : ℤ)
    (hk : a - 2 * b = c + (k : ℂ) * (2 * π * I)) :
    cexp a / cexp b ^ 2 = cexp c := by
  have h2 : cexp b ^ 2 = cexp (2 * b) := by
    rw [← Complex.exp_nat_mul]
    push_cast
    rfl
  rw [h2, ← Complex.exp_sub]
  exact cexp_eq_cexp_of_add_int k hk

private lemma fM1_T_transform (i : Fin 4) {τ : ℂ} (hτ : 0 < τ.im) :
    fM1 i (τ + 1) = wakimotoM1Zeta i * fM1 i τ := by
  have heta_ne : ModularForm.eta τ ≠ 0 := ModularForm.eta_ne_zero hτ
  have hexp_ne : cexp (π * I / 12) ≠ 0 := Complex.exp_ne_zero _
  fin_cases i
  · simp only [fM1, wakimotoM1Zeta]
    rw [eta_add_one, prop_10_1_part2 one_pos 1 (j := 1) le_rfl hτ]
    let a : ℂ := π * I / (2 * (1 : ℕ) + 1) * ((1 : ℕ) + (2 * (1 : ℕ) + 1) / 2 : ℂ) ^ 2 -
      π * I / (2 * (1 : ℕ)) * ((1 : ℕ) + (1 : ℕ) : ℂ) ^ 2
    have hcexp := cexp_div_cexp_sq_eq (a := a) (b := π * I / 12) (c := -π * I / 12) 0
      (by dsimp only [a]; push_cast; ring)
    calc
      -2 * (cexp a * g_j 1 1 1 τ) / (cexp (π * I / 12) * ModularForm.eta τ) ^ 2
        = (cexp a / cexp (π * I / 12) ^ 2) * (-2 * g_j 1 1 1 τ / ModularForm.eta τ ^ 2) := by
            rw [mul_pow]; field_simp [heta_ne, hexp_ne]
      _ = cexp (-π * I / 12) * (-2 * g_j 1 1 1 τ / ModularForm.eta τ ^ 2) := by rw [hcexp]
  · simp only [fM1, wakimotoM1Zeta]
    rw [eta_add_one, prop_10_1_part2 one_pos 0 (j := 0) (by omega) hτ]
    let a : ℂ := π * I / (2 * (1 : ℕ) + 1) * ((0 : ℕ) + (2 * (1 : ℕ) + 1) / 2 : ℂ) ^ 2 -
      π * I / (2 * (1 : ℕ)) * ((0 : ℕ) + (1 : ℕ) : ℂ) ^ 2
    have hcexp := cexp_div_cexp_sq_eq (a := a) (b := π * I / 12) (c := π * I / 12) 0
      (by dsimp only [a]; push_cast; ring)
    calc
      -(cexp a * g_j 1 0 0 τ) / (cexp (π * I / 12) * ModularForm.eta τ) ^ 2
        = (cexp a / cexp (π * I / 12) ^ 2) * (-(g_j 1 0 0 τ) / ModularForm.eta τ ^ 2) := by
            rw [mul_pow]; field_simp [heta_ne, hexp_ne]
      _ = cexp (π * I / 12) * (-(g_j 1 0 0 τ) / ModularForm.eta τ ^ 2) := by rw [hcexp]
  · simp only [fM1, wakimotoM1Zeta]
    rw [eta_add_one, prop_10_1_part2 one_pos 0 (j := 1) le_rfl hτ]
    let a : ℂ := π * I / (2 * (1 : ℕ) + 1) * ((0 : ℕ) + (2 * (1 : ℕ) + 1) / 2 : ℂ) ^ 2 -
      π * I / (2 * (1 : ℕ)) * ((1 : ℕ) + (1 : ℕ) : ℂ) ^ 2
    have hcexp := cexp_div_cexp_sq_eq (a := a) (b := π * I / 12) (c := 7 * π * I / 12) (-1)
      (by dsimp only [a]; push_cast; ring)
    calc
      cexp a * g_j 1 0 1 τ / (cexp (π * I / 12) * ModularForm.eta τ) ^ 2
        = (cexp a / cexp (π * I / 12) ^ 2) * (g_j 1 0 1 τ / ModularForm.eta τ ^ 2) := by
            rw [mul_pow]; field_simp [heta_ne, hexp_ne]
      _ = cexp (7 * π * I / 12) * (g_j 1 0 1 τ / ModularForm.eta τ ^ 2) := by rw [hcexp]
  · simp only [fM1, wakimotoM1Zeta]
    rw [eta_add_one, prop_10_1_part2 one_pos 1 (j := 0) (by omega) hτ]
    let a : ℂ := π * I / (2 * (1 : ℕ) + 1) * ((1 : ℕ) + (2 * (1 : ℕ) + 1) / 2 : ℂ) ^ 2 -
      π * I / (2 * (1 : ℕ)) * ((0 : ℕ) + (1 : ℕ) : ℂ) ^ 2
    have hcexp := cexp_div_cexp_sq_eq (a := a) (b := π * I / 12) (c := 17 * π * I / 12) 0
      (by dsimp only [a]; push_cast; ring)
    calc
      2 * (cexp a * g_j 1 1 0 τ) / (cexp (π * I / 12) * ModularForm.eta τ) ^ 2
        = (cexp a / cexp (π * I / 12) ^ 2) * (2 * g_j 1 1 0 τ / ModularForm.eta τ ^ 2) := by
            rw [mul_pow]; field_simp [heta_ne, hexp_ne]
      _ = cexp (17 * π * I / 12) * (2 * g_j 1 1 0 τ / ModularForm.eta τ ^ 2) := by rw [hcexp]

private lemma hM1_T_transform (i : Fin 4) {τ : ℂ} (hτ : 0 < τ.im) :
    hM1 i (τ + 1) = wakimotoM1Zeta i * hM1 i τ := by
  have heta_ne : ModularForm.eta τ ≠ 0 := ModularForm.eta_ne_zero hτ
  have hexp_ne : cexp (π * I / 12) ≠ 0 := Complex.exp_ne_zero _
  fin_cases i
  · have hth := thetaPlus_three_T 0 τ 0
    norm_num at hth
    simp only [hM1, wakimotoM1Zeta, Nat.cast_zero]
    rw [eta_add_one, hth]
    have hcexp : (1 : ℂ) / cexp (π * I / 12) = cexp (-π * I / 12) := by
      rw [one_div, ← Complex.exp_neg]; congr 1; ring
    calc
      thetaPlus 0 3 τ 0 / (cexp (π * I / 12) * ModularForm.eta τ)
        = (1 / cexp (π * I / 12)) * (thetaPlus 0 3 τ 0 / ModularForm.eta τ) := by
            field_simp [heta_ne, hexp_ne]
      _ = cexp (-π * I / 12) * (thetaPlus 0 3 τ 0 / ModularForm.eta τ) := by rw [hcexp]
  · have hth := thetaPlus_three_T 1 τ 0
    norm_num at hth
    simp only [hM1, wakimotoM1Zeta, Nat.cast_one]
    rw [eta_add_one, hth]
    have hcexp : cexp (π * I / 6) / cexp (π * I / 12) = cexp (π * I / 12) := by
      rw [← Complex.exp_sub]; congr 1; ring
    calc
      cexp (π * I / 6) * thetaPlus 1 3 τ 0 / (cexp (π * I / 12) * ModularForm.eta τ)
        = (cexp (π * I / 6) / cexp (π * I / 12)) * (thetaPlus 1 3 τ 0 / ModularForm.eta τ) := by
            field_simp [heta_ne, hexp_ne]
      _ = cexp (π * I / 12) * (thetaPlus 1 3 τ 0 / ModularForm.eta τ) := by rw [hcexp]
  · have hth := thetaPlus_three_T 2 τ 0
    norm_num at hth
    simp only [hM1, wakimotoM1Zeta]
    change thetaPlus 2 3 (τ + 1) 0 / ModularForm.eta (τ + 1) =
      cexp (7 * π * I / 12) * (thetaPlus 2 3 τ 0 / ModularForm.eta τ)
    rw [eta_add_one, hth]
    have hcexp : cexp (π * I * 4 / 6) / cexp (π * I / 12) = cexp (7 * π * I / 12) := by
      rw [← Complex.exp_sub]; congr 1; ring
    calc
      cexp (π * I * 4 / 6) * thetaPlus 2 3 τ 0 / (cexp (π * I / 12) * ModularForm.eta τ)
        = (cexp (π * I * 4 / 6) / cexp (π * I / 12)) * (thetaPlus 2 3 τ 0 / ModularForm.eta τ) := by
            field_simp [heta_ne, hexp_ne]
      _ = cexp (7 * π * I / 12) * (thetaPlus 2 3 τ 0 / ModularForm.eta τ) := by rw [hcexp]
  · have hth := thetaPlus_three_T 3 τ 0
    norm_num at hth
    simp only [hM1, wakimotoM1Zeta]
    change thetaPlus 3 3 (τ + 1) 0 / ModularForm.eta (τ + 1) =
      cexp (17 * π * I / 12) * (thetaPlus 3 3 τ 0 / ModularForm.eta τ)
    rw [eta_add_one, hth]
    have hcexp : cexp (π * I * 9 / 6) / cexp (π * I / 12) = cexp (17 * π * I / 12) := by
      rw [← Complex.exp_sub]; congr 1; ring
    calc
      cexp (π * I * 9 / 6) * thetaPlus 3 3 τ 0 / (cexp (π * I / 12) * ModularForm.eta τ)
        = (cexp (π * I * 9 / 6) / cexp (π * I / 12)) * (thetaPlus 3 3 τ 0 / ModularForm.eta τ) := by
            field_simp [heta_ne, hexp_ne]
      _ = cexp (17 * π * I / 12) * (thetaPlus 3 3 τ 0 / ModularForm.eta τ) := by rw [hcexp]

private lemma tendsto_cexp_two_pi_I_mul_pos {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun τ : ℍ ↦ cexp (2 * π * I * (τ : ℂ) * (c : ℂ)))
      UpperHalfPlane.atImInfty (nhds 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero, norm_cexp_two_pi_I_mul_real_11, UpperHalfPlane.coe_im]
  have him : Filter.Tendsto (fun τ : ℍ ↦ τ.im) UpperHalfPlane.atImInfty Filter.atTop :=
    Filter.tendsto_comap
  have harg : Filter.Tendsto (fun τ : ℍ ↦ -2 * π * c * τ.im)
      UpperHalfPlane.atImInfty Filter.atBot :=
    him.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos])
  refine (Real.tendsto_exp_atBot.comp harg).congr fun τ ↦ ?_
  dsimp only [Function.comp_def]
  congr 1; ring

private lemma fM1_sub_hM1_tendsto_zero (i : Fin 4) :
    Filter.Tendsto (fun τ : ℍ ↦ fM1 i (τ : ℂ) - hM1 i (τ : ℂ))
      UpperHalfPlane.atImInfty (nhds 0) := by
  fin_cases i
  · change Filter.Tendsto (fun τ : ℍ ↦ fM1 0 (τ : ℂ) - hM1 0 (τ : ℂ))
      UpperHalfPlane.atImInfty (nhds 0)
    simpa only [sub_zero] using (lemma_11_1_part2_zero.sub lemma_11_2_part2_zero).congr fun τ ↦ by
      ring
  · change Filter.Tendsto (fun τ : ℍ ↦ fM1 1 (τ : ℂ) - hM1 1 (τ : ℂ))
      UpperHalfPlane.atImInfty (nhds 0)
    have hq := tendsto_cexp_two_pi_I_mul_pos (c := 1 / 24) (by norm_num)
    have hf1 : Filter.Tendsto (fun τ : ℍ ↦ fM1 1 (τ : ℂ)) UpperHalfPlane.atImInfty (nhds 0) := by
      simpa only [zero_mul] using (hq.mul lemma_11_1_part2_one).congr fun τ ↦ by
        rw [← mul_assoc, ← Complex.exp_add]
        have h0 : 2 * π * I * (τ : ℂ) * ((1 / 24 : ℝ) : ℂ) + -2 * π * I * (τ : ℂ) / 24 = 0 := by
          push_cast; ring
        rw [h0, Complex.exp_zero, one_mul]
    have hh1 : Filter.Tendsto (fun τ : ℍ ↦ hM1 1 (τ : ℂ)) UpperHalfPlane.atImInfty (nhds 0) := by
      simpa only [zero_mul] using (hq.mul lemma_11_2_part2_one).congr fun τ ↦ by
        rw [← mul_assoc, ← Complex.exp_add]
        have h0 : 2 * π * I * (τ : ℂ) * ((1 / 24 : ℝ) : ℂ) + -2 * π * I * (τ : ℂ) / 24 = 0 := by
          push_cast; ring
        rw [h0, Complex.exp_zero, one_mul]
    simpa only [sub_zero] using hf1.sub hh1
  · change Filter.Tendsto (fun τ : ℍ ↦ fM1 2 (τ : ℂ) - hM1 2 (τ : ℂ))
      UpperHalfPlane.atImInfty (nhds 0)
    have hq := tendsto_cexp_two_pi_I_mul_pos (c := 7 / 24) (by norm_num)
    have hf2 : Filter.Tendsto (fun τ : ℍ ↦ fM1 2 (τ : ℂ)) UpperHalfPlane.atImInfty (nhds 0) := by
      simpa only [zero_mul] using (hq.mul lemma_11_1_part2_two).congr fun τ ↦ by
        rw [← mul_assoc, ← Complex.exp_add]
        have h0 : 2 * π * I * (τ : ℂ) * ((7 / 24 : ℝ) : ℂ) +
            -2 * π * I * (τ : ℂ) * ((7 / 24 : ℝ) : ℂ) = 0 := by
          push_cast; ring
        rw [h0, Complex.exp_zero, one_mul]
    have hh2 : Filter.Tendsto (fun τ : ℍ ↦ hM1 2 (τ : ℂ)) UpperHalfPlane.atImInfty (nhds 0) := by
      simpa only [zero_mul] using (hq.mul lemma_11_2_part2_two).congr fun τ ↦ by
        rw [← mul_assoc, ← Complex.exp_add]
        have h0 : 2 * π * I * (τ : ℂ) * ((7 / 24 : ℝ) : ℂ) +
            -2 * π * I * (τ : ℂ) * ((7 / 24 : ℝ) : ℂ) = 0 := by
          push_cast; ring
        rw [h0, Complex.exp_zero, one_mul]
    simpa only [sub_zero] using hf2.sub hh2
  · change Filter.Tendsto (fun τ : ℍ ↦ fM1 3 (τ : ℂ) - hM1 3 (τ : ℂ))
      UpperHalfPlane.atImInfty (nhds 0)
    have hq := tendsto_cexp_two_pi_I_mul_pos (c := 17 / 24) (by norm_num)
    have hf3 : Filter.Tendsto (fun τ : ℍ ↦ fM1 3 (τ : ℂ)) UpperHalfPlane.atImInfty (nhds 0) := by
      simpa only [zero_mul] using (hq.mul lemma_11_1_part2_three).congr fun τ ↦ by
        rw [← mul_assoc, ← Complex.exp_add]
        have h0 : 2 * π * I * (τ : ℂ) * ((17 / 24 : ℝ) : ℂ) +
            -2 * π * I * (τ : ℂ) * ((17 / 24 : ℝ) : ℂ) = 0 := by
          push_cast; ring
        rw [h0, Complex.exp_zero, one_mul]
    have hh3 : Filter.Tendsto (fun τ : ℍ ↦ hM1 3 (τ : ℂ)) UpperHalfPlane.atImInfty (nhds 0) := by
      simpa only [zero_mul] using (hq.mul lemma_11_2_part2_three).congr fun τ ↦ by
        rw [← mul_assoc, ← Complex.exp_add]
        have h0 : 2 * π * I * (τ : ℂ) * ((17 / 24 : ℝ) : ℂ) +
            -2 * π * I * (τ : ℂ) * ((17 / 24 : ℝ) : ℂ) = 0 := by
          push_cast; ring
        rw [h0, Complex.exp_zero, one_mul]
    simpa only [sub_zero] using hf3.sub hh3

/-- **Modular uniqueness ($f_i = h_i$)** in Section 11: for every $i \in \{0, 1, 2, 3\}$ and
$\mathrm{Im}\,\tau > 0$, $f_i(\tau) = h_i(\tau)$. -/
theorem fM1_eq_hM1 (i : Fin 4) {τ : ℂ} (hτ : 0 < τ.im) : fM1 i τ = hM1 i τ := by
  have heq := eq_of_wakimotoM1_pair
    (fun i (z : ℍ) ↦ fM1 i (z : ℂ)) (fun i (z : ℍ) ↦ hM1 i (z : ℂ)) wakimotoM1Zeta
    mdiff_fM1 mdiff_hM1 norm_wakimotoM1Zeta
    (fun i z ↦ by
      have hT : ((ModularGroup.T • z : ℍ) : ℂ) = (z : ℂ) + 1 := by
        rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]; simp [add_comm]
      rw [hT, fM1_T_transform i z.im_pos])
    (fun i z ↦ by
      have hT : ((ModularGroup.T • z : ℍ) : ℂ) = (z : ℂ) + 1 := by
        rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]; simp [add_comm]
      rw [hT, hM1_T_transform i z.im_pos])
    (fun i z ↦ by
      have hS : ((ModularGroup.S • z : ℍ) : ℂ) = -1 / (z : ℂ) := by
        rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, neg_div, one_div, inv_neg]
      rw [hS]
      fin_cases i
      · change fM1 0 (-1 / (z : ℂ)) = ∑ j, wakimotoM1MatrixS 0 j * fM1 j (z : ℂ)
        rw [sum_wakimotoM1MatrixS_zero]; exact lemma_11_1_part1_zero z.im_pos
      · change fM1 1 (-1 / (z : ℂ)) = ∑ j, wakimotoM1MatrixS 1 j * fM1 j (z : ℂ)
        rw [sum_wakimotoM1MatrixS_one]; exact lemma_11_1_part1_one z.im_pos
      · change fM1 2 (-1 / (z : ℂ)) = ∑ j, wakimotoM1MatrixS 2 j * fM1 j (z : ℂ)
        rw [sum_wakimotoM1MatrixS_two]; exact lemma_11_1_part1_two z.im_pos
      · change fM1 3 (-1 / (z : ℂ)) = ∑ j, wakimotoM1MatrixS 3 j * fM1 j (z : ℂ)
        rw [sum_wakimotoM1MatrixS_three]; exact lemma_11_1_part1_three z.im_pos)
    (fun i z ↦ by
      have hS : ((ModularGroup.S • z : ℍ) : ℂ) = -1 / (z : ℂ) := by
        rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, neg_div, one_div, inv_neg]
      rw [hS]
      fin_cases i
      · change hM1 0 (-1 / (z : ℂ)) = ∑ j, wakimotoM1MatrixS 0 j * hM1 j (z : ℂ)
        rw [sum_wakimotoM1MatrixS_zero]; exact lemma_11_2_part1_zero z.im_pos
      · change hM1 1 (-1 / (z : ℂ)) = ∑ j, wakimotoM1MatrixS 1 j * hM1 j (z : ℂ)
        rw [sum_wakimotoM1MatrixS_one]; exact lemma_11_2_part1_one z.im_pos
      · change hM1 2 (-1 / (z : ℂ)) = ∑ j, wakimotoM1MatrixS 2 j * hM1 j (z : ℂ)
        rw [sum_wakimotoM1MatrixS_two]; exact lemma_11_2_part1_two z.im_pos
      · change hM1 3 (-1 / (z : ℂ)) = ∑ j, wakimotoM1MatrixS 3 j * hM1 j (z : ℂ)
        rw [sum_wakimotoM1MatrixS_three]; exact lemma_11_2_part1_three z.im_pos)
    fM1_sub_hM1_tendsto_zero i ⟨τ, hτ⟩
  exact heq

/-! ### Proposition 11.1 -/

/-- **Proposition 11.1(i)**: for $\mathrm{Im}\,\tau > 0$,
$$\Big[\sum_{\substack{j,r \in \mathbb{Z} \\ 0 \le r \le j}} -
\sum_{\substack{j,r \in \mathbb{Z} \\ j < r < 0}}\Big]
(-1)^j q^{\frac32(j+\frac12)^2 - (r+\frac12)^2} = \eta(\tau) \theta_{1,3}(\tau, 0).$$ -/
theorem prop_11_1_i {τ : ℂ} (hτ : 0 < τ.im) :
    (∑' j : ℤ,
        ((∑ r ∈ Finset.Icc (0 : ℤ) j, (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
            ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 2) ^ 2 - ((r : ℂ) + 1 / 2) ^ 2))) -
          ∑ r ∈ Finset.Ioo j (0 : ℤ), (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
            ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 2) ^ 2 - ((r : ℂ) + 1 / 2) ^ 2)))) =
      ModularForm.eta τ * thetaPlus 1 3 τ 0 := by
  have heq := fM1_eq_hM1 1 hτ
  simp only [fM1_one, hM1_one] at heq
  have heta_ne : ModularForm.eta τ ≠ 0 := ModularForm.eta_ne_zero hτ
  have hg : -(g_j 1 0 0 τ) = ModularForm.eta τ * thetaPlus 1 3 τ 0 := by
    calc
      -(g_j 1 0 0 τ) = (-(g_j 1 0 0 τ) / ModularForm.eta τ ^ 2) * ModularForm.eta τ ^ 2 := by
          field_simp [heta_ne]
      _ = (thetaPlus 1 3 τ 0 / ModularForm.eta τ) * ModularForm.eta τ ^ 2 := by rw [heq]
      _ = ModularForm.eta τ * thetaPlus 1 3 τ 0 := by field_simp [heta_ne]
  rw [note_11_1_part1 τ, neg_neg] at hg
  exact hg

/-- **Proposition 11.1(ii)**: for $\mathrm{Im}\,\tau > 0$,
$$\Big[\sum_{\substack{j,r \in \mathbb{Z} \\ 0 \le r \le j}} -
\sum_{\substack{j,r \in \mathbb{Z} \\ j < r < 0}}\Big]
(-1)^j q^{\frac32(j+\frac12)^2 - r^2} = \eta(\tau) \theta_{2,3}(\tau, 0).$$ -/
theorem prop_11_1_ii {τ : ℂ} (hτ : 0 < τ.im) :
    (∑' j : ℤ,
        ((∑ r ∈ Finset.Icc (0 : ℤ) j, (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
            ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 2) ^ 2 - (r : ℂ) ^ 2))) -
          ∑ r ∈ Finset.Ioo j (0 : ℤ), (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
            ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 2) ^ 2 - (r : ℂ) ^ 2)))) =
      ModularForm.eta τ * thetaPlus 2 3 τ 0 := by
  have heq := fM1_eq_hM1 2 hτ
  simp only [fM1_two, hM1_two] at heq
  have heta_ne : ModularForm.eta τ ≠ 0 := ModularForm.eta_ne_zero hτ
  have hg : g_j 1 0 1 τ = ModularForm.eta τ * thetaPlus 2 3 τ 0 := by
    calc
      g_j 1 0 1 τ = (g_j 1 0 1 τ / ModularForm.eta τ ^ 2) * ModularForm.eta τ ^ 2 := by
          field_simp [heta_ne]
      _ = (thetaPlus 2 3 τ 0 / ModularForm.eta τ) * ModularForm.eta τ ^ 2 := by rw [heq]
      _ = ModularForm.eta τ * thetaPlus 2 3 τ 0 := by field_simp [heta_ne]
  rw [note_11_1_part2 τ] at hg
  exact hg

/-- **Proposition 11.1(iii)**: for $\mathrm{Im}\,\tau > 0$,
$$\Big[\sum_{\substack{j,r \in \mathbb{Z} \\ 0 \le r < j}} -
\sum_{\substack{j,r \in \mathbb{Z} \\ j \le r < 0}}\Big]
(-1)^j q^{\frac32(j+\frac16)^2 - (r+\frac12)^2} =
\frac12 \eta(\tau) \theta_{3,3}(\tau, 0).$$ -/
theorem prop_11_1_iii {τ : ℂ} (hτ : 0 < τ.im) :
    (∑' j : ℤ,
        ((∑ r ∈ Finset.Ico (0 : ℤ) j, (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
            ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 6) ^ 2 - ((r : ℂ) + 1 / 2) ^ 2))) -
          ∑ r ∈ Finset.Ico j (0 : ℤ), (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
            ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 6) ^ 2 - ((r : ℂ) + 1 / 2) ^ 2)))) =
      (1 / 2 : ℂ) * ModularForm.eta τ * thetaPlus 3 3 τ 0 := by
  have heq := fM1_eq_hM1 3 hτ
  simp only [fM1_three, hM1_three] at heq
  have heta_ne : ModularForm.eta τ ≠ 0 := ModularForm.eta_ne_zero hτ
  have hg : g_j 1 1 0 τ = (1 / 2 : ℂ) * ModularForm.eta τ * thetaPlus 3 3 τ 0 := by
    calc
      g_j 1 1 0 τ = ((2 * g_j 1 1 0 τ / ModularForm.eta τ ^ 2) * ModularForm.eta τ ^ 2) / 2 := by
          field_simp [heta_ne]
      _ = ((thetaPlus 3 3 τ 0 / ModularForm.eta τ) * ModularForm.eta τ ^ 2) / 2 := by rw [heq]
      _ = (1 / 2 : ℂ) * ModularForm.eta τ * thetaPlus 3 3 τ 0 := by field_simp [heta_ne]
  rw [note_11_1_part3_p1 hτ] at hg
  exact hg

/-- **Proposition 11.1(iv)**: for $\mathrm{Im}\,\tau > 0$,
$$\Big[\sum_{\substack{j,r \in \mathbb{Z} \\ 0 \le r < j}} -
\sum_{\substack{j,r \in \mathbb{Z} \\ j \le r < 0}}\Big]
(-1)^j q^{\frac32(j+\frac16)^2 - r^2} =
\frac12 \Big\{ \eta(\tau) \theta_{0,3}(\tau, 0) +
\theta_{\frac12, \frac32}^{(-)}(\tau, 0) \Big\}.$$ -/
theorem prop_11_1_iv {τ : ℂ} (hτ : 0 < τ.im) :
    (∑' j : ℤ,
        ((∑ r ∈ Finset.Ico (0 : ℤ) j, (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
            ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 6) ^ 2 - (r : ℂ) ^ 2))) -
          ∑ r ∈ Finset.Ico j (0 : ℤ), (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
            ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 6) ^ 2 - (r : ℂ) ^ 2)))) =
      (1 / 2 : ℂ) * (ModularForm.eta τ * thetaPlus 0 3 τ 0 + thetaMinus (1 / 2) (3 / 2) τ 0) := by
  have heq := fM1_eq_hM1 0 hτ
  simp only [fM1_zero, hM1_zero] at heq
  have heta_ne : ModularForm.eta τ ≠ 0 := ModularForm.eta_ne_zero hτ
  have hg : g_j 1 1 1 τ = -(1 / 2 : ℂ) * ModularForm.eta τ * thetaPlus 0 3 τ 0 := by
    calc
      g_j 1 1 1 τ =
          ((-2 * g_j 1 1 1 τ / ModularForm.eta τ ^ 2) * ModularForm.eta τ ^ 2) / (-2) := by
          field_simp [heta_ne]
      _ = ((thetaPlus 0 3 τ 0 / ModularForm.eta τ) * ModularForm.eta τ ^ 2) / (-2) := by rw [heq]
      _ = -(1 / 2 : ℂ) * ModularForm.eta τ * thetaPlus 0 3 τ 0 := by field_simp [heta_ne]
  rw [note_11_1_part4_p1 hτ] at hg
  linear_combination -hg

end Papers.arxiv_2210_02280
