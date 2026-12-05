module

/- Source paper provenance: adapted from Ionel-Dumitrel Ghiba, Mircea Birsan, and Patrizio Neff,
"A linear isotropic Cosserat shell model including terms up to O(h^5). Existence and uniqueness",
arXiv:2208.04574 (https://arxiv.org/abs/2208.04574), dedicated to the public domain under
CC0 1.0 (http://creativecommons.org/publicdomain/zero/1.0/). -/

public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import PaperLib.Analysis.Matrix.ContinuumStrain

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cosserat Shell Elastic Moduli, Quadratic Energies, Eigenvalue Bounds, and Pointwise Coercivity

Pointwise constitutive and algebraic coercivity theory for the $O(h^5)$ and truncated $O(h^3)$
isotropic Cosserat shell models on `Matrix (Fin 3) (Fin 3) ℝ` equipped with
`Matrix.Norms.Frobenius`, `Matrix.infinitesimalStrain`, `Matrix.infinitesimalRotation`, and
`Elasticity.deviatoric`:

1. **Elastic constants and footnote 1 equivalence**: `youngModulus`, `poissonRatio`,
   `bulkModulus`, and `lame_pos_iff_poisson_young` establishing the exact equivalence between
   `0 < μ ∧ 0 < 2 * lam + μ` and `-(1 / 2) < ν ∧ ν < 1 / 2 ∧ 0 < E`.
2. **Quadratic energy densities and bilinear forms**: `shellInftyEnergy`, `shellEnergyBilin`,
   `shellEnergy`, `mpEnergyBilin`, `mpEnergy`, `curvEnergyBilin`, and `curvEnergy`, together with
   bilinearity, symmetry, orthogonal deviatoric-trace identities (`shellEnergy_eq_devSym`,
   `mpEnergy_eq_shellEnergy_add`, `shellEnergy_eq_infty_add_skew`), and Cauchy–Schwarz
   (`shellEnergyBilin_sq_le`).
3. **Exact eigenvalue bounds**: `shellInftyMinEig`, `shellInftyMaxEig`, `curvMinEig`, `curvMaxEig`,
   two-sided spectral bounds `shellInftyEnergy_bounds`, `shellEnergy_bounds`, and
   `curvEnergy_bounds`, and exact sharpness witnesses.
4. **$O(h^5)$ and $O(h^3)$ shell energy densities and coercivity**: `shellMembEnergy`,
   `shellMembBendEnergy`, `shellBendCurvEnergy`, `shellEnergyH5`, `shellEnergyBilinH5`,
   `shellEnergyH3`, `shellEnergyBilinH3`, `propcoerh5_coercive_h5`, `coerh3r_coercive_h3_i`,
   `coerh3r_coercive_h3_ii`, and `coerh3r_coercive_h3`, plus non-vacuity witnesses on a non-flat
   spherical shell configuration.

## Source correspondence

- `linear-models.tex`, Sections 2.3–2.4 and 3.3 (lines 293–317,
  344–347, 373–444, 815–831, 945–979):
  - Footnote 1 (`lines 373–375`): `youngModulus`, `poissonRatio`, `bulkModulus`,
    `lame_pos_iff_poisson_young`.
  - `\label{quadraticforms}` and `\label{e78}` (`lines 309–317, 380–383`): `shellInftyEnergy`,
    `shellEnergyBilin`, `shellEnergy`, `mpEnergyBilin`, `mpEnergy`, `curvEnergyBilin`,
    `curvEnergy`, `shellEnergy_eq_devSym`, `mpEnergy_eq_shellEnergy_add`,
    `shellEnergy_eq_infty_add_skew`.
  - `\label{pozitivdef}` (`lines 385–391`): `shellInftyMinEig`, `shellInftyMaxEig`, `curvMinEig`,
    `curvMaxEig`, `shellInftyEnergy_bounds`, `shellEnergy_bounds`, `curvEnergy_bounds`,
    `shellEnergyBilin_sq_le`.
  - `\label{e90}` and `\label{propcoerh5}` (`lines 294–307, 394–410, 815–831`):
    `shellMembEnergy`, `shellMembBendEnergy`, `shellBendCurvEnergy`, `shellEnergyH5`,
    `shellEnergyBilinH5`, `propcoerh5_coercive_h5`.
  - `\label{h3energy}` and `\label{coerh3r}` (`lines 413–444, 946–979`): `shellEnergyH3`,
    `shellEnergyBilinH3`, `coerh3r_coercive_h3_i`, `coerh3r_coercive_h3_ii`, `coerh3r_coercive_h3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_04574

open Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### Private Algebraic and Inner-Product Helpers -/

private lemma infinitesimalStrain_smul {n : Type*} (c : ℝ) (H : Matrix n n ℝ) :
    Matrix.infinitesimalStrain (c • H) = c • Matrix.infinitesimalStrain H := by
  ext i j; simp only [Matrix.infinitesimalStrain_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma infinitesimalRotation_smul {n : Type*} (c : ℝ) (H : Matrix n n ℝ) :
    Matrix.infinitesimalRotation (c • H) = c • Matrix.infinitesimalRotation H := by
  ext i j; simp only [Matrix.infinitesimalRotation_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma shell_trace_coeff {μ lam t : ℝ} (hden : lam + 2 * μ ≠ 0) :
    μ * (1 / 3 : ℝ) * t + (lam * μ / (lam + 2 * μ)) * t =
      (2 * μ * (2 * lam + μ) / (3 * (lam + 2 * μ))) * t := by
  have h3 : 3 * (lam + 2 * μ) ≠ 0 := mul_ne_zero (by norm_num) hden
  apply mul_left_cancel₀ h3
  calc 3 * (lam + 2 * μ) * (μ * (1 / 3) * t + lam * μ / (lam + 2 * μ) * t)
      = (lam + 2 * μ) * μ * t + 3 * ((lam + 2 * μ) * (lam * μ / (lam + 2 * μ))) * t := by ring
    _ = 2 * μ * (2 * lam + μ) * t := by rw [mul_div_cancel₀ _ hden]; ring
    _ = 3 * (lam + 2 * μ) * (2 * μ * (2 * lam + μ) / (3 * (lam + 2 * μ)) * t) := by
        rw [← mul_assoc, mul_div_cancel₀ _ h3]

private lemma shell_trace_coeff_split {μ lam t : ℝ} (hden : lam + 2 * μ ≠ 0) :
    μ * ((1 / 3 : ℝ) * t) + (lam * μ / (lam + 2 * μ)) * t =
      (2 * μ * (2 * lam + μ) / (lam + 2 * μ)) * ((1 / 3 : ℝ) * t) := by
  apply mul_left_cancel₀ hden
  calc (lam + 2 * μ) * (μ * ((1 / 3 : ℝ) * t) + lam * μ / (lam + 2 * μ) * t)
      = (lam + 2 * μ) * μ * ((1 / 3 : ℝ) * t) +
          ((lam + 2 * μ) * (lam * μ / (lam + 2 * μ))) * t := by ring
    _ = (2 * μ * (2 * lam + μ)) * ((1 / 3 : ℝ) * t) := by rw [mul_div_cancel₀ _ hden]; ring
    _ = (lam + 2 * μ) * ((2 * μ * (2 * lam + μ) / (lam + 2 * μ)) * ((1 / 3 : ℝ) * t)) := by
        rw [← mul_assoc (lam + 2 * μ), mul_div_cancel₀ _ hden]

private lemma mp_trace_coeff {μ lam t : ℝ} (hden : lam + 2 * μ ≠ 0) :
    (lam / 2) * t = (lam * μ / (lam + 2 * μ)) * t + (lam ^ 2 / (2 * (lam + 2 * μ))) * t := by
  have h2 : 2 * (lam + 2 * μ) ≠ 0 := mul_ne_zero (by norm_num) hden
  apply mul_left_cancel₀ h2
  calc 2 * (lam + 2 * μ) * (lam / 2 * t) = 2 * (lam * μ) * t + lam ^ 2 * t := by ring
    _ = 2 * ((lam + 2 * μ) * (lam * μ / (lam + 2 * μ))) * t +
          (2 * (lam + 2 * μ) * (lam ^ 2 / (2 * (lam + 2 * μ)))) * t := by
        rw [mul_div_cancel₀ _ hden, mul_div_cancel₀ _ h2]
    _ = 2 * (lam + 2 * μ) * (lam * μ / (lam + 2 * μ) * t + lam ^ 2 / (2 * (lam + 2 * μ)) * t) := by
        ring

private lemma frobenius_inner_infinitesimalStrain_eq_trace_add_deviatoric
    (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    ⟪Matrix.infinitesimalStrain X, Matrix.infinitesimalStrain Y⟫_ℝ =
      (1 / 3 : ℝ) * (X.trace * Y.trace) +
        ⟪Elasticity.deviatoric (Matrix.infinitesimalStrain X),
          Elasticity.deviatoric (Matrix.infinitesimalStrain Y)⟫_ℝ := by
  have hS : Matrix.infinitesimalStrain X =
      ((1 / 3 : ℝ) * X.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        Elasticity.deviatoric (Matrix.infinitesimalStrain X) := by
    rw [Elasticity.deviatoric_def, Matrix.trace_infinitesimalStrain]
    norm_num [Fintype.card_fin]; rw [smul_smul, add_sub_cancel]
  have h1 : ⟪(1 : Matrix (Fin 3) (Fin 3) ℝ), Matrix.infinitesimalStrain Y⟫_ℝ = Y.trace := by
    rw [frobenius_real_inner_eq_sum_mul, ← Matrix.trace_infinitesimalStrain Y, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  conv_lhs => rw [hS]
  rw [inner_add_left, frobenius_inner_smul_left, RCLike.conj_to_real, h1,
    Elasticity.frobenius_inner_deviatoric_left]; ring

private lemma quad_cs_of_discrim {a b c : ℝ} (ha : 0 ≤ a)
    (hquad : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * b * t + c) : b ^ 2 ≤ a * c := by
  by_cases ha0 : a = 0
  · subst ha0
    have hb0 : b = 0 := by
      by_contra hb
      have h := hquad (-(c + 1) / (2 * b))
      have heq : 0 * (-(c + 1) / (2 * b)) ^ 2 + 2 * b * (-(c + 1) / (2 * b)) + c = -1 := by
        have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hb; field_simp [h2b]; ring
      linarith
    simp [hb0]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h := hquad (-b / a)
    have heq : a * (-b / a) ^ 2 + 2 * b * (-b / a) + c = (a * c - b ^ 2) / a := by
      field_simp [ha_pos.ne']; ring
    rw [heq] at h; have hm := mul_nonneg h ha_pos.le
    rw [div_mul_cancel₀ _ ha_pos.ne'] at hm; linarith

private lemma quad_two_lower_bound {p q r A B : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hdet : 0 < p * q - r ^ 2) :
    ((p * q - r ^ 2) / (p + q)) * (A ^ 2 + B ^ 2) ≤ p * A ^ 2 - 2 * r * A * B + q * B ^ 2 := by
  set δ := (p * q - r ^ 2) / (p + q)
  have hpq : 0 < p + q := add_pos hp hq
  have hpδ : 0 < p - δ := by
    have heq : p - δ = (p ^ 2 + r ^ 2) / (p + q) := by
      dsimp only [δ]; field_simp [hpq.ne']; ring
    rw [heq]; exact div_pos (by positivity) hpq
  have hprod : (p - δ) * (q - δ) - r ^ 2 = δ ^ 2 := by
    dsimp only [δ]; field_simp [hpq.ne']; ring
  have hsq : 0 ≤ (p - δ) * (p * A ^ 2 - 2 * r * A * B + q * B ^ 2 - δ * (A ^ 2 + B ^ 2)) := by
    have heq : (p - δ) * (p * A ^ 2 - 2 * r * A * B + q * B ^ 2 - δ * (A ^ 2 + B ^ 2)) =
        ((p - δ) * A - r * B) ^ 2 + ((p - δ) * (q - δ) - r ^ 2) * B ^ 2 := by ring
    rw [heq, hprod]; positivity
  linarith [nonneg_of_mul_nonneg_right hsq hpδ]

private lemma min_weighted_two {a b x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min a b * (x + y) ≤ a * x + b * y ∧ a * x + b * y ≤ max a b * (x + y) :=
  ⟨by linarith [mul_le_mul_of_nonneg_right (min_le_left a b) hx,
      mul_le_mul_of_nonneg_right (min_le_right a b) hy],
   by linarith [mul_le_mul_of_nonneg_right (le_max_left a b) hx,
      mul_le_mul_of_nonneg_right (le_max_right a b) hy]⟩

private lemma min_weighted_three {a b c x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    min a (min b c) * (x + y + z) ≤ a * x + b * y + c * z ∧
      a * x + b * y + c * z ≤ max a (max b c) * (x + y + z) := by
  have hm := min_weighted_two (a := b) (b := c) hy hz
  have h1 := mul_le_mul_of_nonneg_right (min_le_left a (min b c)) hx
  have h2 := mul_le_mul_of_nonneg_right (min_le_right a (min b c)) (add_nonneg hy hz)
  have h3 := mul_le_mul_of_nonneg_right (le_max_left a (max b c)) hx
  have h4 := mul_le_mul_of_nonneg_right (le_max_right a (max b c)) (add_nonneg hy hz)
  exact ⟨by linarith only [hm.1, h1, h2], by linarith only [hm.2, h3, h4]⟩

private lemma lam_add_mu_pos {μ lam : ℝ} (hμ : 0 < μ) (hlm : 0 < 2 * lam + μ) : 0 < lam + μ := by
  linarith

private lemma lam_add_two_mul_pos {μ lam : ℝ} (hμ : 0 < μ) (hlm : 0 < 2 * lam + μ) :
    0 < lam + 2 * μ := by linarith

/-! ### 1. Elastic Moduli and Footnote 1 Equivalence -/

section ElasticModuli

/-- Young's modulus `E = μ (3λ + 2μ) / (λ + μ)` of an isotropic elastic material. -/
noncomputable def youngModulus (μ lam : ℝ) : ℝ := μ * (3 * lam + 2 * μ) / (lam + μ)
theorem youngModulus_def (μ lam : ℝ) :
    youngModulus μ lam = μ * (3 * lam + 2 * μ) / (lam + μ) := by rfl

/-- Poisson's ratio `ν = λ / (2 (λ + μ))` of an isotropic elastic material. -/
noncomputable def poissonRatio (μ lam : ℝ) : ℝ := lam / (2 * (lam + μ))
theorem poissonRatio_def (μ lam : ℝ) : poissonRatio μ lam = lam / (2 * (lam + μ)) := by rfl

/-- Infinitesimal bulk modulus `κ = (2μ + 3λ) / 3` of an isotropic elastic material. -/
noncomputable def bulkModulus (μ lam : ℝ) : ℝ := (2 * μ + 3 * lam) / 3
theorem bulkModulus_def (μ lam : ℝ) : bulkModulus μ lam = (2 * μ + 3 * lam) / 3 := by rfl

/-- Under `0 < μ` and `0 < 2 * lam + μ`, the bulk modulus is positive. -/
theorem bulkModulus_pos {μ lam : ℝ} (hμ : 0 < μ) (hlm : 0 < 2 * lam + μ) :
    0 < bulkModulus μ lam := by rw [bulkModulus_def]; linarith

/-- Under `0 < μ` and `0 < 2 * lam + μ`, Young's modulus is positive. -/
theorem youngModulus_pos {μ lam : ℝ} (hμ : 0 < μ) (hlm : 0 < 2 * lam + μ) :
    0 < youngModulus μ lam := by
  rw [youngModulus_def]; exact div_pos (mul_pos hμ (by linarith)) (lam_add_mu_pos hμ hlm)

/-- Footnote 1 equivalence: `0 < μ ∧ 0 < 2 * lam + μ` holds iff Poisson's ratio lies in
`(-1 / 2, 1 / 2)` and Young's modulus is positive. -/
theorem lame_pos_iff_poisson_young (μ lam : ℝ) :
    0 < μ ∧ 0 < 2 * lam + μ ↔
      -(1 / 2 : ℝ) < poissonRatio μ lam ∧ poissonRatio μ lam < 1 / 2 ∧
        0 < youngModulus μ lam := by
  rw [poissonRatio_def, youngModulus_def]
  constructor
  · rintro ⟨hμ, hlm⟩
    have h2sum : 0 < 2 * (lam + μ) := by linarith
    refine ⟨(lt_div_iff₀ h2sum).mpr (by linarith), (div_lt_iff₀ h2sum).mpr (by linarith),
      div_pos (mul_pos hμ (by linarith)) (lam_add_mu_pos hμ hlm)⟩
  · rintro ⟨hnu1, hnu2, hE⟩
    have hne : lam + μ ≠ 0 := fun h0 ↦ by rw [h0, div_zero] at hE; exact lt_irrefl 0 hE
    have hpos : 0 < lam + μ := by
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · exfalso; have h2neg : 2 * (lam + μ) < 0 := by linarith
        have hlt1 := (div_lt_iff_of_neg h2neg).mp hnu2
        have hlt2 := (lt_div_iff_of_neg h2neg).mp hnu1
        have hE_neg := div_neg_of_pos_of_neg
          (mul_pos_of_neg_of_neg (by linarith : μ < 0) (by linarith : 3 * lam + 2 * μ < 0)) hneg
        linarith
      · exact hpos
    have h2pos : 0 < 2 * (lam + μ) := by linarith
    exact ⟨by linarith [(div_lt_iff₀ h2pos).mp hnu2], by linarith [(lt_div_iff₀ h2pos).mp hnu1]⟩

end ElasticModuli

/-! ### 2. Quadratic Energy Densities and Bilinear Forms -/

section QuadraticEnergies

/-- Reduced planar shell energy density `W_shell^∞(S)` on `3 × 3` matrices. -/
noncomputable def shellInftyEnergy (μ lam : ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  μ * ‖S‖ ^ 2 + (lam * μ / (lam + 2 * μ)) * S.trace ^ 2
theorem shellInftyEnergy_def (μ lam : ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ) :
    shellInftyEnergy μ lam S = μ * ‖S‖ ^ 2 + (lam * μ / (lam + 2 * μ)) * S.trace ^ 2 := by rfl
@[simp, grind =] theorem shellInftyEnergy_zero (μ lam : ℝ) : shellInftyEnergy μ lam 0 = 0 := by
  simp [shellInftyEnergy_def]
@[simp, grind =] theorem shellInftyEnergy_smul (μ lam c : ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ) :
    shellInftyEnergy μ lam (c • S) = c ^ 2 * shellInftyEnergy μ lam S := by
  simp only [shellInftyEnergy_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    trace_smul, smul_eq_mul]; ring

/-- Bilinear form `𝒲_shell(X, Y)` associated with the Cosserat membrane shell energy. -/
noncomputable def shellEnergyBilin (μ lam μc : ℝ) (X Y : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  μ * ⟪Matrix.infinitesimalStrain X, Matrix.infinitesimalStrain Y⟫_ℝ +
    μc * ⟪Matrix.infinitesimalRotation X, Matrix.infinitesimalRotation Y⟫_ℝ +
    (lam * μ / (lam + 2 * μ)) * (X.trace * Y.trace)
theorem shellEnergyBilin_def (μ lam μc : ℝ) (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    shellEnergyBilin μ lam μc X Y = μ * ⟪Matrix.infinitesimalStrain X,
      Matrix.infinitesimalStrain Y⟫_ℝ + μc * ⟪Matrix.infinitesimalRotation X,
      Matrix.infinitesimalRotation Y⟫_ℝ + (lam * μ / (lam + 2 * μ)) * (X.trace * Y.trace) := by rfl

/-- Cosserat shell membrane quadratic energy density `W_shell(X)`. -/
noncomputable def shellEnergy (μ lam μc : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  μ * ‖Matrix.infinitesimalStrain X‖ ^ 2 +
    μc * ‖Matrix.infinitesimalRotation X‖ ^ 2 + (lam * μ / (lam + 2 * μ)) * X.trace ^ 2
theorem shellEnergy_def (μ lam μc : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    shellEnergy μ lam μc X = μ * ‖Matrix.infinitesimalStrain X‖ ^ 2 +
      μc * ‖Matrix.infinitesimalRotation X‖ ^ 2 + (lam * μ / (lam + 2 * μ)) * X.trace ^ 2 := by rfl

/-- Bilinear form `𝒲_mp(X, Y)` associated with the 3D micropolar Cosserat energy. -/
noncomputable def mpEnergyBilin (μ lam μc : ℝ) (X Y : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  μ * ⟪Matrix.infinitesimalStrain X, Matrix.infinitesimalStrain Y⟫_ℝ +
    μc * ⟪Matrix.infinitesimalRotation X, Matrix.infinitesimalRotation Y⟫_ℝ +
    (lam / 2) * (X.trace * Y.trace)
theorem mpEnergyBilin_def (μ lam μc : ℝ) (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    mpEnergyBilin μ lam μc X Y = μ * ⟪Matrix.infinitesimalStrain X,
      Matrix.infinitesimalStrain Y⟫_ℝ + μc * ⟪Matrix.infinitesimalRotation X,
      Matrix.infinitesimalRotation Y⟫_ℝ + (lam / 2) * (X.trace * Y.trace) := by rfl

/-- Three-dimensional micropolar Cosserat quadratic energy density `W_mp(X)`. -/
noncomputable def mpEnergy (μ lam μc : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  μ * ‖Matrix.infinitesimalStrain X‖ ^ 2 +
    μc * ‖Matrix.infinitesimalRotation X‖ ^ 2 + (lam / 2) * X.trace ^ 2
theorem mpEnergy_def (μ lam μc : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    mpEnergy μ lam μc X = μ * ‖Matrix.infinitesimalStrain X‖ ^ 2 +
      μc * ‖Matrix.infinitesimalRotation X‖ ^ 2 + (lam / 2) * X.trace ^ 2 := by rfl

/-- Bilinear form `𝒲_curv(X, Y)` associated with the Cosserat curvature energy. -/
noncomputable def curvEnergyBilin (μ Lc b₁ b₂ b₃ : ℝ)
    (X Y : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  μ * Lc ^ 2 * (b₁ * ⟪Elasticity.deviatoric (Matrix.infinitesimalStrain X),
    Elasticity.deviatoric (Matrix.infinitesimalStrain Y)⟫_ℝ +
    b₂ * ⟪Matrix.infinitesimalRotation X, Matrix.infinitesimalRotation Y⟫_ℝ +
    b₃ * (X.trace * Y.trace))
theorem curvEnergyBilin_def (μ Lc b₁ b₂ b₃ : ℝ) (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    curvEnergyBilin μ Lc b₁ b₂ b₃ X Y = μ * Lc ^ 2 *
      (b₁ * ⟪Elasticity.deviatoric (Matrix.infinitesimalStrain X),
        Elasticity.deviatoric (Matrix.infinitesimalStrain Y)⟫_ℝ +
        b₂ * ⟪Matrix.infinitesimalRotation X, Matrix.infinitesimalRotation Y⟫_ℝ +
        b₃ * (X.trace * Y.trace)) := by rfl

/-- Cosserat curvature quadratic energy density `W_curv(X)`. -/
noncomputable def curvEnergy (μ Lc b₁ b₂ b₃ : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  μ * Lc ^ 2 * (b₁ * ‖Elasticity.deviatoric (Matrix.infinitesimalStrain X)‖ ^ 2 +
    b₂ * ‖Matrix.infinitesimalRotation X‖ ^ 2 + b₃ * X.trace ^ 2)
theorem curvEnergy_def (μ Lc b₁ b₂ b₃ : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    curvEnergy μ Lc b₁ b₂ b₃ X = μ * Lc ^ 2 *
      (b₁ * ‖Elasticity.deviatoric (Matrix.infinitesimalStrain X)‖ ^ 2 +
        b₂ * ‖Matrix.infinitesimalRotation X‖ ^ 2 + b₃ * X.trace ^ 2) := by rfl

theorem shellEnergyBilin_symm (μ lam μc : ℝ) (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    shellEnergyBilin μ lam μc X Y = shellEnergyBilin μ lam μc Y X := by
  simp only [shellEnergyBilin_def, real_inner_comm]; ring
theorem shellEnergyBilin_add_left (μ lam μc : ℝ) (X₁ X₂ Y : Matrix (Fin 3) (Fin 3) ℝ) :
    shellEnergyBilin μ lam μc (X₁ + X₂) Y =
      shellEnergyBilin μ lam μc X₁ Y + shellEnergyBilin μ lam μc X₂ Y := by
  simp only [shellEnergyBilin_def, Matrix.infinitesimalStrain_add,
    Matrix.infinitesimalRotation_add, inner_add_left, trace_add]; ring
theorem shellEnergyBilin_add_right (μ lam μc : ℝ) (X Y₁ Y₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    shellEnergyBilin μ lam μc X (Y₁ + Y₂) =
      shellEnergyBilin μ lam μc X Y₁ + shellEnergyBilin μ lam μc X Y₂ := by
  rw [shellEnergyBilin_symm, shellEnergyBilin_add_left, shellEnergyBilin_symm μ lam μc Y₁ X,
    shellEnergyBilin_symm μ lam μc Y₂ X]
theorem shellEnergyBilin_smul_left (μ lam μc c : ℝ) (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    shellEnergyBilin μ lam μc (c • X) Y = c * shellEnergyBilin μ lam μc X Y := by
  simp only [shellEnergyBilin_def, infinitesimalStrain_smul, infinitesimalRotation_smul,
    frobenius_inner_smul_left, RCLike.conj_to_real, trace_smul, smul_eq_mul]; ring
theorem shellEnergyBilin_smul_right (μ lam μc c : ℝ) (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    shellEnergyBilin μ lam μc X (c • Y) = c * shellEnergyBilin μ lam μc X Y := by
  rw [shellEnergyBilin_symm, shellEnergyBilin_smul_left, shellEnergyBilin_symm]
theorem shellEnergyBilin_sub_left (μ lam μc : ℝ) (X₁ X₂ Y : Matrix (Fin 3) (Fin 3) ℝ) :
    shellEnergyBilin μ lam μc (X₁ - X₂) Y =
      shellEnergyBilin μ lam μc X₁ Y - shellEnergyBilin μ lam μc X₂ Y := by
  rw [sub_eq_add_neg, shellEnergyBilin_add_left, ← neg_one_smul ℝ X₂, shellEnergyBilin_smul_left]
  ring
theorem shellEnergyBilin_sub_right (μ lam μc : ℝ) (X Y₁ Y₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    shellEnergyBilin μ lam μc X (Y₁ - Y₂) =
      shellEnergyBilin μ lam μc X Y₁ - shellEnergyBilin μ lam μc X Y₂ := by
  rw [shellEnergyBilin_symm, shellEnergyBilin_sub_left, shellEnergyBilin_symm μ lam μc Y₁ X,
    shellEnergyBilin_symm μ lam μc Y₂ X]
@[simp, grind =] theorem shellEnergyBilin_zero_left (μ lam μc : ℝ) (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    shellEnergyBilin μ lam μc 0 Y = 0 := by simp [shellEnergyBilin_def]
@[simp, grind =] theorem shellEnergyBilin_zero_right (μ lam μc : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    shellEnergyBilin μ lam μc X 0 = 0 := by simp [shellEnergyBilin_def]
@[simp, grind =] theorem shellEnergyBilin_self (μ lam μc : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    shellEnergyBilin μ lam μc X X = shellEnergy μ lam μc X := by
  simp only [shellEnergyBilin_def, shellEnergy_def, real_inner_self_eq_norm_sq, sq]
@[simp, grind =] theorem shellEnergy_zero (μ lam μc : ℝ) : shellEnergy μ lam μc 0 = 0 := by
  simp [shellEnergy_def]
@[simp, grind =] theorem shellEnergy_smul (μ lam μc c : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    shellEnergy μ lam μc (c • X) = c ^ 2 * shellEnergy μ lam μc X := by
  rw [← shellEnergyBilin_self, shellEnergyBilin_smul_left, shellEnergyBilin_smul_right,
    shellEnergyBilin_self]; ring

theorem mpEnergyBilin_symm (μ lam μc : ℝ) (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    mpEnergyBilin μ lam μc X Y = mpEnergyBilin μ lam μc Y X := by
  simp only [mpEnergyBilin_def, real_inner_comm]; ring
theorem mpEnergyBilin_add_left (μ lam μc : ℝ) (X₁ X₂ Y : Matrix (Fin 3) (Fin 3) ℝ) :
    mpEnergyBilin μ lam μc (X₁ + X₂) Y =
      mpEnergyBilin μ lam μc X₁ Y + mpEnergyBilin μ lam μc X₂ Y := by
  simp only [mpEnergyBilin_def, Matrix.infinitesimalStrain_add,
    Matrix.infinitesimalRotation_add, inner_add_left, trace_add]; ring
theorem mpEnergyBilin_add_right (μ lam μc : ℝ) (X Y₁ Y₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    mpEnergyBilin μ lam μc X (Y₁ + Y₂) =
      mpEnergyBilin μ lam μc X Y₁ + mpEnergyBilin μ lam μc X Y₂ := by
  rw [mpEnergyBilin_symm, mpEnergyBilin_add_left, mpEnergyBilin_symm μ lam μc Y₁ X,
    mpEnergyBilin_symm μ lam μc Y₂ X]
theorem mpEnergyBilin_smul_left (μ lam μc c : ℝ) (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    mpEnergyBilin μ lam μc (c • X) Y = c * mpEnergyBilin μ lam μc X Y := by
  simp only [mpEnergyBilin_def, infinitesimalStrain_smul, infinitesimalRotation_smul,
    frobenius_inner_smul_left, RCLike.conj_to_real, trace_smul, smul_eq_mul]; ring
theorem mpEnergyBilin_smul_right (μ lam μc c : ℝ) (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    mpEnergyBilin μ lam μc X (c • Y) = c * mpEnergyBilin μ lam μc X Y := by
  rw [mpEnergyBilin_symm, mpEnergyBilin_smul_left, mpEnergyBilin_symm]
@[simp, grind =] theorem mpEnergyBilin_zero_left (μ lam μc : ℝ) (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    mpEnergyBilin μ lam μc 0 Y = 0 := by simp [mpEnergyBilin_def]
@[simp, grind =] theorem mpEnergyBilin_zero_right (μ lam μc : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    mpEnergyBilin μ lam μc X 0 = 0 := by simp [mpEnergyBilin_def]
@[simp, grind =] theorem mpEnergyBilin_self (μ lam μc : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    mpEnergyBilin μ lam μc X X = mpEnergy μ lam μc X := by
  simp only [mpEnergyBilin_def, mpEnergy_def, real_inner_self_eq_norm_sq, sq]
@[simp, grind =] theorem mpEnergy_zero (μ lam μc : ℝ) : mpEnergy μ lam μc 0 = 0 := by
  simp [mpEnergy_def]
@[simp, grind =] theorem mpEnergy_smul (μ lam μc c : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    mpEnergy μ lam μc (c • X) = c ^ 2 * mpEnergy μ lam μc X := by
  rw [← mpEnergyBilin_self, mpEnergyBilin_smul_left, mpEnergyBilin_smul_right,
    mpEnergyBilin_self]; ring

theorem curvEnergyBilin_symm (μ Lc b₁ b₂ b₃ : ℝ) (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    curvEnergyBilin μ Lc b₁ b₂ b₃ X Y = curvEnergyBilin μ Lc b₁ b₂ b₃ Y X := by
  simp only [curvEnergyBilin_def, real_inner_comm]; ring
theorem curvEnergyBilin_add_left (μ Lc b₁ b₂ b₃ : ℝ) (X₁ X₂ Y : Matrix (Fin 3) (Fin 3) ℝ) :
    curvEnergyBilin μ Lc b₁ b₂ b₃ (X₁ + X₂) Y =
      curvEnergyBilin μ Lc b₁ b₂ b₃ X₁ Y + curvEnergyBilin μ Lc b₁ b₂ b₃ X₂ Y := by
  simp only [curvEnergyBilin_def, Matrix.infinitesimalStrain_add, Elasticity.deviatoric_add,
    Matrix.infinitesimalRotation_add, inner_add_left, trace_add]; ring
theorem curvEnergyBilin_add_right (μ Lc b₁ b₂ b₃ : ℝ) (X Y₁ Y₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    curvEnergyBilin μ Lc b₁ b₂ b₃ X (Y₁ + Y₂) =
      curvEnergyBilin μ Lc b₁ b₂ b₃ X Y₁ + curvEnergyBilin μ Lc b₁ b₂ b₃ X Y₂ := by
  rw [curvEnergyBilin_symm, curvEnergyBilin_add_left,
    curvEnergyBilin_symm μ Lc b₁ b₂ b₃ Y₁ X, curvEnergyBilin_symm μ Lc b₁ b₂ b₃ Y₂ X]
theorem curvEnergyBilin_smul_left (μ Lc b₁ b₂ b₃ c : ℝ) (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    curvEnergyBilin μ Lc b₁ b₂ b₃ (c • X) Y = c * curvEnergyBilin μ Lc b₁ b₂ b₃ X Y := by
  simp only [curvEnergyBilin_def, infinitesimalStrain_smul, Elasticity.deviatoric_smul,
    infinitesimalRotation_smul, frobenius_inner_smul_left, RCLike.conj_to_real, trace_smul,
    smul_eq_mul]; ring
theorem curvEnergyBilin_smul_right (μ Lc b₁ b₂ b₃ c : ℝ) (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    curvEnergyBilin μ Lc b₁ b₂ b₃ X (c • Y) = c * curvEnergyBilin μ Lc b₁ b₂ b₃ X Y := by
  rw [curvEnergyBilin_symm, curvEnergyBilin_smul_left, curvEnergyBilin_symm]
@[simp, grind =] theorem curvEnergyBilin_zero_left (μ Lc b₁ b₂ b₃ : ℝ)
    (Y : Matrix (Fin 3) (Fin 3) ℝ) : curvEnergyBilin μ Lc b₁ b₂ b₃ 0 Y = 0 := by
  simp [curvEnergyBilin_def]
@[simp, grind =] theorem curvEnergyBilin_zero_right (μ Lc b₁ b₂ b₃ : ℝ)
    (X : Matrix (Fin 3) (Fin 3) ℝ) : curvEnergyBilin μ Lc b₁ b₂ b₃ X 0 = 0 := by
  simp [curvEnergyBilin_def]
@[simp, grind =] theorem curvEnergyBilin_self (μ Lc b₁ b₂ b₃ : ℝ)
    (X : Matrix (Fin 3) (Fin 3) ℝ) :
    curvEnergyBilin μ Lc b₁ b₂ b₃ X X = curvEnergy μ Lc b₁ b₂ b₃ X := by
  simp only [curvEnergyBilin_def, curvEnergy_def, real_inner_self_eq_norm_sq, sq]
@[simp, grind =] theorem curvEnergy_zero (μ Lc b₁ b₂ b₃ : ℝ) :
    curvEnergy μ Lc b₁ b₂ b₃ 0 = 0 := by simp [curvEnergy_def]
@[simp, grind =] theorem curvEnergy_smul (μ Lc b₁ b₂ b₃ c : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    curvEnergy μ Lc b₁ b₂ b₃ (c • X) = c ^ 2 * curvEnergy μ Lc b₁ b₂ b₃ X := by
  rw [← curvEnergyBilin_self, curvEnergyBilin_smul_left, curvEnergyBilin_smul_right,
    curvEnergyBilin_self]; ring

/-- Orthogonal Cartan decomposition of `shellEnergyBilin` into `dev sym`, `skew`, and `tr`. -/
theorem shellEnergyBilin_eq_devSym {μ lam μc : ℝ} (hden : lam + 2 * μ ≠ 0)
    (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    shellEnergyBilin μ lam μc X Y =
      μ * ⟪Elasticity.deviatoric (Matrix.infinitesimalStrain X),
          Elasticity.deviatoric (Matrix.infinitesimalStrain Y)⟫_ℝ +
        μc * ⟪Matrix.infinitesimalRotation X, Matrix.infinitesimalRotation Y⟫_ℝ +
        (2 * μ * (2 * lam + μ) / (3 * (lam + 2 * μ))) * (X.trace * Y.trace) := by
  rw [shellEnergyBilin_def, frobenius_inner_infinitesimalStrain_eq_trace_add_deviatoric]
  linarith only [shell_trace_coeff (μ := μ) (lam := lam) (t := X.trace * Y.trace) hden]

/-- Orthogonal Cartan decomposition of `shellEnergy` into `dev sym`, `skew`, and `tr`. -/
theorem shellEnergy_eq_devSym {μ lam μc : ℝ} (hden : lam + 2 * μ ≠ 0)
    (X : Matrix (Fin 3) (Fin 3) ℝ) :
    shellEnergy μ lam μc X = μ * ‖Elasticity.deviatoric (Matrix.infinitesimalStrain X)‖ ^ 2 +
      μc * ‖Matrix.infinitesimalRotation X‖ ^ 2 +
      (2 * μ * (2 * lam + μ) / (3 * (lam + 2 * μ))) * X.trace ^ 2 := by
  simpa only [shellEnergyBilin_self, real_inner_self_eq_norm_sq, sq] using
    shellEnergyBilin_eq_devSym (μc := μc) hden X X

/-- Relation between 3D micropolar energy `W_mp` and Cosserat shell energy `W_shell`. -/
theorem mpEnergy_eq_shellEnergy_add {μ lam μc : ℝ} (hden : lam + 2 * μ ≠ 0)
    (X : Matrix (Fin 3) (Fin 3) ℝ) :
    mpEnergy μ lam μc X =
      shellEnergy μ lam μc X + (lam ^ 2 / (2 * (lam + 2 * μ))) * X.trace ^ 2 := by
  rw [mpEnergy_def, shellEnergy_def]
  linarith only [mp_trace_coeff (μ := μ) (lam := lam) (t := X.trace ^ 2) hden]

/-- In particular, `W_shell(X) ≤ W_mp(X)` whenever `0 < lam + 2 * μ`. -/
theorem shellEnergy_le_mpEnergy {μ lam μc : ℝ} (hden : 0 < lam + 2 * μ)
    (X : Matrix (Fin 3) (Fin 3) ℝ) : shellEnergy μ lam μc X ≤ mpEnergy μ lam μc X := by
  rw [mpEnergy_eq_shellEnergy_add hden.ne']; exact le_add_of_nonneg_right (by positivity)

/-- Decomposition `W_shell(X) = W_shell^∞(sym X) + μc * ‖skew X‖^2`. -/
theorem shellEnergy_eq_infty_add_skew (μ lam μc : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    shellEnergy μ lam μc X = shellInftyEnergy μ lam (Matrix.infinitesimalStrain X) +
      μc * ‖Matrix.infinitesimalRotation X‖ ^ 2 := by
  rw [shellEnergy_def, shellInftyEnergy_def, Matrix.trace_infinitesimalStrain]; ring

/-- Nonnegativity of `shellEnergy` under `0 ≤ μ`, `0 ≤ μc`, and `0 ≤ 2 * lam + μ`. -/
theorem shellEnergy_nonneg {μ lam μc : ℝ} (hμ : 0 ≤ μ) (hμc : 0 ≤ μc)
    (hlm : 0 ≤ 2 * lam + μ) (X : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ shellEnergy μ lam μc X := by
  have hden_nonneg : 0 ≤ lam + 2 * μ := by linarith
  rcases eq_or_lt_of_le hden_nonneg with h0 | hpos
  · rw [shellEnergy_def, ← h0, div_zero, zero_mul, add_zero]; positivity
  · rw [shellEnergy_eq_devSym hpos.ne']; positivity

/-- Nonnegativity of `curvEnergy` under `0 ≤ μ`, `0 ≤ b₁`, `0 ≤ b₂`, `0 ≤ b₃`. -/
theorem curvEnergy_nonneg {μ Lc b₁ b₂ b₃ : ℝ} (hμ : 0 ≤ μ)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hb₃ : 0 ≤ b₃) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    0 ≤ curvEnergy μ Lc b₁ b₂ b₃ X := by rw [curvEnergy_def]; positivity

end QuadraticEnergies

/-! ### 3. Exact Eigenvalue Bounds and Cauchy–Schwarz -/

section EigenvalueBounds

/-- Smallest eigenvalue `c₁⁺ = min(μ, 2μ(2λ + μ)/(λ + 2μ))` of `W_shell^∞`. -/
noncomputable def shellInftyMinEig (μ lam : ℝ) : ℝ :=
  min μ (2 * μ * (2 * lam + μ) / (lam + 2 * μ))
theorem shellInftyMinEig_def (μ lam : ℝ) :
    shellInftyMinEig μ lam = min μ (2 * μ * (2 * lam + μ) / (lam + 2 * μ)) := by rfl

/-- Largest eigenvalue `C₁⁺ = max(μ, 2μ(2λ + μ)/(λ + 2μ))` of `W_shell^∞`. -/
noncomputable def shellInftyMaxEig (μ lam : ℝ) : ℝ :=
  max μ (2 * μ * (2 * lam + μ) / (lam + 2 * μ))
theorem shellInftyMaxEig_def (μ lam : ℝ) :
    shellInftyMaxEig μ lam = max μ (2 * μ * (2 * lam + μ) / (lam + 2 * μ)) := by rfl

/-- Smallest eigenvalue `c₂⁺ = μ Lc^2 min(b₁, b₂, 3 b₃)` of `W_curv`. -/
noncomputable def curvMinEig (μ Lc b₁ b₂ b₃ : ℝ) : ℝ := μ * Lc ^ 2 * min b₁ (min b₂ (3 * b₃))
theorem curvMinEig_def (μ Lc b₁ b₂ b₃ : ℝ) :
    curvMinEig μ Lc b₁ b₂ b₃ = μ * Lc ^ 2 * min b₁ (min b₂ (3 * b₃)) := by rfl

/-- Largest eigenvalue `C₂⁺ = μ Lc^2 max(b₁, b₂, 3 b₃)` of `W_curv`. -/
noncomputable def curvMaxEig (μ Lc b₁ b₂ b₃ : ℝ) : ℝ := μ * Lc ^ 2 * max b₁ (max b₂ (3 * b₃))
theorem curvMaxEig_def (μ Lc b₁ b₂ b₃ : ℝ) :
    curvMaxEig μ Lc b₁ b₂ b₃ = μ * Lc ^ 2 * max b₁ (max b₂ (3 * b₃)) := by rfl

theorem shellInftyMinEig_pos {μ lam : ℝ} (hμ : 0 < μ) (hlm : 0 < 2 * lam + μ) :
    0 < shellInftyMinEig μ lam := by
  rw [shellInftyMinEig_def]
  exact lt_min hμ (div_pos (mul_pos (mul_pos two_pos hμ) hlm) (lam_add_two_mul_pos hμ hlm))
theorem shellInftyMaxEig_pos {μ lam : ℝ} (hμ : 0 < μ) (hlm : 0 < 2 * lam + μ) :
    0 < shellInftyMaxEig μ lam :=
  lt_of_lt_of_le (shellInftyMinEig_pos hμ hlm)
    (by rw [shellInftyMinEig_def, shellInftyMaxEig_def]; exact min_le_max)
theorem shellInftyMinEig_le_shellInftyMaxEig (μ lam : ℝ) :
    shellInftyMinEig μ lam ≤ shellInftyMaxEig μ lam := by
  rw [shellInftyMinEig_def, shellInftyMaxEig_def]; exact min_le_max
theorem curvMinEig_pos {μ Lc b₁ b₂ b₃ : ℝ} (hμ : 0 < μ) (hLc : 0 < Lc)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) : 0 < curvMinEig μ Lc b₁ b₂ b₃ := by
  rw [curvMinEig_def]
  exact mul_pos (mul_pos hμ (sq_pos_of_pos hLc)) (lt_min hb₁ (lt_min hb₂ (by linarith)))
theorem curvMaxEig_pos {μ Lc b₁ b₂ b₃ : ℝ} (hμ : 0 < μ) (hLc : 0 < Lc)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) : 0 < curvMaxEig μ Lc b₁ b₂ b₃ := by
  rw [curvMaxEig_def]
  exact mul_pos (mul_pos hμ (sq_pos_of_pos hLc))
    (lt_of_lt_of_le (lt_min hb₁ (lt_min hb₂ (by linarith)))
      (min_le_max.trans (max_le_max le_rfl min_le_max)))
theorem curvMinEig_le_curvMaxEig {μ : ℝ} (hμ : 0 ≤ μ) (Lc b₁ b₂ b₃ : ℝ) :
    curvMinEig μ Lc b₁ b₂ b₃ ≤ curvMaxEig μ Lc b₁ b₂ b₃ := by
  rw [curvMinEig_def, curvMaxEig_def]
  exact mul_le_mul_of_nonneg_left (min_le_max.trans (max_le_max le_rfl min_le_max))
    (mul_nonneg hμ (sq_nonneg Lc))

/-- Exact spectral bounds `c₁⁺ * ‖S‖^2 ≤ W_shell^∞(S) ≤ C₁⁺ * ‖S‖^2` (valid for all `S`, and in
particular symmetric `S`, whenever `lam + 2 * μ ≠ 0`). -/
theorem shellInftyEnergy_bounds {μ lam : ℝ} (hden : lam + 2 * μ ≠ 0)
    (S : Matrix (Fin 3) (Fin 3) ℝ) :
    shellInftyMinEig μ lam * ‖S‖ ^ 2 ≤ shellInftyEnergy μ lam S ∧
      shellInftyEnergy μ lam S ≤ shellInftyMaxEig μ lam * ‖S‖ ^ 2 := by
  have hpyth : ‖S‖ ^ 2 = ‖Elasticity.deviatoric S‖ ^ 2 + (1 / 3 : ℝ) * S.trace ^ 2 := by
    have hp := Elasticity.frobenius_norm_sq_eq_trace_add_deviatoric S
    norm_num [Fintype.card_fin] at hp; linarith
  have hW : shellInftyEnergy μ lam S = μ * ‖Elasticity.deviatoric S‖ ^ 2 +
      (2 * μ * (2 * lam + μ) / (lam + 2 * μ)) * ((1 / 3 : ℝ) * S.trace ^ 2) := by
    rw [shellInftyEnergy_def, hpyth, mul_add, add_assoc]
    linarith only [shell_trace_coeff_split (μ := μ) (lam := lam) (t := S.trace ^ 2) hden]
  rw [shellInftyMinEig_def, shellInftyMaxEig_def, hW, hpyth]
  exact min_weighted_two (sq_nonneg _) (by positivity)

/-- Exact attainment of `shellInftyMinEig` and `shellInftyMaxEig` on `1` and
`diagonal ![1, -1, 0]`. -/
theorem shellInftyEnergy_eigenvalues_attained {μ lam : ℝ} (hden : lam + 2 * μ ≠ 0) :
    let S₁ : Matrix (Fin 3) (Fin 3) ℝ := 1
    let S₂ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -1, 0]
    S₁.IsSymm ∧ S₁ ≠ 0 ∧
      shellInftyEnergy μ lam S₁ = (2 * μ * (2 * lam + μ) / (lam + 2 * μ)) * ‖S₁‖ ^ 2 ∧
    S₂.IsSymm ∧ S₂ ≠ 0 ∧ shellInftyEnergy μ lam S₂ = μ * ‖S₂‖ ^ 2 := by
  dsimp only
  have h1_norm : ‖(1 : Matrix (Fin 3) (Fin 3) ℝ)‖ ^ 2 = 3 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    simp [Fin.sum_univ_three]; norm_num
  have h1_tr : (1 : Matrix (Fin 3) (Fin 3) ℝ).trace = 3 := by simp
  have h2_sym : (Matrix.diagonal ![(1 : ℝ), -1, 0]).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have h2_ne : (Matrix.diagonal ![(1 : ℝ), -1, 0]) ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h 0) 0; norm_num at h0
  have h2_tr : (Matrix.diagonal ![(1 : ℝ), -1, 0]).trace = 0 := by
    simp [Matrix.trace, Fin.sum_univ_three]
  refine ⟨isSymm_one, one_ne_zero, ?_, h2_sym, h2_ne, ?_⟩
  · rw [shellInftyEnergy_def, h1_norm, h1_tr]; apply mul_left_cancel₀ hden
    calc (lam + 2 * μ) * (μ * 3 + lam * μ / (lam + 2 * μ) * 3 ^ 2)
        = (lam + 2 * μ) * μ * 3 + 9 * ((lam + 2 * μ) * (lam * μ / (lam + 2 * μ))) := by ring
      _ = 3 * (2 * μ * (2 * lam + μ)) := by rw [mul_div_cancel₀ _ hden]; ring
      _ = 3 * ((lam + 2 * μ) * (2 * μ * (2 * lam + μ) / (lam + 2 * μ))) := by
          rw [mul_div_cancel₀ _ hden]
      _ = (lam + 2 * μ) * (2 * μ * (2 * lam + μ) / (lam + 2 * μ) * 3) := by ring
  · rw [shellInftyEnergy_def, h2_tr]; ring

/-- Two-sided bounds for `W_shell(X)` in terms of `sym X` and `skew X`. -/
theorem shellEnergy_bounds {μ lam μc : ℝ} (hden : lam + 2 * μ ≠ 0)
    (X : Matrix (Fin 3) (Fin 3) ℝ) :
    shellInftyMinEig μ lam * ‖Matrix.infinitesimalStrain X‖ ^ 2 +
        μc * ‖Matrix.infinitesimalRotation X‖ ^ 2 ≤ shellEnergy μ lam μc X ∧
      shellEnergy μ lam μc X ≤ shellInftyMaxEig μ lam * ‖Matrix.infinitesimalStrain X‖ ^ 2 +
        μc * ‖Matrix.infinitesimalRotation X‖ ^ 2 := by
  have hb := shellInftyEnergy_bounds hden (Matrix.infinitesimalStrain X)
  rw [shellEnergy_eq_infty_add_skew]; exact ⟨by linarith only [hb.1], by linarith only [hb.2]⟩

/-- Lower bound `min c₁⁺ μc * ‖X‖^2 ≤ W_shell(X)`. -/
theorem shellEnergy_ge_min_eig_mul_norm_sq {μ lam μc : ℝ} (hden : lam + 2 * μ ≠ 0)
    (X : Matrix (Fin 3) (Fin 3) ℝ) :
    min (shellInftyMinEig μ lam) μc * ‖X‖ ^ 2 ≤ shellEnergy μ lam μc X := by
  have hpyth := Matrix.frobenius_norm_sq_eq_infinitesimalStrain_add_infinitesimalRotation X
  have hm := min_weighted_two (a := shellInftyMinEig μ lam) (b := μc)
    (sq_nonneg ‖Matrix.infinitesimalStrain X‖) (sq_nonneg ‖Matrix.infinitesimalRotation X‖)
  rw [← hpyth] at hm; exact hm.1.trans (shellEnergy_bounds (μc := μc) hden X).1

/-- Upper bound `W_shell(X) ≤ max C₁⁺ μc * ‖X‖^2`. -/
theorem shellEnergy_le_max_eig_mul_norm_sq {μ lam μc : ℝ} (hden : lam + 2 * μ ≠ 0)
    (X : Matrix (Fin 3) (Fin 3) ℝ) :
    shellEnergy μ lam μc X ≤ max (shellInftyMaxEig μ lam) μc * ‖X‖ ^ 2 := by
  have hpyth := Matrix.frobenius_norm_sq_eq_infinitesimalStrain_add_infinitesimalRotation X
  have hm := min_weighted_two (a := shellInftyMaxEig μ lam) (b := μc)
    (sq_nonneg ‖Matrix.infinitesimalStrain X‖) (sq_nonneg ‖Matrix.infinitesimalRotation X‖)
  rw [← hpyth] at hm; exact (shellEnergy_bounds (μc := μc) hden X).2.trans hm.2

/-- Exact spectral bounds `c₂⁺ * ‖X‖^2 ≤ W_curv(X) ≤ C₂⁺ * ‖X‖^2` for `0 ≤ μ`. -/
theorem curvEnergy_bounds {μ : ℝ} (hμ : 0 ≤ μ) (Lc b₁ b₂ b₃ : ℝ)
    (X : Matrix (Fin 3) (Fin 3) ℝ) :
    curvMinEig μ Lc b₁ b₂ b₃ * ‖X‖ ^ 2 ≤ curvEnergy μ Lc b₁ b₂ b₃ X ∧
      curvEnergy μ Lc b₁ b₂ b₃ X ≤ curvMaxEig μ Lc b₁ b₂ b₃ * ‖X‖ ^ 2 := by
  have hpyth1 := Matrix.frobenius_norm_sq_eq_infinitesimalStrain_add_infinitesimalRotation X
  have hpyth2 := Elasticity.frobenius_norm_sq_eq_trace_add_deviatoric (Matrix.infinitesimalStrain X)
  rw [Matrix.trace_infinitesimalStrain] at hpyth2; norm_num [Fintype.card_fin] at hpyth2
  have hnorm : ‖X‖ ^ 2 = ‖Elasticity.deviatoric (Matrix.infinitesimalStrain X)‖ ^ 2 +
      ‖Matrix.infinitesimalRotation X‖ ^ 2 + (1 / 3 : ℝ) * X.trace ^ 2 := by
    linarith only [hpyth1, hpyth2]
  have hinner := min_weighted_three (a := b₁) (b := b₂) (c := 3 * b₃)
    (sq_nonneg ‖Elasticity.deviatoric (Matrix.infinitesimalStrain X)‖)
    (sq_nonneg ‖Matrix.infinitesimalRotation X‖) (by positivity : 0 ≤ (1 / 3 : ℝ) * X.trace ^ 2)
  have hc_nonneg : 0 ≤ μ * Lc ^ 2 := mul_nonneg hμ (sq_nonneg Lc)
  have hW : curvEnergy μ Lc b₁ b₂ b₃ X = (μ * Lc ^ 2) *
      (b₁ * ‖Elasticity.deviatoric (Matrix.infinitesimalStrain X)‖ ^ 2 +
        b₂ * ‖Matrix.infinitesimalRotation X‖ ^ 2 + (3 * b₃) * ((1 / 3 : ℝ) * X.trace ^ 2)) := by
    rw [curvEnergy_def]; ring
  rw [curvMinEig_def, curvMaxEig_def, hW, hnorm]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left hinner.1 hc_nonneg],
    by linarith only [mul_le_mul_of_nonneg_left hinner.2 hc_nonneg]⟩

/-- Cauchy–Schwarz inequality for the Cosserat shell bilinear form `𝒲_shell`. -/
theorem shellEnergyBilin_sq_le {μ lam μc : ℝ} (hμ : 0 ≤ μ) (hμc : 0 ≤ μc)
    (hlm : 0 ≤ 2 * lam + μ) (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    (shellEnergyBilin μ lam μc X Y) ^ 2 ≤ shellEnergy μ lam μc X * shellEnergy μ lam μc Y := by
  refine quad_cs_of_discrim (shellEnergy_nonneg hμ hμc hlm X) fun t ↦ ?_
  have hquad : shellEnergy μ lam μc (t • X + Y) = shellEnergy μ lam μc X * t ^ 2 +
      2 * shellEnergyBilin μ lam μc X Y * t + shellEnergy μ lam μc Y := by
    rw [← shellEnergyBilin_self, shellEnergyBilin_add_left, shellEnergyBilin_add_right,
      shellEnergyBilin_add_right, shellEnergyBilin_smul_left, shellEnergyBilin_smul_right,
      shellEnergyBilin_smul_left, shellEnergyBilin_smul_right, shellEnergyBilin_symm μ lam μc Y X,
      shellEnergyBilin_self, shellEnergyBilin_self]; ring
  rw [← hquad]; exact shellEnergy_nonneg hμ hμc hlm (t • X + Y)

private lemma abs_shellEnergyBilin_le {μ lam μc : ℝ} (hμ : 0 ≤ μ) (hμc : 0 ≤ μc)
    (hlm : 0 ≤ 2 * lam + μ) (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    |shellEnergyBilin μ lam μc X Y| ≤
      √(shellEnergy μ lam μc X) * √(shellEnergy μ lam μc Y) := by
  have hX := shellEnergy_nonneg hμ hμc hlm X
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hX]
  exact Real.sqrt_le_sqrt (shellEnergyBilin_sq_le hμ hμc hlm X Y)

end EigenvalueBounds

/-! ### 4. $O(h^5)$ and $O(h^3)$ Shell Energy Densities and Bilinear Forms -/

section ShellEnergiesH5H3

/-- Membrane part `W_memb(E)` of the $O(h^5)$ Cosserat shell energy density. -/
noncomputable def shellMembEnergy (μ lam μc h K : ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (h + K * h ^ 3 / 12) * shellEnergy μ lam μc E
theorem shellMembEnergy_def (μ lam μc h K : ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) :
    shellMembEnergy μ lam μc h K E = (h + K * h ^ 3 / 12) * shellEnergy μ lam μc E := by rfl

/-- Membrane–bending coupling part `W_memb,bend(E, Kmat)` of the $O(h^5)$ shell energy density. -/
noncomputable def shellMembBendEnergy (μ lam μc h K H : ℝ)
    (B C E Kmat : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  let S := E * B + C * Kmat
  (h ^ 3 / 12 - K * h ^ 5 / 80) * shellEnergy μ lam μc S -
    (h ^ 3 / 3) * H * shellEnergyBilin μ lam μc E S +
    (h ^ 3 / 6) * shellEnergyBilin μ lam μc E (S * B) + (h ^ 5 / 80) * mpEnergy μ lam μc (S * B)
theorem shellMembBendEnergy_def (μ lam μc h K H : ℝ) (B C E Kmat : Matrix (Fin 3) (Fin 3) ℝ) :
    shellMembBendEnergy μ lam μc h K H B C E Kmat = let S := E * B + C * Kmat
      (h ^ 3 / 12 - K * h ^ 5 / 80) * shellEnergy μ lam μc S - (h ^ 3 / 3) * H *
        shellEnergyBilin μ lam μc E S + (h ^ 3 / 6) * shellEnergyBilin μ lam μc E (S * B) +
        (h ^ 5 / 80) * mpEnergy μ lam μc (S * B) := by rfl

/-- Bending–curvature part `W_bend,curv(Kmat)` of the $O(h^5)$ shell energy density. -/
noncomputable def shellBendCurvEnergy (μ Lc b₁ b₂ b₃ h K : ℝ)
    (B Kmat : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (h - K * h ^ 3 / 12) * curvEnergy μ Lc b₁ b₂ b₃ Kmat +
    (h ^ 3 / 12 - K * h ^ 5 / 80) * curvEnergy μ Lc b₁ b₂ b₃ (Kmat * B) +
    (h ^ 5 / 80) * curvEnergy μ Lc b₁ b₂ b₃ (Kmat * B ^ 2)
theorem shellBendCurvEnergy_def (μ Lc b₁ b₂ b₃ h K : ℝ) (B Kmat : Matrix (Fin 3) (Fin 3) ℝ) :
    shellBendCurvEnergy μ Lc b₁ b₂ b₃ h K B Kmat =
      (h - K * h ^ 3 / 12) * curvEnergy μ Lc b₁ b₂ b₃ Kmat +
        (h ^ 3 / 12 - K * h ^ 5 / 80) * curvEnergy μ Lc b₁ b₂ b₃ (Kmat * B) +
        (h ^ 5 / 80) * curvEnergy μ Lc b₁ b₂ b₃ (Kmat * B ^ 2) := by rfl

/-- Total $O(h^5)$ Cosserat shell energy density `W(E, Kmat)`. -/
noncomputable def shellEnergyH5 (μ lam μc Lc b₁ b₂ b₃ h K H : ℝ)
    (B C E Kmat : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  shellMembEnergy μ lam μc h K E + shellMembBendEnergy μ lam μc h K H B C E Kmat +
    shellBendCurvEnergy μ Lc b₁ b₂ b₃ h K B Kmat
theorem shellEnergyH5_def (μ lam μc Lc b₁ b₂ b₃ h K H : ℝ)
    (B C E Kmat : Matrix (Fin 3) (Fin 3) ℝ) :
    shellEnergyH5 μ lam μc Lc b₁ b₂ b₃ h K H B C E Kmat = shellMembEnergy μ lam μc h K E +
      shellMembBendEnergy μ lam μc h K H B C E Kmat +
      shellBendCurvEnergy μ Lc b₁ b₂ b₃ h K B Kmat := by rfl

/-- Symmetric bilinear integrand of the $O(h^5)$ Cosserat shell weak form. -/
noncomputable def shellEnergyBilinH5 (μ lam μc Lc b₁ b₂ b₃ h K H : ℝ)
    (B C E₁ K₁ E₂ K₂ : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  let S₁ := E₁ * B + C * K₁; let S₂ := E₂ * B + C * K₂
  (h + K * h ^ 3 / 12) * shellEnergyBilin μ lam μc E₁ E₂ +
    (h ^ 3 / 12 - K * h ^ 5 / 80) * shellEnergyBilin μ lam μc S₁ S₂ -
    (h ^ 3 / 6) * H * shellEnergyBilin μ lam μc E₁ S₂ -
    (h ^ 3 / 6) * H * shellEnergyBilin μ lam μc E₂ S₁ +
    (h ^ 3 / 12) * shellEnergyBilin μ lam μc E₁ (S₂ * B) +
    (h ^ 3 / 12) * shellEnergyBilin μ lam μc E₂ (S₁ * B) +
    (h ^ 5 / 80) * mpEnergyBilin μ lam μc (S₁ * B) (S₂ * B) +
    (h - K * h ^ 3 / 12) * curvEnergyBilin μ Lc b₁ b₂ b₃ K₁ K₂ +
    (h ^ 3 / 12 - K * h ^ 5 / 80) * curvEnergyBilin μ Lc b₁ b₂ b₃ (K₁ * B) (K₂ * B) +
    (h ^ 5 / 80) * curvEnergyBilin μ Lc b₁ b₂ b₃ (K₁ * B ^ 2) (K₂ * B ^ 2)
theorem shellEnergyBilinH5_def (μ lam μc Lc b₁ b₂ b₃ h K H : ℝ)
    (B C E₁ K₁ E₂ K₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    shellEnergyBilinH5 μ lam μc Lc b₁ b₂ b₃ h K H B C E₁ K₁ E₂ K₂ =
      let S₁ := E₁ * B + C * K₁; let S₂ := E₂ * B + C * K₂
      (h + K * h ^ 3 / 12) * shellEnergyBilin μ lam μc E₁ E₂ +
        (h ^ 3 / 12 - K * h ^ 5 / 80) * shellEnergyBilin μ lam μc S₁ S₂ -
        (h ^ 3 / 6) * H * shellEnergyBilin μ lam μc E₁ S₂ -
        (h ^ 3 / 6) * H * shellEnergyBilin μ lam μc E₂ S₁ +
        (h ^ 3 / 12) * shellEnergyBilin μ lam μc E₁ (S₂ * B) +
        (h ^ 3 / 12) * shellEnergyBilin μ lam μc E₂ (S₁ * B) +
        (h ^ 5 / 80) * mpEnergyBilin μ lam μc (S₁ * B) (S₂ * B) +
        (h - K * h ^ 3 / 12) * curvEnergyBilin μ Lc b₁ b₂ b₃ K₁ K₂ +
        (h ^ 3 / 12 - K * h ^ 5 / 80) * curvEnergyBilin μ Lc b₁ b₂ b₃ (K₁ * B) (K₂ * B) +
        (h ^ 5 / 80) * curvEnergyBilin μ Lc b₁ b₂ b₃ (K₁ * B ^ 2) (K₂ * B ^ 2) := by rfl

theorem shellEnergyBilinH5_symm (μ lam μc Lc b₁ b₂ b₃ h K H : ℝ)
    (B C E₁ K₁ E₂ K₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    shellEnergyBilinH5 μ lam μc Lc b₁ b₂ b₃ h K H B C E₁ K₁ E₂ K₂ =
      shellEnergyBilinH5 μ lam μc Lc b₁ b₂ b₃ h K H B C E₂ K₂ E₁ K₁ := by
  simp only [shellEnergyBilinH5_def]
  rw [shellEnergyBilin_symm μ lam μc E₁ E₂,
    shellEnergyBilin_symm μ lam μc (E₁ * B + C * K₁) (E₂ * B + C * K₂),
    mpEnergyBilin_symm μ lam μc ((E₁ * B + C * K₁) * B) ((E₂ * B + C * K₂) * B),
    curvEnergyBilin_symm μ Lc b₁ b₂ b₃ K₁ K₂, curvEnergyBilin_symm μ Lc b₁ b₂ b₃ (K₁ * B) (K₂ * B),
    curvEnergyBilin_symm μ Lc b₁ b₂ b₃ (K₁ * B ^ 2) (K₂ * B ^ 2)]; ring
theorem shellEnergyBilinH5_add_left (μ lam μc Lc b₁ b₂ b₃ h K H : ℝ)
    (B C E₁ E₁' K₁ K₁' E₂ K₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    shellEnergyBilinH5 μ lam μc Lc b₁ b₂ b₃ h K H B C (E₁ + E₁') (K₁ + K₁') E₂ K₂ =
      shellEnergyBilinH5 μ lam μc Lc b₁ b₂ b₃ h K H B C E₁ K₁ E₂ K₂ +
        shellEnergyBilinH5 μ lam μc Lc b₁ b₂ b₃ h K H B C E₁' K₁' E₂ K₂ := by
  simp only [shellEnergyBilinH5_def, add_mul, mul_add, shellEnergyBilin_add_left,
    shellEnergyBilin_add_right, mpEnergyBilin_add_left, mpEnergyBilin_add_right,
    curvEnergyBilin_add_left]; ring
theorem shellEnergyBilinH5_add_right (μ lam μc Lc b₁ b₂ b₃ h K H : ℝ)
    (B C E₁ K₁ E₂ E₂' K₂ K₂' : Matrix (Fin 3) (Fin 3) ℝ) :
    shellEnergyBilinH5 μ lam μc Lc b₁ b₂ b₃ h K H B C E₁ K₁ (E₂ + E₂') (K₂ + K₂') =
      shellEnergyBilinH5 μ lam μc Lc b₁ b₂ b₃ h K H B C E₁ K₁ E₂ K₂ +
        shellEnergyBilinH5 μ lam μc Lc b₁ b₂ b₃ h K H B C E₁ K₁ E₂' K₂' := by
  rw [shellEnergyBilinH5_symm, shellEnergyBilinH5_add_left,
    shellEnergyBilinH5_symm μ lam μc Lc b₁ b₂ b₃ h K H B C E₂ K₂ E₁ K₁,
    shellEnergyBilinH5_symm μ lam μc Lc b₁ b₂ b₃ h K H B C E₂' K₂' E₁ K₁]
theorem shellEnergyBilinH5_smul_left (μ lam μc Lc b₁ b₂ b₃ h K H c : ℝ)
    (B C E₁ K₁ E₂ K₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    shellEnergyBilinH5 μ lam μc Lc b₁ b₂ b₃ h K H B C (c • E₁) (c • K₁) E₂ K₂ =
      c * shellEnergyBilinH5 μ lam μc Lc b₁ b₂ b₃ h K H B C E₁ K₁ E₂ K₂ := by
  have hS : (c • E₁) * B + C * (c • K₁) = c • (E₁ * B + C * K₁) := by
    simp only [smul_mul_assoc, mul_smul_comm, smul_add]
  simp only [shellEnergyBilinH5_def]; rw [hS]
  simp only [smul_mul_assoc, shellEnergyBilin_smul_left, shellEnergyBilin_smul_right,
    mpEnergyBilin_smul_left, curvEnergyBilin_smul_left]; ring
theorem shellEnergyBilinH5_smul_right (μ lam μc Lc b₁ b₂ b₃ h K H c : ℝ)
    (B C E₁ K₁ E₂ K₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    shellEnergyBilinH5 μ lam μc Lc b₁ b₂ b₃ h K H B C E₁ K₁ (c • E₂) (c • K₂) =
      c * shellEnergyBilinH5 μ lam μc Lc b₁ b₂ b₃ h K H B C E₁ K₁ E₂ K₂ := by
  rw [shellEnergyBilinH5_symm, shellEnergyBilinH5_smul_left, shellEnergyBilinH5_symm]
@[simp, grind =] theorem shellEnergyBilinH5_zero_left (μ lam μc Lc b₁ b₂ b₃ h K H : ℝ)
    (B C E₂ K₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    shellEnergyBilinH5 μ lam μc Lc b₁ b₂ b₃ h K H B C 0 0 E₂ K₂ = 0 := by
  simpa using shellEnergyBilinH5_smul_left μ lam μc Lc b₁ b₂ b₃ h K H 0 B C 0 0 E₂ K₂
@[simp, grind =] theorem shellEnergyBilinH5_zero_right (μ lam μc Lc b₁ b₂ b₃ h K H : ℝ)
    (B C E₁ K₁ : Matrix (Fin 3) (Fin 3) ℝ) :
    shellEnergyBilinH5 μ lam μc Lc b₁ b₂ b₃ h K H B C E₁ K₁ 0 0 = 0 := by
  rw [shellEnergyBilinH5_symm, shellEnergyBilinH5_zero_left]
@[simp, grind =] theorem shellEnergyBilinH5_self (μ lam μc Lc b₁ b₂ b₃ h K H : ℝ)
    (B C E Kmat : Matrix (Fin 3) (Fin 3) ℝ) :
    shellEnergyBilinH5 μ lam μc Lc b₁ b₂ b₃ h K H B C E Kmat E Kmat =
      shellEnergyH5 μ lam μc Lc b₁ b₂ b₃ h K H B C E Kmat := by
  simp only [shellEnergyBilinH5_def, shellEnergyH5_def, shellMembEnergy_def,
    shellMembBendEnergy_def, shellBendCurvEnergy_def, shellEnergyBilin_self, mpEnergyBilin_self,
    curvEnergyBilin_self]; ring

/-- Truncated $O(h^3)$ Cosserat shell energy density `W^(h^3)(E, Kmat)`. -/
noncomputable def shellEnergyH3 (μ lam μc Lc b₁ b₂ b₃ h K H : ℝ)
    (B C E Kmat : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  let S := E * B + C * Kmat
  (h + K * h ^ 3 / 12) * shellEnergy μ lam μc E + (h ^ 3 / 12) * shellEnergy μ lam μc S -
    (h ^ 3 / 3) * H * shellEnergyBilin μ lam μc E S +
    (h ^ 3 / 6) * shellEnergyBilin μ lam μc E (S * B) +
    (h - K * h ^ 3 / 12) * curvEnergy μ Lc b₁ b₂ b₃ Kmat +
    (h ^ 3 / 12) * curvEnergy μ Lc b₁ b₂ b₃ (Kmat * B)
theorem shellEnergyH3_def (μ lam μc Lc b₁ b₂ b₃ h K H : ℝ)
    (B C E Kmat : Matrix (Fin 3) (Fin 3) ℝ) :
    shellEnergyH3 μ lam μc Lc b₁ b₂ b₃ h K H B C E Kmat = let S := E * B + C * Kmat
      (h + K * h ^ 3 / 12) * shellEnergy μ lam μc E + (h ^ 3 / 12) * shellEnergy μ lam μc S -
        (h ^ 3 / 3) * H * shellEnergyBilin μ lam μc E S + (h ^ 3 / 6) *
        shellEnergyBilin μ lam μc E (S * B) + (h - K * h ^ 3 / 12) *
        curvEnergy μ Lc b₁ b₂ b₃ Kmat + (h ^ 3 / 12) * curvEnergy μ Lc b₁ b₂ b₃ (Kmat * B) := by rfl

/-- Symmetric bilinear integrand of the truncated $O(h^3)$ Cosserat shell weak form. -/
noncomputable def shellEnergyBilinH3 (μ lam μc Lc b₁ b₂ b₃ h K H : ℝ)
    (B C E₁ K₁ E₂ K₂ : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  let S₁ := E₁ * B + C * K₁; let S₂ := E₂ * B + C * K₂
  (h + K * h ^ 3 / 12) * shellEnergyBilin μ lam μc E₁ E₂ +
    (h ^ 3 / 12) * shellEnergyBilin μ lam μc S₁ S₂ -
    (h ^ 3 / 6) * H * shellEnergyBilin μ lam μc E₁ S₂ -
    (h ^ 3 / 6) * H * shellEnergyBilin μ lam μc E₂ S₁ +
    (h ^ 3 / 12) * shellEnergyBilin μ lam μc E₁ (S₂ * B) +
    (h ^ 3 / 12) * shellEnergyBilin μ lam μc E₂ (S₁ * B) +
    (h - K * h ^ 3 / 12) * curvEnergyBilin μ Lc b₁ b₂ b₃ K₁ K₂ +
    (h ^ 3 / 12) * curvEnergyBilin μ Lc b₁ b₂ b₃ (K₁ * B) (K₂ * B)
theorem shellEnergyBilinH3_def (μ lam μc Lc b₁ b₂ b₃ h K H : ℝ)
    (B C E₁ K₁ E₂ K₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    shellEnergyBilinH3 μ lam μc Lc b₁ b₂ b₃ h K H B C E₁ K₁ E₂ K₂ =
      let S₁ := E₁ * B + C * K₁; let S₂ := E₂ * B + C * K₂
      (h + K * h ^ 3 / 12) * shellEnergyBilin μ lam μc E₁ E₂ +
        (h ^ 3 / 12) * shellEnergyBilin μ lam μc S₁ S₂ -
        (h ^ 3 / 6) * H * shellEnergyBilin μ lam μc E₁ S₂ -
        (h ^ 3 / 6) * H * shellEnergyBilin μ lam μc E₂ S₁ +
        (h ^ 3 / 12) * shellEnergyBilin μ lam μc E₁ (S₂ * B) +
        (h ^ 3 / 12) * shellEnergyBilin μ lam μc E₂ (S₁ * B) +
        (h - K * h ^ 3 / 12) * curvEnergyBilin μ Lc b₁ b₂ b₃ K₁ K₂ +
        (h ^ 3 / 12) * curvEnergyBilin μ Lc b₁ b₂ b₃ (K₁ * B) (K₂ * B) := by rfl

theorem shellEnergyBilinH3_symm (μ lam μc Lc b₁ b₂ b₃ h K H : ℝ)
    (B C E₁ K₁ E₂ K₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    shellEnergyBilinH3 μ lam μc Lc b₁ b₂ b₃ h K H B C E₁ K₁ E₂ K₂ =
      shellEnergyBilinH3 μ lam μc Lc b₁ b₂ b₃ h K H B C E₂ K₂ E₁ K₁ := by
  simp only [shellEnergyBilinH3_def]
  rw [shellEnergyBilin_symm μ lam μc E₁ E₂,
    shellEnergyBilin_symm μ lam μc (E₁ * B + C * K₁) (E₂ * B + C * K₂),
    curvEnergyBilin_symm μ Lc b₁ b₂ b₃ K₁ K₂, curvEnergyBilin_symm μ Lc b₁ b₂ b₃ (K₁ * B) (K₂ * B)]
  ring
theorem shellEnergyBilinH3_add_left (μ lam μc Lc b₁ b₂ b₃ h K H : ℝ)
    (B C E₁ E₁' K₁ K₁' E₂ K₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    shellEnergyBilinH3 μ lam μc Lc b₁ b₂ b₃ h K H B C (E₁ + E₁') (K₁ + K₁') E₂ K₂ =
      shellEnergyBilinH3 μ lam μc Lc b₁ b₂ b₃ h K H B C E₁ K₁ E₂ K₂ +
        shellEnergyBilinH3 μ lam μc Lc b₁ b₂ b₃ h K H B C E₁' K₁' E₂ K₂ := by
  simp only [shellEnergyBilinH3_def, add_mul, mul_add, shellEnergyBilin_add_left,
    shellEnergyBilin_add_right, curvEnergyBilin_add_left]; ring
theorem shellEnergyBilinH3_add_right (μ lam μc Lc b₁ b₂ b₃ h K H : ℝ)
    (B C E₁ K₁ E₂ E₂' K₂ K₂' : Matrix (Fin 3) (Fin 3) ℝ) :
    shellEnergyBilinH3 μ lam μc Lc b₁ b₂ b₃ h K H B C E₁ K₁ (E₂ + E₂') (K₂ + K₂') =
      shellEnergyBilinH3 μ lam μc Lc b₁ b₂ b₃ h K H B C E₁ K₁ E₂ K₂ +
        shellEnergyBilinH3 μ lam μc Lc b₁ b₂ b₃ h K H B C E₁ K₁ E₂' K₂' := by
  rw [shellEnergyBilinH3_symm, shellEnergyBilinH3_add_left,
    shellEnergyBilinH3_symm μ lam μc Lc b₁ b₂ b₃ h K H B C E₂ K₂ E₁ K₁,
    shellEnergyBilinH3_symm μ lam μc Lc b₁ b₂ b₃ h K H B C E₂' K₂' E₁ K₁]
theorem shellEnergyBilinH3_smul_left (μ lam μc Lc b₁ b₂ b₃ h K H c : ℝ)
    (B C E₁ K₁ E₂ K₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    shellEnergyBilinH3 μ lam μc Lc b₁ b₂ b₃ h K H B C (c • E₁) (c • K₁) E₂ K₂ =
      c * shellEnergyBilinH3 μ lam μc Lc b₁ b₂ b₃ h K H B C E₁ K₁ E₂ K₂ := by
  have hS : (c • E₁) * B + C * (c • K₁) = c • (E₁ * B + C * K₁) := by
    simp only [smul_mul_assoc, mul_smul_comm, smul_add]
  simp only [shellEnergyBilinH3_def]; rw [hS]
  simp only [smul_mul_assoc, shellEnergyBilin_smul_left, shellEnergyBilin_smul_right,
    curvEnergyBilin_smul_left]; ring
theorem shellEnergyBilinH3_smul_right (μ lam μc Lc b₁ b₂ b₃ h K H c : ℝ)
    (B C E₁ K₁ E₂ K₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    shellEnergyBilinH3 μ lam μc Lc b₁ b₂ b₃ h K H B C E₁ K₁ (c • E₂) (c • K₂) =
      c * shellEnergyBilinH3 μ lam μc Lc b₁ b₂ b₃ h K H B C E₁ K₁ E₂ K₂ := by
  rw [shellEnergyBilinH3_symm, shellEnergyBilinH3_smul_left, shellEnergyBilinH3_symm]
@[simp, grind =] theorem shellEnergyBilinH3_zero_left (μ lam μc Lc b₁ b₂ b₃ h K H : ℝ)
    (B C E₂ K₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    shellEnergyBilinH3 μ lam μc Lc b₁ b₂ b₃ h K H B C 0 0 E₂ K₂ = 0 := by
  simpa using shellEnergyBilinH3_smul_left μ lam μc Lc b₁ b₂ b₃ h K H 0 B C 0 0 E₂ K₂
@[simp, grind =] theorem shellEnergyBilinH3_zero_right (μ lam μc Lc b₁ b₂ b₃ h K H : ℝ)
    (B C E₁ K₁ : Matrix (Fin 3) (Fin 3) ℝ) :
    shellEnergyBilinH3 μ lam μc Lc b₁ b₂ b₃ h K H B C E₁ K₁ 0 0 = 0 := by
  rw [shellEnergyBilinH3_symm, shellEnergyBilinH3_zero_left]
@[simp, grind =] theorem shellEnergyBilinH3_self (μ lam μc Lc b₁ b₂ b₃ h K H : ℝ)
    (B C E Kmat : Matrix (Fin 3) (Fin 3) ℝ) :
    shellEnergyBilinH3 μ lam μc Lc b₁ b₂ b₃ h K H B C E Kmat E Kmat =
      shellEnergyH3 μ lam μc Lc b₁ b₂ b₃ h K H B C E Kmat := by
  simp only [shellEnergyBilinH3_def, shellEnergyH3_def, shellEnergyBilin_self,
    curvEnergyBilin_self]; ring

end ShellEnergiesH5H3

/-! ### 5. Pointwise Coercivity of $O(h^5)$ and $O(h^3)$ Cosserat Shell Energy Densities -/

section PointwiseCoercivity

private lemma curvature_bounds_from_principal {h K H κ₁ κ₂ α : ℝ}
    (hh : 0 < h) (hκ : h * max |κ₁| |κ₂| < α) (hK : K = κ₁ * κ₂) (hH : 2 * H = κ₁ + κ₂) :
    h ^ 2 * |K| < α ^ 2 ∧ h * |H| < α := by
  set m := max |κ₁| |κ₂|
  have h1 := mul_le_mul_of_nonneg_left (le_max_left |κ₁| |κ₂|) hh.le
  have h2 := mul_le_mul_of_nonneg_left (le_max_right |κ₁| |κ₂|) hh.le
  have hK_abs : h ^ 2 * |K| ≤ (h * m) ^ 2 := by
    rw [hK, abs_mul, show h ^ 2 * (|κ₁| * |κ₂|) = (h * |κ₁|) * (h * |κ₂|) by ring, sq]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have h2H : |2 * H| ≤ 2 * m := by
    rw [hH]; exact (abs_add_le κ₁ κ₂).trans
      (by linarith [le_max_left |κ₁| |κ₂|, le_max_right |κ₁| |κ₂|])
  have hH' : |H| ≤ m := by rw [abs_mul, abs_of_pos two_pos] at h2H; linarith
  exact ⟨lt_of_le_of_lt hK_abs (pow_lt_pow_left₀ hκ (by positivity) two_ne_zero),
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hH' hh.le) hκ⟩

private lemma curv_eleven_twelfths_bound {h K c₂ nK cK : ℝ} (hh : 0 < h) (hc₂ : 0 ≤ c₂)
    (hnK : 0 ≤ nK) (hcK : c₂ * nK ≤ cK) (hK1 : h ^ 2 * K < 1) :
    (11 / 12 : ℝ) * h * c₂ * nK ≤ (h - K * h ^ 3 / 12) * cK := by
  have ha := mul_le_mul_of_nonneg_left hcK (by positivity : 0 ≤ 11 / 12 * h)
  have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by linarith only [hK1] : (11 / 12 : ℝ) ≤ 1 - h ^ 2 * K / 12) hh.le)
    (le_trans (mul_nonneg hc₂ hnK) hcK)
  have heq1 : (11 / 12 : ℝ) * h * cK = h * (11 / 12) * cK := by ring
  have heq2 : (h - K * h ^ 3 / 12) * cK = h * (1 - h ^ 2 * K / 12) * cK := by ring
  linarith only [ha, hb, heq1, heq2]

private lemma cross_H_scalar_bound {h H bnd wE wS bES : ℝ} (hh : 0 < h)
    (hH : h * |H| < bnd) (hb : |bES| ≤ √wE * √wS) :
    -(h * ((bnd / 3) * √wE * (h * √wS))) ≤ -(h ^ 3 / 3) * H * bES := by
  have hH_abs : |h * H| ≤ bnd :=
    (by simpa only [abs_mul, abs_of_pos hh] using hH : |h * H| < bnd).le
  have h1 := mul_le_mul hH_abs hb (abs_nonneg _) (by linarith [abs_nonneg (h * H)])
  rw [← abs_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp h1).2 (by positivity : 0 ≤ h ^ 2 / 3)
  have hL : h ^ 2 / 3 * (bnd * (√wE * √wS)) = h * ((bnd / 3) * √wE * (h * √wS)) := by ring
  have hR : h ^ 2 / 3 * (h * H * bES) = (h ^ 3 / 3) * H * bES := by ring
  linarith only [h2, hL, hR]

private lemma propcoerh5_scalar_core
    {h K H α c₀ c₂ nE nS nK wE wS wSB mpSB bES bESB cK cKB cKB2 : ℝ}
    (hh : 0 < h) (hα_one : α ^ 2 < 1) (hc₂ : 0 ≤ c₂)
    (hK_lt : h ^ 2 * |K| < α ^ 2) (hH_lt : h * |H| < α)
    (hp : 0 < 4 / 9 - α ^ 2 / 12) (hq : 0 < 1 / 12 - α ^ 2 / 80)
    (hdet : 0 < (4 / 9 - α ^ 2 / 12) * (1 / 12 - α ^ 2 / 80) - (α / 6) ^ 2)
    (hnE : 0 ≤ nE) (hnS : 0 ≤ nS) (hnK : 0 ≤ nK)
    (hwE : 0 ≤ wE) (hwS : 0 ≤ wS) (hwSB : 0 ≤ wSB) (hmp : wSB ≤ mpSB)
    (hbES : |bES| ≤ √wE * √wS) (hbESB : |bESB| ≤ √wE * √wSB)
    (hcE : c₀ * nE ≤ wE) (hcS : c₀ * nS ≤ wS) (hcK : c₂ * nK ≤ cK)
    (hcKB : 0 ≤ cKB) (hcKB2 : 0 ≤ cKB2) :
    let p := 4 / 9 - α ^ 2 / 12; let q := 1 / 12 - α ^ 2 / 80
    let δ := (p * q - (α / 6) ^ 2) / (p + q)
    min (h * δ * c₀) (min (h ^ 3 * δ * c₀) ((11 / 12 : ℝ) * h * c₂)) * (nE + nS + nK) ≤
      (h + K * h ^ 3 / 12) * wE + ((h ^ 3 / 12 - K * h ^ 5 / 80) * wS -
        (h ^ 3 / 3) * H * bES + (h ^ 3 / 6) * bESB + (h ^ 5 / 80) * mpSB) +
        ((h - K * h ^ 3 / 12) * cK + (h ^ 3 / 12 - K * h ^ 5 / 80) * cKB +
          (h ^ 5 / 80) * cKB2) := by
  intro p q δ
  have hK_bnd : -α ^ 2 < h ^ 2 * K ∧ h ^ 2 * K < α ^ 2 :=
    abs_lt.mp (by simpa only [abs_mul, abs_of_pos (sq_pos_of_pos hh)] using hK_lt)
  have hδ : 0 < δ := div_pos hdet (add_pos hp hq)
  set A := √wE; set Bs := h * √wS; set Cs := h ^ 2 * √wSB
  have hA2 : A ^ 2 = wE := Real.sq_sqrt hwE
  have hB2 : Bs ^ 2 = h ^ 2 * wS := by rw [mul_pow, Real.sq_sqrt hwS]
  have hcross1 : -(h * (2 * (α / 6) * A * Bs)) ≤ -(h ^ 3 / 3) * H * bES := by
    have hc := cross_H_scalar_bound hh hH_lt hbES
    rw [show h * ((α / 3) * A * Bs) = h * (2 * (α / 6) * A * Bs) by ring] at hc; exact hc
  have hcross2 : -(h * (5 / 9 * A ^ 2)) ≤ (h ^ 3 / 6) * bESB + (h ^ 5 / 80) * mpSB := by
    have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hbESB).1 (by positivity : 0 ≤ h ^ 3 / 6)
    have h2 := mul_le_mul_of_nonneg_left hmp (by positivity : 0 ≤ h ^ 5 / 80)
    have hsq := mul_le_mul_of_nonneg_left (sq_nonneg (Cs - 20 / 3 * A)) hh.le
    calc -(h * (5 / 9 * A ^ 2)) ≤ -(h * (5 / 9 * A ^ 2)) + h * (Cs - 20 / 3 * A) ^ 2 / 80 := by
          linarith only [hsq]
      _ = -(h ^ 3 / 6) * (A * √wSB) + (h ^ 5 / 80) * wSB := by
          dsimp only [Cs]; ring_nf; rw [Real.sq_sqrt hwSB]
      _ ≤ (h ^ 3 / 6) * bESB + (h ^ 5 / 80) * mpSB := by linarith only [h1, h2]
  have hm1 : h * ((1 - α ^ 2 / 12) * A ^ 2) ≤ (h + K * h ^ 3 / 12) * wE := by
    have hcf := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith only [hK_bnd.1] : 1 - α ^ 2 / 12 ≤ 1 + h ^ 2 * K / 12) hh.le) hwE
    rw [hA2]; linarith only [hcf]
  have hm2 : h * (q * Bs ^ 2) ≤ (h ^ 3 / 12 - K * h ^ 5 / 80) * wS := by
    have hcf := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by dsimp only [q]; linarith only [hK_bnd.2] : q ≤ 1 / 12 - h ^ 2 * K / 80)
      (by positivity : 0 ≤ h ^ 3)) hwS
    rw [hB2]; linarith only [hcf]
  have hq2 := mul_le_mul_of_nonneg_left (quad_two_lower_bound hp hq hdet (A := A) (B := Bs)) hh.le
  have hn1 := mul_le_mul_of_nonneg_left hcE (mul_nonneg hh.le hδ.le)
  have hn2 := mul_le_mul_of_nonneg_left hcS (by positivity : 0 ≤ h ^ 3 * δ)
  have hcurv1 := curv_eleven_twelfths_bound (K := K) hh hc₂ hnK hcK
    (by linarith only [hK_bnd.2, hα_one])
  have hcKB_coef : 0 ≤ h ^ 3 / 12 - K * h ^ 5 / 80 := by
    rw [show h ^ 3 / 12 - K * h ^ 5 / 80 = h ^ 3 * (1 / 12 - h ^ 2 * K / 80) by ring]
    exact mul_nonneg (by positivity) (by linarith only [hK_bnd.2, hα_one])
  have hcurv2 : 0 ≤ (h ^ 3 / 12 - K * h ^ 5 / 80) * cKB := mul_nonneg hcKB_coef hcKB
  have hcurv3 : 0 ≤ (h ^ 5 / 80) * cKB2 := mul_nonneg (by positivity) hcKB2
  have hm3 := (min_weighted_three (a := h * δ * c₀) (b := h ^ 3 * δ * c₀)
    (c := (11 / 12 : ℝ) * h * c₂) hnE hnS hnK).1
  have hsplit : h * (δ * (A ^ 2 + Bs ^ 2)) = h * δ * wE + h ^ 3 * δ * wS := by
    rw [hA2, hB2]; ring
  have hp_split : h * ((4 / 9 - α ^ 2 / 12) * A ^ 2 - 2 * (α / 6) * A * Bs + q * Bs ^ 2) =
      h * ((1 - α ^ 2 / 12) * A ^ 2) - h * (5 / 9 * A ^ 2) -
        h * (2 * (α / 6) * A * Bs) + h * (q * Bs ^ 2) := by ring
  have hδ_eq : ((4 / 9 - α ^ 2 / 12) * (1 / 12 - α ^ 2 / 80) - (α / 6) ^ 2) /
      (4 / 9 - α ^ 2 / 12 + (1 / 12 - α ^ 2 / 80)) = δ := rfl
  have hq_eq : 1 / 12 - α ^ 2 / 80 = q := rfl
  rw [hδ_eq, hq_eq] at hq2
  linarith only [hq2, hp_split, hsplit, hcross1, hcross2, hm1, hm2, hn1, hn2, hcurv1, hcurv2,
    hcurv3, hm3]

private lemma coerh3r_i_scalar_core
    {h K α c_min C_max c₂ p q r nE nS nK wE wS wR bER cK cKB : ℝ}
    (hh : 0 < h) (hα : 0 ≤ α) (hC_max : 0 ≤ C_max) (hc₂ : 0 ≤ c₂)
    (hK_lt : h ^ 2 * |K| < α ^ 2) (hp : 0 < p) (hq : 0 < q) (hdet : 0 < p * q - r ^ 2)
    (hp_eq : p = (12 - α ^ 2) / 12) (hq_eq : q = p * c₂) (hr_eq : r = (h * α / 4) * √C_max)
    (hnE : 0 ≤ nE) (hnS : 0 ≤ nS) (hnK : 0 ≤ nK) (hwE : 0 ≤ wE)
    (hbER : |bER| ≤ √wE * √wR) (hwR_le : wR ≤ C_max * (3 * (α / h) * √nK) ^ 2)
    (hcE : c_min * nE ≤ wE) (hcS : c_min * nS ≤ wS) (hcK : c₂ * nK ≤ cK) (hcKB : 0 ≤ cKB) :
    let δ := (p * q - r ^ 2) / (p + q)
    min (h * δ * c_min) (min ((h ^ 3 / 12) * c_min) (h * δ)) * (nE + nS + nK) ≤
      (h - K * h ^ 3 / 12) * wE + (h ^ 3 / 12) * wS + (h ^ 3 / 6) * bER +
        ((h - K * h ^ 3 / 12) * cK + (h ^ 3 / 12) * cKB) := by
  intro δ
  have hK_bnd : -α ^ 2 < h ^ 2 * K ∧ h ^ 2 * K < α ^ 2 :=
    abs_lt.mp (by simpa only [abs_mul, abs_of_pos (sq_pos_of_pos hh)] using hK_lt)
  have hδ : 0 < δ := div_pos hdet (add_pos hp hq)
  set A := √wE; set B := √nK
  have hA2 : A ^ 2 = wE := Real.sq_sqrt hwE
  have hB2 : B ^ 2 = nK := Real.sq_sqrt hnK
  have hsqrtR : √wR ≤ √C_max * (3 * (α / h) * B) := by
    have h1 := Real.sqrt_le_sqrt hwR_le
    rw [Real.sqrt_mul hC_max, Real.sqrt_sq (by positivity)] at h1; exact h1
  have hrem : -(h * (2 * r * A * B)) ≤ (h ^ 3 / 6) * bER := by
    have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hbER).1 (by positivity : 0 ≤ h ^ 3 / 6)
    have hm := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsqrtR (Real.sqrt_nonneg wE)) (by positivity : 0 ≤ h ^ 3 / 6)
    have heq1 : (h ^ 3 / 6) * (A * (√C_max * (3 * (α / h) * B))) = h * (2 * r * A * B) := by
      rw [hr_eq]; field_simp [hh.ne']; ring
    linarith only [h1, hm, heq1]
  have hE_coef : h * p ≤ h - K * h ^ 3 / 12 := by
    rw [show h - K * h ^ 3 / 12 = h * (1 - h ^ 2 * K / 12) by ring]
    exact mul_le_mul_of_nonneg_left (by rw [hp_eq]; linarith only [hK_bnd.2]) hh.le
  have hE_term := mul_le_mul_of_nonneg_right hE_coef hwE
  have hcurv1 : h * (q * B ^ 2) ≤ (h - K * h ^ 3 / 12) * cK := by
    have ha := mul_le_mul_of_nonneg_left hcK (mul_nonneg hh.le hp.le)
    have hb := mul_le_mul_of_nonneg_right hE_coef (le_trans (mul_nonneg hc₂ hnK) hcK)
    rw [hB2, hq_eq]; linarith only [ha, hb]
  have hcurv2 : 0 ≤ (h ^ 3 / 12) * cKB := mul_nonneg (by positivity) hcKB
  have hq2 := mul_le_mul_of_nonneg_left (quad_two_lower_bound hp hq hdet (A := A) (B := B)) hh.le
  have hsplit1 : h * (δ * (A ^ 2 + B ^ 2)) = h * δ * wE + h * δ * nK := by rw [hA2, hB2]; ring
  have hsplit2 : h * (p * A ^ 2 - 2 * r * A * B + q * B ^ 2) =
      h * p * wE - h * (2 * r * A * B) + h * (q * B ^ 2) := by rw [hA2]; ring
  have hn1 := mul_le_mul_of_nonneg_left hcE (mul_nonneg hh.le hδ.le)
  have hn2 := mul_le_mul_of_nonneg_left hcS (by positivity : 0 ≤ h ^ 3 / 12)
  have hm3 := (min_weighted_three (a := h * δ * c_min) (b := (h ^ 3 / 12) * c_min)
    (c := h * δ) hnE hnS hnK).1
  linarith only [hq2, hsplit1, hsplit2, hrem, hE_term, hcurv1, hcurv2, hn1, hn2, hm3]

private lemma coerh3r_ii_scalar_core
    {h K H a c_min c₂ p q r ρ nE nS nK wE wS wSB bES bESB cK cKB : ℝ}
    (hh : 0 < h) (ha_pos : 0 < a) (ha_gt : 1 < a ^ 2) (hc₂ : 0 ≤ c₂) (hρ_nn : 0 ≤ ρ)
    (hK_lt : h ^ 2 * |K| < (1 / a) ^ 2) (hH_lt : h * |H| < 1 / a)
    (hp : 0 < p) (hq : 0 < q) (hdet : 0 < p * q - r ^ 2)
    (hp_eq : p = 1 - 1 / (12 * a ^ 2)) (hq_eq : q = 1 / 12) (hr_eq : r = (2 + √ρ) / (12 * a))
    (hnE : 0 ≤ nE) (hnS : 0 ≤ nS) (hnK : 0 ≤ nK) (hwE : 0 ≤ wE) (hwS : 0 ≤ wS)
    (hbES : |bES| ≤ √wE * √wS) (hbESB : |bESB| ≤ √wE * √wSB)
    (hwSB_le : wSB ≤ ρ * (1 / (h * a)) ^ 2 * wS)
    (hcE : c_min * nE ≤ wE) (hcS : c_min * nS ≤ wS) (hcK : c₂ * nK ≤ cK) (hcKB : 0 ≤ cKB) :
    let δ := (p * q - r ^ 2) / (p + q)
    min (h * δ * c_min) (min (h ^ 3 * δ * c_min) ((11 / 12 : ℝ) * h * c₂)) * (nE + nS + nK) ≤
      (h + K * h ^ 3 / 12) * wE + (h ^ 3 / 12) * wS - (h ^ 3 / 3) * H * bES +
        (h ^ 3 / 6) * bESB + ((h - K * h ^ 3 / 12) * cK + (h ^ 3 / 12) * cKB) := by
  intro δ
  have hK_bnd : -(1 / a) ^ 2 < h ^ 2 * K ∧ h ^ 2 * K < (1 / a) ^ 2 :=
    abs_lt.mp (by simpa only [abs_mul, abs_of_pos (sq_pos_of_pos hh)] using hK_lt)
  have hδ : 0 < δ := div_pos hdet (add_pos hp hq)
  set A := √wE; set Bs := h * √wS
  have hA2 : A ^ 2 = wE := Real.sq_sqrt hwE
  have hB2 : Bs ^ 2 = h ^ 2 * wS := by rw [mul_pow, Real.sq_sqrt hwS]
  have hcross1 := cross_H_scalar_bound hh hH_lt hbES
  have hsqrt_SB : √wSB ≤ √ρ * (1 / (h * a)) * √wS := by
    have h1 := Real.sqrt_le_sqrt hwSB_le
    rw [Real.sqrt_mul (mul_nonneg hρ_nn (sq_nonneg _)), Real.sqrt_mul hρ_nn,
      Real.sqrt_sq (by positivity)] at h1; exact h1
  have hcross2 : -(h * ((√ρ / (6 * a)) * A * Bs)) ≤ (h ^ 3 / 6) * bESB := by
    have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hbESB).1 (by positivity : 0 ≤ h ^ 3 / 6)
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_SB (Real.sqrt_nonneg wE))
      (by positivity : 0 ≤ h ^ 3 / 6)
    have heq : (h ^ 3 / 6) * (A * (√ρ * (1 / (h * a)) * √wS)) = h * ((√ρ / (6 * a)) * A * Bs) := by
      field_simp [hh.ne', ha_pos.ne']; ring
    linarith only [h1, h2, heq]
  have hm1 : h * (p * A ^ 2) ≤ (h + K * h ^ 3 / 12) * wE := by
    have h12 : 1 / (12 * a ^ 2) = (1 / a) ^ 2 / 12 := by ring
    have hp_le : p ≤ 1 + h ^ 2 * K / 12 := by rw [hp_eq]; linarith only [hK_bnd.1, h12]
    have hcf := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp_le hh.le) hwE
    rw [hA2]; linarith only [hcf]
  have hm2 : h * (q * Bs ^ 2) = (h ^ 3 / 12) * wS := by rw [hB2, hq_eq]; ring
  have hsplit1 : h * (δ * (A ^ 2 + Bs ^ 2)) = h * δ * wE + h ^ 3 * δ * wS := by
    rw [hA2, hB2]; ring
  have hsplit2 : h * (p * A ^ 2 - 2 * r * A * Bs + q * Bs ^ 2) =
      h * (p * A ^ 2) - h * ((1 / a / 3) * A * Bs) -
        h * ((√ρ / (6 * a)) * A * Bs) + h * (q * Bs ^ 2) := by
    rw [hr_eq]; field_simp [ha_pos.ne']; ring
  have hq2 := mul_le_mul_of_nonneg_left (quad_two_lower_bound hp hq hdet (A := A) (B := Bs)) hh.le
  have hn1 := mul_le_mul_of_nonneg_left hcE (mul_nonneg hh.le hδ.le)
  have hn2 := mul_le_mul_of_nonneg_left hcS (by positivity : 0 ≤ h ^ 3 * δ)
  have h1a : (1 / a) ^ 2 < 1 := by rw [one_div, inv_pow]; exact inv_lt_one_of_one_lt₀ ha_gt
  have hcurv1 := curv_eleven_twelfths_bound (K := K) hh hc₂ hnK hcK
    (by linarith only [hK_bnd.2, h1a])
  have hcurv2 : 0 ≤ (h ^ 3 / 12) * cKB := mul_nonneg (by positivity) hcKB
  have hm3 := (min_weighted_three (a := h * δ * c_min) (b := h ^ 3 * δ * c_min)
    (c := (11 / 12 : ℝ) * h * c₂) hnE hnS hnK).1
  linarith only [hq2, hsplit1, hsplit2, hcross1, hcross2, hm1, hm2, hn1, hn2, hcurv1, hcurv2, hm3]

/-- Coercivity of the $O(h^5)$ Cosserat shell energy density (`Proposition \ref{propcoerh5}`).
The coercivity constant `a₁ > 0` depends only on `(μ, lam, μc, Lc, b₁, b₂, b₃, h, α)`. -/
theorem propcoerh5_coercive_h5 {μ lam μc Lc b₁ b₂ b₃ h α : ℝ}
    (hμ : 0 < μ) (hμc : 0 < μc) (hlm : 0 < 2 * lam + μ)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (hLc : 0 < Lc) (hh : 0 < h)
    (hα₀ : 0 < α) (hα₁ : α < √(2 / 3 * (29 - √761))) :
    ∃ a₁ > 0, ∀ (K H κ₁ κ₂ : ℝ) (B C E Kmat : Matrix (Fin 3) (Fin 3) ℝ),
      h * max |κ₁| |κ₂| < α → K = κ₁ * κ₂ → 2 * H = κ₁ + κ₂ →
      a₁ * (‖E‖ ^ 2 + ‖E * B + C * Kmat‖ ^ 2 + ‖Kmat‖ ^ 2) ≤
        shellEnergyH5 μ lam μc Lc b₁ b₂ b₃ h K H B C E Kmat := by
  have hden := lam_add_two_mul_pos hμ hlm
  have hc₀ : 0 < min (shellInftyMinEig μ lam) μc := lt_min (shellInftyMinEig_pos hμ hlm) hμc
  have hc₂ : 0 < curvMinEig μ Lc b₁ b₂ b₃ := curvMinEig_pos hμ hLc hb₁ hb₂ hb₃
  have h761_gt : (55 / 2 : ℝ) < √761 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hα_sq_lt_root : α ^ 2 < 2 / 3 * (29 - √761) := by
    simpa [sq] using (Real.lt_sqrt hα₀.le).mp hα₁
  have hα_one : α ^ 2 < 1 := by linarith only [h761_gt, hα_sq_lt_root]
  have hp : 0 < 4 / 9 - α ^ 2 / 12 := by linarith only [hα_one]
  have hq : 0 < 1 / 12 - α ^ 2 / 80 := by linarith only [hα_one]
  have hdet : 0 < (4 / 9 - α ^ 2 / 12) * (1 / 12 - α ^ 2 / 80) - (α / 6) ^ 2 := by
    have hfac : 9 * α ^ 4 - 348 * α ^ 2 + 320 =
        9 * (α ^ 2 - 2 / 3 * (29 - √761)) * (α ^ 2 - 2 / 3 * (29 + √761)) := by
      have hsq : √761 ^ 2 = 761 := Real.sq_sqrt (by norm_num); ring_nf; linarith only [hsq]
    have hpoly : 0 < 9 * α ^ 4 - 348 * α ^ 2 + 320 := by
      rw [hfac]; exact mul_pos_of_neg_of_neg (by linarith only [hα_sq_lt_root])
        (by linarith only [hα_sq_lt_root, Real.sqrt_nonneg 761])
    rw [show (4 / 9 - α ^ 2 / 12) * (1 / 12 - α ^ 2 / 80) - (α / 6) ^ 2 =
      (9 * α ^ 4 - 348 * α ^ 2 + 320) / 8640 by ring]; positivity
  set δ := ((4 / 9 - α ^ 2 / 12) * (1 / 12 - α ^ 2 / 80) - (α / 6) ^ 2) /
    ((4 / 9 - α ^ 2 / 12) + (1 / 12 - α ^ 2 / 80))
  have hδ : 0 < δ := div_pos hdet (add_pos hp hq)
  set c₀ := min (shellInftyMinEig μ lam) μc
  refine ⟨min (h * δ * c₀) (min (h ^ 3 * δ * c₀) ((11 / 12 : ℝ) * h * curvMinEig μ Lc b₁ b₂ b₃)),
    lt_min (by positivity) (lt_min (by positivity) (by positivity)),
    fun K H κ₁ κ₂ B C E Kmat hκ hK hH ↦ ?_⟩
  obtain ⟨hK_lt, hH_lt⟩ := curvature_bounds_from_principal hh hκ hK hH
  set S := E * B + C * Kmat
  have hcore := propcoerh5_scalar_core (nE := ‖E‖ ^ 2) (nS := ‖S‖ ^ 2) (nK := ‖Kmat‖ ^ 2)
    (wE := shellEnergy μ lam μc E) (wS := shellEnergy μ lam μc S)
    (wSB := shellEnergy μ lam μc (S * B)) (mpSB := mpEnergy μ lam μc (S * B))
    (bES := shellEnergyBilin μ lam μc E S) (bESB := shellEnergyBilin μ lam μc E (S * B))
    (cK := curvEnergy μ Lc b₁ b₂ b₃ Kmat) (cKB := curvEnergy μ Lc b₁ b₂ b₃ (Kmat * B))
    (cKB2 := curvEnergy μ Lc b₁ b₂ b₃ (Kmat * B ^ 2))
    hh hα_one hc₂.le hK_lt hH_lt hp hq hdet (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
    (shellEnergy_nonneg hμ.le hμc.le hlm.le E) (shellEnergy_nonneg hμ.le hμc.le hlm.le S)
    (shellEnergy_nonneg hμ.le hμc.le hlm.le (S * B)) (shellEnergy_le_mpEnergy hden (S * B))
    (abs_shellEnergyBilin_le hμ.le hμc.le hlm.le E S)
    (abs_shellEnergyBilin_le hμ.le hμc.le hlm.le E (S * B))
    (shellEnergy_ge_min_eig_mul_norm_sq hden.ne' E) (shellEnergy_ge_min_eig_mul_norm_sq hden.ne' S)
    (curvEnergy_bounds hμ.le Lc b₁ b₂ b₃ Kmat).1 (curvEnergy_nonneg hμ.le hb₁.le hb₂.le hb₃.le _)
    (curvEnergy_nonneg hμ.le hb₁.le hb₂.le hb₃.le _)
  rw [shellEnergyH5_def, shellMembEnergy_def, shellMembBendEnergy_def, shellBendCurvEnergy_def]
  exact hcore

/-- Case (i) coercivity of the truncated $O(h^3)$ Cosserat shell energy density
(`Proposition \ref{coerh3r}` item i). -/
theorem coerh3r_coercive_h3_i {μ lam μc Lc b₁ b₂ b₃ h α : ℝ}
    (hμ : 0 < μ) (hμc : 0 < μc) (hlm : 0 < 2 * lam + μ)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (hLc : 0 < Lc) (hh : 0 < h)
    (hα₀ : 0 < α) (hα₁ : α < 2 * √3)
    (hh_ub : h ^ 2 < ((5 - 2 * √6) * (α ^ 2 - 12) ^ 2 / (4 * α ^ 2)) *
      (curvMinEig μ Lc b₁ b₂ b₃ / max (shellInftyMaxEig μ lam) μc)) :
    ∃ a₁ > 0, ∀ (K H κ₁ κ₂ : ℝ) (B C E Kmat : Matrix (Fin 3) (Fin 3) ℝ),
      h * max |κ₁| |κ₂| < α → K = κ₁ * κ₂ → 2 * H = κ₁ + κ₂ →
      (∀ X, ‖X * B‖ ≤ max |κ₁| |κ₂| * ‖X‖) → (∀ X, ‖C * X‖ ≤ ‖X‖) →
      E * B * B - (2 * H) • (E * B) + K • E = 0 →
      a₁ * (‖E‖ ^ 2 + ‖E * B + C * Kmat‖ ^ 2 + ‖Kmat‖ ^ 2) ≤
        shellEnergyH3 μ lam μc Lc b₁ b₂ b₃ h K H B C E Kmat := by
  have hden := lam_add_two_mul_pos hμ hlm
  have hc_min : 0 < min (shellInftyMinEig μ lam) μc := lt_min (shellInftyMinEig_pos hμ hlm) hμc
  have hC_max : 0 < max (shellInftyMaxEig μ lam) μc :=
    lt_max_of_lt_left (shellInftyMaxEig_pos hμ hlm)
  have hc₂ : 0 < curvMinEig μ Lc b₁ b₂ b₃ := curvMinEig_pos hμ hLc hb₁ hb₂ hb₃
  have hα_sq_lt : α ^ 2 < 12 := by
    have hlt := pow_lt_pow_left₀ hα₁ hα₀.le two_ne_zero
    have hsq : (2 * √3) ^ 2 = 12 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith only [hlt, hsq]
  set C_max := max (shellInftyMaxEig μ lam) μc; set c_min := min (shellInftyMinEig μ lam) μc
  set p := (12 - α ^ 2) / 12; set q := p * curvMinEig μ Lc b₁ b₂ b₃
  set r := (h * α / 4) * √C_max
  have hp : 0 < p := by dsimp only [p]; linarith only [hα_sq_lt]
  have hq : 0 < q := mul_pos hp hc₂
  have hdet : 0 < p * q - r ^ 2 := by
    have h6 : (41 / 18 : ℝ) < √6 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hr_sq : r ^ 2 = (h ^ 2 * α ^ 2 / 16) * C_max := by
      dsimp only [r]; rw [mul_pow, Real.sq_sqrt hC_max.le]; ring
    have hpq : p * q = ((α ^ 2 - 12) ^ 2 / 144) * curvMinEig μ Lc b₁ b₂ b₃ := by
      dsimp only [p, q]; ring
    have hα_sq_pos : 0 < α ^ 2 := sq_pos_of_pos hα₀
    have hh_scaled := mul_lt_mul_of_pos_right hh_ub (mul_pos hα_sq_pos hC_max)
    have hlhs : ((5 - 2 * √6) * (α ^ 2 - 12) ^ 2 / (4 * α ^ 2)) *
        (curvMinEig μ Lc b₁ b₂ b₃ / C_max) * (α ^ 2 * C_max) =
        ((5 - 2 * √6) / 4) * (α ^ 2 - 12) ^ 2 * curvMinEig μ Lc b₁ b₂ b₃ := by
      field_simp [hα_sq_pos.ne', hC_max.ne']
    have hpos_fac : 0 < (α ^ 2 - 12) ^ 2 * curvMinEig μ Lc b₁ b₂ b₃ :=
      mul_pos (sq_pos_of_ne_zero (by linarith only [hα_sq_lt])) hc₂
    have hrhs_le := mul_lt_mul_of_pos_right (by linarith only [h6] : (5 - 2 * √6) / 4 < 1 / 9)
      hpos_fac
    rw [hpq, hr_sq]
    linarith only [hh_scaled, hlhs, hrhs_le,
      show h ^ 2 * α ^ 2 * C_max = h ^ 2 * (α ^ 2 * C_max) by ring]
  set δ := (p * q - r ^ 2) / (p + q)
  have hδ : 0 < δ := div_pos hdet (add_pos hp hq)
  refine ⟨min (h * δ * c_min) (min ((h ^ 3 / 12) * c_min) (h * δ)),
    lt_min (by positivity) (lt_min (by positivity) (by positivity)),
    fun K H κ₁ κ₂ B C E Kmat hκ hK hH hB_op hC_op hCH ↦ ?_⟩
  obtain ⟨hK_lt, _⟩ := curvature_bounds_from_principal hh hκ hK hH
  set m := max |κ₁| |κ₂|; set S := E * B + C * Kmat
  set R := (C * Kmat) * B - (2 * H) • (C * Kmat)
  have hSB_split : S * B - (2 * H) • S = -(K • E) + R := by
    have h1 : S * B - (2 * H) • S = (E * B * B - (2 * H) • (E * B)) + R := by
      dsimp only [S, R]; rw [add_mul, smul_add]; abel
    rw [h1, add_eq_zero_iff_eq_neg.mp hCH]
  have hcross_eq : -(h ^ 3 / 3) * H * shellEnergyBilin μ lam μc E S +
      (h ^ 3 / 6) * shellEnergyBilin μ lam μc E (S * B) =
      -(K * h ^ 3 / 6) * shellEnergy μ lam μc E + (h ^ 3 / 6) * shellEnergyBilin μ lam μc E R := by
    have hlin : (h ^ 3 / 6) * shellEnergyBilin μ lam μc E (S * B - (2 * H) • S) =
        (h ^ 3 / 6) * shellEnergyBilin μ lam μc E (S * B) -
          (h ^ 3 / 3) * H * shellEnergyBilin μ lam μc E S := by
      rw [shellEnergyBilin_sub_right, shellEnergyBilin_smul_right]; ring
    have hrhs : (h ^ 3 / 6) * shellEnergyBilin μ lam μc E (-(K • E) + R) =
        -(K * h ^ 3 / 6) * shellEnergy μ lam μc E +
          (h ^ 3 / 6) * shellEnergyBilin μ lam μc E R := by
      rw [shellEnergyBilin_add_right, ← neg_one_smul ℝ (K • E), shellEnergyBilin_smul_right,
        shellEnergyBilin_smul_right, shellEnergyBilin_self]; ring
    rw [hSB_split] at hlin; linarith only [hlin, hrhs]
  have hR_norm : ‖R‖ ≤ 3 * (α / h) * ‖Kmat‖ := by
    have hm_le : m ≤ α / h := (le_div_iff₀' hh).mpr hκ.le
    have h2H : |2 * H| ≤ 2 * m := by
      rw [hH]; exact (abs_add_le κ₁ κ₂).trans
        (by linarith [le_max_left |κ₁| |κ₂|, le_max_right |κ₁| |κ₂|])
    calc ‖(C * Kmat) * B - (2 * H) • (C * Kmat)‖
        ≤ ‖(C * Kmat) * B‖ + ‖(2 * H) • (C * Kmat)‖ := norm_sub_le _ _
      _ = ‖(C * Kmat) * B‖ + |2 * H| * ‖C * Kmat‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ m * ‖C * Kmat‖ + (2 * m) * ‖C * Kmat‖ :=
          add_le_add (hB_op (C * Kmat)) (mul_le_mul_of_nonneg_right h2H (norm_nonneg _))
      _ = 3 * m * ‖C * Kmat‖ := by ring
      _ ≤ 3 * (α / h) * ‖Kmat‖ :=
          mul_le_mul (by linarith only [hm_le]) (hC_op Kmat) (norm_nonneg _) (by positivity)
  have hWR_le : shellEnergy μ lam μc R ≤ C_max * (3 * (α / h) * √(‖Kmat‖ ^ 2)) ^ 2 := by
    rw [Real.sqrt_sq (norm_nonneg Kmat)]
    exact (shellEnergy_le_max_eig_mul_norm_sq (μc := μc) hden.ne' R).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg R) hR_norm 2) hC_max.le)
  have hcore := coerh3r_i_scalar_core (nE := ‖E‖ ^ 2) (nS := ‖S‖ ^ 2) (nK := ‖Kmat‖ ^ 2)
    (wE := shellEnergy μ lam μc E) (wS := shellEnergy μ lam μc S)
    (wR := shellEnergy μ lam μc R) (bER := shellEnergyBilin μ lam μc E R)
    (cK := curvEnergy μ Lc b₁ b₂ b₃ Kmat) (cKB := curvEnergy μ Lc b₁ b₂ b₃ (Kmat * B))
    hh hα₀.le hC_max.le hc₂.le hK_lt hp hq hdet rfl rfl rfl (sq_nonneg _) (sq_nonneg _)
    (sq_nonneg _) (shellEnergy_nonneg hμ.le hμc.le hlm.le E)
    (abs_shellEnergyBilin_le hμ.le hμc.le hlm.le E R) hWR_le
    (shellEnergy_ge_min_eig_mul_norm_sq hden.ne' E) (shellEnergy_ge_min_eig_mul_norm_sq hden.ne' S)
    (curvEnergy_bounds hμ.le Lc b₁ b₂ b₃ Kmat).1 (curvEnergy_nonneg hμ.le hb₁.le hb₂.le hb₃.le _)
  rw [shellEnergyH3_def]; dsimp only; linarith only [hcore, hcross_eq]

/-- Case (ii) coercivity of the truncated $O(h^3)$ Cosserat shell energy density
(`Proposition \ref{coerh3r}` item ii, without `hC_op`, `hBA_op`, or `hCH`). -/
theorem coerh3r_coercive_h3_ii {μ lam μc Lc b₁ b₂ b₃ h a : ℝ}
    (hμ : 0 < μ) (hμc : 0 < μc) (hlm : 0 < 2 * lam + μ)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (hLc : 0 < Lc) (hh : 0 < h)
    (ha_lb : max (1 + √2 / 2)
      ((1 + √(1 + 3 * (max (shellInftyMaxEig μ lam) μc / min (shellInftyMinEig μ lam) μc))) / 2) <
        a) :
    ∃ a₁ > 0, ∀ (K H κ₁ κ₂ : ℝ) (B C E Kmat : Matrix (Fin 3) (Fin 3) ℝ),
      h * max |κ₁| |κ₂| < 1 / a → K = κ₁ * κ₂ → 2 * H = κ₁ + κ₂ →
      (∀ X, ‖X * B‖ ≤ max |κ₁| |κ₂| * ‖X‖) →
      a₁ * (‖E‖ ^ 2 + ‖E * B + C * Kmat‖ ^ 2 + ‖Kmat‖ ^ 2) ≤
        shellEnergyH3 μ lam μc Lc b₁ b₂ b₃ h K H B C E Kmat := by
  have hden := lam_add_two_mul_pos hμ hlm
  set c_min := min (shellInftyMinEig μ lam) μc; set C_max := max (shellInftyMaxEig μ lam) μc
  have hc_min : 0 < c_min := lt_min (shellInftyMinEig_pos hμ hlm) hμc
  have hC_max : 0 < C_max := lt_max_of_lt_left (shellInftyMaxEig_pos hμ hlm)
  have hc₂ : 0 < curvMinEig μ Lc b₁ b₂ b₃ := curvMinEig_pos hμ hLc hb₁ hb₂ hb₃
  set ρ := C_max / c_min
  have hρ_ge : 1 ≤ ρ := (one_le_div hc_min).mpr
    ((min_le_left _ _).trans ((shellInftyMinEig_le_shellInftyMaxEig μ lam).trans (le_max_left _ _)))
  have h2_gt : (1 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have ha1 : 1 + √2 / 2 < a := lt_of_le_of_lt (le_max_left _ _) ha_lb
  have ha2 : (1 + √(1 + 3 * ρ)) / 2 < a := lt_of_le_of_lt (le_max_right _ _) ha_lb
  have ha_pos : 0 < a := by linarith only [h2_gt, ha1]
  have hquad_a : 1 + 3 * ρ < (2 * a - 1) ^ 2 :=
    (Real.sqrt_lt' (by linarith only [h2_gt, ha1])).mp (by linarith only [ha2])
  have hdet_num : (2 + √ρ) ^ 2 < 12 * a ^ 2 - 1 := by
    have hsqrt_ρ_ge : 1 ≤ √ρ := Real.one_le_sqrt.mpr hρ_ge
    have hsqrt_ρ_sq : √ρ ^ 2 = ρ := Real.sq_sqrt (by linarith only [hρ_ge])
    nlinarith only [hquad_a, h2_gt, ha1, hsqrt_ρ_ge, hsqrt_ρ_sq]
  set p := (1 : ℝ) - 1 / (12 * a ^ 2); set q := (1 : ℝ) / 12; set r := (2 + √ρ) / (12 * a)
  have ha_sq_gt : 1 < a ^ 2 := by nlinarith only [h2_gt, ha1]
  have hp : 0 < p := by
    have hdiv : 1 / (12 * a ^ 2) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith only [ha_sq_gt])
    dsimp only [p]; linarith only [hdiv]
  have hq : 0 < q := by dsimp only [q]; norm_num
  have hdet : 0 < p * q - r ^ 2 := by
    have heq : p * q - r ^ 2 = (12 * a ^ 2 - 1 - (2 + √ρ) ^ 2) / (144 * a ^ 2) := by
      dsimp only [p, q, r]; field_simp [ha_pos.ne']; ring
    rw [heq]; exact div_pos (by linarith only [hdet_num]) (by positivity)
  set δ := (p * q - r ^ 2) / (p + q)
  have hδ : 0 < δ := div_pos hdet (add_pos hp hq)
  refine ⟨min (h * δ * c_min)
      (min (h ^ 3 * δ * c_min) ((11 / 12 : ℝ) * h * curvMinEig μ Lc b₁ b₂ b₃)),
    lt_min (by positivity) (lt_min (by positivity) (by positivity)),
    fun K H κ₁ κ₂ B C E Kmat hκ hK hH hB_op ↦ ?_⟩
  obtain ⟨hK_lt, hH_lt⟩ := curvature_bounds_from_principal hh hκ hK hH
  set m := max |κ₁| |κ₂|; set S := E * B + C * Kmat
  have hm_le : m ≤ 1 / (h * a) := by
    rw [le_div_iff₀' (mul_pos hh ha_pos), mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hκ.le ha_pos.le).trans
      (le_of_eq (div_mul_cancel₀ 1 ha_pos.ne'))
  have hWSB_le : shellEnergy μ lam μc (S * B) ≤ ρ * (1 / (h * a)) ^ 2 * shellEnergy μ lam μc S := by
    have hb1 := shellEnergy_le_max_eig_mul_norm_sq (μc := μc) hden.ne' (S * B)
    have hb2 : ‖S * B‖ ≤ (1 / (h * a)) * ‖S‖ :=
      (hB_op S).trans (mul_le_mul_of_nonneg_right hm_le (norm_nonneg S))
    have hb3 : ‖S * B‖ ^ 2 ≤ (1 / (h * a)) ^ 2 * ‖S‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hb2 2
    have hS_sq : ‖S‖ ^ 2 ≤ shellEnergy μ lam μc S / c_min :=
      (le_div_iff₀ hc_min).mpr
        (by linarith only [shellEnergy_ge_min_eig_mul_norm_sq (μc := μc) hden.ne' S])
    calc shellEnergy μ lam μc (S * B) ≤ C_max * ‖S * B‖ ^ 2 := hb1
      _ ≤ C_max * ((1 / (h * a)) ^ 2 * ‖S‖ ^ 2) := mul_le_mul_of_nonneg_left hb3 hC_max.le
      _ ≤ C_max * ((1 / (h * a)) ^ 2 * (shellEnergy μ lam μc S / c_min)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS_sq (sq_nonneg _)) hC_max.le
      _ = ρ * (1 / (h * a)) ^ 2 * shellEnergy μ lam μc S := by dsimp only [ρ]; ring
  have hcore := coerh3r_ii_scalar_core (nE := ‖E‖ ^ 2) (nS := ‖S‖ ^ 2) (nK := ‖Kmat‖ ^ 2)
    (wE := shellEnergy μ lam μc E) (wS := shellEnergy μ lam μc S)
    (wSB := shellEnergy μ lam μc (S * B)) (bES := shellEnergyBilin μ lam μc E S)
    (bESB := shellEnergyBilin μ lam μc E (S * B)) (cK := curvEnergy μ Lc b₁ b₂ b₃ Kmat)
    (cKB := curvEnergy μ Lc b₁ b₂ b₃ (Kmat * B)) (c_min := c_min)
    hh ha_pos ha_sq_gt hc₂.le (by linarith only [hρ_ge]) hK_lt hH_lt hp hq hdet rfl rfl rfl
    (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (shellEnergy_nonneg hμ.le hμc.le hlm.le E)
    (shellEnergy_nonneg hμ.le hμc.le hlm.le S)
    (abs_shellEnergyBilin_le hμ.le hμc.le hlm.le E S)
    (abs_shellEnergyBilin_le hμ.le hμc.le hlm.le E (S * B)) hWSB_le
    (shellEnergy_ge_min_eig_mul_norm_sq hden.ne' E) (shellEnergy_ge_min_eig_mul_norm_sq hden.ne' S)
    (curvEnergy_bounds hμ.le Lc b₁ b₂ b₃ Kmat).1 (curvEnergy_nonneg hμ.le hb₁.le hb₂.le hb₃.le _)
  rw [shellEnergyH3_def]; simpa only [δ, S, ← add_assoc] using hcore

/-- Combined coercivity of the truncated $O(h^3)$ Cosserat shell energy density
(`Proposition \ref{coerh3r}`). Under either thickness condition (i) or (ii) with uniform
curvature bound `κMax`, there exists `a₁ > 0` independent of `K, H, κ₁, κ₂, B, C, E, Kmat`. -/
theorem coerh3r_coercive_h3 {μ lam μc Lc b₁ b₂ b₃ h κMax : ℝ}
    (hμ : 0 < μ) (hμc : 0 < μc) (hlm : 0 < 2 * lam + μ)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (hLc : 0 < Lc) (hh : 0 < h)
    (hcond :
      (∃ α, 0 < α ∧ α < 2 * √3 ∧ h * κMax < α ∧
        h ^ 2 < ((5 - 2 * √6) * (α ^ 2 - 12) ^ 2 / (4 * α ^ 2)) *
          (curvMinEig μ Lc b₁ b₂ b₃ / max (shellInftyMaxEig μ lam) μc)) ∨
      (∃ a, 0 < a ∧ h * κMax < 1 / a ∧
        max (1 + √2 / 2)
          ((1 + √(1 + 3 * (max (shellInftyMaxEig μ lam) μc /
            min (shellInftyMinEig μ lam) μc))) / 2) < a)) :
    ∃ a₁ > 0, ∀ (K H κ₁ κ₂ : ℝ) (B C E Kmat : Matrix (Fin 3) (Fin 3) ℝ),
      max |κ₁| |κ₂| ≤ κMax → K = κ₁ * κ₂ → 2 * H = κ₁ + κ₂ →
      (∀ X, ‖X * B‖ ≤ max |κ₁| |κ₂| * ‖X‖) → (∀ X, ‖C * X‖ ≤ ‖X‖) →
      E * B * B - (2 * H) • (E * B) + K • E = 0 →
      a₁ * (‖E‖ ^ 2 + ‖E * B + C * Kmat‖ ^ 2 + ‖Kmat‖ ^ 2) ≤
        shellEnergyH3 μ lam μc Lc b₁ b₂ b₃ h K H B C E Kmat := by
  rcases hcond with ⟨α, hα₀, hα₁, hκ_ub, hh_ub⟩ | ⟨a, _, hκ_ub, ha_lb⟩
  · obtain ⟨a₁, ha₁, hcoer⟩ :=
      coerh3r_coercive_h3_i hμ hμc hlm hb₁ hb₂ hb₃ hLc hh hα₀ hα₁ hh_ub
    refine ⟨a₁, ha₁, fun K H κ₁ κ₂ B C E Kmat hκ hK hH hB_op hC_op hCH ↦ ?_⟩
    exact hcoer K H κ₁ κ₂ B C E Kmat
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hκ hh.le) hκ_ub) hK hH hB_op hC_op hCH
  · obtain ⟨a₁, ha₁, hcoer⟩ :=
      coerh3r_coercive_h3_ii hμ hμc hlm hb₁ hb₂ hb₃ hLc hh ha_lb
    refine ⟨a₁, ha₁, fun K H κ₁ κ₂ B C E Kmat hκ hK hH hB_op _ _ ↦ ?_⟩
    exact hcoer K H κ₁ κ₂ B C E Kmat
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hκ hh.le) hκ_ub) hK hH hB_op

end PointwiseCoercivity

/-! ### 6. Non-Vacuity Witness on a Curved Spherical Shell Tensor Tuple -/

section NonVacuityWitness

/-- Joint non-vacuity witness on a unit-sphere shell configuration (`κ₁ = κ₂ = 1`,
`B = diag(1,1,0)`, `C = e₁ ⊗ e₂ - e₂ ⊗ e₁`, `E = diag(1,1,0)`, `Kmat = diag(1,0,0)`): all
hypotheses of `propcoerh5_coercive_h5`, `coerh3r_coercive_h3_i`, `coerh3r_coercive_h3_ii`, and
`coerh3r_coercive_h3` hold simultaneously with strictly positive coercive energies. -/
theorem spherical_shell_coercivity_witness :
    let μ : ℝ := 1; let lam : ℝ := 1; let μc : ℝ := 1; let Lc : ℝ := 1
    let b₁ : ℝ := 1; let b₂ : ℝ := 1; let b₃ : ℝ := 1
    let h : ℝ := 1 / 10; let α : ℝ := 1 / 2; let a : ℝ := 5
    let κ₁ : ℝ := 1; let κ₂ : ℝ := 1; let K : ℝ := κ₁ * κ₂; let H : ℝ := (κ₁ + κ₂) / 2
    let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, 0]
    let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
    let E : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, 0]
    let Kmat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 0, 0]
    E ≠ 0 ∧ B ≠ 0 ∧ Kmat ≠ 0 ∧
    (0 < μ ∧ 0 < μc ∧ 0 < 2 * lam + μ ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < b₃ ∧ 0 < Lc ∧ 0 < h) ∧
    (0 < α ∧ α < √(2 / 3 * (29 - √761)) ∧ h * max |κ₁| |κ₂| < α) ∧
    (α < 2 * √3 ∧ h ^ 2 < ((5 - 2 * √6) * (α ^ 2 - 12) ^ 2 / (4 * α ^ 2)) *
      (curvMinEig μ Lc b₁ b₂ b₃ / max (shellInftyMaxEig μ lam) μc)) ∧
    (0 < a ∧ h * max |κ₁| |κ₂| < 1 / a ∧
      max (1 + √2 / 2) ((1 + √(1 + 3 * (max (shellInftyMaxEig μ lam) μc /
        min (shellInftyMinEig μ lam) μc))) / 2) < a) ∧
    (∀ X, ‖X * B‖ ≤ max |κ₁| |κ₂| * ‖X‖) ∧ (∀ X, ‖C * X‖ ≤ ‖X‖) ∧
    E * B * B - (2 * H) • (E * B) + K • E = 0 ∧
    0 < shellEnergyH5 μ lam μc Lc b₁ b₂ b₃ h K H B C E Kmat ∧
    0 < shellEnergyH3 μ lam μc Lc b₁ b₂ b₃ h K H B C E Kmat := by
  dsimp only
  let B0 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, 0]
  let C0 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  let K0 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 0, 0]
  have hB_ne : B0 ≠ 0 := fun h0 ↦ by have := congrFun (congrFun h0 0) 0; norm_num [B0] at this
  have hK_ne : K0 ≠ 0 := fun h0 ↦ by have := congrFun (congrFun h0 0) 0; norm_num [K0] at this
  have h761 : √761 < (276 / 10 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hα_h5 : (1 / 2 : ℝ) < √(2 / 3 * (29 - √761)) :=
    Real.lt_sqrt_of_sq_lt (by linarith only [h761])
  have h3_gt : (1 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h6_lt : √6 < (249 / 100 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h2_lt : √2 < (3 / 2 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h7_lt : √7 < (3 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hc1_eq : shellInftyMinEig 1 1 = 1 := by rw [shellInftyMinEig_def]; norm_num
  have hC1_eq : shellInftyMaxEig 1 1 = 2 := by rw [shellInftyMaxEig_def]; norm_num
  have hc2_eq : curvMinEig 1 1 1 1 1 = 1 := by rw [curvMinEig_def]; norm_num
  have hmax_a : max (1 + √2 / 2) ((1 + √(1 + 3 * (max (shellInftyMaxEig 1 1) 1 /
      min (shellInftyMinEig 1 1) 1))) / 2) < 5 := by
    rw [hc1_eq, hC1_eq]; have h1 : 1 + 3 * (max (2 : ℝ) 1 / min 1 1) = 7 := by norm_num
    rw [h1]; exact max_lt (by linarith only [h2_lt]) (by linarith only [h7_lt])
  have hB_op : ∀ X : Matrix (Fin 3) (Fin 3) ℝ, ‖X * B0‖ ≤ max |(1 : ℝ)| |1| * ‖X‖ := by
    intro X; rw [show max |(1 : ℝ)| |1| = 1 by norm_num, one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul, Fin.sum_univ_three,
      Matrix.mul_apply, Matrix.diagonal_apply, B0]; norm_num
    refine add_le_add (add_le_add ?_ ?_) ?_ <;>
      linarith [sq_nonneg (X 0 2), sq_nonneg (X 1 2), sq_nonneg (X 2 2)]
  have hC_op : ∀ X : Matrix (Fin 3) (Fin 3) ℝ, ‖C0 * X‖ ≤ ‖X‖ := by
    intro X; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul, Fin.sum_univ_three,
      Matrix.mul_apply, Matrix.of_apply, C0]; norm_num
    linarith [sq_nonneg (X 2 0), sq_nonneg (X 2 1), sq_nonneg (X 2 2)]
  have hCH : B0 * B0 * B0 - (2 * ((1 + 1) / 2 : ℝ)) • (B0 * B0) + ((1 : ℝ) * 1) • B0 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B0] <;> norm_num
  have hh5 : 0 < shellEnergyH5 1 1 1 1 1 1 1 (1 / 10) (1 * 1) ((1 + 1) / 2) B0 C0 B0 K0 := by
    obtain ⟨a₁, ha₁, hcoer⟩ := propcoerh5_coercive_h5 (μ := 1) (lam := 1) (μc := 1)
      (Lc := 1) (b₁ := 1) (b₂ := 1) (b₃ := 1) (h := 1 / 10) (α := 1 / 2)
      one_pos one_pos (by norm_num) one_pos one_pos one_pos one_pos (by norm_num)
      (by norm_num) hα_h5
    have hlow := hcoer (1 * 1) ((1 + 1) / 2) 1 1 B0 C0 B0 K0 (by norm_num) rfl (by ring)
    have hE_pos : 0 < ‖B0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hB_ne)
    have hpos_lhs : 0 < a₁ * (‖B0‖ ^ 2 + ‖B0 * B0 + C0 * K0‖ ^ 2 + ‖K0‖ ^ 2) :=
      mul_pos ha₁ (by positivity)
    linarith only [hlow, hpos_lhs]
  have hh3 : 0 < shellEnergyH3 1 1 1 1 1 1 1 (1 / 10) (1 * 1) ((1 + 1) / 2) B0 C0 B0 K0 := by
    obtain ⟨a₁, ha₁, hcoer⟩ := coerh3r_coercive_h3_ii (μ := 1) (lam := 1) (μc := 1)
      (Lc := 1) (b₁ := 1) (b₂ := 1) (b₃ := 1) (h := 1 / 10) (a := 5)
      one_pos one_pos (by norm_num) one_pos one_pos one_pos one_pos (by norm_num) hmax_a
    have hlow := hcoer (1 * 1) ((1 + 1) / 2) 1 1 B0 C0 B0 K0 (by norm_num) rfl (by ring) hB_op
    have hE_pos : 0 < ‖B0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hB_ne)
    have hpos_lhs : 0 < a₁ * (‖B0‖ ^ 2 + ‖B0 * B0 + C0 * K0‖ ^ 2 + ‖K0‖ ^ 2) :=
      mul_pos ha₁ (by positivity)
    linarith only [hlow, hpos_lhs]
  refine ⟨hB_ne, hB_ne, hK_ne,
    ⟨one_pos, one_pos, by norm_num, one_pos, one_pos, one_pos, one_pos, by norm_num⟩,
    ⟨by norm_num, hα_h5, by norm_num⟩, ⟨by linarith only [h3_gt], ?_⟩,
    ⟨by norm_num, by norm_num, hmax_a⟩, hB_op, hC_op, hCH, hh5, hh3⟩
  rw [hc2_eq, hC1_eq]; norm_num; linarith only [h6_lt]

end NonVacuityWitness

end Papers.arxiv_2208_04574
