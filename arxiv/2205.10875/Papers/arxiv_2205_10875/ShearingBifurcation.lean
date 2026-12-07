module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. R. Rajagopal, Casey Rodriguez, "On an
   elastic strain-limiting special Cosserat rod model", arXiv:2205.10875 (v2),
   https://arxiv.org/abs/2205.10875. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2205_10875.EulerAngles

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tensile Shearing Bifurcation and Multiplicity of Equilibria

This module formalizes the sheared tensile branch of Section 4.2 ("Rod subject to isolated contact
forces", Propositions 4.3 and 4.4) and the boundary-value multiplicity analysis of Section 5.1
("Boundary value problems and stability") of K. R. Rajagopal and Casey Rodriguez,
*"On an elastic strain-limiting special Cosserat rod model"* (`arXiv:2205.10875v2`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_10875.shearedModuli_first_iff_diff_inv_sq_pos`,
  `Papers.arxiv_2205_10875.shearedModuli_diff_inv_sq_pos_iff_eta_sq`,
  `Papers.arxiv_2205_10875.shearedModuli_second_iff_rpow`, and
  `Papers.arxiv_2205_10875.sheared_equilibrium_moduli_necessity`: equivalences and necessity of
  the material-moduli inequalities governing the sheared tensile branch.
- `Papers.arxiv_2205_10875.thrustThreshold`, `Papers.arxiv_2205_10875.shearedDilatationFn`,
  `Papers.arxiv_2205_10875.bifurcationAuxFn`, `Papers.arxiv_2205_10875.bifurcationAngle`, and
  `Papers.arxiv_2205_10875.asymptoticBifurcationAngle`: critical thrust `N_thresh`, reduced
  dilatation maps, unique bifurcation angle `θ̂(N) ∈ (0, π / 2)` for `N > N_thresh`, closed-form
  `p = 2` formula, threshold continuity, and large-thrust limit `θ̂(∞)`.
- `Papers.arxiv_2205_10875.sheared_pure_force_equilibrium_characterization`,
  `Papers.arxiv_2205_10875.shearedThrustConfig`, and
  `Papers.arxiv_2205_10875.shearedThrustEquilibrium`: characterization and explicit construction
  of the sheared tensile equilibrium branch.
- `Papers.arxiv_2205_10875.exists_multiple_equilibria_zero_resultant_couple` and
  `Papers.arxiv_2205_10875.chiralBifurcatingRod`: coexistence of unsheared and sheared
  equilibria under zero resultant contact couple, and a chiral (`ι ≠ 0`) material witness.

## Source correspondence

- Section 4.2 (`Strain_Limited_SCRod.tex`, lines 1001–1216): ,
  , , , Proposition 4.3
  with , , , `p = 2` closed form
  (lines 1071–1082), auxiliary map `f_N` (lines 1089–1137), , and
  Proposition 4.4 (lines 1190–1216).
- Section 5.1 (`Strain_Limited_SCRod.tex`, lines 1363–1372): clamped exclusion versus multiplicity
  under zero resultant contact couple about `o`.

## Formalization Notes

Two typographical slips in intermediate proof display lines of Proposition 4.3
(`Strain_Limited_SCRod.tex`, Section 4.2) do not affect the statement of Proposition 4.3:
1. Line 1107 writes `1 + q(x) ^ (p / 2 - 1) * (1 / ζ ^ 2 - β ^ 2 / det23) * x ^ 2` inside the
   bracket of `f'_N(x)` after factoring `(N ^ (-p) + q(x) ^ (p / 2)) ^ (-1 / p - 1)`; the exact
   factor is `N ^ (-p) + q(x) ^ (p / 2) + q(x) ^ (p / 2 - 1) * (1 / ζ ^ 2 - β ^ 2 / det23) *`
   `x ^ 2` (see `hasDerivAt_bifurcationAuxFn` and
   `exists_printed_bifurcationAuxFn_deriv_counterexample`).
2. Line 1156 writes `β / (β ^ 2 * η ^ 2 - ι ^ 2)` in place of `β ^ 2 / (β ^ 2 * η ^ 2 - ι ^ 2)`.
-/

public section

namespace Papers.arxiv_2205_10875

open Matrix Real InnerProductSpace
open scoped RealInnerProductSpace

/-! ## Sheared Branch Moduli Conditions and Necessity -/

private theorem det23_eq (P : RodMaterialConstants) :
    P.det23 = P.β ^ 2 * P.η ^ 2 - P.ι ^ 2 := rfl

private theorem strictMonoOn_Icc_of_hasDerivAt_pos {a b : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Set.Icc a b, 0 < f' x) : StrictMonoOn f (Set.Icc a b) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  have hsub : Set.Icc x₁ x₂ ⊆ Set.Icc a b := fun z hz ↦ ⟨hx₁.1.trans hz.1, hz.2.trans hx₂.2⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
    (fun z hz ↦ (hf z (hsub hz)).continuousAt.continuousWithinAt)
    (fun z hz ↦ hf z (hsub (Set.Ioo_subset_Icc_self hz)))
  have hdx : 0 < x₂ - x₁ := sub_pos.mpr hlt
  have hmul : 0 < (x₂ - x₁) * f' c := mul_pos hdx (hpos c (hsub (Set.Ioo_subset_Icc_self hc)))
  rw [hslope, mul_div_cancel₀ _ (ne_of_gt hdx)] at hmul
  exact sub_pos.mp hmul

private theorem diff_inv_sq_eq (P : RodMaterialConstants) :
    1 / P.ζ ^ 2 - P.β ^ 2 / P.det23 =
      (P.β ^ 2 / P.det23) * (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1) := by
  have := ne_of_gt P.hβ; have := ne_of_gt P.hζ; have := ne_of_gt P.det23_pos
  field_simp

/-- Equivalence between `0 < det23 / (β ^ 2 * ζ ^ 2) - 1` and `0 < 1 / ζ ^ 2 - β ^ 2 / det23`. -/
theorem shearedModuli_first_iff_diff_inv_sq_pos (P : RodMaterialConstants) :
    0 < P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1 ↔ 0 < 1 / P.ζ ^ 2 - P.β ^ 2 / P.det23 := by
  rw [diff_inv_sq_eq P, mul_pos_iff_of_pos_left (div_pos (sq_pos_of_pos P.hβ) P.det23_pos)]

/-- Equivalence between `0 < 1 / ζ ^ 2 - β ^ 2 / det23` and `ζ ^ 2 + ι ^ 2 / β ^ 2 < η ^ 2`. -/
theorem shearedModuli_diff_inv_sq_pos_iff_eta_sq (P : RodMaterialConstants) :
    0 < 1 / P.ζ ^ 2 - P.β ^ 2 / P.det23 ↔ P.ζ ^ 2 + P.ι ^ 2 / P.β ^ 2 < P.η ^ 2 := by
  have hβ := ne_of_gt P.hβ; have hζ := ne_of_gt P.hζ; have hΔ := ne_of_gt P.det23_pos
  have h1 : 1 / P.ζ ^ 2 - P.β ^ 2 / P.det23 =
      (P.det23 - P.β ^ 2 * P.ζ ^ 2) / (P.ζ ^ 2 * P.det23) := by field_simp
  have h2 : P.η ^ 2 - (P.ζ ^ 2 + P.ι ^ 2 / P.β ^ 2) =
      (P.det23 - P.β ^ 2 * P.ζ ^ 2) / P.β ^ 2 := by rw [det23_eq]; field_simp; ring
  rw [h1, div_pos_iff_of_pos_right (mul_pos (sq_pos_of_pos P.hζ) P.det23_pos),
    ← sub_pos (a := P.η ^ 2), h2, div_pos_iff_of_pos_right (sq_pos_of_pos P.hβ)]

/-- Equivalence between `0 < det23 / (β ^ 2 * ζ ^ 2) - 1` and `ζ ^ 2 + ι ^ 2 / β ^ 2 < η ^ 2`. -/
theorem shearedModuli_first_iff_eta_sq (P : RodMaterialConstants) :
    0 < P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1 ↔ P.ζ ^ 2 + P.ι ^ 2 / P.β ^ 2 < P.η ^ 2 :=
  (shearedModuli_first_iff_diff_inv_sq_pos P).trans (shearedModuli_diff_inv_sq_pos_iff_eta_sq P)

/-- Equivalence between positive- and negative-exponent forms of the second moduli inequality. -/
theorem shearedModuli_second_iff_rpow_neg_half (P : RodMaterialConstants) :
    (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ < P.β / P.det23 ^ (1 / 2 : ℝ) ↔
      (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ < P.β * P.det23 ^ (-(1 / 2 : ℝ)) := by
  rw [rpow_neg (le_of_lt P.det23_pos), ← div_eq_mul_inv]

/-- Under `0 < det23 / (β ^ 2 * ζ ^ 2) - 1`, equivalence between the limiting dilatation bound
and its `p`-th power algebraic form. -/
theorem shearedModuli_second_iff_rpow (P : RodMaterialConstants)
    (h1 : 0 < P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1) :
    (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ < P.β / P.det23 ^ (1 / 2 : ℝ) ↔
      P.β ^ P.p / P.det23 ^ (P.p / 2) <
        (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1) ^ P.p * (P.β ^ (2 * P.p) / P.det23 ^ P.p) := by
  have hd_half : 0 < P.det23 ^ (1 / 2 : ℝ) := rpow_pos_of_pos P.det23_pos _
  have hq : 0 < P.β / P.det23 ^ (1 / 2 : ℝ) := div_pos P.hβ hd_half
  have hqp : (P.β / P.det23 ^ (1 / 2 : ℝ)) ^ P.p = P.β ^ P.p / P.det23 ^ (P.p / 2) := by
    rw [div_rpow (le_of_lt P.hβ) (le_of_lt hd_half), ← rpow_mul (le_of_lt P.det23_pos)]
    congr 2; ring
  have hqp_pos : 0 < P.β ^ P.p / P.det23 ^ (P.p / 2) := hqp ▸ rpow_pos_of_pos hq P.p
  have hqp_sq : (P.β ^ P.p / P.det23 ^ (P.p / 2)) * (P.β ^ P.p / P.det23 ^ (P.p / 2)) =
      P.β ^ (2 * P.p) / P.det23 ^ P.p := by
    rw [div_mul_div_comm, ← rpow_add P.hβ, ← rpow_add P.det23_pos]
    congr 1 <;> congr 1 <;> ring
  rw [inv_eq_one_div, div_lt_iff₀ h1, mul_comm,
    ← rpow_lt_rpow_iff zero_le_one (le_of_lt (mul_pos h1 hq)) P.hp, one_rpow,
    mul_rpow (le_of_lt h1) (le_of_lt hq), hqp, ← mul_lt_mul_iff_left₀ hqp_pos, one_mul,
    mul_assoc, hqp_sq]

/-- Under `0 < det23 / (β ^ 2 * ζ ^ 2) - 1`, equivalence between the second moduli inequality and
`β ^ 2 / det23 < (1 / ζ ^ 2 - β ^ 2 / det23) ^ 2`. -/
theorem shearedModuli_second_iff_sq (P : RodMaterialConstants)
    (h1 : 0 < P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1) :
    (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ < P.β * P.det23 ^ (-(1 / 2 : ℝ)) ↔
      P.β ^ 2 / P.det23 < (1 / P.ζ ^ 2 - P.β ^ 2 / P.det23) ^ 2 := by
  set A := P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1
  set B := P.β ^ 2 / P.det23
  have hB : 0 < B := div_pos (sq_pos_of_pos P.hβ) P.det23_pos
  have hrhs_pos : 0 < P.β * P.det23 ^ (-(1 / 2 : ℝ)) :=
    mul_pos P.hβ (rpow_pos_of_pos P.det23_pos _)
  have hrhs_sq : (P.β * P.det23 ^ (-(1 / 2 : ℝ))) ^ 2 = B := by
    rw [mul_pow, ← rpow_natCast (P.det23 ^ _), ← rpow_mul (le_of_lt P.det23_pos),
      show (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 by norm_num, rpow_neg_one, ← div_eq_mul_inv]
  have hsq_iff : A⁻¹ < P.β * P.det23 ^ (-(1 / 2 : ℝ)) ↔
      (A⁻¹) ^ 2 < (P.β * P.det23 ^ (-(1 / 2 : ℝ))) ^ 2 :=
    ⟨fun hlt ↦ pow_lt_pow_left₀ hlt (inv_nonneg.mpr (le_of_lt h1)) (by decide),
      lt_of_pow_lt_pow_left₀ 2 (le_of_lt hrhs_pos)⟩
  rw [hsq_iff, hrhs_sq, inv_pow, inv_eq_one_div, div_lt_iff₀ (sq_pos_of_pos h1), diff_inv_sq_eq P]
  change 1 < B * A ^ 2 ↔ B < (B * A) ^ 2
  rw [mul_pow, ← mul_lt_mul_iff_right₀ hB, mul_one]
  constructor <;> intro h <;> linarith

/-- Reduced tensile dilatation function along pure-force states `n = N g₃`. -/
noncomputable def shearedDilatationFn (P : RodMaterialConstants) (N θ : ℝ) : ℝ :=
  (1 + ((1 / P.ζ ^ 2) * N ^ 2 * Real.sin θ ^ 2 +
    (P.β ^ 2 / P.det23) * N ^ 2 * Real.cos θ ^ 2) ^ (P.p / 2)) ^ (-(1 / P.p)) *
    (P.β ^ 2 / P.det23) * N * Real.cos θ

/-- Definitional formula for `shearedDilatationFn`. -/
theorem shearedDilatationFn_def (P : RodMaterialConstants) (N θ : ℝ) :
    shearedDilatationFn P N θ =
      (1 + ((1 / P.ζ ^ 2) * N ^ 2 * Real.sin θ ^ 2 +
        (P.β ^ 2 / P.det23) * N ^ 2 * Real.cos θ ^ 2) ^ (P.p / 2)) ^ (-(1 / P.p)) *
        (P.β ^ 2 / P.det23) * N * Real.cos θ := by rfl

private theorem stressQuadForm_pure_force_euler (P : RodMaterialConstants)
    {cfg : RodConfiguration} (eq : RodEquilibrium cfg) {g : Fin 3 → Vec3}
    (hg : IsRightHandedOrthonormalFrame g) (φ θ : ℝ → ℝ) {N s : ℝ}
    (hm : eq.m s = 0) (hn : eq.n s = N • g 2) :
    stressQuadForm P (eulerCoupleM eq g φ θ s) (eulerForceN eq g φ θ s) =
      (1 / P.ζ ^ 2) * N ^ 2 * Real.sin (θ s) ^ 2 +
        (P.β ^ 2 / P.det23) * N ^ 2 * Real.cos (θ s) ^ 2 := by
  have hM0 : eulerCoupleM eq g φ θ s = 0 := by
    funext k; rw [eulerCoupleM_apply, hm, inner_zero_left]; rfl
  rw [hM0, eulerForceN_of_eq_smul_g2 eq hg φ θ hn, stressQuadForm_def]
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    mul_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  ring

/-- Necessity of tensile thrust, positive extension, both moduli inequalities, and the exact
dilatation value for an orientation-preserving pure-force equilibrium with `θ(s) ∈ (0, π / 2)`. -/
theorem sheared_equilibrium_moduli_necessity {P : RodMaterialConstants}
    {cfg : RodConfiguration} {eq : RodEquilibrium cfg}
    (hconst : IsStrainLimitedEquilibrium P cfg eq) (hγ1 : P.γ = 1)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    {N s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) (hm : eq.m s = 0) (hn : eq.n s = N • g 2)
    (hv3_pos : 0 < cfg.strainV s 2) (hθ : θ s ∈ Set.Ioo 0 (Real.pi / 2))
    (hcase2 : cfg.strainV s 2 =
      shearComplianceV P (eq.coupleComp s) (eq.forceComp s) * N * Real.cos (θ s)) :
    0 < N ∧ 0 < cfg.strainV s 2 - 1 ∧ P.ζ ^ 2 + P.ι ^ 2 / P.β ^ 2 < P.η ^ 2 ∧
      (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ < P.β * P.det23 ^ (-(1 / 2 : ℝ)) ∧
      cfg.strainV s 2 - 1 = (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ ∧
      shearedDilatationFn P N (θ s) = (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ := by
  have hcos_pos : 0 < Real.cos (θ s) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hNcos_pos : 0 < N * Real.cos (θ s) :=
    pos_of_mul_pos_right (by linarith [hcase2, hv3_pos] :
      0 < shearComplianceV P (eq.coupleComp s) (eq.forceComp s) * (N * Real.cos (θ s)))
      (le_of_lt (shearComplianceV_pos P _ _))
  have hN_pos : 0 < N := pos_of_mul_pos_left hNcos_pos (le_of_lt hcos_pos)
  have hmc : eq.coupleComp s = 0 := by
    funext k; rw [eq.coupleComp_apply, hm, inner_zero_left]; rfl
  have hfc2 : eq.forceComp s 2 = N * Real.cos (θ s) := by
    simpa using congr_fun (forceComp_of_eq_smul_g2 eq hparam hs hn) 2
  have hv2_const : cfg.strainV s 2 - 1 =
      complianceFactor P (eq.coupleComp s) (eq.forceComp s) *
        (P.β ^ 2 / P.det23) * N * Real.cos (θ s) := by
    have hv2 := congr_fun ((isStrainLimitedEquilibrium_iff P cfg eq).mp hconst s hs).2 2
    rw [strainFromStressV_two, hmc, hfc2] at hv2
    simp only [Pi.zero_apply, mul_zero, zero_add] at hv2
    rw [hmc]
    linarith [show complianceFactor P 0 (eq.forceComp s) * (1 / P.det23) *
        (P.β ^ 2 * (N * Real.cos (θ s))) =
      complianceFactor P 0 (eq.forceComp s) * (P.β ^ 2 / P.det23) * N * Real.cos (θ s) by ring]
  have hv3_sub_pos : 0 < cfg.strainV s 2 - 1 := by
    rw [hv2_const]
    exact mul_pos (mul_pos (mul_pos (complianceFactor_pos P _ _)
      (div_pos (sq_pos_of_pos P.hβ) P.det23_pos)) hN_pos) hcos_pos
  have hratio : cfg.strainV s 2 = (P.det23 / (P.β ^ 2 * P.ζ ^ 2)) * (cfg.strainV s 2 - 1) := by
    conv_lhs => rw [hcase2]
    rw [shearComplianceV_def, hv2_const]
    have := ne_of_gt P.hβ; have := ne_of_gt P.hζ; have := ne_of_gt P.det23_pos
    field_simp
  have hmul_one : (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1) * (cfg.strainV s 2 - 1) = 1 := by linarith
  have hR_pos : 0 < P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1 :=
    pos_of_mul_pos_left (hmul_one.symm ▸ one_pos) (le_of_lt hv3_sub_pos)
  have hv3_inv : cfg.strainV s 2 - 1 = (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ :=
    eq_inv_of_mul_eq_one_right hmul_one
  have h_in2 : (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ < P.β * P.det23 ^ (-(1 / 2 : ℝ)) := by
    have habs := strainQuadForm_lt_one_v2_sub_one_abs_lt P (hconst.strainQuadForm_lt_one hs)
    rwa [abs_of_pos hv3_sub_pos, hv3_inv] at habs
  have h_dil : shearedDilatationFn P N (θ s) = cfg.strainV s 2 - 1 := by
    rw [hv2_const, complianceFactor_euler_eq P eq hparam hs, complianceFactor_def, hγ1, one_rpow,
      stressQuadForm_pure_force_euler P eq hparam.hg φ θ hm hn, shearedDilatationFn_def]
  exact ⟨hN_pos, hv3_sub_pos, (shearedModuli_first_iff_eta_sq P).mp hR_pos, h_in2, hv3_inv,
    h_dil.trans hv3_inv⟩

/-! ## Critical Thrust Threshold, Shearing Bifurcation Angle, and Asymptotic Limit -/

/-- Critical tensile thrust threshold `N_thresh` above which the sheared branch bifurcates. -/
noncomputable def thrustThreshold (P : RodMaterialConstants) : ℝ :=
  ((P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1) ^ P.p * (P.β ^ (2 * P.p) / P.det23 ^ P.p) -
    P.β ^ P.p / P.det23 ^ (P.p / 2)) ^ (-(1 / P.p))

/-- Definitional formula for `thrustThreshold`. -/
theorem thrustThreshold_def (P : RodMaterialConstants) :
    thrustThreshold P =
      ((P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1) ^ P.p * (P.β ^ (2 * P.p) / P.det23 ^ P.p) -
        P.β ^ P.p / P.det23 ^ (P.p / 2)) ^ (-(1 / P.p)) := by rfl

/-- Positivity of `thrustThreshold P` under the two sheared-branch moduli inequalities. -/
theorem thrustThreshold_pos (P : RodMaterialConstants)
    (h1 : P.ζ ^ 2 + P.ι ^ 2 / P.β ^ 2 < P.η ^ 2)
    (h2 : (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ < P.β * P.det23 ^ (-(1 / 2 : ℝ))) :
    0 < thrustThreshold P :=
  rpow_pos_of_pos (sub_pos.mpr ((shearedModuli_second_iff_rpow P
    ((shearedModuli_first_iff_eta_sq P).mpr h1)).mp
      ((shearedModuli_second_iff_rpow_neg_half P).mpr h2))) _

/-- Defining `-p`-th power equation satisfied by `thrustThreshold P`. -/
theorem thrustThreshold_rpow_neg_p (P : RodMaterialConstants)
    (h1 : P.ζ ^ 2 + P.ι ^ 2 / P.β ^ 2 < P.η ^ 2)
    (h2 : (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ < P.β * P.det23 ^ (-(1 / 2 : ℝ))) :
    (thrustThreshold P) ^ (-P.p) =
      (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1) ^ P.p * (P.β ^ (2 * P.p) / P.det23 ^ P.p) -
        P.β ^ P.p / P.det23 ^ (P.p / 2) := by
  have hpos := sub_pos.mpr ((shearedModuli_second_iff_rpow P
    ((shearedModuli_first_iff_eta_sq P).mpr h1)).mp
      ((shearedModuli_second_iff_rpow_neg_half P).mpr h2))
  have hp : P.p ≠ 0 := ne_of_gt P.hp
  rw [thrustThreshold_def, ← rpow_mul (le_of_lt hpos),
    show (-(1 / P.p)) * (-P.p) = 1 by field_simp, rpow_one]

/-- Auxiliary scalar function `f_N(x)` on `[0, 1]` corresponding to `x = cos θ` for `N > 0`. -/
noncomputable def bifurcationAuxFn (P : RodMaterialConstants) (N x : ℝ) : ℝ :=
  (N ^ (-P.p) + ((1 / P.ζ ^ 2) * (1 - x ^ 2) +
    (P.β ^ 2 / P.det23) * x ^ 2) ^ (P.p / 2)) ^ (-(1 / P.p)) * (P.β ^ 2 / P.det23) * x

/-- Definitional formula for `bifurcationAuxFn`. -/
theorem bifurcationAuxFn_def (P : RodMaterialConstants) (N x : ℝ) :
    bifurcationAuxFn P N x =
      (N ^ (-P.p) + ((1 / P.ζ ^ 2) * (1 - x ^ 2) +
        (P.β ^ 2 / P.det23) * x ^ 2) ^ (P.p / 2)) ^ (-(1 / P.p)) *
        (P.β ^ 2 / P.det23) * x := by rfl

@[simp]
theorem bifurcationAuxFn_zero (P : RodMaterialConstants) (N : ℝ) :
    bifurcationAuxFn P N 0 = 0 := by simp [bifurcationAuxFn_def]

/-- For `N > 0`, `shearedDilatationFn P N θ` equals `bifurcationAuxFn P N (cos θ)`. -/
theorem shearedDilatationFn_eq_bifurcationAuxFn (P : RodMaterialConstants) {N : ℝ}
    (hN : 0 < N) (θ : ℝ) :
    shearedDilatationFn P N θ = bifurcationAuxFn P N (Real.cos θ) := by
  let x := Real.cos θ
  have hsin2 : Real.sin θ ^ 2 = 1 - x ^ 2 := by linear_combination Real.cos_sq_add_sin_sq θ
  let q := (1 / P.ζ ^ 2) * (1 - x ^ 2) + (P.β ^ 2 / P.det23) * x ^ 2
  have hq_nonneg : 0 ≤ q := add_nonneg
    (mul_nonneg (le_of_lt (one_div_pos.mpr (sq_pos_of_pos P.hζ)))
      (hsin2 ▸ sq_nonneg (Real.sin θ)))
    (mul_nonneg (le_of_lt (div_pos (sq_pos_of_pos P.hβ) P.det23_pos)) (sq_nonneg x))
  have hG_pos : 0 < N ^ (-P.p) + q ^ (P.p / 2) :=
    add_pos_of_pos_of_nonneg (rpow_pos_of_pos hN (-P.p)) (rpow_nonneg hq_nonneg _)
  have hN2_rpow : (N ^ 2 * q) ^ (P.p / 2) = N ^ P.p * q ^ (P.p / 2) := by
    rw [mul_rpow (sq_nonneg N) hq_nonneg, ← rpow_natCast N, ← rpow_mul (le_of_lt hN)]
    congr 2; push_cast; ring
  have hp_ne : P.p ≠ 0 := ne_of_gt P.hp
  have hrpow : (1 + (N ^ 2 * q) ^ (P.p / 2)) ^ (-(1 / P.p)) =
      N⁻¹ * (N ^ (-P.p) + q ^ (P.p / 2)) ^ (-(1 / P.p)) := by
    rw [hN2_rpow, show 1 + N ^ P.p * q ^ (P.p / 2) = N ^ P.p * (N ^ (-P.p) + q ^ (P.p / 2)) by
        rw [mul_add, ← rpow_add hN, add_neg_cancel, rpow_zero],
      mul_rpow (le_of_lt (rpow_pos_of_pos hN P.p)) (le_of_lt hG_pos), ← rpow_mul (le_of_lt hN),
      show P.p * (-(1 / P.p)) = -1 by field_simp, rpow_neg_one]
  rw [shearedDilatationFn_def, bifurcationAuxFn_def, hsin2]
  change (1 + ((1 / P.ζ ^ 2) * N ^ 2 * (1 - x ^ 2) +
      (P.β ^ 2 / P.det23) * N ^ 2 * x ^ 2) ^ (P.p / 2)) ^ (-(1 / P.p)) *
      (P.β ^ 2 / P.det23) * N * x =
    (N ^ (-P.p) + q ^ (P.p / 2)) ^ (-(1 / P.p)) * (P.β ^ 2 / P.det23) * x
  rw [show (1 / P.ζ ^ 2) * N ^ 2 * (1 - x ^ 2) +
      (P.β ^ 2 / P.det23) * N ^ 2 * x ^ 2 = N ^ 2 * q by dsimp [q]; ring, hrpow]
  linear_combination
    (N ^ (-P.p) + q ^ (P.p / 2)) ^ (-(1 / P.p)) * (P.β ^ 2 / P.det23) * x *
      inv_mul_cancel₀ (ne_of_gt hN)

private theorem auxQuad_pos_of_mem_Icc (P : RodMaterialConstants) {x : ℝ}
    (hx : x ∈ Set.Icc 0 1) :
    0 < (1 / P.ζ ^ 2) * (1 - x ^ 2) + (P.β ^ 2 / P.det23) * x ^ 2 := by
  have hζ : 0 < 1 / P.ζ ^ 2 := one_div_pos.mpr (sq_pos_of_pos P.hζ)
  have hB : 0 < P.β ^ 2 / P.det23 := div_pos (sq_pos_of_pos P.hβ) P.det23_pos
  have hx2_le : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  rcases eq_or_lt_of_le (sq_nonneg x) with hx0 | hx_pos
  · rw [← hx0]; linarith
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt hζ) (by linarith)) (mul_pos hB hx_pos)

private theorem hasDerivAt_auxQuad (P : RodMaterialConstants) (x : ℝ) :
    HasDerivAt (fun y ↦ (1 / P.ζ ^ 2) * (1 - y ^ 2) + (P.β ^ 2 / P.det23) * y ^ 2)
      (-2 * (1 / P.ζ ^ 2 - P.β ^ 2 / P.det23) * x) x := by
  have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x :=
    (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ sq y)).congr_deriv (by ring)
  exact (((((hasDerivAt_const x (1 : ℝ)).sub hsq).const_mul (1 / P.ζ ^ 2)).add
    (hsq.const_mul (P.β ^ 2 / P.det23))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)

/-- Closed-form derivative of `bifurcationAuxFn P N` at every `x ∈ [0, 1]` for `N > 0`. -/
theorem hasDerivAt_bifurcationAuxFn (P : RodMaterialConstants) {N x : ℝ}
    (hN : 0 < N) (hx : x ∈ Set.Icc 0 1) :
    HasDerivAt (bifurcationAuxFn P N)
      ((N ^ (-P.p) + ((1 / P.ζ ^ 2) * (1 - x ^ 2) + (P.β ^ 2 / P.det23) * x ^ 2) ^ (P.p / 2)) ^
          (-(1 / P.p) - 1) * (P.β ^ 2 / P.det23) *
        (N ^ (-P.p) + ((1 / P.ζ ^ 2) * (1 - x ^ 2) + (P.β ^ 2 / P.det23) * x ^ 2) ^ (P.p / 2) +
          ((1 / P.ζ ^ 2) * (1 - x ^ 2) + (P.β ^ 2 / P.det23) * x ^ 2) ^ (P.p / 2 - 1) *
            (1 / P.ζ ^ 2 - P.β ^ 2 / P.det23) * x ^ 2)) x := by
  set B := P.β ^ 2 / P.det23; set D := 1 / P.ζ ^ 2 - B
  let q : ℝ → ℝ := fun y ↦ (1 / P.ζ ^ 2) * (1 - y ^ 2) + B * y ^ 2
  have hq_pos : 0 < q x := auxQuad_pos_of_mem_Icc P hx
  have hqp_deriv := (hasDerivAt_auxQuad P x).rpow_const (p := P.p / 2) (Or.inl (ne_of_gt hq_pos))
  let G : ℝ → ℝ := fun y ↦ N ^ (-P.p) + q y ^ (P.p / 2)
  have hG_pos : 0 < G x := add_pos (rpow_pos_of_pos hN (-P.p)) (rpow_pos_of_pos hq_pos _)
  have hG_deriv : HasDerivAt G ((-2 * D * x) * (P.p / 2) * q x ^ (P.p / 2 - 1)) x :=
    (((hasDerivAt_const x (N ^ (-P.p))).add hqp_deriv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by dsimp [D, B]; ring)
  have hprod :=
    ((hG_deriv.rpow_const (p := -(1 / P.p)) (Or.inl (ne_of_gt hG_pos))).mul_const B).mul
      (hasDerivAt_id' x)
  refine (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  have hp : P.p ≠ 0 := ne_of_gt P.hp
  have hG_split : G x ^ (-(1 / P.p)) = G x ^ (-(1 / P.p) - 1) * G x := by
    rw [← rpow_add_one (ne_of_gt hG_pos)]; congr 1; ring
  have hcancel : (-2 * D * x) * (P.p / 2) * q x ^ (P.p / 2 - 1) * (-(1 / P.p)) =
      q x ^ (P.p / 2 - 1) * D * x := by field_simp
  dsimp only [G, q, D, B] at hG_split hcancel ⊢
  rw [mul_one, hcancel, hG_split]; ring

/-- Strict positivity of the derivative of `bifurcationAuxFn P N` on `[0, 1]` for `N > 0`. -/
theorem bifurcationAuxFn_deriv_pos (P : RodMaterialConstants) {N x : ℝ}
    (hN : 0 < N) (hx : x ∈ Set.Icc 0 1) :
    0 < ((N ^ (-P.p) + ((1 / P.ζ ^ 2) * (1 - x ^ 2) + (P.β ^ 2 / P.det23) * x ^ 2) ^ (P.p / 2)) ^
          (-(1 / P.p) - 1) * (P.β ^ 2 / P.det23) *
        (N ^ (-P.p) + ((1 / P.ζ ^ 2) * (1 - x ^ 2) + (P.β ^ 2 / P.det23) * x ^ 2) ^ (P.p / 2) +
          ((1 / P.ζ ^ 2) * (1 - x ^ 2) + (P.β ^ 2 / P.det23) * x ^ 2) ^ (P.p / 2 - 1) *
            (1 / P.ζ ^ 2 - P.β ^ 2 / P.det23) * x ^ 2)) := by
  set B := P.β ^ 2 / P.det23
  set q := (1 / P.ζ ^ 2) * (1 - x ^ 2) + B * x ^ 2
  have hq_pos : 0 < q := auxQuad_pos_of_mem_Icc P hx
  have hNneg_pos : 0 < N ^ (-P.p) := rpow_pos_of_pos hN (-P.p)
  have hq_split : q ^ (P.p / 2) = q ^ (P.p / 2 - 1) * q := by
    rw [← rpow_add_one (ne_of_gt hq_pos)]; congr 1; ring
  rw [show N ^ (-P.p) + q ^ (P.p / 2) + q ^ (P.p / 2 - 1) * (1 / P.ζ ^ 2 - B) * x ^ 2 =
      N ^ (-P.p) + q ^ (P.p / 2 - 1) * (1 / P.ζ ^ 2) by rw [hq_split]; dsimp [q]; ring]
  exact mul_pos (mul_pos (rpow_pos_of_pos (add_pos hNneg_pos (rpow_pos_of_pos hq_pos _)) _)
    (div_pos (sq_pos_of_pos P.hβ) P.det23_pos))
    (add_pos hNneg_pos
      (mul_pos (rpow_pos_of_pos hq_pos _) (one_div_pos.mpr (sq_pos_of_pos P.hζ))))

/-- Strict monotonicity of `bifurcationAuxFn P N` on `[0, 1]` for every `N > 0`. -/
theorem strictMonoOn_bifurcationAuxFn (P : RodMaterialConstants) {N : ℝ} (hN : 0 < N) :
    StrictMonoOn (bifurcationAuxFn P N) (Set.Icc 0 1) :=
  strictMonoOn_Icc_of_hasDerivAt_pos (fun _ hx ↦ hasDerivAt_bifurcationAuxFn P hN hx)
    (fun _ hx ↦ bifurcationAuxFn_deriv_pos P hN hx)

/-- Evaluation of `bifurcationAuxFn P N 1`. -/
theorem bifurcationAuxFn_one (P : RodMaterialConstants) (N : ℝ) :
    bifurcationAuxFn P N 1 =
      (N ^ (-P.p) + P.β ^ P.p / P.det23 ^ (P.p / 2)) ^ (-(1 / P.p)) * (P.β ^ 2 / P.det23) := by
  have hrpow : (P.β ^ 2 / P.det23) ^ (P.p / 2) = P.β ^ P.p / P.det23 ^ (P.p / 2) := by
    rw [div_rpow (sq_nonneg P.β) (le_of_lt P.det23_pos), ← rpow_natCast P.β,
      ← rpow_mul (le_of_lt P.hβ)]
    congr 2; push_cast; ring
  rw [bifurcationAuxFn_def]; simp only [one_pow, sub_self, mul_zero, zero_add, mul_one, hrpow]

private theorem strictMonoOn_bifurcationAuxFn_one (P : RodMaterialConstants) :
    StrictMonoOn (fun N ↦ bifurcationAuxFn P N 1) (Set.Ioi 0) := by
  intro N₁ hN₁ N₂ hN₂ hlt
  dsimp only
  have hc_pos : 0 < P.β ^ P.p / P.det23 ^ (P.p / 2) :=
    div_pos (rpow_pos_of_pos P.hβ _) (rpow_pos_of_pos P.det23_pos _)
  have hpow_lt : N₂ ^ (-P.p) < N₁ ^ (-P.p) := rpow_lt_rpow_of_neg hN₁ hlt (neg_lt_zero.mpr P.hp)
  have hrpow_gt := rpow_lt_rpow_of_neg (add_pos (rpow_pos_of_pos hN₂ _) hc_pos)
    (by linarith : N₂ ^ (-P.p) + P.β ^ P.p / P.det23 ^ (P.p / 2) <
      N₁ ^ (-P.p) + P.β ^ P.p / P.det23 ^ (P.p / 2)) (neg_lt_zero.mpr (one_div_pos.mpr P.hp))
  rw [bifurcationAuxFn_one, bifurcationAuxFn_one]
  exact mul_lt_mul_of_pos_right hrpow_gt (div_pos (sq_pos_of_pos P.hβ) P.det23_pos)

/-- Evaluation `bifurcationAuxFn P (thrustThreshold P) 1 = (det23 / (β ^ 2 * ζ ^ 2) - 1)⁻¹`. -/
theorem bifurcationAuxFn_thrustThreshold_one (P : RodMaterialConstants)
    (h1 : P.ζ ^ 2 + P.ι ^ 2 / P.β ^ 2 < P.η ^ 2)
    (h2 : (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ < P.β * P.det23 ^ (-(1 / 2 : ℝ))) :
    bifurcationAuxFn P (thrustThreshold P) 1 = (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ := by
  set A := P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1; set B := P.β ^ 2 / P.det23
  have hA : 0 < A := (shearedModuli_first_iff_eta_sq P).mpr h1
  have hB : 0 < B := div_pos (sq_pos_of_pos P.hβ) P.det23_pos
  have hp : P.p ≠ 0 := ne_of_gt P.hp
  have hBp : B ^ P.p = P.β ^ (2 * P.p) / P.det23 ^ P.p := by
    rw [div_rpow (sq_nonneg P.β) (le_of_lt P.det23_pos), ← rpow_natCast P.β,
      ← rpow_mul (le_of_lt P.hβ)]
    push_cast; rfl
  rw [bifurcationAuxFn_one, thrustThreshold_rpow_neg_p P h1 h2, sub_add_cancel, ← hBp,
    ← mul_rpow (le_of_lt hA) (le_of_lt hB), ← rpow_mul (le_of_lt (mul_pos hA hB)),
    show P.p * (-(1 / P.p)) = -1 by field_simp, rpow_neg_one, mul_inv, mul_assoc,
    inv_mul_cancel₀ (ne_of_gt hB), mul_one]

/-- Below or at `thrustThreshold P`, no angle `θ ∈ (0, π / 2)` solves the dilatation equation. -/
theorem not_exists_shearedDilatationFn_eq_of_le_thrustThreshold (P : RodMaterialConstants)
    (h1 : P.ζ ^ 2 + P.ι ^ 2 / P.β ^ 2 < P.η ^ 2)
    (h2 : (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ < P.β * P.det23 ^ (-(1 / 2 : ℝ)))
    {N : ℝ} (hN_pos : 0 < N) (hN_le : N ≤ thrustThreshold P) :
    ¬∃ θ ∈ Set.Ioo 0 (Real.pi / 2),
      shearedDilatationFn P N θ = (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ := by
  rintro ⟨θ, hθ, heq⟩
  have hcos_pos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hcos_lt : Real.cos θ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, le_of_lt Real.pi_pos⟩
      ⟨le_of_lt hθ.1, by linarith [hθ.2, Real.pi_pos]⟩ hθ.1
  have hf_lt := strictMonoOn_bifurcationAuxFn P hN_pos ⟨le_of_lt hcos_pos, le_of_lt hcos_lt⟩
    ⟨zero_le_one, le_rfl⟩ hcos_lt
  have hf1_le := (strictMonoOn_bifurcationAuxFn_one P).monotoneOn hN_pos
    (thrustThreshold_pos P h1 h2) hN_le
  rw [shearedDilatationFn_eq_bifurcationAuxFn P hN_pos θ] at heq
  linarith [bifurcationAuxFn_thrustThreshold_one P h1 h2]

/-- Existence and uniqueness of the sheared bifurcation angle `θ ∈ (0, π / 2)` for
`N > thrustThreshold P` under the two moduli inequalities. -/
theorem existsUnique_shearedDilatationFn_eq (P : RodMaterialConstants)
    (h1 : P.ζ ^ 2 + P.ι ^ 2 / P.β ^ 2 < P.η ^ 2)
    (h2 : (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ < P.β * P.det23 ^ (-(1 / 2 : ℝ)))
    {N : ℝ} (hN : thrustThreshold P < N) :
    ∃! θ : ℝ, θ ∈ Set.Ioo 0 (Real.pi / 2) ∧
      shearedDilatationFn P N θ = (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ := by
  let target := (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹
  have ht_pos : 0 < target := inv_pos.mpr ((shearedModuli_first_iff_eta_sq P).mpr h1)
  have hN0_pos : 0 < thrustThreshold P := thrustThreshold_pos P h1 h2
  have hN_pos : 0 < N := hN0_pos.trans hN
  have ht_lt : target < bifurcationAuxFn P N 1 := by
    dsimp only [target]; rw [← bifurcationAuxFn_thrustThreshold_one P h1 h2]
    exact strictMonoOn_bifurcationAuxFn_one P hN0_pos hN_pos hN
  obtain ⟨x, hx_Icc, hfx⟩ := intermediate_value_Icc zero_le_one
    (fun x hx ↦ (hasDerivAt_bifurcationAuxFn P hN_pos hx).continuousAt.continuousWithinAt)
    (by rw [bifurcationAuxFn_zero]; exact ⟨le_of_lt ht_pos, le_of_lt ht_lt⟩)
  have hx_pos : 0 < x := lt_of_le_of_ne hx_Icc.1 fun h0 ↦
    ne_of_gt ht_pos (by rw [← h0, bifurcationAuxFn_zero] at hfx; exact hfx.symm)
  have hx_lt_one : x < 1 := lt_of_le_of_ne hx_Icc.2 fun h1_eq ↦ ne_of_gt ht_lt (h1_eq ▸ hfx)
  let θ₀ := Real.arccos x
  have hθ₀_mem : θ₀ ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨Real.arccos_pos.mpr hx_lt_one, Real.arccos_lt_pi_div_two.mpr hx_pos⟩
  have hcos_θ₀ : Real.cos θ₀ = x := Real.cos_arccos (by linarith) (le_of_lt hx_lt_one)
  refine ⟨θ₀, ⟨hθ₀_mem, ?_⟩, fun θ ⟨hθ_mem, hθ_eq⟩ ↦ ?_⟩
  · rw [shearedDilatationFn_eq_bifurcationAuxFn P hN_pos θ₀, hcos_θ₀, hfx]
  rw [shearedDilatationFn_eq_bifurcationAuxFn P hN_pos θ] at hθ_eq
  have hcos_Icc : Real.cos θ ∈ Set.Icc 0 1 :=
    ⟨le_of_lt (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_mem.1, Real.pi_pos], hθ_mem.2⟩),
      Real.cos_le_one θ⟩
  exact Real.injOn_cos ⟨le_of_lt hθ_mem.1, by linarith [hθ_mem.2, Real.pi_pos]⟩
    ⟨le_of_lt hθ₀_mem.1, by linarith [hθ₀_mem.2, Real.pi_pos]⟩
    (hcos_θ₀.symm ▸ (strictMonoOn_bifurcationAuxFn P hN_pos).injOn hcos_Icc hx_Icc
      (hθ_eq.trans hfx.symm))

/-- Unique shearing bifurcation angle `θ̂(N) ∈ (0, π / 2)` for `N > thrustThreshold P` under the
two moduli inequalities (returning `0` outside the supercritical domain). -/
noncomputable def bifurcationAngle (P : RodMaterialConstants) (N : ℝ) : ℝ :=
  @dite ℝ (P.ζ ^ 2 + P.ι ^ 2 / P.β ^ 2 < P.η ^ 2 ∧
      (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ < P.β * P.det23 ^ (-(1 / 2 : ℝ)) ∧
      thrustThreshold P < N)
    (Classical.propDecidable _)
    (fun h ↦ (existsUnique_shearedDilatationFn_eq P h.1 h.2.1 h.2.2).choose) (fun _ ↦ 0)

/-- Outside the supercritical domain, `bifurcationAngle P N` equals `0`. -/
theorem bifurcationAngle_of_not (P : RodMaterialConstants) (N : ℝ)
    (hnot : ¬(P.ζ ^ 2 + P.ι ^ 2 / P.β ^ 2 < P.η ^ 2 ∧
      (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ < P.β * P.det23 ^ (-(1 / 2 : ℝ)) ∧
      thrustThreshold P < N)) :
    bifurcationAngle P N = 0 := by
  change @dite ℝ _ (Classical.propDecidable _) _ _ = 0
  split_ifs with h; exacts [False.elim (hnot h), rfl]

/-- Membership `bifurcationAngle P N ∈ (0, π / 2)` for `N > thrustThreshold P`. -/
theorem bifurcationAngle_mem_Ioo (P : RodMaterialConstants)
    (h1 : P.ζ ^ 2 + P.ι ^ 2 / P.β ^ 2 < P.η ^ 2)
    (h2 : (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ < P.β * P.det23 ^ (-(1 / 2 : ℝ)))
    {N : ℝ} (hN : thrustThreshold P < N) :
    bifurcationAngle P N ∈ Set.Ioo 0 (Real.pi / 2) := by
  change @dite ℝ _ (Classical.propDecidable _) _ _ ∈ Set.Ioo 0 (Real.pi / 2)
  split_ifs with h
  · exact (existsUnique_shearedDilatationFn_eq P h.1 h.2.1 h.2.2).choose_spec.1.1
  · exact False.elim (h ⟨h1, h2, hN⟩)

/-- Defining dilatation equation satisfied by `bifurcationAngle P N`
when `N > thrustThreshold P`. -/
theorem shearedDilatationFn_bifurcationAngle (P : RodMaterialConstants)
    (h1 : P.ζ ^ 2 + P.ι ^ 2 / P.β ^ 2 < P.η ^ 2)
    (h2 : (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ < P.β * P.det23 ^ (-(1 / 2 : ℝ)))
    {N : ℝ} (hN : thrustThreshold P < N) :
    shearedDilatationFn P N (bifurcationAngle P N) =
      (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ := by
  change shearedDilatationFn P N (@dite ℝ _ (Classical.propDecidable _) _ _) = _
  split_ifs with h
  · exact (existsUnique_shearedDilatationFn_eq P h.1 h.2.1 h.2.2).choose_spec.1.2
  · exact False.elim (h ⟨h1, h2, hN⟩)

/-- Uniqueness characterization of `bifurcationAngle P N` among angles in `(0, π / 2)`. -/
theorem eq_bifurcationAngle_of_mem_Ioo (P : RodMaterialConstants)
    (h1 : P.ζ ^ 2 + P.ι ^ 2 / P.β ^ 2 < P.η ^ 2)
    (h2 : (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ < P.β * P.det23 ^ (-(1 / 2 : ℝ)))
    {N θ : ℝ} (hN : thrustThreshold P < N) (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    (heq : shearedDilatationFn P N θ = (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹) :
    θ = bifurcationAngle P N := by
  change θ = @dite ℝ _ (Classical.propDecidable _) _ _
  split_ifs with h
  · exact (existsUnique_shearedDilatationFn_eq P h.1 h.2.1 h.2.2).choose_spec.2 θ ⟨hθ, heq⟩
  · exact False.elim (h ⟨h1, h2, hN⟩)

private theorem rpow_neg_half_sq_of_pos {a : ℝ} (ha : 0 < a) :
    (a ^ (-(1 / 2 : ℝ))) ^ 2 = a⁻¹ := by
  rw [← rpow_natCast, ← rpow_mul (le_of_lt ha), show (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 by norm_num,
    rpow_neg_one]

private theorem quad_inv_sqrt_eval {S D B x : ℝ} (hS : 0 < S) (hD : 0 < D) (hx : 0 < x)
    (hx_sq : x ^ 2 = S / (D ^ 2 + D)) :
    (S - D * x ^ 2) ^ (-(1 / 2 : ℝ)) * B * x = B * (1 / D) := by
  set M := S - D * x ^ 2
  have hD_ne := ne_of_gt hD; have hD1_ne : D + 1 ≠ 0 := ne_of_gt (by linarith)
  have hS_ne := ne_of_gt hS
  have hM_eq : M = S * D / (D + 1) := by dsimp [M]; rw [hx_sq]; field_simp; ring
  have hM_pos : 0 < M := hM_eq ▸ div_pos (mul_pos hS hD) (by linarith)
  have hratio_sq : (M ^ (-(1 / 2 : ℝ)) * x) ^ 2 = (1 / D) ^ 2 := by
    rw [mul_pow, rpow_neg_half_sq_of_pos hM_pos, hx_sq, hM_eq]; field_simp
  have hratio_eq : M ^ (-(1 / 2 : ℝ)) * x = 1 / D :=
    (sq_eq_sq₀ (le_of_lt (mul_pos (rpow_pos_of_pos hM_pos _) hx))
      (le_of_lt (one_div_pos.mpr hD))).mp hratio_sq
  linear_combination B * hratio_eq

/-- Explicit closed-form `arccos` formula for `bifurcationAngle P N` when `P.p = 2`. -/
theorem bifurcationAngle_eq_arccos_of_p_eq_two (P : RodMaterialConstants) (hp2 : P.p = 2)
    (h1 : P.ζ ^ 2 + P.ι ^ 2 / P.β ^ 2 < P.η ^ 2)
    (h2 : (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ < P.β * P.det23 ^ (-(1 / 2 : ℝ)))
    {N : ℝ} (hN : thrustThreshold P < N) :
    bifurcationAngle P N = Real.arccos
      ((((1 / P.ζ ^ 2 - P.β ^ 2 / P.det23) ^ 2 +
          (1 / P.ζ ^ 2 - P.β ^ 2 / P.det23)) ^ (-(1 / 2 : ℝ))) *
        (1 / N ^ 2 + 1 / P.ζ ^ 2) ^ (1 / 2 : ℝ)) := by
  let A := P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1; let B := P.β ^ 2 / P.det23
  let D := 1 / P.ζ ^ 2 - B; let S := 1 / N ^ 2 + 1 / P.ζ ^ 2
  let x := (D ^ 2 + D) ^ (-(1 / 2 : ℝ)) * S ^ (1 / 2 : ℝ)
  have hA : 0 < A := (shearedModuli_first_iff_eta_sq P).mpr h1
  have hD_pos : 0 < D := (shearedModuli_first_iff_diff_inv_sq_pos P).mp hA
  have hDD_pos : 0 < D ^ 2 + D := by positivity
  have hN0_pos := thrustThreshold_pos P h1 h2; have hN_pos := hN0_pos.trans hN
  have hS_pos : 0 < S := add_pos (one_div_pos.mpr (sq_pos_of_pos hN_pos))
    (one_div_pos.mpr (sq_pos_of_pos P.hζ))
  have hx_pos : 0 < x := mul_pos (rpow_pos_of_pos hDD_pos _) (rpow_pos_of_pos hS_pos _)
  have hx_sq : x ^ 2 = S / (D ^ 2 + D) := by
    dsimp [x]; rw [mul_pow, rpow_neg_half_sq_of_pos hDD_pos, ← rpow_natCast (S ^ _),
      ← rpow_mul (le_of_lt hS_pos), show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, rpow_one]; ring
  have hthresh_eq : (thrustThreshold P) ^ (-P.p) = D ^ 2 - B := by
    rw [thrustThreshold_rpow_neg_p P h1 h2, hp2]
    change A ^ (2 : ℝ) * (P.β ^ ((2 : ℝ) * 2) / P.det23 ^ (2 : ℝ)) -
      P.β ^ (2 : ℝ) / P.det23 ^ ((2 : ℝ) / 2) = D ^ 2 - B
    rw [rpow_ofNat A 2, show (2 : ℝ) * 2 = (4 : ℕ) by norm_num, rpow_natCast, rpow_ofNat,
      show (2 : ℝ) / 2 = 1 by norm_num, rpow_ofNat, rpow_one,
      show D = B * A from diff_inv_sq_eq P]
    have := ne_of_gt P.det23_pos; dsimp only [B]; field_simp; ring
  have hN_neg2 : N ^ (-P.p) = 1 / N ^ 2 := by
    rw [hp2, rpow_neg (le_of_lt hN_pos), rpow_ofNat, one_div]
  have hS_lt : S < D ^ 2 + D := by
    have hpow_lt := rpow_lt_rpow_of_neg hN0_pos hN (neg_lt_zero.mpr P.hp)
    rw [hthresh_eq, hN_neg2] at hpow_lt; dsimp [S, D]; linarith
  have hx_lt_one : x < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le_one
    (by rw [hx_sq, one_pow, div_lt_one hDD_pos]; exact hS_lt)
  symm
  refine eq_bifurcationAngle_of_mem_Ioo P h1 h2 hN
    ⟨Real.arccos_pos.mpr hx_lt_one, Real.arccos_lt_pi_div_two.mpr hx_pos⟩ ?_
  rw [shearedDilatationFn_eq_bifurcationAuxFn P hN_pos,
    Real.cos_arccos (by linarith) (le_of_lt hx_lt_one), bifurcationAuxFn_def, hN_neg2, hp2,
    show (2 : ℝ) / 2 = 1 by norm_num, rpow_one]
  change (1 / N ^ 2 + ((1 / P.ζ ^ 2) * (1 - x ^ 2) + B * x ^ 2)) ^ (-(1 / 2 : ℝ)) * B * x = A⁻¹
  rw [show 1 / N ^ 2 + ((1 / P.ζ ^ 2) * (1 - x ^ 2) + B * x ^ 2) = S - D * x ^ 2 by
      dsimp [S, D]; ring, quad_inv_sqrt_eval hS_pos hD_pos hx_pos hx_sq,
    show D = B * A from diff_inv_sq_eq P]
  have hB_ne : B ≠ 0 := ne_of_gt (div_pos (sq_pos_of_pos P.hβ) P.det23_pos); have := ne_of_gt hA
  field_simp

/-- Asymptotic shearing bifurcation angle `θ̂(∞) = lim_{N → ∞} θ̂(N)`. -/
noncomputable def asymptoticBifurcationAngle (P : RodMaterialConstants) : ℝ :=
  Real.arccos ((((1 / P.ζ ^ 2 - P.β ^ 2 / P.det23) ^ 2 +
    (1 / P.ζ ^ 2 - P.β ^ 2 / P.det23)) ^ (-(1 / 2 : ℝ))) * (1 / P.ζ))

/-- Definitional formula for `asymptoticBifurcationAngle`. -/
theorem asymptoticBifurcationAngle_def (P : RodMaterialConstants) :
    asymptoticBifurcationAngle P = Real.arccos
      ((((1 / P.ζ ^ 2 - P.β ^ 2 / P.det23) ^ 2 +
          (1 / P.ζ ^ 2 - P.β ^ 2 / P.det23)) ^ (-(1 / 2 : ℝ))) * (1 / P.ζ)) := by rfl

/-- Guard on the `arccos` argument of `asymptoticBifurcationAngle P`: under the two moduli
inequalities, the limiting cosine lies strictly in `(0, 1)`. -/
theorem asymptoticBifurcationCos_mem_Ioo (P : RodMaterialConstants)
    (h1 : P.ζ ^ 2 + P.ι ^ 2 / P.β ^ 2 < P.η ^ 2)
    (h2 : (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ < P.β * P.det23 ^ (-(1 / 2 : ℝ))) :
    (((1 / P.ζ ^ 2 - P.β ^ 2 / P.det23) ^ 2 +
        (1 / P.ζ ^ 2 - P.β ^ 2 / P.det23)) ^ (-(1 / 2 : ℝ))) * (1 / P.ζ) ∈ Set.Ioo 0 1 := by
  set B := P.β ^ 2 / P.det23; set D := 1 / P.ζ ^ 2 - B
  set x := (D ^ 2 + D) ^ (-(1 / 2 : ℝ)) * (1 / P.ζ)
  have h1' : 0 < P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1 := (shearedModuli_first_iff_eta_sq P).mpr h1
  have hD_pos : 0 < D := (shearedModuli_first_iff_diff_inv_sq_pos P).mp h1'
  have h2_sq : B < D ^ 2 := (shearedModuli_second_iff_sq P h1').mp h2
  have hDD_pos : 0 < D ^ 2 + D := by positivity
  have hx_sq : x ^ 2 = (1 / P.ζ ^ 2) / (D ^ 2 + D) := by
    dsimp [x]; rw [mul_pow, rpow_neg_half_sq_of_pos hDD_pos, div_pow, one_pow]; ring
  have hlt : 1 / P.ζ ^ 2 < D ^ 2 + D := by linarith [show 1 / P.ζ ^ 2 = D + B by dsimp [D]; ring]
  exact ⟨mul_pos (rpow_pos_of_pos hDD_pos _) (one_div_pos.mpr P.hζ),
    lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rw [hx_sq, one_pow, div_lt_one hDD_pos]; exact hlt)⟩

/-- Under the two moduli inequalities, `asymptoticBifurcationAngle P ∈ (0, π / 2)`. -/
theorem asymptoticBifurcationAngle_mem_Ioo (P : RodMaterialConstants)
    (h1 : P.ζ ^ 2 + P.ι ^ 2 / P.β ^ 2 < P.η ^ 2)
    (h2 : (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ < P.β * P.det23 ^ (-(1 / 2 : ℝ))) :
    asymptoticBifurcationAngle P ∈ Set.Ioo 0 (Real.pi / 2) := by
  rcases asymptoticBifurcationCos_mem_Ioo P h1 h2 with ⟨hx_pos, hx_lt⟩
  exact ⟨Real.arccos_pos.mpr hx_lt, Real.arccos_lt_pi_div_two.mpr hx_pos⟩

private noncomputable def asymptoticAuxFn (P : RodMaterialConstants) (x : ℝ) : ℝ :=
  ((1 / P.ζ ^ 2) * (1 - x ^ 2) + (P.β ^ 2 / P.det23) * x ^ 2) ^ (-(1 / 2 : ℝ)) *
    (P.β ^ 2 / P.det23) * x

private theorem strictMonoOn_asymptoticAuxFn (P : RodMaterialConstants) :
    StrictMonoOn (asymptoticAuxFn P) (Set.Icc 0 1) := by
  set B := P.β ^ 2 / P.det23
  let q : ℝ → ℝ := fun y ↦ (1 / P.ζ ^ 2) * (1 - y ^ 2) + B * y ^ 2
  refine strictMonoOn_Icc_of_hasDerivAt_pos
    (f' := fun x ↦ q x ^ (-(3 / 2 : ℝ)) * B * (1 / P.ζ ^ 2)) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · have hq_pos : 0 < q x := auxQuad_pos_of_mem_Icc P hx
    have hprod := (((hasDerivAt_auxQuad P x).rpow_const (p := -(1 / 2 : ℝ))
      (Or.inl (ne_of_gt hq_pos))).mul_const B).mul (hasDerivAt_id' x)
    refine (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
    have hq_split : q x ^ (-(1 / 2 : ℝ)) = q x ^ (-(3 / 2 : ℝ)) * q x := by
      rw [← hexp, ← rpow_add_one (ne_of_gt hq_pos)]; congr 1; ring
    dsimp only [q, B] at hq_split ⊢; rw [mul_one, hexp, hq_split]; ring
  · exact mul_pos (mul_pos (rpow_pos_of_pos (auxQuad_pos_of_mem_Icc P hx) _)
      (div_pos (sq_pos_of_pos P.hβ) P.det23_pos)) (one_div_pos.mpr (sq_pos_of_pos P.hζ))

private theorem tendsto_bifurcationAuxFn_atTop (P : RodMaterialConstants) {x : ℝ}
    (hx : x ∈ Set.Icc 0 1) :
    Filter.Tendsto (fun N ↦ bifurcationAuxFn P N x) Filter.atTop
      (nhds (asymptoticAuxFn P x)) := by
  let q := (1 / P.ζ ^ 2) * (1 - x ^ 2) + (P.β ^ 2 / P.det23) * x ^ 2
  have hq_pos : 0 < q := auxQuad_pos_of_mem_Icc P hx
  have ht_inner : Filter.Tendsto (fun N : ℝ ↦ N ^ (-P.p) + q ^ (P.p / 2)) Filter.atTop
      (nhds (q ^ (P.p / 2))) := by
    simpa [zero_add] using (tendsto_rpow_neg_atTop P.hp).add_const (q ^ (P.p / 2))
  have ht_rpow := (Real.continuousAt_rpow_const _ (-(1 / P.p))
    (Or.inl (ne_of_gt (rpow_pos_of_pos hq_pos _)))).tendsto.comp ht_inner
  have hq_half : (q ^ (P.p / 2)) ^ (-(1 / P.p)) = q ^ (-(1 / 2 : ℝ)) := by
    have : P.p ≠ 0 := ne_of_gt P.hp
    rw [← rpow_mul (le_of_lt hq_pos)]; congr 1; field_simp
  have hmul := (ht_rpow.mul_const (P.β ^ 2 / P.det23)).mul_const x
  rwa [hq_half] at hmul

private theorem asymptoticAuxFn_cos_eq (P : RodMaterialConstants)
    (h1 : P.ζ ^ 2 + P.ι ^ 2 / P.β ^ 2 < P.η ^ 2) :
    asymptoticAuxFn P ((((1 / P.ζ ^ 2 - P.β ^ 2 / P.det23) ^ 2 +
        (1 / P.ζ ^ 2 - P.β ^ 2 / P.det23)) ^ (-(1 / 2 : ℝ))) * (1 / P.ζ)) =
      (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ := by
  let A := P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1
  let B := P.β ^ 2 / P.det23; let D := 1 / P.ζ ^ 2 - B
  let x := (D ^ 2 + D) ^ (-(1 / 2 : ℝ)) * (1 / P.ζ)
  have hA : 0 < A := (shearedModuli_first_iff_eta_sq P).mpr h1
  have hD_pos : 0 < D := (shearedModuli_first_iff_diff_inv_sq_pos P).mp hA
  have hDD_pos : 0 < D ^ 2 + D := by positivity
  have hx_sq : x ^ 2 = (1 / P.ζ ^ 2) / (D ^ 2 + D) := by
    dsimp [x]; rw [mul_pow, rpow_neg_half_sq_of_pos hDD_pos, div_pow, one_pow]; ring
  change ((1 / P.ζ ^ 2) * (1 - x ^ 2) + B * x ^ 2) ^ (-(1 / 2 : ℝ)) * B * x = A⁻¹
  rw [show (1 / P.ζ ^ 2) * (1 - x ^ 2) + B * x ^ 2 = 1 / P.ζ ^ 2 - D * x ^ 2 by dsimp [D]; ring,
    quad_inv_sqrt_eval (one_div_pos.mpr (sq_pos_of_pos P.hζ)) hD_pos
      (mul_pos (rpow_pos_of_pos hDD_pos _) (one_div_pos.mpr P.hζ)) hx_sq,
    show D = B * A from diff_inv_sq_eq P]
  have hB_ne : B ≠ 0 := ne_of_gt (div_pos (sq_pos_of_pos P.hβ) P.det23_pos); have := ne_of_gt hA
  field_simp

private theorem tendsto_bifurcationAngle_of_sandwich (P : RodMaterialConstants)
    (h1 : P.ζ ^ 2 + P.ι ^ 2 / P.β ^ 2 < P.η ^ 2)
    (h2 : (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ < P.β * P.det23 ^ (-(1 / 2 : ℝ)))
    {l : Filter ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioc 0 1) (hev_N : ∀ᶠ N in l, thrustThreshold P < N)
    (hlow : ∀ x ∈ Set.Icc 0 1, x < x₀ →
      ∀ᶠ N in l, bifurcationAuxFn P N x < (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹)
    (hhigh : ∀ x ∈ Set.Icc 0 1, x₀ < x →
      ∀ᶠ N in l, (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ < bifurcationAuxFn P N x) :
    Filter.Tendsto (bifurcationAngle P) l (nhds (Real.arccos x₀)) := by
  have hbranch : ∀ᶠ N in l, 0 < N ∧ Real.cos (bifurcationAngle P N) ∈ Set.Icc 0 1 ∧
      bifurcationAuxFn P N (Real.cos (bifurcationAngle P N)) =
        (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ := by
    filter_upwards [hev_N] with N hN
    have hN_pos := (thrustThreshold_pos P h1 h2).trans hN
    have hθ := bifurcationAngle_mem_Ioo P h1 h2 hN
    refine ⟨hN_pos, ⟨le_of_lt (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩),
      Real.cos_le_one _⟩, ?_⟩
    rw [← shearedDilatationFn_eq_bifurcationAuxFn P hN_pos,
      shearedDilatationFn_bifurcationAngle P h1 h2 hN]
  have hcos : Filter.Tendsto (fun N ↦ Real.cos (bifurcationAngle P N)) l (nhds x₀) := by
    rw [tendsto_order]; refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · let x₁ := max a 0
      have hx₁_lt : x₁ < x₀ := max_lt ha hx₀.1
      have hx₁_Icc : x₁ ∈ Set.Icc 0 1 := ⟨le_max_right a 0, le_of_lt (hx₁_lt.trans_le hx₀.2)⟩
      filter_upwards [hlow x₁ hx₁_Icc hx₁_lt, hbranch] with N hlt ⟨hN_pos, hcos_Icc, hf_cos⟩
      refine lt_of_le_of_lt (le_max_left a 0) ?_
      by_contra hle; push Not at hle
      linarith [(strictMonoOn_bifurcationAuxFn P hN_pos).monotoneOn hcos_Icc hx₁_Icc hle]
    · by_cases hb1 : 1 < b
      · filter_upwards [hev_N] with N _; exact lt_of_le_of_lt (Real.cos_le_one _) hb1
      · push Not at hb1
        have hb_Icc : b ∈ Set.Icc 0 1 := ⟨le_of_lt (hx₀.1.trans hb), hb1⟩
        filter_upwards [hhigh b hb_Icc hb, hbranch] with N hgt ⟨hN_pos, hcos_Icc, hf_cos⟩
        by_contra hle; push Not at hle
        linarith [(strictMonoOn_bifurcationAuxFn P hN_pos).monotoneOn hb_Icc hcos_Icc hle]
  refine ((Real.continuous_arccos.continuousAt (x := x₀)).tendsto.comp hcos).congr' ?_
  filter_upwards [hev_N] with N hN
  have hθ := bifurcationAngle_mem_Ioo P h1 h2 hN
  exact Real.arccos_cos (le_of_lt hθ.1) (by linarith [hθ.2, Real.pi_pos])

/-- Large-thrust asymptotic limit
`lim_{N → ∞} bifurcationAngle P N = asymptoticBifurcationAngle P`. -/
theorem tendsto_bifurcationAngle_atTop (P : RodMaterialConstants)
    (h1 : P.ζ ^ 2 + P.ι ^ 2 / P.β ^ 2 < P.η ^ 2)
    (h2 : (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ < P.β * P.det23 ^ (-(1 / 2 : ℝ))) :
    Filter.Tendsto (bifurcationAngle P) Filter.atTop (nhds (asymptoticBifurcationAngle P)) := by
  rcases asymptoticBifurcationCos_mem_Ioo P h1 h2 with ⟨hx_pos, hx_lt⟩
  have hfinf := asymptoticAuxFn_cos_eq P h1
  rw [asymptoticBifurcationAngle_def]
  exact tendsto_bifurcationAngle_of_sandwich P h1 h2 ⟨hx_pos, le_of_lt hx_lt⟩
    (Filter.eventually_gt_atTop _)
    (fun x hx hlt ↦ (tendsto_bifurcationAuxFn_atTop P hx).eventually
      (gt_mem_nhds (hfinf ▸ strictMonoOn_asymptoticAuxFn P hx ⟨le_of_lt hx_pos, le_of_lt hx_lt⟩
        hlt)))
    (fun x hx hgt ↦ (tendsto_bifurcationAuxFn_atTop P hx).eventually
      (lt_mem_nhds (hfinf ▸ strictMonoOn_asymptoticAuxFn P ⟨le_of_lt hx_pos, le_of_lt hx_lt⟩ hx
        hgt)))

/-- Continuous bifurcation at `(thrustThreshold P, 0)`:
`lim_{N → (thrustThreshold P)⁺} bifurcationAngle P N = 0`. -/
theorem tendsto_bifurcationAngle_nhdsWithin_thrustThreshold (P : RodMaterialConstants)
    (h1 : P.ζ ^ 2 + P.ι ^ 2 / P.β ^ 2 < P.η ^ 2)
    (h2 : (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ < P.β * P.det23 ^ (-(1 / 2 : ℝ))) :
    Filter.Tendsto (bifurcationAngle P)
      (nhdsWithin (thrustThreshold P) (Set.Ioi (thrustThreshold P))) (nhds 0) := by
  have hN₀_pos := thrustThreshold_pos P h1 h2
  have hf1 := bifurcationAuxFn_thrustThreshold_one P h1 h2
  rw [← Real.arccos_one]
  refine tendsto_bifurcationAngle_of_sandwich P h1 h2 ⟨zero_lt_one, le_rfl⟩ self_mem_nhdsWithin
    (fun x hx hlt ↦ ?_) (fun x hx hgt ↦ absurd hx.2 (not_le_of_gt hgt))
  let q := ((1 / P.ζ ^ 2) * (1 - x ^ 2) + (P.β ^ 2 / P.det23) * x ^ 2) ^ (P.p / 2)
  have hG_pos : 0 < (thrustThreshold P) ^ (-P.p) + q :=
    add_pos (rpow_pos_of_pos hN₀_pos _) (rpow_pos_of_pos (auxQuad_pos_of_mem_Icc P hx) _)
  have hc1 : ContinuousAt (fun N : ℝ ↦ N ^ (-P.p) + q) (thrustThreshold P) :=
    (Real.continuousAt_rpow_const _ (-P.p) (Or.inl (ne_of_gt hN₀_pos))).add continuousAt_const
  have hc2 : ContinuousAt (fun N : ℝ ↦ (N ^ (-P.p) + q) ^ (-(1 / P.p))) (thrustThreshold P) :=
    ContinuousAt.comp (g := fun t : ℝ ↦ t ^ (-(1 / P.p)))
      (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt hG_pos))) hc1
  exact ((hc2.mul continuousAt_const).mul continuousAt_const).continuousWithinAt.eventually
    (gt_mem_nhds (hf1 ▸ strictMonoOn_bifurcationAuxFn P hN₀_pos hx ⟨zero_le_one, le_rfl⟩ hlt))

/-! ## Characterization and Construction of the Sheared Tensile Equilibrium Branch -/

/-- Compliance factor identity along the sheared tensile branch solving
`shearedDilatationFn P N θ = (det23 / (β ^ 2 * ζ ^ 2) - 1)⁻¹`. -/
theorem sheared_compliance_identity (P : RodMaterialConstants) {N θ : ℝ}
    (hN : N ≠ 0) (hcos : Real.cos θ ≠ 0)
    (heq : shearedDilatationFn P N θ = (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹) :
    (1 + ((1 / P.ζ ^ 2) * N ^ 2 * Real.sin θ ^ 2 +
        (P.β ^ 2 / P.det23) * N ^ 2 * Real.cos θ ^ 2) ^ (P.p / 2)) ^ (-(1 / P.p)) =
      (P.det23 / P.β ^ 2) * (1 / (N * Real.cos θ)) *
        (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ := by
  have hβ : P.β ≠ 0 := ne_of_gt P.hβ; have hΔ : P.det23 ≠ 0 := ne_of_gt P.det23_pos
  rw [shearedDilatationFn_def] at heq
  apply mul_right_cancel₀ (b := (P.β ^ 2 / P.det23) * N * Real.cos θ)
    (mul_ne_zero (mul_ne_zero (div_ne_zero (pow_ne_zero 2 hβ) hΔ) hN) hcos)
  calc (1 + ((1 / P.ζ ^ 2) * N ^ 2 * Real.sin θ ^ 2 +
          (P.β ^ 2 / P.det23) * N ^ 2 * Real.cos θ ^ 2) ^ (P.p / 2)) ^ (-(1 / P.p)) *
        ((P.β ^ 2 / P.det23) * N * Real.cos θ)
      = (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ := by linear_combination heq
    _ = (P.det23 / P.β ^ 2) * (1 / (N * Real.cos θ)) *
          (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ * ((P.β ^ 2 / P.det23) * N * Real.cos θ) := by
        field_simp

/-- Specialization of `sheared_compliance_identity` at `θ = bifurcationAngle P N`. -/
theorem sheared_compliance_identity_bifurcationAngle (P : RodMaterialConstants)
    (h1 : P.ζ ^ 2 + P.ι ^ 2 / P.β ^ 2 < P.η ^ 2)
    (h2 : (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ < P.β * P.det23 ^ (-(1 / 2 : ℝ)))
    {N : ℝ} (hN : thrustThreshold P < N) :
    (1 + ((1 / P.ζ ^ 2) * N ^ 2 * Real.sin (bifurcationAngle P N) ^ 2 +
        (P.β ^ 2 / P.det23) * N ^ 2 * Real.cos (bifurcationAngle P N) ^ 2) ^ (P.p / 2)) ^
          (-(1 / P.p)) =
      (P.det23 / P.β ^ 2) * (1 / (N * Real.cos (bifurcationAngle P N))) *
        (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ := by
  have hθ := bifurcationAngle_mem_Ioo P h1 h2 hN
  exact sheared_compliance_identity P (ne_of_gt ((thrustThreshold_pos P h1 h2).trans hN))
    (ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩))
    (shearedDilatationFn_bifurcationAngle P h1 h2 hN)

private theorem eq_const_on_Icc_of_deriv_eq_zero {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hd : ∀ s ∈ Set.Icc 0 L, deriv f s = 0)
    {s : ℝ} (hs : s ∈ Set.Icc 0 L) : f s = f 0 := by
  have hle := (convex_Icc 0 L).norm_image_sub_le_of_norm_deriv_le (C := 0)
    (fun t _ ↦ hf t) (fun t ht ↦ by rw [hd t ht, norm_zero]) ⟨le_rfl, le_of_lt hL⟩ hs
  rw [zero_mul] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

private theorem one_add_cbif_eq (P : RodMaterialConstants)
    (h1 : P.ζ ^ 2 + P.ι ^ 2 / P.β ^ 2 < P.η ^ 2) :
    1 + (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ =
      (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ * (P.det23 / (P.β ^ 2 * P.ζ ^ 2)) := by
  let R := P.det23 / (P.β ^ 2 * P.ζ ^ 2)
  have hR : R - 1 ≠ 0 := ne_of_gt ((shearedModuli_first_iff_eta_sq P).mpr h1)
  change 1 + (R - 1)⁻¹ = (R - 1)⁻¹ * R
  field_simp; ring

private theorem complianceFactor_sheared_eq (P : RodMaterialConstants) (hγ1 : P.γ = 1)
    (h1 : P.ζ ^ 2 + P.ι ^ 2 / P.β ^ 2 < P.η ^ 2)
    (h2 : (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ < P.β * P.det23 ^ (-(1 / 2 : ℝ)))
    {N : ℝ} (hN : thrustThreshold P < N) {cfg : RodConfiguration} (eq : RodEquilibrium cfg)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    {s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) (hm : eq.m s = 0) (hn : eq.n s = N • g 2)
    (hθs : θ s = bifurcationAngle P N) :
    complianceFactor P (eq.coupleComp s) (eq.forceComp s) =
      (P.det23 / P.β ^ 2) * (1 / (N * Real.cos (bifurcationAngle P N))) *
        (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ := by
  rw [complianceFactor_euler_eq P eq hparam hs, complianceFactor_def, hγ1, one_rpow,
    stressQuadForm_pure_force_euler P eq hparam.hg φ θ hm hn, hθs]
  exact sheared_compliance_identity_bifurcationAngle P h1 h2 hN

/-- Any orientation-preserving strain-limited pure-force equilibrium with `P.γ = 1`, zero external
body loads, nonzero end thrust `eq.n cfg.L = N • g 2`, and `θ 0 ∈ (0, π / 2)` automatically
satisfies both sheared-branch moduli inequalities, `thrustThreshold P < N`, and
`θ 0 = bifurcationAngle P N`. -/
theorem sheared_pure_force_equilibrium_angle_eq {P : RodMaterialConstants}
    {cfg : RodConfiguration} {eq : RodEquilibrium cfg}
    (hγ1 : P.γ = 1) (hconst : IsStrainLimitedEquilibrium P cfg eq)
    (horient : cfg.IsOrientationPreserving)
    (hf : ∀ s ∈ Set.Icc 0 cfg.L, eq.f s = 0) (hl : ∀ s ∈ Set.Icc 0 cfg.L, eq.l s = 0)
    (hm : ∀ s ∈ Set.Icc 0 cfg.L, eq.m s = 0)
    {g : Fin 3 → Vec3} {N : ℝ} (hN_ne : N ≠ 0) (hnL : eq.n cfg.L = N • g 2)
    {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    (hθ0 : θ 0 ∈ Set.Ioo 0 (Real.pi / 2)) :
    P.ζ ^ 2 + P.ι ^ 2 / P.β ^ 2 < P.η ^ 2 ∧
      (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ < P.β * P.det23 ^ (-(1 / 2 : ℝ)) ∧
      thrustThreshold P < N ∧ θ 0 = bifurcationAngle P N := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 cfg.L := ⟨le_rfl, le_of_lt cfg.hL⟩
  have hn0 : eq.n 0 = N • g 2 := eq_n_of_end_thrust eq hf hnL h0
  have hM_zero : Set.EqOn (fun t ↦ eulerCoupleM eq g φ θ t 1) (fun _ ↦ (0 : ℝ))
      (Set.Icc 0 cfg.L) := fun t ht ↦ by
    dsimp only; rw [eulerCoupleM_apply, hm t ht, inner_zero_left]
  have hdM1_0 : deriv (fun t ↦ eulerCoupleM eq g φ θ t 1) 0 = 0 := by
    have huniq := uniqueDiffOn_Icc cfg.hL 0 h0
    rw [← (differentiable_eulerCoupleM eq g hparam.differentiable_φ hparam.differentiable_θ 1
      0).hasDerivAt.hasDerivWithinAt.derivWithin huniq, derivWithin_congr hM_zero (hM_zero h0)]
    exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.derivWithin huniq
  have hode1 := eulerCoupleM_one_deriv_eq hconst hparam hl h0 hn0
  rw [hdM1_0, show eulerCoupleM eq g φ θ 0 0 = 0 by rw [eulerCoupleM_apply, hm 0 h0,
    inner_zero_left], show eulerCoupleM eq g φ θ 0 2 = 0 by rw [eulerCoupleM_apply, hm 0 h0,
    inner_zero_left]] at hode1
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hθ0.1 (by linarith [hθ0.2, Real.pi_pos])
  have hprod_zero : (N * Real.sin (θ 0)) * (cfg.strainV 0 2 -
      shearComplianceV P (eq.coupleComp 0) (eq.forceComp 0) * N * Real.cos (θ 0)) = 0 := by
    linear_combination -hode1
  have hcase2 := sub_eq_zero.mp ((mul_eq_zero.mp hprod_zero).resolve_left
    (mul_ne_zero hN_ne (ne_of_gt hsin_pos)))
  rcases sheared_equilibrium_moduli_necessity hconst hγ1 hparam h0 (hm 0 h0) hn0
      ((cfg.isOrientationPreserving_iff.mp horient) 0 h0) hθ0 hcase2 with
    ⟨hN_pos, _, h_in1, h_in2, _, h_dil⟩
  have hN_gt : thrustThreshold P < N := by
    by_contra hle; push Not at hle
    exact not_exists_shearedDilatationFn_eq_of_le_thrustThreshold P h_in1 h_in2 hN_pos hle
      ⟨θ 0, hθ0, h_dil⟩
  exact ⟨h_in1, h_in2, hN_gt, eq_bifurcationAngle_of_mem_Ioo P h_in1 h_in2 hN_gt hθ0 h_dil⟩

/-- Complete strain, center-line, and director characterization of the sheared tensile pure-force
equilibrium branch on `[0, cfg.L]` when `φ 0 = 0` and `θ 0 = bifurcationAngle P N`. -/
theorem sheared_pure_force_equilibrium_characterization {P : RodMaterialConstants}
    {cfg : RodConfiguration} {eq : RodEquilibrium cfg}
    (hγ1 : P.γ = 1) (h1 : P.ζ ^ 2 + P.ι ^ 2 / P.β ^ 2 < P.η ^ 2)
    (h2 : (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ < P.β * P.det23 ^ (-(1 / 2 : ℝ)))
    {N : ℝ} (hN : thrustThreshold P < N) (hconst : IsStrainLimitedEquilibrium P cfg eq)
    (hf : ∀ s ∈ Set.Icc 0 cfg.L, eq.f s = 0) (hm : ∀ s ∈ Set.Icc 0 cfg.L, eq.m s = 0)
    {g : Fin 3 → Vec3} (hnL : eq.n cfg.L = N • g 2)
    {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    (hφ0 : φ 0 = 0) (hθ0 : θ 0 = bifurcationAngle P N) {s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) :
    let θ_N := bifurcationAngle P N
    let c_bif := (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹
    let u3_bif := c_bif * (-P.ι / P.β ^ 2)
    φ s = 0 ∧ θ s = θ_N ∧ cfg.strainU s = ![0, 0, u3_bif] ∧
      cfg.strainV s 0 = -c_bif * (P.det23 / (P.β ^ 2 * P.ζ ^ 2)) * Real.tan θ_N *
        Real.cos (u3_bif * s + ψ 0) ∧
      cfg.strainV s 1 = c_bif * (P.det23 / (P.β ^ 2 * P.ζ ^ 2)) * Real.tan θ_N *
        Real.sin (u3_bif * s + ψ 0) ∧
      cfg.strainV s 2 - 1 = c_bif ∧
      deriv cfg.r s = ((1 + c_bif) / Real.cos θ_N) • g 2 ∧
      cfg.d1 s = (Real.cos θ_N * Real.cos (u3_bif * s + ψ 0)) • g 0 +
        Real.sin (u3_bif * s + ψ 0) • g 1 -
        (Real.sin θ_N * Real.cos (u3_bif * s + ψ 0)) • g 2 ∧
      cfg.d2 s = -(Real.cos θ_N * Real.sin (u3_bif * s + ψ 0)) • g 0 +
        Real.cos (u3_bif * s + ψ 0) • g 1 +
        (Real.sin θ_N * Real.sin (u3_bif * s + ψ 0)) • g 2 ∧
      cfg.d3 s = Real.sin θ_N • g 0 + Real.cos θ_N • g 2 := by
  let θ_N := bifurcationAngle P N
  let c_bif := (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹
  let u3_bif := c_bif * (-P.ι / P.β ^ 2)
  have hθN_mem : θ_N ∈ Set.Ioo 0 (Real.pi / 2) := bifurcationAngle_mem_Ioo P h1 h2 hN
  have hsin_pos : 0 < Real.sin θ_N :=
    Real.sin_pos_of_pos_of_lt_pi hθN_mem.1 (by linarith [hθN_mem.2, Real.pi_pos])
  have hcos_ne : Real.cos θ_N ≠ 0 :=
    ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθN_mem.1, Real.pi_pos], hθN_mem.2⟩)
  have hdθ_zero : ∀ t ∈ Set.Icc 0 cfg.L, deriv θ t = 0 := fun t ht ↦ by
    rw [deriv_theta_eq hconst hparam ht, eulerCoupleM_apply, hm t ht, inner_zero_left, mul_zero]
  have hθ_eq : ∀ t ∈ Set.Icc 0 cfg.L, θ t = θ_N := fun t ht ↦
    (eq_const_on_Icc_of_deriv_eq_zero cfg.hL hparam.differentiable_θ hdθ_zero ht).trans hθ0
  have hdφ_zero : ∀ t ∈ Set.Icc 0 cfg.L, deriv φ t = 0 := fun t ht ↦ by
    have hode := sin_theta_mul_deriv_phi_eq hconst hparam ht
    rw [hθ_eq t ht, eulerCoupleM_apply, hm t ht, inner_zero_left, mul_zero] at hode
    exact (mul_eq_zero.mp hode).resolve_left (ne_of_gt hsin_pos)
  have hφ_eq : ∀ t ∈ Set.Icc 0 cfg.L, φ t = 0 := fun t ht ↦
    (eq_const_on_Icc_of_deriv_eq_zero cfg.hL hparam.differentiable_φ hdφ_zero ht).trans hφ0
  have hcomp_val : ∀ t ∈ Set.Icc 0 cfg.L,
      complianceFactor P (eq.coupleComp t) (eq.forceComp t) =
        (P.det23 / P.β ^ 2) * (1 / (N * Real.cos θ_N)) * c_bif := fun t ht ↦
    complianceFactor_sheared_eq P hγ1 h1 h2 hN eq hparam ht (hm t ht)
      (eq_n_of_end_thrust eq hf hnL ht) (hθ_eq t ht)
  have hβ_ne := ne_of_gt P.hβ; have hζ_ne := ne_of_gt P.hζ; have hΔ_ne := ne_of_gt P.det23_pos
  have hN_ne := ne_of_gt ((thrustThreshold_pos P h1 h2).trans hN)
  have hu_eq : ∀ t ∈ Set.Icc 0 cfg.L, cfg.strainU t = ![0, 0, u3_bif] := by
    intro t ht
    have hmc : eq.coupleComp t = 0 := by
      funext k; rw [eq.coupleComp_apply, hm t ht, inner_zero_left]; rfl
    have hfc2 : eq.forceComp t 2 = N * Real.cos θ_N := by
      simpa [hθ_eq t ht] using
        congr_fun (forceComp_of_eq_smul_g2 eq hparam ht (eq_n_of_end_thrust eq hf hnL ht)) 2
    rw [((isStrainLimitedEquilibrium_iff P cfg eq).mp hconst t ht).1]
    funext k; fin_cases k
    · simp [hmc]
    · simp [hmc]
    · change strainFromStressU P (eq.coupleComp t) (eq.forceComp t) 2 = u3_bif
      rw [strainFromStressU_two, hcomp_val t ht, hmc, hfc2]
      simp only [Pi.zero_apply, mul_zero, zero_sub]; dsimp only [u3_bif]; field_simp
  have hψ_eq : ψ s = u3_bif * s + ψ 0 := by
    let δ : ℝ → ℝ := fun t ↦ ψ t - (u3_bif * t + ψ 0)
    have hδ_diff : Differentiable ℝ δ :=
      hparam.differentiable_ψ.sub ((differentiable_id.const_mul u3_bif).add_const (ψ 0))
    have hδ_deriv : ∀ t ∈ Set.Icc 0 cfg.L, deriv δ t = 0 := fun t ht ↦ by
      have hd_lin : HasDerivAt (fun τ ↦ u3_bif * τ + ψ 0) u3_bif t := by
        simpa using ((hasDerivAt_id' t).const_mul u3_bif).add_const (ψ 0)
      have hpsi_ode := deriv_psi_add_cos_theta_mul_deriv_phi_eq hparam ht
      have hu2 : cfg.strainU t 2 = u3_bif := by simpa using congr_fun (hu_eq t ht) 2
      rw [hdφ_zero t ht, mul_zero, add_zero, hu2] at hpsi_ode
      exact ((((hparam.differentiable_ψ t).hasDerivAt.sub hd_lin).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by rw [hpsi_ode, sub_self])).deriv
    have h0_eq := eq_const_on_Icc_of_deriv_eq_zero cfg.hL hδ_diff hδ_deriv hs
    dsimp [δ] at h0_eq; linarith
  have hns := eq_n_of_end_thrust eq hf hnL hs
  have hmcs : eq.coupleComp s = 0 := by
    funext k; rw [eq.coupleComp_apply, hm s hs, inner_zero_left]; rfl
  have hfcs := forceComp_of_eq_smul_g2 eq hparam hs hns
  have hvs := ((isStrainLimitedEquilibrium_iff P cfg eq).mp hconst s hs).2
  have hv0 : cfg.strainV s 0 =
      -c_bif * (P.det23 / (P.β ^ 2 * P.ζ ^ 2)) * Real.tan θ_N * Real.cos (u3_bif * s + ψ 0) := by
    have hfc0 : eq.forceComp s 0 = -N * Real.sin θ_N * Real.cos (u3_bif * s + ψ 0) := by
      simpa [hθ_eq s hs, hψ_eq] using congr_fun hfcs 0
    rw [congr_fun hvs 0, strainFromStressV_zero, hcomp_val s hs, hfc0, Real.tan_eq_sin_div_cos]
    field_simp
  have hv1 : cfg.strainV s 1 =
      c_bif * (P.det23 / (P.β ^ 2 * P.ζ ^ 2)) * Real.tan θ_N * Real.sin (u3_bif * s + ψ 0) := by
    have hfc1 : eq.forceComp s 1 = N * Real.sin θ_N * Real.sin (u3_bif * s + ψ 0) := by
      simpa [hθ_eq s hs, hψ_eq] using congr_fun hfcs 1
    rw [congr_fun hvs 1, strainFromStressV_one, hcomp_val s hs, hfc1, Real.tan_eq_sin_div_cos]
    field_simp
  have hv2 : cfg.strainV s 2 - 1 = c_bif := by
    have hfc2 : eq.forceComp s 2 = N * Real.cos θ_N := by
      simpa [hθ_eq s hs] using congr_fun hfcs 2
    rw [congr_fun hvs 2, strainFromStressV_two, hcomp_val s hs, hmcs, hfc2]
    simp only [Pi.zero_apply, mul_zero, zero_add]; field_simp; ring
  have hdr : deriv cfg.r s = ((1 + c_bif) / Real.cos θ_N) • g 2 := by
    have hv3_eq : cfg.strainV s 2 = 1 + c_bif := by linarith
    have h1c : 1 + c_bif = c_bif * (P.det23 / (P.β ^ 2 * P.ζ ^ 2)) := one_add_cbif_eq P h1
    have hv_N : shearComplianceV P (eq.coupleComp s) (eq.forceComp s) * N =
        (1 + c_bif) / Real.cos θ_N := by
      rw [shearComplianceV_def, hcomp_val s hs, h1c]; field_simp
    rw [deriv_r_eq_eulerE_of_eq_smul_g2 hconst hparam hs hns, hφ_eq s hs, hθ_eq s hs, hv3_eq,
      show -shearComplianceV P (eq.coupleComp s) (eq.forceComp s) * N * Real.sin θ_N =
        -((1 + c_bif) / Real.cos θ_N) * Real.sin θ_N by linear_combination -Real.sin θ_N * hv_N,
      g2_eq_eulerE g 0 θ_N]
    ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp
  have hframe := hparam.frame_eq hs
  rw [hφ_eq s hs, hθ_eq s hs, hψ_eq] at hframe
  refine ⟨hφ_eq s hs, hθ_eq s hs, hu_eq s hs, hv0, hv1, hv2, hdr, ?_, ?_, ?_⟩
  · rw [← cfg.frame_zero s, hframe, eulerFrame_zero_phi_zero]
    ext k; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · rw [← cfg.frame_one s, hframe, eulerFrame_one_phi_zero]
    ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · rw [← cfg.frame_two s, hframe, eulerFrame_two_phi_zero]

private theorem hasDerivAt_const_add_smul_vec3 (r₀ v : Vec3) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ r₀ + t • v) v s :=
  (((hasDerivAt_const s r₀).add (hasDerivAt_smul_const_vec3 v s)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (zero_add v)

private theorem differentiable_const_add_smul_vec3 (r₀ v : Vec3) :
    Differentiable ℝ (fun s : ℝ ↦ r₀ + s • v) :=
  fun s ↦ (hasDerivAt_const_add_smul_vec3 r₀ v s).differentiableAt

/-- Explicit Cosserat rod configuration along the sheared tensile branch on `[0, L]`. -/
noncomputable def shearedThrustConfig (P : RodMaterialConstants) (L : ℝ) (hL : 0 < L)
    (g : Fin 3 → Vec3) (hg : IsRightHandedOrthonormalFrame g) (r₀ : Vec3) (ψ₀ N : ℝ) :
    RodConfiguration :=
  let θ_N := bifurcationAngle P N
  let c_bif := (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹
  let u3_bif := c_bif * (-P.ι / P.β ^ 2)
  eulerRodConfiguration L hL g hg (fun s ↦ r₀ + s • (((1 + c_bif) / Real.cos θ_N) • g 2))
    (fun _ ↦ 0) (fun _ ↦ θ_N) (fun s ↦ u3_bif * s + ψ₀)
    (differentiable_const_add_smul_vec3 r₀ (((1 + c_bif) / Real.cos θ_N) • g 2))
    (differentiable_const 0) (differentiable_const θ_N)
    ((differentiable_id.const_mul u3_bif).add_const ψ₀)

@[simp]
theorem shearedThrustConfig_L (P : RodMaterialConstants) (L : ℝ) (hL : 0 < L)
    (g : Fin 3 → Vec3) (hg : IsRightHandedOrthonormalFrame g) (r₀ : Vec3) (ψ₀ N : ℝ) :
    (shearedThrustConfig P L hL g hg r₀ ψ₀ N).L = L := by
  dsimp only [shearedThrustConfig]; exact eulerRodConfiguration_L _ _ _ _ _ _ _ _ _ _ _ _

/-- Center-line map of `shearedThrustConfig`. -/
theorem shearedThrustConfig_r_eq (P : RodMaterialConstants) (L : ℝ) (hL : 0 < L)
    (g : Fin 3 → Vec3) (hg : IsRightHandedOrthonormalFrame g) (r₀ : Vec3) (ψ₀ N : ℝ) :
    (shearedThrustConfig P L hL g hg r₀ ψ₀ N).r =
      fun s ↦ r₀ + s • (((1 + (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹) /
        Real.cos (bifurcationAngle P N)) • g 2) := by
  dsimp only [shearedThrustConfig]; exact eulerRodConfiguration_r _ _ _ _ _ _ _ _ _ _ _ _

@[simp]
theorem shearedThrustConfig_r (P : RodMaterialConstants) (L : ℝ) (hL : 0 < L)
    (g : Fin 3 → Vec3) (hg : IsRightHandedOrthonormalFrame g) (r₀ : Vec3) (ψ₀ N s : ℝ) :
    (shearedThrustConfig P L hL g hg r₀ ψ₀ N).r s =
      r₀ + s • (((1 + (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹) /
        Real.cos (bifurcationAngle P N)) • g 2) := by
  rw [shearedThrustConfig_r_eq]

/-- Third director formula for `shearedThrustConfig`. -/
theorem shearedThrustConfig_d3 (P : RodMaterialConstants) (L : ℝ) (hL : 0 < L)
    (g : Fin 3 → Vec3) (hg : IsRightHandedOrthonormalFrame g) (r₀ : Vec3) (ψ₀ N s : ℝ) :
    (shearedThrustConfig P L hL g hg r₀ ψ₀ N).d3 s =
      Real.sin (bifurcationAngle P N) • g 0 + Real.cos (bifurcationAngle P N) • g 2 := by
  dsimp only [shearedThrustConfig]; rw [eulerRodConfiguration_d3, eulerFrame_two_phi_zero]

/-- Euler-angle parameterization of `shearedThrustConfig`. -/
theorem shearedThrustConfig_hasEulerParameterization (P : RodMaterialConstants) (L : ℝ)
    (hL : 0 < L) (g : Fin 3 → Vec3) (hg : IsRightHandedOrthonormalFrame g)
    (r₀ : Vec3) (ψ₀ N : ℝ) :
    HasEulerParameterization (shearedThrustConfig P L hL g hg r₀ ψ₀ N) g
      (fun _ ↦ 0) (fun _ ↦ bifurcationAngle P N)
      (fun s ↦ (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ * (-P.ι / P.β ^ 2) * s + ψ₀) := by
  exact eulerRodConfiguration_hasEulerParameterization L hL g hg _ _ _ _ _ _ _ _

/-- Pure-force equilibrium state `(n = N • g 2, m = 0, f = 0, l = 0)` on `shearedThrustConfig`. -/
noncomputable def shearedThrustEquilibrium (P : RodMaterialConstants) (L : ℝ) (hL : 0 < L)
    (g : Fin 3 → Vec3) (hg : IsRightHandedOrthonormalFrame g) (r₀ : Vec3) (ψ₀ N : ℝ) :
    RodEquilibrium (shearedThrustConfig P L hL g hg r₀ ψ₀ N) where
  n := fun _ ↦ N • g 2
  m := fun _ ↦ 0
  f := fun _ ↦ 0
  l := fun _ ↦ 0
  differentiable_n := differentiable_const _
  differentiable_m := differentiable_const 0
  linear_momentum := fun _ _ ↦ by simp [deriv_const]
  angular_momentum := fun s _ ↦ by
    rw [deriv_const, shearedThrustConfig_r_eq, (hasDerivAt_const_add_smul_vec3 r₀ _ s).deriv,
      cross3_smul_left, cross3_smul_right, cross3_self]; simp

@[simp]
theorem shearedThrustEquilibrium_n (P : RodMaterialConstants) (L : ℝ) (hL : 0 < L)
    (g : Fin 3 → Vec3) (hg : IsRightHandedOrthonormalFrame g) (r₀ : Vec3) (ψ₀ N s : ℝ) :
    (shearedThrustEquilibrium P L hL g hg r₀ ψ₀ N).n s = N • g 2 := by rfl

@[simp]
theorem shearedThrustEquilibrium_m (P : RodMaterialConstants) (L : ℝ) (hL : 0 < L)
    (g : Fin 3 → Vec3) (hg : IsRightHandedOrthonormalFrame g) (r₀ : Vec3) (ψ₀ N s : ℝ) :
    (shearedThrustEquilibrium P L hL g hg r₀ ψ₀ N).m s = 0 := by rfl

@[simp]
theorem shearedThrustEquilibrium_f (P : RodMaterialConstants) (L : ℝ) (hL : 0 < L)
    (g : Fin 3 → Vec3) (hg : IsRightHandedOrthonormalFrame g) (r₀ : Vec3) (ψ₀ N s : ℝ) :
    (shearedThrustEquilibrium P L hL g hg r₀ ψ₀ N).f s = 0 := by rfl

@[simp]
theorem shearedThrustEquilibrium_l (P : RodMaterialConstants) (L : ℝ) (hL : 0 < L)
    (g : Fin 3 → Vec3) (hg : IsRightHandedOrthonormalFrame g) (r₀ : Vec3) (ψ₀ N s : ℝ) :
    (shearedThrustEquilibrium P L hL g hg r₀ ψ₀ N).l s = 0 := by rfl

/-- Orientation preservation of `shearedThrustConfig` for `N > thrustThreshold P`. -/
theorem shearedThrustConfig_isOrientationPreserving (P : RodMaterialConstants) (L : ℝ)
    (hL : 0 < L) (g : Fin 3 → Vec3) (hg : IsRightHandedOrthonormalFrame g)
    (r₀ : Vec3) (ψ₀ : ℝ) (h1 : P.ζ ^ 2 + P.ι ^ 2 / P.β ^ 2 < P.η ^ 2)
    (h2 : (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ < P.β * P.det23 ^ (-(1 / 2 : ℝ)))
    (N : ℝ) (hN : thrustThreshold P < N) :
    (shearedThrustConfig P L hL g hg r₀ ψ₀ N).IsOrientationPreserving := by
  rw [RodConfiguration.isOrientationPreserving_iff]; intro s _
  let θ_N := bifurcationAngle P N; let c_bif := (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹
  have hθ : θ_N ∈ Set.Ioo 0 (Real.pi / 2) := bifurcationAngle_mem_Ioo P h1 h2 hN
  have hcos_ne : Real.cos θ_N ≠ 0 :=
    ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
  have hcbif_pos : 0 < c_bif := inv_pos.mpr ((shearedModuli_first_iff_eta_sq P).mpr h1)
  rw [RodConfiguration.strainV_apply, RodConfiguration.frame_two, shearedThrustConfig_r_eq,
    (hasDerivAt_const_add_smul_vec3 r₀ _ s).deriv, shearedThrustConfig_d3, inner_add_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    hg.inner_eq_zero (by decide : (2 : Fin 3) ≠ 0), hg.inner_self 2]
  have hv3_eq : ((1 + c_bif) / Real.cos θ_N) * (Real.sin θ_N * 0) +
      ((1 + c_bif) / Real.cos θ_N) * (Real.cos θ_N * 1) = 1 + c_bif := by field_simp; ring
  change 0 < ((1 + c_bif) / Real.cos θ_N) * (Real.sin θ_N * 0) +
    ((1 + c_bif) / Real.cos θ_N) * (Real.cos θ_N * 1)
  rw [hv3_eq]; linarith

/-- `(shearedThrustConfig, shearedThrustEquilibrium)` satisfies the strain-limiting constitutive
law for `P.γ = 1` and `N > thrustThreshold P`. -/
theorem shearedThrustEquilibrium_isStrainLimitedEquilibrium (P : RodMaterialConstants)
    (hγ1 : P.γ = 1) (L : ℝ) (hL : 0 < L)
    (g : Fin 3 → Vec3) (hg : IsRightHandedOrthonormalFrame g) (r₀ : Vec3) (ψ₀ : ℝ)
    (h1 : P.ζ ^ 2 + P.ι ^ 2 / P.β ^ 2 < P.η ^ 2)
    (h2 : (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ < P.β * P.det23 ^ (-(1 / 2 : ℝ)))
    (N : ℝ) (hN : thrustThreshold P < N) :
    IsStrainLimitedEquilibrium P (shearedThrustConfig P L hL g hg r₀ ψ₀ N)
      (shearedThrustEquilibrium P L hL g hg r₀ ψ₀ N) := by
  let cfg := shearedThrustConfig P L hL g hg r₀ ψ₀ N
  let eq := shearedThrustEquilibrium P L hL g hg r₀ ψ₀ N
  let θ_N := bifurcationAngle P N; let c_bif := (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹
  let u3_bif := c_bif * (-P.ι / P.β ^ 2); let ψ_fn : ℝ → ℝ := fun s ↦ u3_bif * s + ψ₀
  have hparam := shearedThrustConfig_hasEulerParameterization P L hL g hg r₀ ψ₀ N
  have hθ : θ_N ∈ Set.Ioo 0 (Real.pi / 2) := bifurcationAngle_mem_Ioo P h1 h2 hN
  have hcos_ne : Real.cos θ_N ≠ 0 :=
    ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
  have hN_ne := ne_of_gt ((thrustThreshold_pos P h1 h2).trans hN)
  have hβ_ne := ne_of_gt P.hβ; have hζ_ne := ne_of_gt P.hζ; have hΔ_ne := ne_of_gt P.det23_pos
  have h1c : 1 + c_bif = c_bif * (P.det23 / (P.β ^ 2 * P.ζ ^ 2)) := one_add_cbif_eq P h1
  rw [isStrainLimitedEquilibrium_iff]; intro s hs
  have hmc : eq.coupleComp s = 0 := by
    funext k; rw [eq.coupleComp_apply, shearedThrustEquilibrium_m, inner_zero_left]; rfl
  have hfc := forceComp_of_eq_smul_g2 eq hparam hs
    (shearedThrustEquilibrium_n P L hL g hg r₀ ψ₀ N s)
  have hcomp : complianceFactor P (eq.coupleComp s) (eq.forceComp s) =
      (P.det23 / P.β ^ 2) * (1 / (N * Real.cos θ_N)) * c_bif :=
    complianceFactor_sheared_eq P hγ1 h1 h2 hN eq hparam hs
      (shearedThrustEquilibrium_m P L hL g hg r₀ ψ₀ N s)
      (shearedThrustEquilibrium_n P L hL g hg r₀ ψ₀ N s) rfl
  have hdr : deriv cfg.r s = ((1 + c_bif) / Real.cos θ_N) • g 2 := by
    dsimp only [cfg]; rw [shearedThrustConfig_r_eq]
    exact (hasDerivAt_const_add_smul_vec3 r₀ _ s).deriv
  have hdψ : deriv ψ_fn s = u3_bif := by simp [ψ_fn]
  constructor
  · funext k; fin_cases k
    · rw [Fin.zero_eta, strainU_zero_euler hparam hs, deriv_const, hmc]; simp
    · rw [Fin.mk_one, strainU_one_euler hparam hs, deriv_const, hmc]; simp
    · change cfg.strainU s 2 = strainFromStressU P (eq.coupleComp s) (eq.forceComp s) 2
      have hfc2 : eq.forceComp s 2 = N * Real.cos θ_N := by simpa [θ_N] using congr_fun hfc 2
      rw [strainU_two_euler hparam hs, deriv_const, zero_mul, add_zero, hdψ,
        strainFromStressU_two, hcomp, hmc, hfc2]
      simp only [Pi.zero_apply, mul_zero, zero_sub]; dsimp only [u3_bif]; field_simp
  · have hfr := cfg.frame_isRightHandedOrthonormal hs
    have hdr_exp : deriv cfg.r s =
        (((1 + c_bif) / Real.cos θ_N) * (-Real.sin θ_N * Real.cos (ψ_fn s))) • cfg.frame s 0 +
          (((1 + c_bif) / Real.cos θ_N) * (Real.sin θ_N * Real.sin (ψ_fn s))) • cfg.frame s 1 +
          (((1 + c_bif) / Real.cos θ_N) * Real.cos θ_N) • cfg.frame s 2 := by
      rw [hdr, g2_eq_eulerFrame g 0 θ_N (ψ_fn s), ← hparam.frame_eq hs]
      ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    funext k; fin_cases k
    · have hfc0 : eq.forceComp s 0 = -N * Real.sin θ_N * Real.cos (ψ_fn s) := by
        simpa [θ_N, ψ_fn, u3_bif, c_bif] using congr_fun hfc 0
      rw [Fin.zero_eta, cfg.strainV_apply, hdr_exp, inner_add_left, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, hfr.inner_self 0,
        hfr.inner_eq_zero (by decide : (1 : Fin 3) ≠ 0),
        hfr.inner_eq_zero (by decide : (2 : Fin 3) ≠ 0), strainFromStressV_zero, hcomp, hfc0, h1c]
      field_simp; ring
    · have hfc1 : eq.forceComp s 1 = N * Real.sin θ_N * Real.sin (ψ_fn s) := by
        simpa [θ_N, ψ_fn, u3_bif, c_bif] using congr_fun hfc 1
      rw [Fin.mk_one, cfg.strainV_apply, hdr_exp, inner_add_left, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        hfr.inner_eq_zero (by decide : (0 : Fin 3) ≠ 1), hfr.inner_self 1,
        hfr.inner_eq_zero (by decide : (2 : Fin 3) ≠ 1), strainFromStressV_one, hcomp, hfc1, h1c]
      field_simp; ring
    · change cfg.strainV s 2 = strainFromStressV P (eq.coupleComp s) (eq.forceComp s) 2
      have hfc2 : eq.forceComp s 2 = N * Real.cos θ_N := by simpa [θ_N] using congr_fun hfc 2
      rw [cfg.strainV_apply, hdr_exp, inner_add_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left,
        hfr.inner_eq_zero (by decide : (0 : Fin 3) ≠ 2),
        hfr.inner_eq_zero (by decide : (1 : Fin 3) ≠ 2), hfr.inner_self 2,
        strainFromStressV_two, hcomp, hmc, hfc2]
      simp only [Pi.zero_apply, mul_zero, zero_add]; field_simp

/-! ## Boundary-Value Multiplicity under Zero Resultant Couple and Chiral Non-Vacuity -/

/-- Clamped initial directors `d₃(0) = g 2` exclude every Euler-parameterized configuration with
polar angle `θ(0) ∈ (0, π)`. -/
theorem clamped_d3_excludes_sheared_angle {cfg : RodConfiguration} {g : Fin 3 → Vec3}
    {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ) (hd3_0 : cfg.d3 0 = g 2) :
    θ 0 ∉ Set.Ioo 0 Real.pi := by
  intro hθ
  have hfr0 : g 2 = eulerE g (φ 0) (θ 0) 2 := by
    rw [← hd3_0, ← cfg.frame_two 0, hparam.frame_eq ⟨le_rfl, le_of_lt cfg.hL⟩, eulerFrame_two]
  have hin := congr_arg (fun v ↦ ⟪v, g 2⟫) hfr0
  simp only [eulerE_two, inner_add_left, real_inner_smul_left,
    hparam.hg.inner_eq_zero (by decide : (0 : Fin 3) ≠ 2),
    hparam.hg.inner_eq_zero (by decide : (1 : Fin 3) ≠ 2), hparam.hg.inner_self 2] at hin
  nlinarith [Real.cos_sq_add_sin_sq (θ 0), sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)]

/-- Under `P.γ = 1`, both sheared-branch moduli inequalities, and `N > thrustThreshold P`, the
zero-resultant-couple boundary-value problem on `[0, 1]` admits distinct unsheared and sheared
orientation-preserving strain-limited equilibria with zero body loads. -/
theorem exists_multiple_equilibria_zero_resultant_couple (P : RodMaterialConstants)
    (hγ1 : P.γ = 1) (h1 : P.ζ ^ 2 + P.ι ^ 2 / P.β ^ 2 < P.η ^ 2)
    (h2 : (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ < P.β * P.det23 ^ (-(1 / 2 : ℝ)))
    {N : ℝ} (hN : thrustThreshold P < N)
    {g : Fin 3 → Vec3} (hg : IsRightHandedOrthonormalFrame g) (o : Vec3) :
    ∃ (cfg₁ : RodConfiguration) (eq₁ : RodEquilibrium cfg₁)
      (cfg₂ : RodConfiguration) (eq₂ : RodEquilibrium cfg₂),
      cfg₁.L = 1 ∧ cfg₂.L = 1 ∧ cfg₁.IsOrientationPreserving ∧ cfg₂.IsOrientationPreserving ∧
        IsStrainLimitedEquilibrium P cfg₁ eq₁ ∧ IsStrainLimitedEquilibrium P cfg₂ eq₂ ∧
        (∀ s ∈ Set.Icc 0 1, eq₁.f s = 0 ∧ eq₁.l s = 0) ∧
        (∀ s ∈ Set.Icc 0 1, eq₂.f s = 0 ∧ eq₂.l s = 0) ∧
        (cfg₁.r 0 = o ∧ eq₁.m 1 + cross3 (cfg₁.r 1 - o) (eq₁.n 1) - eq₁.m 0 = 0 ∧
          eq₁.n 1 = N • g 2) ∧
        (cfg₂.r 0 = o ∧ eq₂.m 1 + cross3 (cfg₂.r 1 - o) (eq₂.n 1) - eq₂.m 0 = 0 ∧
          eq₂.n 1 = N • g 2) ∧
        cfg₁.d3 1 = g 2 ∧
        cfg₂.d3 1 = Real.sin (bifurcationAngle P N) • g 0 +
          Real.cos (bifurcationAngle P N) • g 2 ∧
        cfg₁.d3 1 ≠ cfg₂.d3 1 ∧ cfg₂.d3 0 ≠ g 2 := by
  have hN_pos : 0 < N := (thrustThreshold_pos P h1 h2).trans hN
  let c₁ := complianceFactor P 0 ![0, 0, N]
  let u3₁ := c₁ * (1 / P.det23) * (-P.ι * N)
  let v3₁ := 1 + c₁ * (1 / P.det23) * (P.β ^ 2 * N)
  have hv3₁_pos : 0 < v3₁ := by
    have hterm : 0 < c₁ * (1 / P.det23) * (P.β ^ 2 * N) :=
      mul_pos (mul_pos (complianceFactor_pos P 0 ![0, 0, N]) (one_div_pos.mpr P.det23_pos))
        (mul_pos (sq_pos_of_pos P.hβ) hN_pos)
    dsimp [v3₁]; linarith
  let cfg₁ := eulerRodConfiguration 1 one_pos g hg (fun s ↦ o + s • (v3₁ • g 2))
    (fun _ ↦ 0) (fun _ ↦ 0) (fun s ↦ u3₁ * s)
    (differentiable_const_add_smul_vec3 o (v3₁ • g 2))
    (differentiable_const 0) (differentiable_const 0) (differentiable_id.const_mul u3₁)
  have hL₁ : cfg₁.L = 1 := eulerRodConfiguration_L _ _ _ _ _ _ _ _ _ _ _ _
  have hr₁ : cfg₁.r = fun s ↦ o + s • (v3₁ • g 2) :=
    eulerRodConfiguration_r _ _ _ _ _ _ _ _ _ _ _ _
  have hparam₁ : HasEulerParameterization cfg₁ g (fun _ ↦ 0) (fun _ ↦ 0) (fun s ↦ u3₁ * s) :=
    eulerRodConfiguration_hasEulerParameterization 1 one_pos g hg _ _ _ _ _ _ _ _
  have hdr₁ : ∀ s : ℝ, deriv cfg₁.r s = v3₁ • g 2 := fun s ↦ by
    rw [hr₁]; exact (hasDerivAt_const_add_smul_vec3 o (v3₁ • g 2) s).deriv
  let eq₁ : RodEquilibrium cfg₁ :=
    { n := fun _ ↦ N • g 2, m := fun _ ↦ 0, f := fun _ ↦ 0, l := fun _ ↦ 0
      differentiable_n := differentiable_const _, differentiable_m := differentiable_const 0
      linear_momentum := fun _ _ ↦ by simp [deriv_const]
      angular_momentum := fun s _ ↦ by
        rw [deriv_const, hdr₁ s, cross3_smul_left, cross3_smul_right, cross3_self]; simp }
  have hd3₁ : ∀ s : ℝ, cfg₁.d3 s = g 2 := fun s ↦ by
    dsimp only [cfg₁]; rw [eulerRodConfiguration_d3, eulerFrame_two_theta_zero]
  have hv₁_eq : ∀ s ∈ Set.Icc 0 cfg₁.L, cfg₁.strainV s = ![0, 0, v3₁] := by
    intro s hs
    have hfr := cfg₁.frame_isRightHandedOrthonormal hs
    have hd3_fr : cfg₁.frame s 2 = g 2 := by rw [cfg₁.frame_two, hd3₁ s]
    funext k; fin_cases k
    · rw [Fin.zero_eta, cfg₁.strainV_apply, hdr₁ s, ← hd3_fr, real_inner_smul_left,
        hfr.inner_eq_zero (by decide : (2 : Fin 3) ≠ 0)]; simp
    · rw [Fin.mk_one, cfg₁.strainV_apply, hdr₁ s, ← hd3_fr, real_inner_smul_left,
        hfr.inner_eq_zero (by decide : (2 : Fin 3) ≠ 1)]; simp
    · change cfg₁.strainV s 2 = v3₁
      rw [cfg₁.strainV_apply, hdr₁ s, ← hd3_fr, real_inner_smul_left, hfr.inner_self 2, mul_one]
  have horient₁ : cfg₁.IsOrientationPreserving := by
    rw [cfg₁.isOrientationPreserving_iff]; intro s hs; rw [hv₁_eq s hs]; exact hv3₁_pos
  have hconst₁ : IsStrainLimitedEquilibrium P cfg₁ eq₁ := by
    rw [isStrainLimitedEquilibrium_iff]; intro s hs
    have hmc : eq₁.coupleComp s = 0 := by funext k; rw [eq₁.coupleComp_apply]; simp [eq₁]
    have hfc : eq₁.forceComp s = ![0, 0, N] := by
      rw [forceComp_of_eq_smul_g2 eq₁ hparam₁ hs (rfl : eq₁.n s = N • g 2)]
      funext k; fin_cases k <;> simp
    have hdu3 : deriv (fun t ↦ u3₁ * t) s = u3₁ := by simp
    rw [hmc, hfc, hv₁_eq s hs]; refine ⟨?_, by funext k; fin_cases k <;> simp [v3₁, c₁]⟩
    funext k; fin_cases k
    · rw [Fin.zero_eta, strainU_zero_euler hparam₁ hs, deriv_const]; simp
    · rw [Fin.mk_one, strainU_one_euler hparam₁ hs, deriv_const]; simp
    · change cfg₁.strainU s 2 = strainFromStressU P 0 ![0, 0, N] 2
      rw [strainU_two_euler hparam₁ hs, deriv_const, zero_mul, add_zero, hdu3,
        strainFromStressU_two]
      dsimp [u3₁, c₁]; ring
  let cfg₂ := shearedThrustConfig P 1 one_pos g hg o 0 N
  let eq₂ := shearedThrustEquilibrium P 1 one_pos g hg o 0 N
  have hθ := bifurcationAngle_mem_Ioo P h1 h2 hN
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hd3₂_ne : Real.sin (bifurcationAngle P N) • g 0 +
      Real.cos (bifurcationAngle P N) • g 2 ≠ g 2 := fun heq ↦ by
    have hin := congr_arg (fun v ↦ ⟪v, g 0⟫) heq
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hg.inner_self 0,
      hg.inner_eq_zero (by decide : (2 : Fin 3) ≠ 0)] at hin
    linarith
  refine ⟨cfg₁, eq₁, cfg₂, eq₂, hL₁, shearedThrustConfig_L P 1 one_pos g hg o 0 N, horient₁,
    shearedThrustConfig_isOrientationPreserving P 1 one_pos g hg o 0 h1 h2 N hN, hconst₁,
    shearedThrustEquilibrium_isStrainLimitedEquilibrium P hγ1 1 one_pos g hg o 0 h1 h2 N hN,
    fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩, ?_, ?_, hd3₁ 1,
    shearedThrustConfig_d3 P 1 one_pos g hg o 0 N 1, ?_, ?_⟩
  · refine ⟨by rw [hr₁]; simp, ?_, rfl⟩
    have hr1 : cfg₁.r 1 - o = v3₁ • g 2 := by rw [hr₁]; simp
    rw [hr1]; change (0 : Vec3) + cross3 (v3₁ • g 2) (N • g 2) - 0 = 0
    rw [cross3_smul_left, cross3_smul_right, cross3_self]; simp
  · refine ⟨by dsimp [cfg₂]; simp, ?_, rfl⟩
    have hr2 : cfg₂.r 1 - o = ((1 + (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹) /
        Real.cos (bifurcationAngle P N)) • g 2 := by
      dsimp [cfg₂]; simp
    rw [hr2]; dsimp [eq₂]
    rw [shearedThrustEquilibrium_m, shearedThrustEquilibrium_m, shearedThrustEquilibrium_n,
      cross3_smul_left, cross3_smul_right, cross3_self]; simp
  · rw [hd3₁ 1, shearedThrustConfig_d3]; exact hd3₂_ne.symm
  · rw [shearedThrustConfig_d3]; exact hd3₂_ne

/-- Explicit chiral (`ι = 1 ≠ 0`) material parameter witness admitting the supercritical tensile
shearing bifurcation. -/
def chiralBifurcatingRod : RodMaterialConstants where
  p := 2; α := 1; β := 1; γ := 1; ζ := 1; η := 3; ι := 1
  hp := by norm_num
  hα := by norm_num
  hβ := by norm_num
  hγ := by norm_num
  hζ := by norm_num
  hη := by norm_num
  hΔ := by norm_num

/-- Joint verification of `γ = 1`, chirality (`ι ≠ 0`), orientation-preservation chiral modulus
condition, both sheared-branch moduli inequalities, and `thrustThreshold chiralBifurcatingRod < 2`
for `chiralBifurcatingRod`. -/
theorem chiralBifurcatingRod_properties :
    chiralBifurcatingRod.γ = 1 ∧ chiralBifurcatingRod.ι ≠ 0 ∧
      1 + chiralBifurcatingRod.ι ^ 2 / chiralBifurcatingRod.β ^ 2 < chiralBifurcatingRod.η ^ 2 ∧
      chiralBifurcatingRod.ζ ^ 2 + chiralBifurcatingRod.ι ^ 2 / chiralBifurcatingRod.β ^ 2 <
        chiralBifurcatingRod.η ^ 2 ∧
      (chiralBifurcatingRod.det23 /
          (chiralBifurcatingRod.β ^ 2 * chiralBifurcatingRod.ζ ^ 2) - 1)⁻¹ <
        chiralBifurcatingRod.β * chiralBifurcatingRod.det23 ^ (-(1 / 2 : ℝ)) ∧
      thrustThreshold chiralBifurcatingRod < 2 := by
  have h1 : chiralBifurcatingRod.ζ ^ 2 +
      chiralBifurcatingRod.ι ^ 2 / chiralBifurcatingRod.β ^ 2 < chiralBifurcatingRod.η ^ 2 := by
    norm_num [chiralBifurcatingRod]
  have h1' := (shearedModuli_first_iff_eta_sq chiralBifurcatingRod).mpr h1
  have hdet : chiralBifurcatingRod.det23 = 8 := by rw [det23_eq]; norm_num [chiralBifurcatingRod]
  have h2 : (chiralBifurcatingRod.det23 /
      (chiralBifurcatingRod.β ^ 2 * chiralBifurcatingRod.ζ ^ 2) - 1)⁻¹ <
      chiralBifurcatingRod.β * chiralBifurcatingRod.det23 ^ (-(1 / 2 : ℝ)) := by
    rw [shearedModuli_second_iff_sq chiralBifurcatingRod h1', hdet]
    norm_num [chiralBifurcatingRod]
  have hthresh : thrustThreshold chiralBifurcatingRod < 2 := by
    have hrpow := thrustThreshold_rpow_neg_p chiralBifurcatingRod h1 h2
    have hp : chiralBifurcatingRod.p = 2 := rfl
    rw [hp] at hrpow
    have hval : (thrustThreshold chiralBifurcatingRod) ^ (-(2 : ℝ)) = 41 / 64 := by
      rw [hrpow, hdet]; norm_num [chiralBifurcatingRod]
    have hgt : (2 : ℝ) ^ (-(2 : ℝ)) < (thrustThreshold chiralBifurcatingRod) ^ (-(2 : ℝ)) := by
      rw [hval, rpow_neg zero_le_two, rpow_ofNat]; norm_num
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [heq] at hgt; exact lt_irrefl _ hgt
    · linarith [rpow_lt_rpow_of_neg two_pos hlt (by norm_num : -(2 : ℝ) < 0)]
  exact ⟨rfl, by norm_num [chiralBifurcatingRod], by norm_num [chiralBifurcatingRod],
    h1, h2, hthresh⟩

/-- Genuine-carrier counterexample refuting the printed `1 + ...` bracket in the intermediate
derivative formula for `bifurcationAuxFn` at `P = chiralBifurcatingRod`,
`N = 2 > thrustThreshold P`, and `x = 0 ∈ [0, 1]`. -/
theorem exists_printed_bifurcationAuxFn_deriv_counterexample :
    ∃ (P : RodMaterialConstants) (N x : ℝ),
      P.γ = 1 ∧ P.ζ ^ 2 + P.ι ^ 2 / P.β ^ 2 < P.η ^ 2 ∧
        (P.det23 / (P.β ^ 2 * P.ζ ^ 2) - 1)⁻¹ < P.β * P.det23 ^ (-(1 / 2 : ℝ)) ∧
        thrustThreshold P < N ∧ x ∈ Set.Icc 0 1 ∧
        deriv (bifurcationAuxFn P N) x ≠
          (N ^ (-P.p) +
              ((1 / P.ζ ^ 2) * (1 - x ^ 2) + (P.β ^ 2 / P.det23) * x ^ 2) ^ (P.p / 2)) ^
                (-(1 / P.p) - 1) * (P.β ^ 2 / P.det23) *
            (1 + ((1 / P.ζ ^ 2) * (1 - x ^ 2) + (P.β ^ 2 / P.det23) * x ^ 2) ^ (P.p / 2 - 1) *
              (1 / P.ζ ^ 2 - P.β ^ 2 / P.det23) * x ^ 2) := by
  rcases chiralBifurcatingRod_properties with ⟨hγ1, _, _, h1, h2, hthresh⟩
  refine ⟨chiralBifurcatingRod, 2, 0, hγ1, h1, h2, hthresh, ⟨le_rfl, zero_le_one⟩, ?_⟩
  rw [(hasDerivAt_bifurcationAuxFn chiralBifurcatingRod two_pos ⟨le_rfl, zero_le_one⟩).deriv]
  set G0 := (2 : ℝ) ^ (-chiralBifurcatingRod.p) +
    ((1 / chiralBifurcatingRod.ζ ^ 2) * (1 - (0 : ℝ) ^ 2) +
      (chiralBifurcatingRod.β ^ 2 / chiralBifurcatingRod.det23) * (0 : ℝ) ^ 2) ^
        (chiralBifurcatingRod.p / 2)
  have hG0_val : G0 = 5 / 4 := by
    dsimp [G0]; rw [det23_eq]; norm_num [chiralBifurcatingRod]
  have hpref_pos : 0 < G0 ^ (-(1 / chiralBifurcatingRod.p) - 1) *
      (chiralBifurcatingRod.β ^ 2 / chiralBifurcatingRod.det23) :=
    mul_pos (rpow_pos_of_pos (by linarith) _)
      (div_pos (sq_pos_of_pos chiralBifurcatingRod.hβ) chiralBifurcatingRod.det23_pos)
  intro heq
  simp only [show (0 : ℝ) ^ 2 = 0 by norm_num, mul_zero, add_zero] at heq
  linarith [mul_left_cancel₀ (ne_of_gt hpref_pos) heq]

end Papers.arxiv_2205_10875
