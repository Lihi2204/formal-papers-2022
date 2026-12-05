module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Akerson, "Optimal Structures for
   Failure Resistance Under Impact", arXiv:2207.09678 (arXiv:2207.09678v1),
   https://arxiv.org/abs/2207.09678, DOI: https://doi.org/10.1016/j.jmps.2022.105172. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.Poromechanics
public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2207_09678.Defs
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Pointwise Constitutive Laws for Coupled Plasticity and Phase-Field Damage

Pointwise constitutive laws, stored-energy derivatives, Mises and flow-direction kinematics,
power-law hardening and viscoplastic potentials, asymptotic limits, irreversible subdifferential
KKT characterizations, and concrete `table1Material` benchmark specializations for Andrew Akerson,
*Optimal Structures for Failure Resistance Under Impact* (`arXiv:2207.09678v1`), formalized
under standard Lean axioms.

## Main declarations

- **Damage**: `degradation`, `degradationDeriv`, `degradationDeriv2`, `hasDerivAt_degradation`,
  `hasDerivAt_degradationDeriv`, `degradation_pos`, `damageHardening`, `damageHardeningDeriv`,
  `damageHardeningDeriv2`, `hasDerivAt_damageHardening`, `hasDerivAt_damageHardeningDeriv`,
  `convexOn_damageHardening`.
- **Volumetric split & stored energy**: `tracePos`, `traceNeg`, `tracePos_add_traceNeg`,
  `tracePos_mul_traceNeg`, `tracePos_sq_add_traceNeg_sq`, `elasticStrain`, `matrixInnerCLM`,
  `hasGradientAt_iff_hasFDerivAt_matrixInnerCLM`, `elasticEnergy`, `cauchyStress`,
  `hasGradientAt_elasticEnergy_strain`, `hasFDerivAt_elasticEnergy_strain`,
  `elasticEnergyDerivDamage`, `hasDerivAt_elasticEnergy_damage`.
- **Mises & flow**: `accumPlasticRate`, `normalizedDevStress`, `normalizedMisesStress`,
  `misesStress`, `plasticFlowDir`, `frobenius_norm_sq_plasticFlowDir`,
  `normalizedMisesStress_eq_three_mul_shearModulus_mul_vonMisesStrain`,
  `accumPlasticRate_smul_plasticFlowDir`, `frobenius_inner_normalizedDevStress_plasticFlowDir`,
  `hasGradientAt_normalizedMisesStress`, `hasFDerivAt_normalizedMisesStress`.
- **Hardening, rate potentials & benchmark specializations**: `plasticPotential`, `hardeningStress`,
  `hasDerivAt_plasticPotential`, `convexOn_plasticPotential_Ici`, `plasticRatePotReal`,
  `plasticRateDeriv`, `hasDerivAt_plasticRatePotReal`, `convexOn_plasticRatePotReal_Ici`,
  `tendsto_hardeningStress_atTop`, `tendsto_plasticPotential_atTop`,
  `tendsto_plasticRateDeriv_atTop`, `tendsto_plasticRatePotReal_atTop`, `irreversiblePotential`,
  `plasticRatePot`, `rateIndepDamageRatePot`, `mem_subdifferential_rateIndepDamageRatePot_iff`,
  `mem_subdifferential_plasticRatePot_iff`, `existsUnique_mem_subdifferential_plasticRatePot`,
  `table1ShearStrain`, `table1_shearStrain_properties`,
  `table1_tension_compression_asymmetry`, `table1_plastic_elastic_separation`,
  `table1_damage_kkt_complementarity`.

## Source correspondence

- `main.tex` (`arXiv:2207.09678v1`, `\label{sec:forward}`,
  Eqs. (2)–(8), (10b)–(10d)):
  `accumPlasticRate`, `elasticEnergy`, `cauchyStress`, `hasGradientAt_elasticEnergy_strain`,
  `hasFDerivAt_elasticEnergy_strain`, `hasDerivAt_elasticEnergy_damage`, `degradation`,
  `damageHardening`, `tracePos`, `traceNeg`, `plasticPotential`, `plasticRatePotReal`,
  `irreversiblePotential`, `plasticRatePot`, `rateIndepDamageRatePot`, `normalizedMisesStress`,
  `plasticFlowDir`, and KKT laws (`\label{eq:for_yield}`–`\label{eq:for_a}`).
- Asymptotic limit normalization (Eq. (7)): as $n \to +\infty$,
  $\sigma_0(q) \to 2\sigma_y$ ($q > 0$) and $W^p(q) \to 2\sigma_y q$ ($q \ge 0$), while as
  $m \to +\infty$, $\bar{g}^*(\dot{q}) \to \sigma_y \dot{q}$ ($\dot{q} \ge 0$) and
  $\bar{g}^{*\prime}(\dot{q}) \to \sigma_y$ ($\dot{q} > 0$).
-/

public section

namespace Papers.arxiv_2207_09678

open Filter Set Topology
open scoped Matrix.Norms.Frobenius InnerProductSpace

private lemma convexOn_Ici_of_hasDerivAt {f f' : ℝ → ℝ} (hc : Continuous f)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hm : MonotoneOn f' (Ioi 0)) : ConvexOn ℝ (Ici 0) f := by
  refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) hc.continuousOn
    (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt) fun x hx y hy hxy ↦ ?_
  rw [interior_Ici] at hx hy; rw [(hd x).deriv, (hd y).deriv]; exact hm hx hy hxy

/-! ### Damage Degradation and Hardening Functions -/

section DamageFunctions

/-- Quadratic damage degradation `d(a) = (1 - a) ^ 2 + d₁ * a ^ 2`. -/
def degradation (d1 a : ℝ) : ℝ := (1 - a) ^ 2 + d1 * a ^ 2
/-- First derivative `d'(a) = -2 * (1 - a) + 2 * d₁ * a` of `degradation d₁`. -/
def degradationDeriv (d1 a : ℝ) : ℝ := -2 * (1 - a) + 2 * d1 * a
/-- Second derivative `d''(a) = 2 * (1 + d₁)` of `degradation d₁`. -/
def degradationDeriv2 (d1 : ℝ) : ℝ := 2 * (1 + d1)
theorem degradation_def (d1 a : ℝ) : degradation d1 a = (1 - a) ^ 2 + d1 * a ^ 2 := by rfl
theorem degradationDeriv_def (d1 a : ℝ) :
    degradationDeriv d1 a = -2 * (1 - a) + 2 * d1 * a := by rfl
theorem degradationDeriv2_def (d1 : ℝ) : degradationDeriv2 d1 = 2 * (1 + d1) := by rfl
@[simp, grind =] theorem degradation_zero (d1 : ℝ) : degradation d1 0 = 1 := by
  simp [degradation_def]
@[simp, grind =] theorem degradation_one (d1 : ℝ) : degradation d1 1 = d1 := by
  simp [degradation_def]
@[simp, grind =] theorem degradationDeriv_zero (d1 : ℝ) : degradationDeriv d1 0 = -2 := by
  simp [degradationDeriv_def]
@[simp, grind =] theorem degradationDeriv_one (d1 : ℝ) : degradationDeriv d1 1 = 2 * d1 := by
  simp [degradationDeriv_def]
/-- First derivative of `degradation d₁`. -/
theorem hasDerivAt_degradation (d1 a : ℝ) :
    HasDerivAt (degradation d1) (degradationDeriv d1 a) a := by
  rw [show degradation d1 = fun x ↦ (1 - x) ^ 2 + d1 * x ^ 2 from funext (degradation_def d1),
    degradationDeriv_def]
  exact ((((hasDerivAt_id' a).const_sub (1 : ℝ)).pow 2).fun_add
    (((hasDerivAt_id' a).pow 2).const_mul d1)).congr_deriv (by ring)
/-- Second derivative of `degradation d₁`. -/
theorem hasDerivAt_degradationDeriv (d1 a : ℝ) :
    HasDerivAt (degradationDeriv d1) (degradationDeriv2 d1) a := by
  rw [show degradationDeriv d1 = fun x ↦ -2 * (1 - x) + 2 * d1 * x from
    funext (degradationDeriv_def d1), degradationDeriv2_def]
  exact ((((hasDerivAt_id' a).const_sub (1 : ℝ)).const_mul (-2)).fun_add
    ((hasDerivAt_id' a).const_mul (2 * d1))).congr_deriv (by ring)
/-- Nonnegativity of `degradation d₁` when `0 ≤ d₁`. -/
theorem degradation_nonneg {d1 : ℝ} (hd1 : 0 ≤ d1) (a : ℝ) : 0 ≤ degradation d1 a := by
  rw [degradation_def]; positivity
/-- Strict positivity of `degradation d₁` for all `a : ℝ` when `0 < d₁`. -/
theorem degradation_pos {d1 : ℝ} (hd1 : 0 < d1) (a : ℝ) : 0 < degradation d1 a := by
  rw [degradation_def]; by_cases ha : a = 0
  · subst ha; norm_num
  · linarith [sq_nonneg (1 - a), mul_pos hd1 (sq_pos_iff.mpr ha)]
/-- Normalized damage crack-surface potential `w^a(a) = w₁ * a + (1 - w₁) * a ^ 2`. -/
def damageHardening (w1 a : ℝ) : ℝ := w1 * a + (1 - w1) * a ^ 2
/-- First derivative `w^{a\prime}(a) = w₁ + 2 * (1 - w₁) * a` of `damageHardening w₁`. -/
def damageHardeningDeriv (w1 a : ℝ) : ℝ := w1 + 2 * (1 - w1) * a
/-- Second derivative `w^{a\prime\prime}(a) = 2 * (1 - w₁)` of `damageHardening w₁`. -/
def damageHardeningDeriv2 (w1 : ℝ) : ℝ := 2 * (1 - w1)
theorem damageHardening_def (w1 a : ℝ) : damageHardening w1 a = w1 * a + (1 - w1) * a ^ 2 :=
  by rfl
theorem damageHardeningDeriv_def (w1 a : ℝ) :
    damageHardeningDeriv w1 a = w1 + 2 * (1 - w1) * a := by rfl
theorem damageHardeningDeriv2_def (w1 : ℝ) : damageHardeningDeriv2 w1 = 2 * (1 - w1) := by rfl
@[simp, grind =] theorem damageHardening_zero (w1 : ℝ) : damageHardening w1 0 = 0 := by
  simp [damageHardening_def]
@[simp, grind =] theorem damageHardening_one (w1 : ℝ) : damageHardening w1 1 = 1 := by
  simp [damageHardening_def]
@[simp, grind =] theorem damageHardeningDeriv_zero (w1 : ℝ) :
    damageHardeningDeriv w1 0 = w1 := by simp [damageHardeningDeriv_def]
@[simp, grind =] theorem damageHardeningDeriv_one (w1 : ℝ) :
    damageHardeningDeriv w1 1 = 2 - w1 := by simp [damageHardeningDeriv_def]; ring
/-- First derivative of `damageHardening w₁`. -/
theorem hasDerivAt_damageHardening (w1 a : ℝ) :
    HasDerivAt (damageHardening w1) (damageHardeningDeriv w1 a) a := by
  rw [show damageHardening w1 = fun x ↦ w1 * x + (1 - w1) * x ^ 2 from
    funext (damageHardening_def w1), damageHardeningDeriv_def]
  exact (((hasDerivAt_id' a).const_mul w1).fun_add
    (((hasDerivAt_id' a).pow 2).const_mul (1 - w1))).congr_deriv (by ring)
/-- Second derivative of `damageHardening w₁`. -/
theorem hasDerivAt_damageHardeningDeriv (w1 a : ℝ) :
    HasDerivAt (damageHardeningDeriv w1) (damageHardeningDeriv2 w1) a := by
  rw [show damageHardeningDeriv w1 = fun x ↦ w1 + 2 * (1 - w1) * x from
    funext (damageHardeningDeriv_def w1), damageHardeningDeriv2_def]
  exact (((hasDerivAt_id' a).const_mul (2 * (1 - w1))).const_add w1).congr_deriv (by ring)
/-- Nonnegativity of `damageHardening w₁` for `w₁ ∈ [0, 1]` and `a ≥ 0`. -/
theorem damageHardening_nonneg {w1 a : ℝ} (hw10 : 0 ≤ w1) (hw11 : w1 ≤ 1) (ha : 0 ≤ a) :
    0 ≤ damageHardening w1 a := by rw [damageHardening_def]; have := sub_nonneg.mpr hw11; positivity
/-- Nonnegativity of `damageHardeningDeriv w₁` for `w₁ ∈ [0, 1]` and `a ≥ 0`. -/
theorem damageHardeningDeriv_nonneg {w1 a : ℝ} (hw10 : 0 ≤ w1) (hw11 : w1 ≤ 1) (ha : 0 ≤ a) :
    0 ≤ damageHardeningDeriv w1 a := by
  rw [damageHardeningDeriv_def]; have := sub_nonneg.mpr hw11; positivity
/-- Global convexity of `damageHardening w₁` whenever `w₁ ≤ 1`. -/
theorem convexOn_damageHardening {w1 : ℝ} (hw1 : w1 ≤ 1) :
    ConvexOn ℝ univ (damageHardening w1) := by
  have hcont : Continuous (damageHardening w1) := by
    rw [show damageHardening w1 = fun x ↦ w1 * x + (1 - w1) * x ^ 2 from
      funext (damageHardening_def w1)]; fun_prop
  refine MonotoneOn.convexOn_of_deriv convex_univ hcont.continuousOn
    (fun x _ ↦ (hasDerivAt_damageHardening w1 x).differentiableAt.differentiableWithinAt)
    fun x _ y _ hxy ↦ ?_
  rw [(hasDerivAt_damageHardening w1 x).deriv, (hasDerivAt_damageHardening w1 y).deriv,
    damageHardeningDeriv_def, damageHardeningDeriv_def]; nlinarith [sub_nonneg.mpr hw1]

end DamageFunctions

/-! ### Volumetric Tension–Compression Split and Stored Elastic Energy -/

section TraceAndInner

variable {ι : Type*} [Fintype ι]

/-- Positive volumetric trace part `tr⁺(ε) = max (tr ε) 0`. -/
def tracePos (ε : Matrix ι ι ℝ) : ℝ := max ε.trace 0
/-- Negative volumetric trace part `tr⁻(ε) = min (tr ε) 0`. -/
def traceNeg (ε : Matrix ι ι ℝ) : ℝ := min ε.trace 0
theorem tracePos_def (ε : Matrix ι ι ℝ) : tracePos ε = max ε.trace 0 := by rfl
theorem tracePos_nonneg (ε : Matrix ι ι ℝ) : 0 ≤ tracePos ε := le_max_right _ _
@[simp, grind =] theorem tracePos_zero : tracePos (0 : Matrix ι ι ℝ) = 0 := by simp [tracePos_def]
theorem tracePos_of_nonneg {ε : Matrix ι ι ℝ} (h : 0 ≤ ε.trace) : tracePos ε = ε.trace :=
  max_eq_left h
theorem tracePos_of_nonpos {ε : Matrix ι ι ℝ} (h : ε.trace ≤ 0) : tracePos ε = 0 := max_eq_right h
theorem traceNeg_def (ε : Matrix ι ι ℝ) : traceNeg ε = min ε.trace 0 := by rfl
theorem traceNeg_nonpos (ε : Matrix ι ι ℝ) : traceNeg ε ≤ 0 := min_le_right _ _
@[simp, grind =] theorem traceNeg_zero : traceNeg (0 : Matrix ι ι ℝ) = 0 := by simp [traceNeg_def]
theorem traceNeg_of_nonpos {ε : Matrix ι ι ℝ} (h : ε.trace ≤ 0) : traceNeg ε = ε.trace :=
  min_eq_left h
theorem traceNeg_of_nonneg {ε : Matrix ι ι ℝ} (h : 0 ≤ ε.trace) : traceNeg ε = 0 := min_eq_right h
/-- Additive split `tr⁺(ε) + tr⁻(ε) = tr(ε)`. -/
theorem tracePos_add_traceNeg (ε : Matrix ι ι ℝ) : tracePos ε + traceNeg ε = ε.trace := by
  rw [tracePos_def, traceNeg_def, max_add_min, add_zero]
/-- Orthogonality of the signed trace split: `tr⁺(ε) * tr⁻(ε) = 0`. -/
theorem tracePos_mul_traceNeg (ε : Matrix ι ι ℝ) : tracePos ε * traceNeg ε = 0 := by
  rw [tracePos_def, traceNeg_def]; rcases le_total ε.trace 0 with h | h <;> simp [h]
/-- Quadratic Pythagorean trace identity `tr⁺(ε)² + tr⁻(ε)² = tr(ε)²`. -/
theorem tracePos_sq_add_traceNeg_sq (ε : Matrix ι ι ℝ) :
    tracePos ε ^ 2 + traceNeg ε ^ 2 = ε.trace ^ 2 := by
  calc tracePos ε ^ 2 + traceNeg ε ^ 2
      = (tracePos ε + traceNeg ε) ^ 2 - 2 * (tracePos ε * traceNeg ε) := by ring
    _ = ε.trace ^ 2 := by rw [tracePos_add_traceNeg, tracePos_mul_traceNeg]; ring
/-- Frobenius inner-product functional `Δ ↦ ⟪G, Δ⟫_ℝ` over `Matrix.module`. -/
noncomputable def matrixInnerCLM (G : Matrix ι ι ℝ) : Matrix ι ι ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun Δ ↦ ⟪G, Δ⟫_ℝ, map_add' := fun Δ₁ Δ₂ ↦ inner_add_right G Δ₁ Δ₂
      map_smul' := fun c Δ ↦ by
        rw [real_inner_comm, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real,
          real_inner_comm, RingHom.id_apply, smul_eq_mul] } ‖G‖ fun Δ ↦ norm_inner_le_norm G Δ
@[simp, grind =] theorem matrixInnerCLM_apply (G Δ : Matrix ι ι ℝ) :
    matrixInnerCLM G Δ = ⟪G, Δ⟫_ℝ := by rfl
/-- Equivalence between `HasGradientAt` and `HasFDerivAt` against `matrixInnerCLM`. -/
theorem hasGradientAt_iff_hasFDerivAt_matrixInnerCLM {F : Matrix ι ι ℝ → ℝ}
    {G X : Matrix ι ι ℝ} : HasGradientAt F G X ↔ HasFDerivAt F (matrixInnerCLM G) X := by
  rw [hasGradientAt_iff_isLittleO]; simp_rw [← matrixInnerCLM_apply G]
  exact (@hasFDerivAt_iff_isLittleO ℝ _ (Matrix ι ι ℝ) Matrix.frobeniusSeminormedAddCommGroup
    Matrix.frobeniusNormedSpace ℝ _ _ F (matrixInnerCLM G) X).symm

private lemma matrix_inner_add_left (A B C : Matrix ι ι ℝ) :
    ⟪A + B, C⟫_ℝ = ⟪A, C⟫_ℝ + ⟪B, C⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.add_apply, add_mul,
    Finset.sum_add_distrib]
private lemma hasGradientAt_add {f g : Matrix ι ι ℝ → ℝ} {f' g' x : Matrix ι ι ℝ}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y + g y) (f' + g') x := by
  rw [hasGradientAt_iff_isLittleO] at hf hg ⊢
  exact (hf.add hg).congr' (Eventually.of_forall fun y ↦ by
    dsimp only; rw [matrix_inner_add_left]; ring) EventuallyEq.rfl
private lemma hasGradientAt_const_mul (c : ℝ) {f : Matrix ι ι ℝ → ℝ} {f' x : Matrix ι ι ℝ}
    (hf : HasGradientAt f f' x) : HasGradientAt (fun y ↦ c * f y) (c • f') x := by
  rw [hasGradientAt_iff_isLittleO] at hf ⊢
  exact (hf.const_mul_left c).congr' (Eventually.of_forall fun y ↦ by
    dsimp only; rw [Matrix.frobenius_inner_smul_left, RCLike.conj_to_real]; ring) EventuallyEq.rfl
private lemma hasGradientAt_comp_hasDerivAt {d : ℝ → ℝ} {d' : ℝ} {g : Matrix ι ι ℝ → ℝ}
    {g' x : Matrix ι ι ℝ} (hd : HasDerivAt d d' (g x)) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ d (g y)) (d' • g') x := by
  have hg_o := hasGradientAt_iff_isLittleO.mp hg
  have hd_o := (hasDerivAt_iff_isLittleO.mp hd).comp_tendsto hg.continuousAt.tendsto
  rw [hasGradientAt_iff_isLittleO]
  exact ((hd_o.trans_isBigO hg.isBigO_sub).add (hg_o.const_mul_left d')).congr'
    (Eventually.of_forall fun y ↦ by
      simp only [Function.comp_def, smul_eq_mul, Matrix.frobenius_inner_smul_left,
        RCLike.conj_to_real]; ring) EventuallyEq.rfl

end TraceAndInner

section ElasticStrain

/-- Elastic strain `ε^e = ε - ε^p`. -/
def elasticStrain {ι : Type*} (ε εp : Matrix ι ι ℝ) : Matrix ι ι ℝ := ε - εp
theorem elasticStrain_def {ι : Type*} (ε εp : Matrix ι ι ℝ) : elasticStrain ε εp = ε - εp :=
  by rfl
@[simp, grind =] theorem elasticStrain_apply {ι : Type*} (ε εp : Matrix ι ι ℝ) (i j : ι) :
    elasticStrain ε εp i j = ε i j - εp i j := by rfl
/-- Symmetry of `elasticStrain` when `ε` and `ε^p` are symmetric. -/
theorem isSymm_elasticStrain {ι : Type*} {ε εp : Matrix ι ι ℝ} (hε : ε.IsSymm)
    (hεp : εp.IsSymm) : (elasticStrain ε εp).IsSymm := hε.sub hεp

end ElasticStrain

section ElasticEnergyAndStress

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Stored elastic energy density with volumetric tension–compression split:
`W^e(ε, ε^p, a) = (K / 2) * tr⁻(ε^e)² + d(a) * ((K / 2) * tr⁺(ε^e)² + μ * ‖dev(ε^e)‖²)`. -/
noncomputable def elasticEnergy (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ) (a : ℝ) : ℝ :=
  (p.bulkModulus / 2) * traceNeg (ε - εp) ^ 2 + degradation p.residualStiffness a *
    ((p.bulkModulus / 2) * tracePos (ε - εp) ^ 2 +
      p.shearModulus * ‖Elasticity.deviatoric (ε - εp)‖ ^ 2)
theorem elasticEnergy_def (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ) (a : ℝ) :
    elasticEnergy p ε εp a = (p.bulkModulus / 2) * traceNeg (ε - εp) ^ 2 +
      degradation p.residualStiffness a * ((p.bulkModulus / 2) * tracePos (ε - εp) ^ 2 +
        p.shearModulus * ‖Elasticity.deviatoric (ε - εp)‖ ^ 2) := by rfl
/-- Nonnegativity of `elasticEnergy` under nonnegative moduli and residual stiffness. -/
theorem elasticEnergy_nonneg {p : ElastoplasticMaterial} (hK : 0 ≤ p.bulkModulus)
    (hμ : 0 ≤ p.shearModulus) (hd1 : 0 ≤ p.residualStiffness) (ε εp : Matrix ι ι ℝ) (a : ℝ) :
    0 ≤ elasticEnergy p ε εp a := by
  rw [elasticEnergy_def]; have hd := degradation_nonneg hd1 a; positivity
/-- Undamaged stored elastic energy reduces to `(K / 2) * tr(ε - ε^p)² + μ * ‖dev(ε - ε^p)‖²`. -/
theorem elasticEnergy_zero_damage (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ) :
    elasticEnergy p ε εp 0 = (p.bulkModulus / 2) * (ε - εp).trace ^ 2 +
      p.shearModulus * ‖Elasticity.deviatoric (ε - εp)‖ ^ 2 := by
  rw [elasticEnergy_def, degradation_zero, one_mul, ← tracePos_sq_add_traceNeg_sq (ε - εp)]; ring
/-- Cauchy stress `σ = ∂W^e / ∂ε` corresponding to the volumetric tension–compression split. -/
noncomputable def cauchyStress (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ) (a : ℝ) :
    Matrix ι ι ℝ :=
  (p.bulkModulus * traceNeg (ε - εp)) • (1 : Matrix ι ι ℝ) +
    degradation p.residualStiffness a • ((p.bulkModulus * tracePos (ε - εp)) •
      (1 : Matrix ι ι ℝ) + (2 * p.shearModulus) • Elasticity.deviatoric (ε - εp))
theorem cauchyStress_def (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ) (a : ℝ) :
    cauchyStress p ε εp a = (p.bulkModulus * traceNeg (ε - εp)) • (1 : Matrix ι ι ℝ) +
      degradation p.residualStiffness a • ((p.bulkModulus * tracePos (ε - εp)) •
        (1 : Matrix ι ι ℝ) + (2 * p.shearModulus) • Elasticity.deviatoric (ε - εp)) := by rfl
@[simp, grind =]
theorem cauchyStress_apply (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ) (a : ℝ) (i j : ι) :
    cauchyStress p ε εp a i j = (p.bulkModulus * traceNeg (ε - εp)) * (1 : Matrix ι ι ℝ) i j +
      degradation p.residualStiffness a * ((p.bulkModulus * tracePos (ε - εp)) *
        (1 : Matrix ι ι ℝ) i j + (2 * p.shearModulus) * Elasticity.deviatoric (ε - εp) i j) := by
  simp only [cauchyStress_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
/-- Symmetry of `cauchyStress` when `ε` and `ε^p` are symmetric. -/
theorem isSymm_cauchyStress (p : ElastoplasticMaterial) {ε εp : Matrix ι ι ℝ}
    (hε : ε.IsSymm) (hεp : εp.IsSymm) (a : ℝ) : (cauchyStress p ε εp a).IsSymm := by
  rw [cauchyStress_def]
  exact ((Matrix.isSymm_one).smul _).add
    (((Matrix.isSymm_one.smul _).add ((Elasticity.isSymm_deviatoric (hε.sub hεp)).smul _)).smul _)
/-- Undamaged Cauchy stress equals `K * tr(ε - ε^p) • 1 + 2μ • dev(ε - ε^p)`. -/
theorem cauchyStress_zero_damage (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ) :
    cauchyStress p ε εp 0 = (p.bulkModulus * (ε - εp).trace) • (1 : Matrix ι ι ℝ) +
      (2 * p.shearModulus) • Elasticity.deviatoric (ε - εp) := by
  rw [cauchyStress_def, degradation_zero, one_smul, ← add_assoc, ← add_smul, ← mul_add,
    add_comm (traceNeg (ε - εp)), tracePos_add_traceNeg]

private lemma frobenius_inner_one_left_constit (A : Matrix ι ι ℝ) :
    ⟪(1 : Matrix ι ι ℝ), A⟫_ℝ = A.trace := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi
private lemma frobenius_inner_deviatoric_left_constit (A B : Matrix ι ι ℝ) :
    ⟪Elasticity.deviatoric A, B⟫_ℝ = ⟪Elasticity.deviatoric A, Elasticity.deviatoric B⟫_ℝ := by
  by_cases hι : Nonempty ι
  · exact Elasticity.frobenius_inner_deviatoric_left A B
  · have hB : B = 0 := by ext i j; exact False.elim (hι ⟨i⟩)
    simp [hB]
private lemma hasDerivAt_half_max_zero_sq (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (max x 0) ^ 2) (max t 0) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_ |> fun h ↦ by
      simpa [max_eq_right (le_of_lt ht)] using h
    filter_upwards [Iio_mem_nhds ht] with x hx; simp [max_eq_right (le_of_lt hx)]
  · rw [max_self, hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [sub_zero, zero_add, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, smul_zero, Asymptotics.isLittleO_iff]
    intro c hc; filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 2 * c)]
      with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs]
    nlinarith [abs_nonneg h, pow_le_pow_left₀ (le_max_right h 0)
      (max_le (le_abs_self h) (abs_nonneg h)) 2]
  · have hev : (fun x : ℝ ↦ (1 / 2 : ℝ) * (max x 0) ^ 2) =ᶠ[𝓝 t]
        fun x ↦ (1 / 2 : ℝ) * x ^ 2 := by
      filter_upwards [Ioi_mem_nhds ht] with x hx; simp [max_eq_left (le_of_lt hx)]
    convert ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq hev using 1
    simp [max_eq_left (le_of_lt ht)]
private lemma hasDerivAt_half_min_zero_sq (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (min x 0) ^ 2) (min t 0) t := by
  have hmin : ∀ x : ℝ, min x 0 = -max (-x) 0 := fun x ↦ by
    rcases le_total x 0 with h | h <;> simp [h]
  simpa only [Function.comp_def, hmin, neg_sq, mul_neg_one, neg_neg] using
    (hasDerivAt_half_max_zero_sq (-t)).comp t (hasDerivAt_neg t)
private lemma hasGradientAt_deviatoric_norm_sq (ε εp : Matrix ι ι ℝ) :
    HasGradientAt (fun ε' : Matrix ι ι ℝ ↦ ‖Elasticity.deviatoric (ε' - εp)‖ ^ 2)
      ((2 : ℝ) • Elasticity.deviatoric (ε - εp)) ε := by
  rw [hasGradientAt_iff_isLittleO]
  have heq : (fun ε' : Matrix ι ι ℝ ↦ ‖Elasticity.deviatoric (ε' - εp)‖ ^ 2 -
      ‖Elasticity.deviatoric (ε - εp)‖ ^ 2 - ⟪(2 : ℝ) • Elasticity.deviatoric (ε - εp),
        ε' - ε⟫_ℝ) = fun ε' ↦ ‖Elasticity.deviatoric (ε' - ε)‖ ^ 2 := by
    funext ε'; rw [show ε' - εp = (ε - εp) + (ε' - ε) by abel, Elasticity.deviatoric_add,
      norm_add_sq_real, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real,
      ← frobenius_inner_deviatoric_left_constit]; ring
  rw [heq, Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [Metric.ball_mem_nhds ε hc] with ε' hε'
  rw [Metric.mem_ball, dist_eq_norm] at hε'
  have hdev_le : ‖Elasticity.deviatoric (ε' - ε)‖ ^ 2 ≤ ‖ε' - ε‖ ^ 2 := by
    have h2 : ‖Elasticity.deviatoric (ε' - ε)‖ ^ 2 ≤
        ‖Elasticity.deviatoric (ε' - ε)‖ * ‖ε' - ε‖ := by
      rw [← real_inner_self_eq_norm_sq, ← frobenius_inner_deviatoric_left_constit]
      exact real_inner_le_norm _ _
    rw [sq] at h2; by_cases h0 : ‖Elasticity.deviatoric (ε' - ε)‖ = 0
    · simp [h0]
    · exact pow_le_pow_left₀ (norm_nonneg _)
        (le_of_mul_le_mul_left h2 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))) 2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact hdev_le.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right hε'.le (norm_nonneg _))
private lemma hasGradientAt_trace_sub (ε εp : Matrix ι ι ℝ) :
    HasGradientAt (fun ε' : Matrix ι ι ℝ ↦ (ε' - εp).trace) (1 : Matrix ι ι ℝ) ε := by
  rw [hasGradientAt_iff_isLittleO, show (fun ε' : Matrix ι ι ℝ ↦ (ε' - εp).trace -
      (ε - εp).trace - ⟪(1 : Matrix ι ι ℝ), ε' - ε⟫_ℝ) = 0 from funext fun ε' ↦ by
    simp only [Pi.zero_apply, frobenius_inner_one_left_constit, Matrix.trace_sub]; ring]
  exact Asymptotics.isLittleO_zero _ _

/-- Frobenius gradient of `ε' ↦ W^e(ε', ε^p, a)` equals `cauchyStress p ε ε^p a`. -/
theorem hasGradientAt_elasticEnergy_strain (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ)
    (a : ℝ) : HasGradientAt (fun ε' ↦ elasticEnergy p ε' εp a) (cauchyStress p ε εp a) ε := by
  have htr := hasGradientAt_trace_sub ε εp
  have htot := hasGradientAt_add
    (hasGradientAt_const_mul p.bulkModulus (hasGradientAt_comp_hasDerivAt
      (g := fun ε' : Matrix ι ι ℝ ↦ (ε' - εp).trace) (hasDerivAt_half_min_zero_sq _) htr))
    (hasGradientAt_const_mul (degradation p.residualStiffness a) (hasGradientAt_add
      (hasGradientAt_const_mul p.bulkModulus (hasGradientAt_comp_hasDerivAt
        (g := fun ε' : Matrix ι ι ℝ ↦ (ε' - εp).trace) (hasDerivAt_half_max_zero_sq _) htr))
      (hasGradientAt_const_mul p.shearModulus (hasGradientAt_deviatoric_norm_sq ε εp))))
  convert htot using 1
  · funext ε'; simp only [elasticEnergy_def, traceNeg_def, tracePos_def]; ring
  · ext i j; simp only [cauchyStress_def, traceNeg_def, tracePos_def, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]; ring
/-- Fréchet derivative of `ε' ↦ W^e(ε', ε^p, a)` against `matrixInnerCLM (cauchyStress ...)`. -/
theorem hasFDerivAt_elasticEnergy_strain (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ) (a : ℝ) :
    HasFDerivAt (fun ε' ↦ elasticEnergy p ε' εp a) (matrixInnerCLM (cauchyStress p ε εp a)) ε :=
  hasGradientAt_iff_hasFDerivAt_matrixInnerCLM.mp (hasGradientAt_elasticEnergy_strain p ε εp a)
/-- Damage-derivative driving force `∂W^e / ∂a` of the stored elastic energy. -/
noncomputable def elasticEnergyDerivDamage (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ)
    (a : ℝ) : ℝ :=
  degradationDeriv p.residualStiffness a * ((p.bulkModulus / 2) * tracePos (ε - εp) ^ 2 +
    p.shearModulus * ‖Elasticity.deviatoric (ε - εp)‖ ^ 2)
theorem elasticEnergyDerivDamage_def (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ) (a : ℝ) :
    elasticEnergyDerivDamage p ε εp a = degradationDeriv p.residualStiffness a *
      ((p.bulkModulus / 2) * tracePos (ε - εp) ^ 2 +
        p.shearModulus * ‖Elasticity.deviatoric (ε - εp)‖ ^ 2) := by rfl
/-- Derivative of `elasticEnergy p ε ε^p` with respect to damage `a`. -/
theorem hasDerivAt_elasticEnergy_damage (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ) (a : ℝ) :
    HasDerivAt (elasticEnergy p ε εp) (elasticEnergyDerivDamage p ε εp a) a := by
  rw [show elasticEnergy p ε εp = fun x ↦ (p.bulkModulus / 2) * traceNeg (ε - εp) ^ 2 +
      degradation p.residualStiffness x * ((p.bulkModulus / 2) * tracePos (ε - εp) ^ 2 +
        p.shearModulus * ‖Elasticity.deviatoric (ε - εp)‖ ^ 2) from
    funext (elasticEnergy_def p ε εp), elasticEnergyDerivDamage_def]
  exact ((hasDerivAt_degradation p.residualStiffness a).mul_const _).const_add _

end ElasticEnergyAndStress

/-! ### Normalized Mises Stress, Plastic Flow Direction, and Accumulated Plastic Strain Rate -/

section MisesAndFlow

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Equivalent accumulated plastic strain rate `q̇ = √((2 / 3) * ‖ε̇^p‖²)`. -/
noncomputable def accumPlasticRate (εpDot : Matrix ι ι ℝ) : ℝ :=
  Real.sqrt ((2 / 3 : ℝ) * ‖εpDot‖ ^ 2)
theorem accumPlasticRate_def (εpDot : Matrix ι ι ℝ) :
    accumPlasticRate εpDot = Real.sqrt ((2 / 3 : ℝ) * ‖εpDot‖ ^ 2) := by rfl
theorem accumPlasticRate_nonneg (εpDot : Matrix ι ι ℝ) : 0 ≤ accumPlasticRate εpDot :=
  Real.sqrt_nonneg _
@[simp, grind =] theorem accumPlasticRate_zero : accumPlasticRate (0 : Matrix ι ι ℝ) = 0 := by
  simp [accumPlasticRate_def]
/-- Positive homogeneity `q̇(c • ε̇^p) = |c| * q̇(ε̇^p)` of accumulated plastic strain rate. -/
theorem accumPlasticRate_smul (c : ℝ) (εpDot : Matrix ι ι ℝ) :
    accumPlasticRate (c • εpDot) = |c| * accumPlasticRate εpDot := by
  rw [accumPlasticRate_def, accumPlasticRate_def, norm_smul, Real.norm_eq_abs, mul_pow,
    show (2 / 3 : ℝ) * (|c| ^ 2 * ‖εpDot‖ ^ 2) = |c| ^ 2 * ((2 / 3 : ℝ) * ‖εpDot‖ ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg |c|), Real.sqrt_sq (abs_nonneg c)]
/-- Damage-normalized deviatoric Cauchy stress `s̄ = 2 μ dev(ε - ε^p)`. -/
noncomputable def normalizedDevStress (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ) :
    Matrix ι ι ℝ := (2 * p.shearModulus) • Elasticity.deviatoric (ε - εp)
theorem normalizedDevStress_def (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ) :
    normalizedDevStress p ε εp = (2 * p.shearModulus) • Elasticity.deviatoric (ε - εp) := by rfl
@[simp, grind =] theorem normalizedDevStress_apply (p : ElastoplasticMaterial)
    (ε εp : Matrix ι ι ℝ) (i j : ι) : normalizedDevStress p ε εp i j =
      (2 * p.shearModulus) * Elasticity.deviatoric (ε - εp) i j := by rfl
/-- Trace-freeness of `normalizedDevStress`. -/
theorem trace_normalizedDevStress (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ) :
    (normalizedDevStress p ε εp).trace = 0 := by
  rw [normalizedDevStress_def, Matrix.trace_smul, smul_eq_mul]
  by_cases hι : Nonempty ι
  · rw [Elasticity.trace_deviatoric, mul_zero]
  · simp [Matrix.trace, Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hι)]
/-- Symmetry of `normalizedDevStress` for symmetric strains `ε` and `ε^p`. -/
theorem isSymm_normalizedDevStress (p : ElastoplasticMaterial) {ε εp : Matrix ι ι ℝ}
    (hε : ε.IsSymm) (hεp : εp.IsSymm) : (normalizedDevStress p ε εp).IsSymm := by
  rw [normalizedDevStress_def]; exact (Elasticity.isSymm_deviatoric (hε.sub hεp)).smul _
/-- Damage-normalized Mises equivalent stress `σ̄_M = √((3 / 2) * ‖s̄‖²)`. -/
noncomputable def normalizedMisesStress (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ) : ℝ :=
  Real.sqrt ((3 / 2 : ℝ) * ‖normalizedDevStress p ε εp‖ ^ 2)
theorem normalizedMisesStress_def (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ) :
    normalizedMisesStress p ε εp =
      Real.sqrt ((3 / 2 : ℝ) * ‖normalizedDevStress p ε εp‖ ^ 2) := by rfl
theorem normalizedMisesStress_nonneg (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ) :
    0 ≤ normalizedMisesStress p ε εp := Real.sqrt_nonneg _
theorem normalizedMisesStress_sq (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ) :
    normalizedMisesStress p ε εp ^ 2 = (3 / 2 : ℝ) * ‖normalizedDevStress p ε εp‖ ^ 2 := by
  rw [normalizedMisesStress_def, Real.sq_sqrt (by positivity)]
@[simp, grind =] theorem normalizedMisesStress_self (p : ElastoplasticMaterial)
    (ε : Matrix ι ι ℝ) : normalizedMisesStress p ε ε = 0 := by
  simp [normalizedMisesStress_def, normalizedDevStress_def]
/-- Degraded Mises equivalent stress `σ_M = d(a) * σ̄_M`. -/
noncomputable def misesStress (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ) (a : ℝ) : ℝ :=
  degradation p.residualStiffness a * normalizedMisesStress p ε εp
theorem misesStress_def (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ) (a : ℝ) :
    misesStress p ε εp a = degradation p.residualStiffness a * normalizedMisesStress p ε εp :=
  by rfl
@[simp, grind =] theorem misesStress_zero_damage (p : ElastoplasticMaterial)
    (ε εp : Matrix ι ι ℝ) : misesStress p ε εp 0 = normalizedMisesStress p ε εp := by
  simp [misesStress_def]
/-- Equivalence between `misesStress` and the Mises norm of `d(a) • s̄` when `0 ≤ d(a)`. -/
theorem misesStress_eq_norm_devCauchyStress {p : ElastoplasticMaterial} {a : ℝ}
    (hd : 0 ≤ degradation p.residualStiffness a) (ε εp : Matrix ι ι ℝ) :
    misesStress p ε εp a = Real.sqrt ((3 / 2 : ℝ) *
      ‖degradation p.residualStiffness a • normalizedDevStress p ε εp‖ ^ 2) := by
  rw [misesStress_def, normalizedMisesStress_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg hd,
    mul_pow, show (3 / 2 : ℝ) * (degradation p.residualStiffness a ^ 2 *
      ‖normalizedDevStress p ε εp‖ ^ 2) = degradation p.residualStiffness a ^ 2 *
        ((3 / 2 : ℝ) * ‖normalizedDevStress p ε εp‖ ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd]
/-- In dimension `3`, `normalizedMisesStress p ε εp = 3 * μ * ε_eq(ε - ε^p)`. -/
theorem normalizedMisesStress_eq_three_mul_shearModulus_mul_vonMisesStrain
    (hcard : Fintype.card ι = 3) {p : ElastoplasticMaterial} (hμ : 0 ≤ p.shearModulus)
    (ε εp : Matrix ι ι ℝ) :
    normalizedMisesStress p ε εp = 3 * p.shearModulus * Elasticity.vonMisesStrain (ε - εp) := by
  rw [normalizedMisesStress_def, normalizedDevStress_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by linarith), Elasticity.vonMisesStrain_def, hcard]
  rw [show (3 / 2 : ℝ) * ((2 * p.shearModulus) * ‖Elasticity.deviatoric (ε - εp)‖) ^ 2 =
      (3 * p.shearModulus) ^ 2 * ((((3 : ℝ) - 1) / (3 : ℝ)) *
        ‖Elasticity.deviatoric (ε - εp)‖ ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]; norm_num
/-- Plastic flow direction `M = (3 / 2 / σ̄_M) • s̄`. -/
noncomputable def plasticFlowDir (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (3 / 2 / normalizedMisesStress p ε εp) • normalizedDevStress p ε εp
theorem plasticFlowDir_def (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ) :
    plasticFlowDir p ε εp =
      (3 / 2 / normalizedMisesStress p ε εp) • normalizedDevStress p ε εp := by rfl
@[simp, grind =] theorem plasticFlowDir_apply (p : ElastoplasticMaterial)
    (ε εp : Matrix ι ι ℝ) (i j : ι) : plasticFlowDir p ε εp i j =
      (3 / 2 / normalizedMisesStress p ε εp) * normalizedDevStress p ε εp i j := by rfl
/-- Strict positivity of `normalizedMisesStress` for nonzero deviatoric elastic strain. -/
theorem normalizedMisesStress_pos {p : ElastoplasticMaterial} (hμ : 0 < p.shearModulus)
    {ε εp : Matrix ι ι ℝ} (hdev : Elasticity.deviatoric (ε - εp) ≠ 0) :
    0 < normalizedMisesStress p ε εp := by
  rw [normalizedMisesStress_def]
  have hnd : normalizedDevStress p ε εp ≠ 0 := by
    rw [normalizedDevStress_def]; exact smul_ne_zero (by linarith) hdev
  have hnorm : 0 < ‖normalizedDevStress p ε εp‖ := norm_pos_iff.mpr hnd; positivity
/-- Volume preservation (zero trace) of the plastic flow direction `M`. -/
theorem trace_plasticFlowDir (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ) :
    (plasticFlowDir p ε εp).trace = 0 := by
  rw [plasticFlowDir_def, Matrix.trace_smul, smul_eq_mul, trace_normalizedDevStress, mul_zero]
/-- Symmetry of the plastic flow direction `M` for symmetric strains `ε` and `ε^p`. -/
theorem isSymm_plasticFlowDir (p : ElastoplasticMaterial) {ε εp : Matrix ι ι ℝ}
    (hε : ε.IsSymm) (hεp : εp.IsSymm) : (plasticFlowDir p ε εp).IsSymm := by
  rw [plasticFlowDir_def]; exact (isSymm_normalizedDevStress p hε hεp).smul _
/-- Normalization `‖M‖² = 3 / 2` of the plastic flow direction for nonzero deviatoric strain. -/
theorem frobenius_norm_sq_plasticFlowDir {p : ElastoplasticMaterial} (hμ : 0 < p.shearModulus)
    {ε εp : Matrix ι ι ℝ} (hdev : Elasticity.deviatoric (ε - εp) ≠ 0) :
    ‖plasticFlowDir p ε εp‖ ^ 2 = 3 / 2 := by
  have hm : 0 < normalizedMisesStress p ε εp := normalizedMisesStress_pos hμ hdev
  rw [plasticFlowDir_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow,
    div_pow, normalizedMisesStress_sq]
  have hnd : ‖normalizedDevStress p ε εp‖ ≠ 0 := norm_ne_zero_iff.mpr <| by
    rw [normalizedDevStress_def]; exact smul_ne_zero (by linarith) hdev
  field_simp [hnd]
/-- Consistency of `accumPlasticRate (q̇ • M) = q̇` for `q̇ ≥ 0` and nonzero deviatoric strain. -/
theorem accumPlasticRate_smul_plasticFlowDir {p : ElastoplasticMaterial} (hμ : 0 < p.shearModulus)
    {ε εp : Matrix ι ι ℝ} (hdev : Elasticity.deviatoric (ε - εp) ≠ 0)
    {qDot : ℝ} (hq : 0 ≤ qDot) : accumPlasticRate (qDot • plasticFlowDir p ε εp) = qDot := by
  rw [accumPlasticRate_smul, abs_of_nonneg hq, accumPlasticRate_def,
    frobenius_norm_sq_plasticFlowDir hμ hdev]; norm_num
/-- Plastic dissipation pairing `⟪s̄, M⟫_ℝ = σ̄_M`. -/
theorem frobenius_inner_normalizedDevStress_plasticFlowDir (p : ElastoplasticMaterial)
    (ε εp : Matrix ι ι ℝ) :
    ⟪normalizedDevStress p ε εp, plasticFlowDir p ε εp⟫_ℝ = normalizedMisesStress p ε εp := by
  rw [plasticFlowDir_def, real_inner_comm, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq]
  by_cases h0 : normalizedMisesStress p ε εp = 0
  · have hnd : ‖normalizedDevStress p ε εp‖ ^ 2 = 0 := by
      have hsq := normalizedMisesStress_sq p ε εp; rw [h0] at hsq; linarith
    simp [h0, hnd]
  · have hmul := (normalizedMisesStress_sq p ε εp).symm; field_simp [h0]; nlinarith
/-- Frobenius gradient of `ε' ↦ σ̄_M(ε', ε^p)` equals `(2μ) • M(ε, ε^p)` when `dev(ε - ε^p) ≠ 0`. -/
theorem hasGradientAt_normalizedMisesStress (p : ElastoplasticMaterial) {ε : Matrix ι ι ℝ}
    (εp : Matrix ι ι ℝ) (hμ : 0 < p.shearModulus) (hdev : Elasticity.deviatoric (ε - εp) ≠ 0) :
    HasGradientAt (fun ε' ↦ normalizedMisesStress p ε' εp)
      ((2 * p.shearModulus) • plasticFlowDir p ε εp) ε := by
  have hm : 0 < normalizedMisesStress p ε εp := normalizedMisesStress_pos hμ hdev
  have hsq_fun : (fun ε' : Matrix ι ι ℝ ↦ (3 / 2 : ℝ) * ‖normalizedDevStress p ε' εp‖ ^ 2) =
      fun ε' ↦ ((3 / 2 : ℝ) * (2 * p.shearModulus) ^ 2) *
        ‖Elasticity.deviatoric (ε' - εp)‖ ^ 2 := by
    funext ε'; rw [normalizedDevStress_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have htot := hasGradientAt_comp_hasDerivAt
    (g := fun ε' : Matrix ι ι ℝ ↦ (3 / 2 : ℝ) * ‖normalizedDevStress p ε' εp‖ ^ 2)
    (Real.hasDerivAt_sqrt (by rw [← normalizedMisesStress_sq]; positivity))
    (hsq_fun ▸ hasGradientAt_const_mul ((3 / 2 : ℝ) * (2 * p.shearModulus) ^ 2)
      (hasGradientAt_deviatoric_norm_sq ε εp))
  rw [← normalizedMisesStress_def] at htot
  rw [show (fun ε' ↦ normalizedMisesStress p ε' εp) =
    fun y ↦ Real.sqrt ((3 / 2 : ℝ) * ‖normalizedDevStress p y εp‖ ^ 2) from rfl]
  convert htot using 1; ext i j
  simp only [plasticFlowDir_def, normalizedDevStress_def, Matrix.smul_apply, smul_eq_mul]
  field_simp [hm.ne']
/-- Fréchet derivative of `ε' ↦ σ̄_M(ε', ε^p)` against `matrixInnerCLM ((2μ) • M)`. -/
theorem hasFDerivAt_normalizedMisesStress (p : ElastoplasticMaterial) {ε : Matrix ι ι ℝ}
    (εp : Matrix ι ι ℝ) (hμ : 0 < p.shearModulus) (hdev : Elasticity.deviatoric (ε - εp) ≠ 0) :
    HasFDerivAt (fun ε' ↦ normalizedMisesStress p ε' εp)
      (matrixInnerCLM ((2 * p.shearModulus) • plasticFlowDir p ε εp)) ε :=
  hasGradientAt_iff_hasFDerivAt_matrixInnerCLM.mp
    (hasGradientAt_normalizedMisesStress p εp hμ hdev)

end MisesAndFlow

/-! ### Power-Law Hardening, Viscoplastic Dissipation, Limits, and Subdifferential KKT Bridges -/

section HardeningAndRatePotentials

private lemma hasDerivAt_power_scale {c a p x : ℝ} (hp : 0 < p) (ha : a ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (p * c * a / (p + 1)) * (t / a) ^ ((p + 1) / p))
      (c * (x / a) ^ (1 / p)) x := by
  have hge : 1 ≤ (p + 1) / p := by rw [le_div_iff₀ hp]; linarith
  have hexp : (p + 1) / p - 1 = 1 / p := by field_simp [hp.ne']; ring
  have hd : HasDerivAt (fun t : ℝ ↦ (t / a) ^ ((p + 1) / p))
      (((p + 1) / p) * (x / a) ^ (1 / p) / a) x := by
    refine ((Real.hasDerivAt_rpow_const (Or.inr hge) (x := x / a)).comp x
      ((hasDerivAt_id' x).div_const a)).congr_deriv ?_; rw [hexp]; ring
  refine (hd.const_mul (p * c * a / (p + 1))).congr_deriv ?_
  have hp1 : p + 1 ≠ 0 := by linarith
  field_simp [hp.ne', hp1, ha]
private lemma continuous_rpow_ratio (a : ℝ) {p : ℝ} (hp : 0 < p) :
    Continuous (fun x : ℝ ↦ (x / a) ^ ((p + 1) / p)) :=
  (continuous_id.div_const _).rpow_const (fun _ ↦ Or.inr (by positivity))
private lemma monotoneOn_rpow_ratio {a p : ℝ} (ha : 0 < a) (hp : 0 < p) :
    MonotoneOn (fun x : ℝ ↦ (x / a) ^ (1 / p)) (Ioi 0) := fun x hx y _ hxy ↦
  Real.rpow_le_rpow (div_nonneg (mem_Ioi.mp hx).le ha.le)
    (div_le_div_of_nonneg_right hxy ha.le) (by positivity)
private lemma tendsto_rpow_one_div_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun m : ℝ ↦ c ^ (1 / m)) atTop (𝓝 1) := by
  rw [show (fun m : ℝ ↦ c ^ (1 / m)) = fun m : ℝ ↦ Real.exp (Real.log c * (1 / m)) from
    funext fun m ↦ Real.rpow_def_of_pos hc _]
  have hlog : Tendsto (fun m : ℝ ↦ Real.log c * (1 / m)) atTop (𝓝 0) := by
    simpa only [mul_zero, id_eq] using
      (tendsto_const_nhds (x := Real.log c)).mul (tendsto_const_nhds.div_atTop tendsto_id)
  simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hlog
private lemma tendsto_div_add_one_atTop : Tendsto (fun m : ℝ ↦ m / (m + 1)) atTop (𝓝 1) := by
  have hev : (fun m : ℝ ↦ m / (m + 1)) =ᶠ[atTop] fun m : ℝ ↦ 1 - 1 / (m + 1) :=
    (eventually_gt_atTop (0 : ℝ)).mono fun m hm ↦ by field_simp [hm.ne']; ring
  simpa only [sub_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds))).congr' hev.symm
private lemma tendsto_powerLaw_term_atTop {a : ℝ} (ha : 0 < a) {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun m : ℝ ↦ (m * a / (m + 1)) * (q / a) ^ ((m + 1) / m)) atTop (𝓝 q) := by
  rcases eq_or_lt_of_le hq with rfl | hqp
  · have hev : (fun m : ℝ ↦ (m * a / (m + 1)) * (0 / a) ^ ((m + 1) / m)) =ᶠ[atTop]
        fun _ ↦ (0 : ℝ) := (eventually_gt_atTop (0 : ℝ)).mono fun m hm ↦ by
      simp [Real.zero_rpow (by positivity : (m + 1) / m ≠ 0)]
    exact (tendsto_const_nhds (x := (0 : ℝ))).congr' hev.symm
  · have hev : (fun m : ℝ ↦ (m * a / (m + 1)) * (q / a) ^ ((m + 1) / m)) =ᶠ[atTop]
        fun m : ℝ ↦ (m / (m + 1)) * q * (q / a) ^ (1 / m) :=
      (eventually_gt_atTop (0 : ℝ)).mono fun m hm ↦ by
        dsimp only; rw [show (m + 1) / m = 1 + 1 / m by field_simp [hm.ne'],
          Real.rpow_add (div_pos hqp ha), Real.rpow_one]
        field_simp [ha.ne', (by linarith : m + 1 ≠ 0)]
    have hlim := (tendsto_div_add_one_atTop.mul (tendsto_const_nhds (x := q))).mul
      (tendsto_rpow_one_div_atTop (div_pos hqp ha))
    rw [one_mul, mul_one] at hlim; exact hlim.congr' hev.symm

/-- Power-law isotropic plastic hardening energy
`W^p(q) = σ_y * (q + (n * ε^p₀ / (n + 1)) * (q / ε^p₀) ^ ((n + 1) / n))`. -/
noncomputable def plasticPotential (p : ElastoplasticMaterial) (q : ℝ) : ℝ :=
  p.yieldStress * (q + (p.hardeningPower * p.refPlasticStrain / (p.hardeningPower + 1)) *
    (q / p.refPlasticStrain) ^ ((p.hardeningPower + 1) / p.hardeningPower))
/-- Hardening flow stress `σ₀(q) = ∂W^p / ∂q = σ_y * (1 + (q / ε^p₀) ^ (1 / n))`. -/
noncomputable def hardeningStress (p : ElastoplasticMaterial) (q : ℝ) : ℝ :=
  p.yieldStress * (1 + (q / p.refPlasticStrain) ^ (1 / p.hardeningPower))
theorem plasticPotential_def (p : ElastoplasticMaterial) (q : ℝ) :
    plasticPotential p q = p.yieldStress * (q + (p.hardeningPower * p.refPlasticStrain /
      (p.hardeningPower + 1)) * (q / p.refPlasticStrain) ^
        ((p.hardeningPower + 1) / p.hardeningPower)) := by rfl
theorem hardeningStress_def (p : ElastoplasticMaterial) (q : ℝ) :
    hardeningStress p q =
      p.yieldStress * (1 + (q / p.refPlasticStrain) ^ (1 / p.hardeningPower)) := by rfl
/-- Zero plastic hardening energy at `q = 0`. -/
theorem plasticPotential_zero (p : ElastoplasticMaterial) (hn : 0 < p.hardeningPower) :
    plasticPotential p 0 = 0 := by
  have hexp : (p.hardeningPower + 1) / p.hardeningPower ≠ 0 := by positivity
  simp [plasticPotential_def, Real.zero_rpow hexp]
/-- Initial hardening stress `σ₀(0) = σ_y`. -/
theorem hardeningStress_zero (p : ElastoplasticMaterial) (hn : 0 < p.hardeningPower) :
    hardeningStress p 0 = p.yieldStress := by
  have hexp : 1 / p.hardeningPower ≠ 0 := by positivity
  rw [hardeningStress_def, zero_div, Real.zero_rpow hexp, add_zero, mul_one]
/-- Derivative of `plasticPotential p` equals `hardeningStress p q`. -/
theorem hasDerivAt_plasticPotential (p : ElastoplasticMaterial) (hep0 : p.refPlasticStrain ≠ 0)
    (hn : 0 < p.hardeningPower) (q : ℝ) :
    HasDerivAt (plasticPotential p) (hardeningStress p q) q := by
  rw [show plasticPotential p = fun x ↦ p.yieldStress * (x + (p.hardeningPower * (1 : ℝ) *
      p.refPlasticStrain / (p.hardeningPower + 1)) * (x / p.refPlasticStrain) ^
        ((p.hardeningPower + 1) / p.hardeningPower)) from funext fun x ↦ by
    simp only [plasticPotential_def, mul_one], hardeningStress_def]
  exact (((hasDerivAt_id' q).fun_add (hasDerivAt_power_scale hn hep0)).const_mul
    p.yieldStress).congr_deriv (by ring)
/-- Within-set derivative of `plasticPotential p`. -/
theorem hasDerivWithinAt_plasticPotential (p : ElastoplasticMaterial)
    (hep0 : p.refPlasticStrain ≠ 0) (hn : 0 < p.hardeningPower) (s : Set ℝ) (q : ℝ) :
    HasDerivWithinAt (plasticPotential p) (hardeningStress p q) s q :=
  (hasDerivAt_plasticPotential p hep0 hn q).hasDerivWithinAt
/-- Convexity of `plasticPotential p` on `[0, +∞)`. -/
theorem convexOn_plasticPotential_Ici (p : ElastoplasticMaterial) (hy : 0 ≤ p.yieldStress)
    (hep0 : 0 < p.refPlasticStrain) (hn : 0 < p.hardeningPower) :
    ConvexOn ℝ (Ici 0) (plasticPotential p) := by
  have hcont : Continuous (plasticPotential p) := by
    rw [show plasticPotential p = fun x ↦ p.yieldStress * (x +
        (p.hardeningPower * p.refPlasticStrain / (p.hardeningPower + 1)) *
          (x / p.refPlasticStrain) ^ ((p.hardeningPower + 1) / p.hardeningPower))
      from funext (plasticPotential_def p)]
    exact continuous_const.mul (continuous_id.add (continuous_const.mul
      (continuous_rpow_ratio p.refPlasticStrain hn)))
  refine convexOn_Ici_of_hasDerivAt hcont (hasDerivAt_plasticPotential p hep0.ne' hn)
    fun x hx y hy_m hxy ↦ ?_
  rw [hardeningStress_def, hardeningStress_def]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (monotoneOn_rpow_ratio hep0 hn hx hy_m hxy)) hy

/-- Real-valued power-law viscoplastic dissipation potential for `q̇ ≥ 0`:
`ḡ*(q̇) = (m * σ_y * ε̇^p₀ / (m + 1)) * (q̇ / ε̇^p₀) ^ ((m + 1) / m)`. -/
noncomputable def plasticRatePotReal (p : ElastoplasticMaterial) (qDot : ℝ) : ℝ :=
  (p.ratePower * p.yieldStress * p.refPlasticRate / (p.ratePower + 1)) *
    (qDot / p.refPlasticRate) ^ ((p.ratePower + 1) / p.ratePower)
/-- Derivative `ḡ*'(q̇) = σ_y * (q̇ / ε̇^p₀) ^ (1 / m)` of `plasticRatePotReal`. -/
noncomputable def plasticRateDeriv (p : ElastoplasticMaterial) (qDot : ℝ) : ℝ :=
  p.yieldStress * (qDot / p.refPlasticRate) ^ (1 / p.ratePower)
theorem plasticRatePotReal_def (p : ElastoplasticMaterial) (qDot : ℝ) :
    plasticRatePotReal p qDot = (p.ratePower * p.yieldStress * p.refPlasticRate /
      (p.ratePower + 1)) * (qDot / p.refPlasticRate) ^ ((p.ratePower + 1) / p.ratePower) := by rfl
theorem plasticRateDeriv_def (p : ElastoplasticMaterial) (qDot : ℝ) :
    plasticRateDeriv p qDot = p.yieldStress * (qDot / p.refPlasticRate) ^ (1 / p.ratePower) :=
  by rfl
/-- Zero viscoplastic rate potential at `q̇ = 0`. -/
theorem plasticRatePotReal_zero (p : ElastoplasticMaterial) (hm : 0 < p.ratePower) :
    plasticRatePotReal p 0 = 0 := by
  have hexp : (p.ratePower + 1) / p.ratePower ≠ 0 := by positivity
  simp [plasticRatePotReal_def, Real.zero_rpow hexp]
/-- Zero viscoplastic rate derivative at `q̇ = 0`. -/
theorem plasticRateDeriv_zero (p : ElastoplasticMaterial) (hm : 0 < p.ratePower) :
    plasticRateDeriv p 0 = 0 := by
  have hexp : 1 / p.ratePower ≠ 0 := by positivity
  rw [plasticRateDeriv_def, zero_div, Real.zero_rpow hexp, mul_zero]
/-- Nonnegativity of `plasticRatePotReal p q̇` for `q̇ ≥ 0`. -/
theorem plasticRatePotReal_nonneg {p : ElastoplasticMaterial} (hy : 0 ≤ p.yieldStress)
    (hr : 0 < p.refPlasticRate) (hm : 0 < p.ratePower) {qDot : ℝ} (hq : 0 ≤ qDot) :
    0 ≤ plasticRatePotReal p qDot := by rw [plasticRatePotReal_def]; positivity
/-- Strict positivity of `plasticRateDeriv p q̇` for `q̇ > 0`. -/
theorem plasticRateDeriv_pos {p : ElastoplasticMaterial} (hy : 0 < p.yieldStress)
    (hr : 0 < p.refPlasticRate) {qDot : ℝ} (hq : 0 < qDot) : 0 < plasticRateDeriv p qDot := by
  rw [plasticRateDeriv_def]; have : 0 < qDot / p.refPlasticRate := div_pos hq hr; positivity
/-- Derivative of `plasticRatePotReal p` equals `plasticRateDeriv p q̇`. -/
theorem hasDerivAt_plasticRatePotReal (p : ElastoplasticMaterial) (hr : p.refPlasticRate ≠ 0)
    (hm : 0 < p.ratePower) (qDot : ℝ) :
    HasDerivAt (plasticRatePotReal p) (plasticRateDeriv p qDot) qDot := by
  rw [show plasticRatePotReal p = fun x ↦
      (p.ratePower * p.yieldStress * p.refPlasticRate / (p.ratePower + 1)) *
        (x / p.refPlasticRate) ^ ((p.ratePower + 1) / p.ratePower)
    from funext (plasticRatePotReal_def p), plasticRateDeriv_def]
  exact hasDerivAt_power_scale hm hr
/-- Within-set derivative of `plasticRatePotReal p`. -/
theorem hasDerivWithinAt_plasticRatePotReal (p : ElastoplasticMaterial) (hr : p.refPlasticRate ≠ 0)
    (hm : 0 < p.ratePower) (s : Set ℝ) (qDot : ℝ) :
    HasDerivWithinAt (plasticRatePotReal p) (plasticRateDeriv p qDot) s qDot :=
  (hasDerivAt_plasticRatePotReal p hr hm qDot).hasDerivWithinAt
/-- Convexity of `plasticRatePotReal p` on `[0, +∞)`. -/
theorem convexOn_plasticRatePotReal_Ici (p : ElastoplasticMaterial) (hy : 0 ≤ p.yieldStress)
    (hr : 0 < p.refPlasticRate) (hm : 0 < p.ratePower) :
    ConvexOn ℝ (Ici 0) (plasticRatePotReal p) := by
  have hcont : Continuous (plasticRatePotReal p) := by
    rw [show plasticRatePotReal p = fun x ↦
        (p.ratePower * p.yieldStress * p.refPlasticRate / (p.ratePower + 1)) *
          (x / p.refPlasticRate) ^ ((p.ratePower + 1) / p.ratePower)
      from funext (plasticRatePotReal_def p)]
    exact continuous_const.mul (continuous_rpow_ratio p.refPlasticRate hm)
  refine convexOn_Ici_of_hasDerivAt hcont (hasDerivAt_plasticRatePotReal p hr.ne' hm)
    fun x hx y hy_m hxy ↦ ?_
  rw [plasticRateDeriv_def, plasticRateDeriv_def]
  exact mul_le_mul_of_nonneg_left (monotoneOn_rpow_ratio hr hm hx hy_m hxy) hy

/-- Perfectly-plastic limit `σ₀(q) → 2 * σ_y` as `n → +∞` for `q > 0`. -/
theorem tendsto_hardeningStress_atTop (p : ElastoplasticMaterial) (hep0 : 0 < p.refPlasticStrain)
    {q : ℝ} (hq : 0 < q) :
    Tendsto (fun n ↦ hardeningStress { p with hardeningPower := n } q) atTop
      (𝓝 (2 * p.yieldStress)) := by
  simpa only [hardeningStress_def, show p.yieldStress * (1 + 1) = 2 * p.yieldStress by ring] using
    (tendsto_const_nhds (x := p.yieldStress)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_rpow_one_div_atTop (div_pos hq hep0)))
/-- Perfectly-plastic limit `W^p(q) → 2 * σ_y * q` as `n → +∞` for `q ≥ 0`. -/
theorem tendsto_plasticPotential_atTop (p : ElastoplasticMaterial) (hep0 : 0 < p.refPlasticStrain)
    {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun n ↦ plasticPotential { p with hardeningPower := n } q) atTop
      (𝓝 (2 * p.yieldStress * q)) := by
  simpa only [plasticPotential_def, show p.yieldStress * (q + q) = 2 * p.yieldStress * q by ring]
    using (tendsto_const_nhds (x := p.yieldStress)).mul
      ((tendsto_const_nhds (x := q)).add (tendsto_powerLaw_term_atTop hep0 hq))
/-- Rate-independent limit `ḡ*'(q̇) → σ_y` as `m → +∞` for `q̇ > 0`. -/
theorem tendsto_plasticRateDeriv_atTop (p : ElastoplasticMaterial) (hr : 0 < p.refPlasticRate)
    {qDot : ℝ} (hq : 0 < qDot) :
    Tendsto (fun m ↦ plasticRateDeriv { p with ratePower := m } qDot) atTop (𝓝 p.yieldStress) := by
  simpa only [plasticRateDeriv_def, mul_one] using
    (tendsto_const_nhds (x := p.yieldStress)).mul (tendsto_rpow_one_div_atTop (div_pos hq hr))
/-- Rate-independent limit `ḡ*(q̇) → σ_y * q̇` as `m → +∞` for `q̇ ≥ 0`. -/
theorem tendsto_plasticRatePotReal_atTop (p : ElastoplasticMaterial) (hr : 0 < p.refPlasticRate)
    {qDot : ℝ} (hq : 0 ≤ qDot) :
    Tendsto (fun m ↦ plasticRatePotReal { p with ratePower := m } qDot) atTop
      (𝓝 (p.yieldStress * qDot)) := by
  have hlim := (tendsto_const_nhds (x := p.yieldStress)).mul (tendsto_powerLaw_term_atTop hr hq)
  convert hlim using 2 with m; simp only [plasticRatePotReal_def]; ring

/-- Extended-real irreversible rate potential: finite `f x` for `x ≥ 0` and `⊤` for `x < 0`. -/
noncomputable def irreversiblePotential (f : ℝ → ℝ) (x : ℝ) : EReal :=
  if 0 ≤ x then (f x : EReal) else ⊤
theorem irreversiblePotential_def (f : ℝ → ℝ) (x : ℝ) :
    irreversiblePotential f x = if 0 ≤ x then (f x : EReal) else ⊤ := by rfl
@[simp, grind =] theorem irreversiblePotential_of_nonneg (f : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    irreversiblePotential f x = (f x : EReal) := by simp [irreversiblePotential_def, hx]
@[simp, grind =] theorem irreversiblePotential_of_neg (f : ℝ → ℝ) {x : ℝ} (hx : x < 0) :
    irreversiblePotential f x = ⊤ := by simp [irreversiblePotential_def, not_le.mpr hx]
theorem mem_subdifferential_irreversiblePotential_iff (f : ℝ → ℝ) {x s : ℝ} :
    s ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ) (irreversiblePotential f) x ↔
      0 ≤ x ∧ ∀ x' ≥ 0, f x + (x' - x) * s ≤ f x' := by
  classical
  rw [show irreversiblePotential f = fun y ↦ if y ∈ Ici (0 : ℝ) then (f y : EReal) else ⊤ by
    funext y; simp [irreversiblePotential_def, mem_Ici]]
  by_cases hx : 0 ≤ x
  · rw [TauCeti.mem_subdifferential_ite_iff (LinearMap.mul ℝ ℝ) (show x ∈ Ici (0 : ℝ) from hx)]
    simp only [hx, true_and, mem_Ici, LinearMap.mul_apply']
  · have htop : (if x ∈ Ici (0 : ℝ) then (f x : EReal) else ⊤) = ⊤ := by simp [mem_Ici, hx]
    rw [TauCeti.subdifferential_eq_empty_of_eq_top (LinearMap.mul ℝ ℝ) htop]; simp [hx]

/-- Extended-real viscoplastic dissipation potential `g*(q̇)`. -/
noncomputable def plasticRatePot (p : ElastoplasticMaterial) (qDot : ℝ) : EReal :=
  irreversiblePotential (plasticRatePotReal p) qDot
/-- Extended-real rate-independent damage irreversibility indicator potential `ψ*(ȧ)`. -/
noncomputable def rateIndepDamageRatePot (aDot : ℝ) : EReal :=
  irreversiblePotential (fun _ ↦ 0) aDot
theorem plasticRatePot_def (p : ElastoplasticMaterial) (qDot : ℝ) :
    plasticRatePot p qDot = irreversiblePotential (plasticRatePotReal p) qDot := by rfl
@[simp, grind =] theorem plasticRatePot_of_nonneg (p : ElastoplasticMaterial) {qDot : ℝ}
    (hq : 0 ≤ qDot) : plasticRatePot p qDot = (plasticRatePotReal p qDot : EReal) := by
  rw [plasticRatePot_def, irreversiblePotential_of_nonneg _ hq]
@[simp, grind =] theorem plasticRatePot_of_neg (p : ElastoplasticMaterial) {qDot : ℝ}
    (hq : qDot < 0) : plasticRatePot p qDot = ⊤ := by
  rw [plasticRatePot_def, irreversiblePotential_of_neg _ hq]
theorem rateIndepDamageRatePot_def (aDot : ℝ) :
    rateIndepDamageRatePot aDot = irreversiblePotential (fun _ ↦ 0) aDot := by rfl
@[simp, grind =] theorem rateIndepDamageRatePot_of_nonneg {aDot : ℝ} (ha : 0 ≤ aDot) :
    rateIndepDamageRatePot aDot = (0 : EReal) := by
  rw [rateIndepDamageRatePot_def, irreversiblePotential_of_nonneg _ ha]; rfl
@[simp, grind =] theorem rateIndepDamageRatePot_of_neg {aDot : ℝ} (ha : aDot < 0) :
    rateIndepDamageRatePot aDot = ⊤ := by
  rw [rateIndepDamageRatePot_def, irreversiblePotential_of_neg _ ha]

/-- Subdifferential KKT characterization of `rateIndepDamageRatePot`:
`s ∈ ∂ψ*(ȧ) ↔ ȧ ≥ 0 ∧ s ≤ 0 ∧ ȧ * s = 0`. -/
theorem mem_subdifferential_rateIndepDamageRatePot_iff {aDot s : ℝ} :
    s ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ) rateIndepDamageRatePot aDot ↔
      0 ≤ aDot ∧ s ≤ 0 ∧ aDot * s = 0 := by
  rw [show rateIndepDamageRatePot = irreversiblePotential (fun _ ↦ 0) from
    funext rateIndepDamageRatePot_def, mem_subdifferential_irreversiblePotential_iff]
  constructor
  · rintro ⟨ha, h⟩
    exact ⟨ha, by simpa using h (aDot + 1) (by linarith),
      le_antisymm (mul_nonpos_of_nonneg_of_nonpos ha (by simpa using h (aDot + 1) (by linarith)))
        (by have h0 := h 0 le_rfl; linarith)⟩
  · rintro ⟨ha, hs, heq⟩
    exact ⟨ha, fun x' hx' ↦ by have := mul_nonpos_of_nonneg_of_nonpos hx' hs; linarith⟩
theorem mem_subdifferential_rateIndepDamageRatePot_iff_isKuhnTucker {aDot s : ℝ} :
    s ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ) rateIndepDamageRatePot aDot ↔
      Elasticity.IsKuhnTuckerPlastic aDot s := by
  rw [mem_subdifferential_rateIndepDamageRatePot_iff, Elasticity.isKuhnTuckerPlastic_iff]
theorem neg_mem_subdifferential_rateIndepDamageRatePot_iff {aDot dA : ℝ} :
    -dA ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ) rateIndepDamageRatePot aDot ↔
      0 ≤ aDot ∧ 0 ≤ dA ∧ aDot * dA = 0 := by
  rw [mem_subdifferential_rateIndepDamageRatePot_iff]; simp only [neg_nonpos, mul_neg, neg_eq_zero]

private lemma tangent_le_of_convexOn_hasDerivAt {f : ℝ → ℝ} {a x' f' : ℝ}
    (hf : ConvexOn ℝ (Ici 0) f) (ha : 0 < a) (hx' : 0 ≤ x') (hd : HasDerivAt f f' a) :
    f a + (x' - a) * f' ≤ f x' := by
  have hpath : HasDerivAt (fun t : ℝ ↦ f (a + t * (x' - a))) ((x' - a) * f') 0 := by
    simpa [Function.comp_def, mul_comm] using
      (show HasDerivAt f f' (a + (0 : ℝ) * (x' - a)) by simpa using hd).comp 0
        (by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (x' - a)).const_add a)
  have htend : Tendsto (fun t : ℝ ↦ (f (a + t * (x' - a)) - f a) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 ((x' - a) * f')) :=
    ((hasDerivAt_iff_tendsto_slope.mp hpath).mono_left (nhdsGT_le_nhdsNE 0)).congr'
      (Eventually.of_forall fun t ↦ by simp [slope_def_field])
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), (f (a + t * (x' - a)) - f a) / t ≤ f x' - f a := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have hconv := hf.2 ha.le hx' (by linarith [ht.2] : 0 ≤ 1 - t) ht.1.le (by ring)
    rw [show (1 - t) • a + t • x' = a + t * (x' - a) by simp [smul_eq_mul]; ring,
      smul_eq_mul, smul_eq_mul] at hconv; rw [div_le_iff₀ ht.1]; linarith
  linarith [le_of_tendsto htend hle]

/-- Exact characterization of `s ∈ ∂g*(q̇)` for the power-law viscoplastic dissipation potential. -/
theorem mem_subdifferential_plasticRatePot_iff {p : ElastoplasticMaterial}
    (hy : 0 < p.yieldStress) (hr : 0 < p.refPlasticRate) (hm : 0 < p.ratePower) {qDot s : ℝ} :
    s ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ) (plasticRatePot p) qDot ↔
      (qDot = 0 ∧ s ≤ 0) ∨ (0 < qDot ∧ s = plasticRateDeriv p qDot) := by
  rw [show plasticRatePot p = irreversiblePotential (plasticRatePotReal p) from
    funext (plasticRatePot_def p), mem_subdifferential_irreversiblePotential_iff]
  constructor
  · rintro ⟨hq, hsub⟩; rcases eq_or_lt_of_le hq with rfl | hqp
    · refine Or.inl ⟨rfl, ?_⟩; by_contra hs; have hsp : 0 < s := not_le.mp hs
      set t : ℝ := s / (2 * p.yieldStress); have ht : 0 < t := div_pos hsp (by linarith)
      set x' : ℝ := p.refPlasticRate * t ^ p.ratePower
      have hx' : 0 < x' := mul_pos hr (Real.rpow_pos_of_pos ht _)
      have hx'0 := hsub x' hx'.le; rw [plasticRatePotReal_zero p hm, zero_add, sub_zero] at hx'0
      have hpow : (x' / p.refPlasticRate) ^ ((p.ratePower + 1) / p.ratePower) =
          t ^ p.ratePower * t := by
        rw [show x' / p.refPlasticRate = t ^ p.ratePower by simp [x', hr.ne'],
          show (p.ratePower + 1) / p.ratePower = 1 + 1 / p.ratePower by field_simp [hm.ne'],
          Real.rpow_add (Real.rpow_pos_of_pos ht _), Real.rpow_one,
          ← Real.rpow_mul ht.le, mul_one_div_cancel hm.ne', Real.rpow_one]
      have hpot : plasticRatePotReal p x' =
          (p.ratePower / (p.ratePower + 1)) * ((1 / 2 : ℝ) * (x' * s)) := by
        rw [plasticRatePotReal_def, hpow]
        have hts : p.yieldStress * t = s / 2 := by dsimp only [t]; field_simp [hy.ne']
        calc (p.ratePower * p.yieldStress * p.refPlasticRate / (p.ratePower + 1)) *
              (t ^ p.ratePower * t)
            = (p.ratePower / (p.ratePower + 1)) * (x' * (p.yieldStress * t)) := by
              dsimp only [x']; field_simp [hr.ne', (by linarith : p.ratePower + 1 ≠ 0)]
          _ = (p.ratePower / (p.ratePower + 1)) * ((1 / 2 : ℝ) * (x' * s)) := by rw [hts]; ring
      have hlt1 : p.ratePower / (p.ratePower + 1) < 1 :=
        (div_lt_one (by linarith)).mpr (by linarith)
      nlinarith [mul_pos hx' hsp]
    · refine Or.inr ⟨hqp, le_antisymm ?_ ?_⟩
      · refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp
          (hasDerivAt_plasticRatePotReal p hr.ne' hm qDot)).mono_left (nhdsGT_le_nhdsNE qDot)) ?_
        filter_upwards [self_mem_nhdsWithin] with y hy_m
        have hsuby := hsub y (hqp.trans (mem_Ioi.mp hy_m)).le
        rw [slope_def_field, le_div_iff₀ (sub_pos.mpr (mem_Ioi.mp hy_m))]; linarith
      · refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp
          (hasDerivAt_plasticRatePotReal p hr.ne' hm qDot)).mono_left (nhdsLT_le_nhdsNE qDot)) ?_
        filter_upwards [Ioo_mem_nhdsLT hqp] with y hy_m
        have hsuby := hsub y hy_m.1.le
        rw [slope_def_field, div_le_iff_of_neg (sub_neg.mpr hy_m.2)]; linarith
  · rintro (⟨rfl, hs⟩ | ⟨hqp, rfl⟩)
    · refine ⟨le_rfl, fun x' hx' ↦ ?_⟩
      rw [plasticRatePotReal_zero p hm, zero_add, sub_zero]
      exact (mul_nonpos_of_nonneg_of_nonpos hx' hs).trans
        (plasticRatePotReal_nonneg hy.le hr hm hx')
    · exact ⟨hqp.le, fun x' hx' ↦ tangent_le_of_convexOn_hasDerivAt
        (convexOn_plasticRatePotReal_Ici p hy.le hr hm) hqp hx'
        (hasDerivAt_plasticRatePotReal p hr.ne' hm qDot)⟩

/-- Perzyna inversion of `s ∈ ∂g*(q̇)` for nonnegative overstress `0 ≤ s`. -/
theorem mem_subdifferential_plasticRatePot_iff_perzyna {p : ElastoplasticMaterial}
    (hy : 0 < p.yieldStress) (hr : 0 < p.refPlasticRate) (hm : 0 < p.ratePower)
    {s : ℝ} (hs : 0 ≤ s) (qDot : ℝ) :
    s ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ) (plasticRatePot p) qDot ↔
      qDot = p.refPlasticRate * (s / p.yieldStress) ^ p.ratePower := by
  rw [mem_subdifferential_plasticRatePot_iff hy hr hm]
  rcases eq_or_lt_of_le hs with rfl | hsp
  · simp only [zero_div, Real.zero_rpow hm.ne', mul_zero, le_refl, and_true]
    exact ⟨fun h ↦ h.elim id fun ⟨hqp, h0⟩ ↦ absurd h0 (plasticRateDeriv_pos hy hr hqp).ne, Or.inl⟩
  · constructor
    · rintro (⟨_, hs0⟩ | ⟨hqp, hsd⟩)
      · exact absurd hs0 (not_le.mpr hsp)
      · rw [hsd, plasticRateDeriv_def]
        have hdiv : (p.yieldStress * (qDot / p.refPlasticRate) ^ (1 / p.ratePower)) /
            p.yieldStress = (qDot / p.refPlasticRate) ^ (1 / p.ratePower) := by field_simp [hy.ne']
        rw [hdiv, ← Real.rpow_mul (div_nonneg hqp.le hr.le), one_div_mul_cancel hm.ne',
          Real.rpow_one]; field_simp [hr.ne']
    · intro hq
      refine Or.inr ⟨by rw [hq]; exact mul_pos hr (Real.rpow_pos_of_pos (div_pos hsp hy) _), ?_⟩
      rw [plasticRateDeriv_def, hq, show (p.refPlasticRate * (s / p.yieldStress) ^ p.ratePower) /
          p.refPlasticRate = (s / p.yieldStress) ^ p.ratePower by field_simp [hr.ne'],
        ← Real.rpow_mul (div_nonneg hs hy.le), mul_one_div_cancel hm.ne', Real.rpow_one]
      field_simp [hy.ne']

/-- Unique solvability of the viscoplastic inclusion `s ∈ ∂g*(q̇)` for every overstress `s`. -/
theorem existsUnique_mem_subdifferential_plasticRatePot {p : ElastoplasticMaterial}
    (hy : 0 < p.yieldStress) (hr : 0 < p.refPlasticRate) (hm : 0 < p.ratePower) (s : ℝ) :
    ∃! qDot : ℝ, s ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ) (plasticRatePot p) qDot := by
  rcases le_or_gt s 0 with hs | hs
  · refine ⟨0, (mem_subdifferential_plasticRatePot_iff hy hr hm).mpr (Or.inl ⟨rfl, hs⟩), ?_⟩
    intro qDot hq
    rcases (mem_subdifferential_plasticRatePot_iff hy hr hm).mp hq with ⟨rfl, _⟩ | ⟨hqp, _⟩
    · rfl
    · linarith [plasticRateDeriv_pos hy hr hqp]
  · exact ⟨p.refPlasticRate * (s / p.yieldStress) ^ p.ratePower,
      (mem_subdifferential_plasticRatePot_iff_perzyna hy hr hm hs.le _).mpr rfl,
      fun qDot hq ↦ (mem_subdifferential_plasticRatePot_iff_perzyna hy hr hm hs.le qDot).mp hq⟩

end HardeningAndRatePotentials

/-! ### Concrete `table1Material` Benchmark Witnesses on `Matrix (Fin 3) (Fin 3) ℝ` -/

section BenchmarkSpecializations

/-- Concrete symmetric trace-free 3D shear strain for `table1Material` benchmark specializations. -/
noncomputable def table1ShearStrain : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (1 / 20 : ℝ) else 0
theorem table1ShearStrain_def : table1ShearStrain =
    Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (1 / 20 : ℝ) else 0 := by rfl
@[simp, grind =] theorem table1ShearStrain_apply (i j : Fin 3) : table1ShearStrain i j =
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (1 / 20 : ℝ) else 0 := by rfl

private lemma table1ShearStrain_isSymm : table1ShearStrain.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma deviatoric_table1ShearStrain_ne_zero :
    Elasticity.deviatoric table1ShearStrain ≠ 0 := by
  intro h0
  have htr : table1ShearStrain.trace = 0 := by simp [Matrix.trace, Fin.sum_univ_three]
  have h01 := congrFun (congrFun h0 0) 1; simp [Elasticity.deviatoric_apply, htr] at h01

/-- Concrete 3D symmetric shear-strain benchmark specialization for `table1Material`. -/
theorem table1_shearStrain_properties :
    table1Material.IsPhysical ∧ 0 < normalizedMisesStress table1Material table1ShearStrain 0 ∧
      ‖plasticFlowDir table1Material table1ShearStrain 0‖ ^ 2 = 3 / 2 ∧
      (plasticFlowDir table1Material table1ShearStrain 0).trace = 0 ∧
      (plasticFlowDir table1Material table1ShearStrain 0).IsSymm ∧
      accumPlasticRate ((1 : ℝ) • plasticFlowDir table1Material table1ShearStrain 0) = 1 ∧
      HasFDerivAt (fun ε' ↦ elasticEnergy table1Material ε' 0 0)
        (matrixInnerCLM (cauchyStress table1Material table1ShearStrain 0 0)) table1ShearStrain ∧
      HasFDerivAt (fun ε' ↦ normalizedMisesStress table1Material ε' 0)
        (matrixInnerCLM ((2 * table1Material.shearModulus) •
          plasticFlowDir table1Material table1ShearStrain 0)) table1ShearStrain := by
  have hphys := table1Material_isPhysical
  have hμ : 0 < table1Material.shearModulus := by
    rw [ElastoplasticMaterial.isPhysical_iff] at hphys; exact hphys.2.2.1
  have hdev : Elasticity.deviatoric (table1ShearStrain - 0) ≠ 0 := by
    simpa only [sub_zero] using deviatoric_table1ShearStrain_ne_zero
  exact ⟨hphys, normalizedMisesStress_pos hμ hdev, frobenius_norm_sq_plasticFlowDir hμ hdev,
    trace_plasticFlowDir table1Material table1ShearStrain 0,
    isSymm_plasticFlowDir table1Material table1ShearStrain_isSymm Matrix.isSymm_zero,
    accumPlasticRate_smul_plasticFlowDir hμ hdev zero_le_one,
    hasFDerivAt_elasticEnergy_strain table1Material table1ShearStrain 0 0,
    hasFDerivAt_normalizedMisesStress table1Material 0 hμ hdev⟩

/-- Tension–compression asymmetry benchmark specialization at full damage `a = 1`. -/
theorem table1_tension_compression_asymmetry :
    elasticEnergy table1Material ((-1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 1 =
        (table1Material.bulkModulus / 2) * 9 ∧
      elasticEnergy table1Material (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 1 =
        (1 / 100 : ℝ) * ((table1Material.bulkModulus / 2) * 9) ∧
      elasticEnergy table1Material (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 1 <
        elasticEnergy table1Material ((-1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 1 := by
  have hK : 0 < table1Material.bulkModulus := by
    have hphys := table1Material_isPhysical; rw [ElastoplasticMaterial.isPhysical_iff] at hphys
    exact hphys.2.1
  have hd1 : table1Material.residualStiffness = 1 / 100 := by simp [table1Material_def]
  have hc : elasticEnergy table1Material ((-1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 1 =
      (table1Material.bulkModulus / 2) * 9 := by
    rw [elasticEnergy_def, traceNeg_of_nonpos (by simp), tracePos_of_nonpos (by simp),
      show Elasticity.deviatoric ((-1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - 0) = 0 by
        rw [sub_zero, Elasticity.deviatoric_smul, Elasticity.deviatoric_one, smul_zero],
      show ((-1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - 0).trace = -3 by simp, norm_zero]; ring
  have ht : elasticEnergy table1Material (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 1 =
      (1 / 100 : ℝ) * ((table1Material.bulkModulus / 2) * 9) := by
    rw [elasticEnergy_def, traceNeg_of_nonneg (by simp), tracePos_of_nonneg (by simp),
      show Elasticity.deviatoric ((1 : Matrix (Fin 3) (Fin 3) ℝ) - 0) = 0 by
        rw [sub_zero, Elasticity.deviatoric_one],
      show ((1 : Matrix (Fin 3) (Fin 3) ℝ) - 0).trace = 3 by simp, degradation_one, hd1,
      norm_zero]; ring
  refine ⟨hc, ht, ?_⟩; rw [hc, ht]; nlinarith

/-- Elastic vs viscoplastic subdifferential separation on `table1Material`. -/
theorem table1_plastic_elastic_separation :
    ((-1 / 1000 : ℝ) ∈
        TauCeti.subdifferential (LinearMap.mul ℝ ℝ) (plasticRatePot table1Material) 0 ∧
      ¬ ∃ qDot > 0, (-1 / 1000 : ℝ) ∈
        TauCeti.subdifferential (LinearMap.mul ℝ ℝ) (plasticRatePot table1Material) qDot) ∧
      ((1 / 1000 : ℝ) ∈
          TauCeti.subdifferential (LinearMap.mul ℝ ℝ) (plasticRatePot table1Material)
            ((1 / 5 : ℝ) ^ 6) ∧
      ¬ (1 / 1000 : ℝ) ∈
        TauCeti.subdifferential (LinearMap.mul ℝ ℝ) (plasticRatePot table1Material) 0) := by
  have hy : table1Material.yieldStress = 1 / 200 := table1Material_yieldStress
  have hr : table1Material.refPlasticRate = 1 := table1Material_refPlasticRate
  have hm : table1Material.ratePower = 6 := table1Material_ratePower
  have hy_pos : 0 < table1Material.yieldStress := by linarith
  have hr_pos : 0 < table1Material.refPlasticRate := by linarith
  have hm_pos : 0 < table1Material.ratePower := by linarith
  refine ⟨⟨(mem_subdifferential_plasticRatePot_iff hy_pos hr_pos hm_pos).mpr
      (Or.inl ⟨rfl, by norm_num⟩), ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨qDot, hqp, hmem⟩
    rcases (mem_subdifferential_plasticRatePot_iff hy_pos hr_pos hm_pos).mp hmem with
      ⟨rfl, _⟩ | ⟨_, _⟩
    · exact lt_irrefl 0 hqp
    · linarith [plasticRateDeriv_pos hy_pos hr_pos hqp]
  · refine (mem_subdifferential_plasticRatePot_iff_perzyna hy_pos hr_pos hm_pos
        (by norm_num) _).mpr ?_; rw [hr, hy, hm]; norm_num
  · intro hmem
    rcases (mem_subdifferential_plasticRatePot_iff hy_pos hr_pos hm_pos).mp hmem with
      ⟨_, hle⟩ | ⟨hlt, _⟩
    · norm_num at hle
    · exact lt_irrefl 0 hlt

/-- Damage irreversibility KKT benchmark specialization on `rateIndepDamageRatePot`. -/
theorem table1_damage_kkt_complementarity :
    (0 : ℝ) ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ) rateIndepDamageRatePot 0 ∧
      (0 : ℝ) ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ) rateIndepDamageRatePot 1 ∧
      ∀ aDot : ℝ,
        ¬ (1 : ℝ) ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ) rateIndepDamageRatePot aDot := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_subdifferential_rateIndepDamageRatePot_iff]; norm_num
  · rw [mem_subdifferential_rateIndepDamageRatePot_iff]; norm_num
  · intro aDot hmem
    rw [mem_subdifferential_rateIndepDamageRatePot_iff] at hmem; linarith [hmem.2.1]

end BenchmarkSpecializations

end Papers.arxiv_2207_09678
