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

public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2207_09678.Constitutive

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-! # Forward Variational Formulation and Continuous ADMM Operator Split
Continuum incremental energy, admissible Sobolev spaces, damage-independent plasticity, dynamic
action stationarity, nonlocal damage Fréchet derivative, continuous ADMM split equivalence, and
3D `table1Material` non-vacuity for `arXiv:2207.09678v1`, formalized under standard Lean axioms.

## Main declarations
`admissibleDispDirichlet`, `admissibleDamageDirichlet`, `dispVecAt`, `gradMatrixAt`,
`strainMatrixAt`, `incrementalEnergyDensity`, `incrementalEnergyDensityEReal`,
`incrementalEnergy`, `damageNonlocalEnergy`, `damageNonlocalEnergy_eq_hilbertForm`,
`frobenius_inner_cauchyStress_plasticFlowDir`, `degraded_plastic_yield_iff_normalized`,
`plasticFlow_trace_eq_zero`, `plasticFlow_isSymm`, `plasticFlow_accumPlasticRate_eq`,
`accumPlasticRate_eq_of_yield_and_flow`, `incrementalAction`, `weakMomentumResidual`,
`hasDerivAt_kineticAction`, `weakMomentumResidual_eq_zero_of_action_stationary`,
`damageNonlocalEnergyFDeriv`, `hasFDerivAt_damageNonlocalEnergy`, `localDamageDrivingForce`,
`admmCouplingEnergy`, `augmentedIncrementalEnergy`, `augmentedDamageGlobalEnergy`,
`augmentedDamageGlobalEnergyFDerivA`, `hasFDerivAt_augmentedDamageGlobalEnergy_a`,
`hasFDerivAt_augmentedDamageGlobalEnergy_lam`, `admm_multiplier_constraint_iff_eq`,
`admm_split_equivalence`, `unitBall3D`, `table1_unitBall3D_forward_variational_nonvacuity`.

## Source correspondence & errata
- `main.tex` (`arXiv:2207.09678v1`, `\label{sec:forward}` Eqs.
  (1)–(2), (9)–(11), line 147; `\label{sec:auglag}` Eqs. (16)–(18)). Source discrepancies: None. -/

public section
namespace Papers.arxiv_2207_09678
open Filter MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Matrix.Norms.Frobenius Topology
local notation "Euc(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "Mat(" d ")" => Matrix (Fin d) (Fin d) ℝ
local notation "H1(" Ω ")" => W1p volume Ω 2
local notation "μDom(" d ", " Ω ")" => volume.restrict (Ω : Set (Euc(d)))
local notation "L2Dom(" d ", " Ω ")" => Lp ℝ 2 (μDom(d, Ω))

private lemma lp_half_add_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} (f g : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, ((1 / 2 : ℝ) • (f + g) : Lp ℝ 2 μ) x = (1 / 2 : ℝ) * (f x + g x) := by
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (f + g), Lp.coeFn_add f g] with x h1 h2
  rw [h1, Pi.smul_apply, h2, Pi.add_apply, smul_eq_mul]
private lemma lp2_mul_int {α : Type*} [MeasurableSpace α] {μ : Measure α} (u v : Lp ℝ 2 μ) :
    Integrable (fun x ↦ u x * v x) μ := (Lp.memLp u).integrable_mul (Lp.memLp v)
private lemma lp2_sub_mul_int {α : Type*} [MeasurableSpace α] {μ : Measure α} (u v w : Lp ℝ 2 μ) :
    Integrable (fun x ↦ (u x - v x) * w x) μ :=
  (lp2_mul_int (u - v) w).congr ((Lp.coeFn_sub u v).mono fun _ h ↦ by dsimp only; rw [h]; rfl)
private lemma lp2_inner_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} (u v : Lp ℝ 2 μ) :
    ⟪u, v⟫_ℝ = ∫ x, u x * v x ∂μ :=
  (L2.inner_def u v).trans (integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _))
private lemma lp2_sub_inner_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u v w : Lp ℝ 2 μ) : ⟪u - v, w⟫_ℝ = ∫ x, (u x - v x) * w x ∂μ := (lp2_inner_eq (u - v) w).trans
  (integral_congr_ae ((Lp.coeFn_sub u v).mono fun _ hx ↦ by dsimp only; rw [hx, Pi.sub_apply]))
private lemma inner_constW1p_one {d : ℕ} {Ω : Opens (Euc(d))}
    (hfin : volume (Ω : Set (Euc(d))) < ⊤) (v : H1(Ω)) :
    ⟪W1p.value (constW1p hfin 1), W1p.value v⟫_ℝ = ∫ x in ↑Ω, W1p.value v x :=
  (W1p.inner_value_eq_setIntegral _ _).trans (integral_congr_ae
    ((value_constW1p_ae hfin 1).mono fun _ hx ↦ by dsimp only; rw [hx, one_mul]))

/-! ### Admissible Variations, Kinematics, and Incremental Energy (Eqs. (1), (11), (18)) -/
section ContinuumEnergy
variable {d : ℕ}
/-- Homogeneous Dirichlet displacement variation subspace `H¹₀(Ω; ℝ^d) ↪ H¹(Ω; ℝ^d)`. -/
noncomputable def admissibleDispDirichlet (Ω : Opens (Euc(d))) : Submodule ℝ (SobolevH1Vec Ω) :=
  LinearMap.range (sobolevH10VecInclL (Ω := Ω)).toLinearMap
theorem admissibleDispDirichlet_def (Ω : Opens (Euc(d))) : admissibleDispDirichlet Ω =
    LinearMap.range (sobolevH10VecInclL (Ω := Ω)).toLinearMap := by rfl
@[simp] theorem sobolevH10VecInclL_mem_admissibleDispDirichlet {Ω : Opens (Euc(d))}
    (u : SobolevH10Vec Ω) : sobolevH10VecInclL u ∈ admissibleDispDirichlet Ω := ⟨u, rfl⟩
/-- Homogeneous Dirichlet scalar damage variation subspace `W^{1,2}_0(Ω) ⊆ W^{1,2}(Ω)`. -/
noncomputable def admissibleDamageDirichlet (Ω : Opens (Euc(d))) : Submodule ℝ H1(Ω) :=
  (w1p0Submodule volume Ω 2).toSubmodule
theorem admissibleDamageDirichlet_def (Ω : Opens (Euc(d))) :
    admissibleDamageDirichlet Ω = (w1p0Submodule volume Ω 2).toSubmodule := by rfl
@[simp, grind =] theorem mem_admissibleDamageDirichlet_iff {Ω : Opens (Euc(d))} (a : H1(Ω)) :
    a ∈ admissibleDamageDirichlet Ω ↔ a ∈ w1p0Submodule volume Ω 2 := Iff.rfl
/-- Pointwise Euclidean displacement representative of `u : SobolevH1Vec Ω` at `x`. -/
noncomputable def dispVecAt {Ω : Opens (Euc(d))} (u : SobolevH1Vec Ω) (x : Euc(d)) : Euc(d) :=
  WithLp.toLp 2 (fun i ↦ W1p.value (u i) x)
theorem dispVecAt_def {Ω : Opens (Euc(d))} (u : SobolevH1Vec Ω) (x : Euc(d)) :
    dispVecAt u x = WithLp.toLp 2 (fun i ↦ W1p.value (u i) x) := by rfl
@[simp, grind =] theorem dispVecAt_apply {Ω : Opens (Euc(d))} (u : SobolevH1Vec Ω) (x : Euc(d))
    (i : Fin d) : dispVecAt u x i = W1p.value (u i) x := by rfl
/-- Pointwise weak Jacobian matrix representative `(∇u)_{ij}(x)` of `u : SobolevH1Vec Ω`. -/
noncomputable def gradMatrixAt {Ω : Opens (Euc(d))} (u : SobolevH1Vec Ω) (x : Euc(d)) : Mat(d) :=
  Matrix.of fun i j ↦ sobolevGradL u i j x
theorem gradMatrixAt_def {Ω : Opens (Euc(d))} (u : SobolevH1Vec Ω) (x : Euc(d)) :
    gradMatrixAt u x = Matrix.of fun i j ↦ sobolevGradL u i j x := by rfl
@[simp, grind =] theorem gradMatrixAt_apply {Ω : Opens (Euc(d))} (u : SobolevH1Vec Ω) (x : Euc(d))
    (i j : Fin d) : gradMatrixAt u x i j = sobolevGradL u i j x := by rfl
/-- Pointwise linearized symmetric strain matrix `ε(u)(x)` of `u : SobolevH1Vec Ω`. -/
noncomputable def strainMatrixAt {Ω : Opens (Euc(d))} (u : SobolevH1Vec Ω) (x : Euc(d)) :
    Mat(d) := Matrix.of fun i j ↦ sobolevSymmStrainL u i j x
theorem strainMatrixAt_def {Ω : Opens (Euc(d))} (u : SobolevH1Vec Ω) (x : Euc(d)) :
    strainMatrixAt u x = Matrix.of fun i j ↦ sobolevSymmStrainL u i j x := by rfl
@[simp, grind =] theorem strainMatrixAt_apply {Ω : Opens (Euc(d))} (u : SobolevH1Vec Ω)
    (x : Euc(d)) (i j : Fin d) : strainMatrixAt u x i j = sobolevSymmStrainL u i j x := by rfl
/-- Pointwise matrix symmetry of `strainMatrixAt u x`. -/
theorem isSymm_strainMatrixAt {Ω : Opens (Euc(d))} (u : SobolevH1Vec Ω) (x : Euc(d)) :
    (strainMatrixAt u x).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, strainMatrixAt_apply]; rw [sobolevSymmStrainL_symm]
/-- Almost everywhere on `Ω`, `strainMatrixAt u x` is the symmetric part of `gradMatrixAt u x`. -/
theorem strainMatrixAt_ae_eq_symm_gradMatrixAt {Ω : Opens (Euc(d))} (u : SobolevH1Vec Ω) :
    ∀ᵐ x ∂μDom(d, Ω), strainMatrixAt u x =
      (1 / 2 : ℝ) • (gradMatrixAt u x + (gradMatrixAt u x).transpose) := by
  have hij (i j : Fin d) : ∀ᵐ x ∂μDom(d, Ω), sobolevSymmStrainL u i j x =
      (1 / 2 : ℝ) * (sobolevGradL u i j x + sobolevGradL u j i x) := by
    rw [sobolevSymmStrainL_apply, sobolevGradL_apply, sobolevGradL_apply]
    simpa [one_div] using lp_half_add_ae (w1pPartialDerivL j (u i)) (w1pPartialDerivL i (u j))
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hij i j] with x hx
  ext i j; simp only [strainMatrixAt_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, gradMatrixAt_apply, smul_eq_mul, hx i j]
/-- Against a symmetric stress field, `gradMatrixAt` and `strainMatrixAt` agree in `⟪S, ·⟫`. -/
theorem frobenius_inner_symm_gradMatrixAt_ae {Ω : Opens (Euc(d))} {S : Euc(d) → Mat(d)}
    (hS : ∀ᵐ x ∂μDom(d, Ω), (S x).IsSymm) (u : SobolevH1Vec Ω) :
    ∀ᵐ x ∂μDom(d, Ω), ⟪S x, gradMatrixAt u x⟫_ℝ = ⟪S x, strainMatrixAt u x⟫_ℝ := by
  filter_upwards [hS, strainMatrixAt_ae_eq_symm_gradMatrixAt u] with x hs hstr
  rw [hstr, Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
  have hsij (i j : Fin d) : S x j i = S x i j := by simpa using congrFun (congrFun hs i) j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ S x i j * ((1 / 2 : ℝ) * gradMatrixAt u x j i))]
  simp_rw [hsij, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Pointwise incremental energy density combining elastic, plastic, and fracture terms. -/
noncomputable def incrementalEnergyDensity (p : ElastoplasticMaterial) (ε εp : Mat(d))
    (q intG a : ℝ) (gradA : Euc(d)) (intPsi : ℝ) : ℝ := elasticEnergy p ε εp a +
  degradation p.residualStiffness a * (plasticPotential p q + intG) + (p.toughness / (4 * p.cw)) *
  (damageHardening p.damageLinearWeight a / p.lengthScale + p.lengthScale * ‖gradA‖ ^ 2) + intPsi
theorem incrementalEnergyDensity_def (p : ElastoplasticMaterial) (ε εp : Mat(d)) (q intG a : ℝ)
    (gradA : Euc(d)) (intPsi : ℝ) : incrementalEnergyDensity p ε εp q intG a gradA intPsi =
  elasticEnergy p ε εp a + degradation p.residualStiffness a * (plasticPotential p q + intG) +
  (p.toughness / (4 * p.cw)) * (damageHardening p.damageLinearWeight a / p.lengthScale +
    p.lengthScale * ‖gradA‖ ^ 2) + intPsi := by rfl
/-- Extended-real incremental energy density enforcing irreversibility (`q̇ ≥ 0`, `ȧ ≥ 0`). -/
noncomputable def incrementalEnergyDensityEReal (p : ElastoplasticMaterial) (ε εp : Mat(d))
    (q intG a : ℝ) (gradA : Euc(d)) (intPsi qDot aDot : ℝ) : EReal := if 0 ≤ qDot ∧ 0 ≤ aDot then
  (incrementalEnergyDensity p ε εp q intG a gradA intPsi : EReal) else ⊤
theorem incrementalEnergyDensityEReal_def (p : ElastoplasticMaterial) (ε εp : Mat(d))
    (q intG a : ℝ) (gradA : Euc(d)) (intPsi qDot aDot : ℝ) :
    incrementalEnergyDensityEReal p ε εp q intG a gradA intPsi qDot aDot = if 0 ≤ qDot ∧ 0 ≤ aDot
      then (incrementalEnergyDensity p ε εp q intG a gradA intPsi : EReal) else ⊤ := by rfl
@[simp, grind =] theorem incrementalEnergyDensityEReal_of_nonneg (p : ElastoplasticMaterial)
    (ε εp : Mat(d)) (q intG a : ℝ) (gradA : Euc(d)) (intPsi : ℝ) {qDot aDot : ℝ} (hq : 0 ≤ qDot)
    (ha : 0 ≤ aDot) : incrementalEnergyDensityEReal p ε εp q intG a gradA intPsi qDot aDot =
      (incrementalEnergyDensity p ε εp q intG a gradA intPsi : EReal) := by
  simp [incrementalEnergyDensityEReal_def, hq, ha]
/-- Negative plastic rate drives `incrementalEnergyDensityEReal` to `⊤`. -/
theorem incrementalEnergyDensityEReal_of_qDot_neg (p : ElastoplasticMaterial) (ε εp : Mat(d))
    (q intG a : ℝ) (gradA : Euc(d)) (intPsi : ℝ) {qDot : ℝ} (hq : qDot < 0) (aDot : ℝ) :
    incrementalEnergyDensityEReal p ε εp q intG a gradA intPsi qDot aDot = ⊤ := by
  simp [incrementalEnergyDensityEReal_def, not_le.mpr hq]
/-- Negative damage rate drives `incrementalEnergyDensityEReal` to `⊤`. -/
theorem incrementalEnergyDensityEReal_of_aDot_neg (p : ElastoplasticMaterial) (ε εp : Mat(d))
    (q intG a : ℝ) (gradA : Euc(d)) (intPsi qDot : ℝ) {aDot : ℝ} (ha : aDot < 0) :
    incrementalEnergyDensityEReal p ε εp q intG a gradA intPsi qDot aDot = ⊤ := by
  simp [incrementalEnergyDensityEReal_def, not_le.mpr ha]
/-- At the undamaged zero state, `incrementalEnergyDensity` vanishes whenever `0 < n`. -/
theorem incrementalEnergyDensity_zero {p : ElastoplasticMaterial} (hn : 0 < p.hardeningPower) :
    incrementalEnergyDensity p (0 : Mat(d)) 0 0 0 0 0 0 = 0 := by
  rw [incrementalEnergyDensity_def, elasticEnergy_zero_damage, sub_self, Matrix.trace_zero,
    Elasticity.deviatoric_zero, norm_zero, degradation_zero, plasticPotential_zero p hn,
    damageHardening_zero, norm_zero]; ring
/-- Nonnegativity of `incrementalEnergyDensity` for physical materials and nonnegative states. -/
theorem incrementalEnergyDensity_nonneg {p : ElastoplasticMaterial} (hp : p.IsPhysical)
    (ε εp : Mat(d)) {q intG a intPsi : ℝ} (hq : 0 ≤ q) (hg : 0 ≤ intG) (ha : 0 ≤ a)
    (hpsi : 0 ≤ intPsi) (gradA : Euc(d)) :
    0 ≤ incrementalEnergyDensity p ε εp q intG a gradA intPsi := by
  rw [ElastoplasticMaterial.isPhysical_iff] at hp
  rcases hp with ⟨_, hK, hμ, hy, hep0, hn, _, _, hgc, hell, hcw, hd1, _, hw10, hw11⟩
  rw [incrementalEnergyDensity_def]; have hel := elasticEnergy_nonneg hK.le hμ.le hd1.le ε εp a
  have hdeg := degradation_nonneg hd1.le a; have hdam := damageHardening_nonneg hw10 hw11 ha
  have hr := Real.rpow_nonneg (div_nonneg hq hep0.le) ((p.hardeningPower + 1) / p.hardeningPower)
  have hwp : 0 ≤ plasticPotential p q := by
    rw [plasticPotential_def]
    exact mul_nonneg hy.le (add_nonneg hq (mul_nonneg (div_nonneg (mul_nonneg hn.le hep0.le)
      (by linarith)) hr))
  positivity
/-- Global continuum incremental energy functional over `Ω`. -/
noncomputable def incrementalEnergy (Ω : Opens (Euc(d))) (mat : Euc(d) → ElastoplasticMaterial)
    (u : SobolevH1Vec Ω) (εp : Euc(d) → Mat(d)) (q intG : Euc(d) → ℝ) (a : H1(Ω))
    (intPsi : Euc(d) → ℝ) : ℝ := ∫ x in ↑Ω, incrementalEnergyDensity (mat x) (strainMatrixAt u x)
  (εp x) (q x) (intG x) (W1p.value a x) (W1p.gradient a x) (intPsi x)
theorem incrementalEnergy_def (Ω : Opens (Euc(d))) (mat : Euc(d) → ElastoplasticMaterial)
    (u : SobolevH1Vec Ω) (εp : Euc(d) → Mat(d)) (q intG : Euc(d) → ℝ) (a : H1(Ω))
    (intPsi : Euc(d) → ℝ) : incrementalEnergy Ω mat u εp q intG a intPsi = ∫ x in ↑Ω,
  incrementalEnergyDensity (mat x) (strainMatrixAt u x) (εp x) (q x) (intG x) (W1p.value a x)
    (W1p.gradient a x) (intPsi x) := by rfl
/-- Pure nonlocal phase-field fracture and damage hardening energy on `W^{1,2}(Ω)`. -/
noncomputable def damageNonlocalEnergy (Ω : Opens (Euc(d))) (gc ell cw w1 : ℝ) (a : H1(Ω)) : ℝ :=
  ∫ x in ↑Ω, (gc / (4 * cw)) *
    (damageHardening w1 (W1p.value a x) / ell + ell * ‖W1p.gradient a x‖ ^ 2)
theorem damageNonlocalEnergy_def (Ω : Opens (Euc(d))) (gc ell cw w1 : ℝ) (a : H1(Ω)) :
    damageNonlocalEnergy Ω gc ell cw w1 a = ∫ x in ↑Ω, (gc / (4 * cw)) *
  (damageHardening w1 (W1p.value a x) / ell + ell * ‖W1p.gradient a x‖ ^ 2) := by rfl
private lemma integrable_value_and_sq {Ω : Opens (Euc(d))} (hfin : volume (Ω : Set (Euc(d))) < ⊤)
    (a : H1(Ω)) : Integrable (fun x ↦ W1p.value a x) μDom(d, Ω) ∧
      Integrable (fun x ↦ (W1p.value a x) ^ 2) μDom(d, Ω) :=
  have : IsFiniteMeasure μDom(d, Ω) := ⟨by simpa using hfin⟩
  ⟨(Lp.memLp (W1p.value a)).integrable one_le_two, (lp2_mul_int (W1p.value a)
    (W1p.value a)).congr (Eventually.of_forall fun _ ↦ (sq _).symm)⟩
private lemma integrable_norm_gradient_sq {Ω : Opens (Euc(d))} (a : H1(Ω)) :
    Integrable (fun x ↦ ‖W1p.gradient a x‖ ^ 2) μDom(d, Ω) := by
  have hginn : Integrable (fun x ↦ ⟪W1p.gradient a x, W1p.gradient a x⟫_ℝ) μDom(d, Ω) :=
    (Lp.memLp (W1p.gradient a)).integrable_inner (Lp.memLp (W1p.gradient a))
  exact hginn.congr (Eventually.of_forall fun x ↦ real_inner_self_eq_norm_sq (W1p.gradient a x))
/-- Integrability of the nonlocal phase-field damage integrand on finite-measure `Ω`. -/
theorem integrableOn_damageNonlocalEnergy {Ω : Opens (Euc(d))}
    (hfin : volume (Ω : Set (Euc(d))) < ⊤) (gc ell cw w1 : ℝ) (a : H1(Ω)) :
    IntegrableOn (fun x ↦ (gc / (4 * cw)) * (damageHardening w1 (W1p.value a x) / ell +
      ell * ‖W1p.gradient a x‖ ^ 2)) ↑Ω volume := by
  rcases integrable_value_and_sq hfin a with ⟨hval, hsq⟩; simp_rw [damageHardening_def]
  exact ((((hval.const_mul w1).fun_add (hsq.const_mul (1 - w1))).div_const ell).fun_add
    ((integrable_norm_gradient_sq a).const_mul ell)).const_mul _
/-- Hilbert-space norm and `L²`-inner-product decomposition of `damageNonlocalEnergy`. -/
theorem damageNonlocalEnergy_eq_hilbertForm {Ω : Opens (Euc(d))}
    (hfin : volume (Ω : Set (Euc(d))) < ⊤) (gc ell cw w1 : ℝ) (a : H1(Ω)) :
    damageNonlocalEnergy Ω gc ell cw w1 a =
      (gc * w1 / (4 * cw * ell)) * ⟪W1p.value (constW1p hfin 1), W1p.value a⟫_ℝ +
      (gc * (1 - w1) / (4 * cw * ell)) * ‖W1p.value a‖ ^ 2 +
      (gc * ell / (4 * cw)) * ‖W1p.gradient a‖ ^ 2 := by
  rcases integrable_value_and_sq hfin a with ⟨hval, hsq⟩
  let c1 := gc * w1 / (4 * cw * ell); let c2 := gc * (1 - w1) / (4 * cw * ell)
  let c3 := gc * ell / (4 * cw)
  have hrew : (fun x ↦ (gc / (4 * cw)) * (damageHardening w1 (W1p.value a x) / ell +
      ell * ‖W1p.gradient a x‖ ^ 2)) = fun x ↦ (c1 * W1p.value a x + c2 * (W1p.value a x) ^ 2) +
        c3 * ‖W1p.gradient a x‖ ^ 2 := funext fun _ ↦ by
    dsimp only [c1, c2, c3]; rw [damageHardening_def, add_div, mul_add, mul_add]
    rw [div_mul_div_comm, div_mul_div_comm]; ring
  rw [damageNonlocalEnergy_def, hrew, integral_add ((hval.const_mul _).fun_add (hsq.const_mul _))
    ((integrable_norm_gradient_sq a).const_mul _), integral_add (hval.const_mul _)
    (hsq.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul,
    ← inner_constW1p_one hfin a, W1p.integral_value_sq_eq_norm_value_sq,
    W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
end ContinuumEnergy

/-! ### Damage-Independent Plastic Yield and Flow Evolution (line 147, Eqs. (2), (10b)–(10c)) -/
section DamageIndependentPlasticity
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Thermodynamic plastic work pairing `⟪σ, M⟫_ℝ = σ_M = d(a) * σ̄_M`. -/
theorem frobenius_inner_cauchyStress_plasticFlowDir (p : ElastoplasticMaterial)
    (ε εp : Matrix ι ι ℝ) (a : ℝ) :
    ⟪cauchyStress p ε εp a, plasticFlowDir p ε εp⟫_ℝ = misesStress p ε εp a := by
  have hone : ⟪(1 : Matrix ι ι ℝ), plasticFlowDir p ε εp⟫_ℝ = (plasticFlowDir p ε εp).trace := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.trace]; exact Finset.sum_congr rfl
      fun i _ ↦ by rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)]; simp
  rw [cauchyStress_def, ← normalizedDevStress_def, inner_add_left,
    Matrix.frobenius_inner_smul_left, Matrix.frobenius_inner_smul_left, inner_add_left,
    Matrix.frobenius_inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real,
    RCLike.conj_to_real, hone, trace_plasticFlowDir,
    frobenius_inner_normalizedDevStress_plasticFlowDir, misesStress_def]; ring
/-- Equivalence of the degraded and normalized viscoplastic yield inclusions for `0 < d₁`. -/
theorem degraded_plastic_yield_iff_normalized {p : ElastoplasticMaterial}
    (hd1 : 0 < p.residualStiffness) (ε εp : Matrix ι ι ℝ) (q a qDot : ℝ) :
    misesStress p ε εp a - degradation p.residualStiffness a * hardeningStress p q ∈
        subdifferential (LinearMap.mul ℝ ℝ) (irreversiblePotential (fun r ↦
          degradation p.residualStiffness a * plasticRatePotReal p r)) qDot ↔
      normalizedMisesStress p ε εp - hardeningStress p q ∈
        subdifferential (LinearMap.mul ℝ ℝ) (plasticRatePot p) qDot := by
  rw [show plasticRatePot p = irreversiblePotential (plasticRatePotReal p) from
      funext (plasticRatePot_def p), mem_subdifferential_irreversiblePotential_iff,
    mem_subdifferential_irreversiblePotential_iff, misesStress_def]
  refine and_congr_right fun _ ↦ forall_congr' fun x' ↦ imp_congr_right fun _ ↦ ?_
  rw [show degradation p.residualStiffness a * plasticRatePotReal p qDot + (x' - qDot) *
        (degradation p.residualStiffness a * normalizedMisesStress p ε εp -
          degradation p.residualStiffness a * hardeningStress p q) =
      degradation p.residualStiffness a * (plasticRatePotReal p qDot +
        (x' - qDot) * (normalizedMisesStress p ε εp - hardeningStress p q)) by ring]
  exact mul_le_mul_iff_right₀ (degradation_pos hd1 a)
/-- Volume preservation (`tr(ε̇^p) = 0`) for any plastic strain rate obeying `ε̇^p = q̇ • M`. -/
theorem plasticFlow_trace_eq_zero {p : ElastoplasticMaterial} {ε εp εpDot : Matrix ι ι ℝ}
    {qDot : ℝ} (hflow : εpDot = qDot • plasticFlowDir p ε εp) : εpDot.trace = 0 := by
  rw [hflow, Matrix.trace_smul, trace_plasticFlowDir, smul_zero]
/-- Symmetry of `ε̇^p` under `ε̇^p = q̇ • M` when `ε` and `ε^p` are symmetric. -/
theorem plasticFlow_isSymm {p : ElastoplasticMaterial} {ε εp εpDot : Matrix ι ι ℝ} {qDot : ℝ}
    (hε : ε.IsSymm) (hεp : εp.IsSymm) (hflow : εpDot = qDot • plasticFlowDir p ε εp) :
    εpDot.IsSymm := hflow ▸ (isSymm_plasticFlowDir p hε hεp).smul qDot
/-- Recovery of `accumPlasticRate ε̇^p = q̇` from `ε̇^p = q̇ • M` when deviatoric is nonzero. -/
theorem plasticFlow_accumPlasticRate_eq {p : ElastoplasticMaterial} (hμ : 0 < p.shearModulus)
    {ε εp εpDot : Matrix ι ι ℝ} (hdev : Elasticity.deviatoric (ε - εp) ≠ 0) {qDot : ℝ}
    (hq : 0 ≤ qDot) (hflow : εpDot = qDot • plasticFlowDir p ε εp) :
    accumPlasticRate εpDot = qDot := hflow ▸ accumPlasticRate_smul_plasticFlowDir hμ hdev hq
/-- Rate consistency for coupled yield and flow: `0 ≤ q̇`, `tr(ε̇^p) = 0`, and `|ε̇^p|_M = q̇`. -/
theorem accumPlasticRate_eq_of_yield_and_flow {p : ElastoplasticMaterial} (hp : p.IsPhysical)
    {ε εp εpDot : Matrix ι ι ℝ} {q qDot : ℝ} (hq : 0 ≤ q)
    (hyield : normalizedMisesStress p ε εp - hardeningStress p q ∈
      subdifferential (LinearMap.mul ℝ ℝ) (plasticRatePot p) qDot)
    (hflow : εpDot = qDot • plasticFlowDir p ε εp) :
    0 ≤ qDot ∧ εpDot.trace = 0 ∧ accumPlasticRate εpDot = qDot := by
  rw [ElastoplasticMaterial.isPhysical_iff] at hp
  rcases hp with ⟨_, _, hμ, hsy, hep0, _, hr, hm, _⟩
  rw [mem_subdifferential_plasticRatePot_iff hsy hr hm] at hyield
  rcases hyield with ⟨rfl, _⟩ | ⟨hqpos, _⟩
  · exact ⟨le_rfl, plasticFlow_trace_eq_zero hflow, by rw [hflow, zero_smul, accumPlasticRate_zero]⟩
  · have hdev : Elasticity.deviatoric (ε - εp) ≠ 0 := fun h0 ↦ by
      have hm0 : normalizedMisesStress p ε εp = 0 := by
        rw [normalizedMisesStress_def, normalizedDevStress_def, h0]; simp
      have hrp := Real.rpow_nonneg (div_nonneg hq hep0.le) (1 / p.hardeningPower)
      have hhs : 0 < hardeningStress p q := by
        rw [hardeningStress_def]; exact mul_pos hsy (by linarith)
      linarith [plasticRateDeriv_pos hsy hr hqpos]
    exact ⟨hqpos.le, plasticFlow_trace_eq_zero hflow,
      plasticFlow_accumPlasticRate_eq hμ hdev hqpos.le hflow⟩
end DamageIndependentPlasticity

/-! ### Incremental Action and Euler–Lagrange Stationarity (Eqs. (9), (10a), (10d)–(10e)) -/
section ActionAndStationarity
variable {d : ℕ}
/-- Dynamic incremental action over `[t₁, t₂]` subtracting kinetic and external work. -/
noncomputable def incrementalAction (Ω : Opens (Euc(d))) (mat : Euc(d) → ElastoplasticMaterial)
    (t1 t2 : ℝ) (u : ℝ → SobolevH1Vec Ω) (uDot fb : ℝ → Euc(d) → Euc(d))
    (εp : ℝ → Euc(d) → Mat(d)) (q intG intPsi : ℝ → Euc(d) → ℝ) (a : ℝ → H1(Ω))
    (tractionWork : ℝ → (SobolevH1Vec Ω →L[ℝ] ℝ)) : ℝ :=
  ∫ t in t1..t2, (incrementalEnergy Ω mat (u t) (εp t) (q t) (intG t) (a t) (intPsi t) -
    (∫ x in ↑Ω, ((mat x).rho / 2) * ‖uDot t x‖ ^ 2) -
    (∫ x in ↑Ω, ⟪fb t x, dispVecAt (u t) x⟫_ℝ) - tractionWork t (u t))
theorem incrementalAction_def (Ω : Opens (Euc(d))) (mat : Euc(d) → ElastoplasticMaterial)
    (t1 t2 : ℝ) (u : ℝ → SobolevH1Vec Ω) (uDot fb : ℝ → Euc(d) → Euc(d))
    (εp : ℝ → Euc(d) → Mat(d)) (q intG intPsi : ℝ → Euc(d) → ℝ) (a : ℝ → H1(Ω))
    (tractionWork : ℝ → (SobolevH1Vec Ω →L[ℝ] ℝ)) : incrementalAction Ω mat t1 t2 u uDot fb εp q
      intG intPsi a tractionWork = ∫ t in t1..t2, (incrementalEnergy Ω mat (u t) (εp t) (q t)
  (intG t) (a t) (intPsi t) - (∫ x in ↑Ω, ((mat x).rho / 2) * ‖uDot t x‖ ^ 2) -
  (∫ x in ↑Ω, ⟪fb t x, dispVecAt (u t) x⟫_ℝ) - tractionWork t (u t)) := by rfl
/-- Spatial weak dynamic momentum residual functional tested against `δu : SobolevH1Vec Ω`. -/
noncomputable def weakMomentumResidual (Ω : Opens (Euc(d))) (mat : Euc(d) → ElastoplasticMaterial)
    (uDDot fb : Euc(d) → Euc(d)) (u : SobolevH1Vec Ω) (εp : Euc(d) → Mat(d)) (a : H1(Ω))
    (traction : SobolevH1Vec Ω →L[ℝ] ℝ) (δu : SobolevH1Vec Ω) : ℝ :=
  (∫ x in ↑Ω, ((mat x).rho * ⟪uDDot x, dispVecAt δu x⟫_ℝ + ⟪cauchyStress (mat x)
    (strainMatrixAt u x) (εp x) (W1p.value a x), gradMatrixAt δu x⟫_ℝ)) -
    (∫ x in ↑Ω, ⟪fb x, dispVecAt δu x⟫_ℝ) - traction δu
theorem weakMomentumResidual_def (Ω : Opens (Euc(d))) (mat : Euc(d) → ElastoplasticMaterial)
    (uDDot fb : Euc(d) → Euc(d)) (u : SobolevH1Vec Ω) (εp : Euc(d) → Mat(d)) (a : H1(Ω))
    (traction : SobolevH1Vec Ω →L[ℝ] ℝ) (δu : SobolevH1Vec Ω) :
    weakMomentumResidual Ω mat uDDot fb u εp a traction δu = (∫ x in ↑Ω, ((mat x).rho *
  ⟪uDDot x, dispVecAt δu x⟫_ℝ + ⟪cauchyStress (mat x) (strainMatrixAt u x) (εp x)
    (W1p.value a x), gradMatrixAt δu x⟫_ℝ)) -
  (∫ x in ↑Ω, ⟪fb x, dispVecAt δu x⟫_ℝ) - traction δu := by rfl
/-- When `ε^p` is symmetric a.e., `weakMomentumResidual` replaces `∇δu` by `ε(δu)`. -/
theorem weakMomentumResidual_congr_strain {Ω : Opens (Euc(d))}
    (mat : Euc(d) → ElastoplasticMaterial) (uDDot fb : Euc(d) → Euc(d)) (u : SobolevH1Vec Ω)
    {εp : Euc(d) → Mat(d)} (hεp : ∀ᵐ x ∂μDom(d, Ω), (εp x).IsSymm) (a : H1(Ω))
    (traction : SobolevH1Vec Ω →L[ℝ] ℝ) (δu : SobolevH1Vec Ω) :
    weakMomentumResidual Ω mat uDDot fb u εp a traction δu = (∫ x in ↑Ω, ((mat x).rho *
      ⟪uDDot x, dispVecAt δu x⟫_ℝ + ⟪cauchyStress (mat x) (strainMatrixAt u x) (εp x)
        (W1p.value a x), strainMatrixAt δu x⟫_ℝ)) -
      (∫ x in ↑Ω, ⟪fb x, dispVecAt δu x⟫_ℝ) - traction δu := by
  rw [weakMomentumResidual_def]; congr 2
  exact integral_congr_ae ((frobenius_inner_symm_gradMatrixAt_ae (hεp.mono fun x hx ↦
    isSymm_cauchyStress (mat x) (isSymm_strainMatrixAt u x) hx (W1p.value a x)) δu).mono
    fun _ hx ↦ by dsimp only; rw [hx])
/-- Euler–Lagrange integration-by-parts derivative of kinetic action for `C²` paths. -/
theorem hasDerivAt_kineticAction (rho t1 t2 : ℝ) {u δu : ℝ → Euc(d)}
    (hu : ContDiff ℝ 2 u) (hδu : ContDiff ℝ 2 δu) (ht1 : δu t1 = 0) (ht2 : δu t2 = 0) :
    HasDerivAt (fun s : ℝ ↦ ∫ t in t1..t2, -(rho / 2) * ‖deriv (fun τ ↦ u τ + s • δu τ) t‖ ^ 2)
      (∫ t in t1..t2, rho * ⟪deriv (deriv u) t, δu t⟫_ℝ) 0 := by
  have hdu := ((contDiff_succ_iff_deriv (n := 1)).mp hu).2.2
  have hdδu := ((contDiff_succ_iff_deriv (n := 1)).mp hδu).2.2
  have hi1 := (Continuous.inner (𝕜 := ℝ) (hdu.continuous_deriv le_rfl)
    hδu.continuous).intervalIntegrable (μ := volume) t1 t2
  have hi2 := (Continuous.inner (𝕜 := ℝ) hdu.continuous
    hdδu.continuous).intervalIntegrable (μ := volume) t1 t2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ ⟪deriv u t, δu t⟫_ℝ)
    (f' := fun t ↦ ⟪deriv u t, deriv δu t⟫_ℝ + ⟪deriv (deriv u) t, δu t⟫_ℝ)
    (fun t _ ↦ (hdu.differentiable one_ne_zero).differentiableAt.hasDerivAt.inner ℝ
      (hδu.differentiable two_ne_zero).differentiableAt.hasDerivAt) (hi2.add hi1)
  rw [ht1, ht2, inner_zero_right, inner_zero_right, sub_self,
    intervalIntegral.integral_add hi2 hi1] at hftc
  have hibp : ∫ t in t1..t2, -rho * ⟪deriv u t, deriv δu t⟫_ℝ =
      ∫ t in t1..t2, rho * ⟪deriv (deriv u) t, δu t⟫_ℝ := by
    rw [intervalIntegral.integral_const_mul, eq_neg_of_add_eq_zero_left hftc,
      intervalIntegral.integral_const_mul]; ring
  have hc (f : ℝ → Euc(d)) (hf : Continuous f) :
      IntervalIntegrable (fun t ↦ -(rho / 2) * ‖f t‖ ^ 2) volume t1 t2 :=
    (Continuous.const_mul ((continuous_norm.comp hf).pow 2) _).intervalIntegrable
      (μ := volume) t1 t2
  have hc0 := hc _ hdu.continuous; have hc2 := hc _ hdδu.continuous
  have hpoly : (fun s : ℝ ↦ ∫ t in t1..t2, -(rho / 2) * ‖deriv (fun τ ↦ u τ + s • δu τ) t‖ ^ 2) =
      fun s : ℝ ↦ (∫ t in t1..t2, -(rho / 2) * ‖deriv u t‖ ^ 2) +
        s * (∫ t in t1..t2, -rho * ⟪deriv u t, deriv δu t⟫_ℝ) +
        s ^ 2 * (∫ t in t1..t2, -(rho / 2) * ‖deriv δu t‖ ^ 2) := funext fun s ↦ by
    have hpt : (fun t ↦ -(rho / 2) * ‖deriv (fun τ ↦ u τ + s • δu τ) t‖ ^ 2) = fun t ↦
        (-(rho / 2) * ‖deriv u t‖ ^ 2 + s * (-rho * ⟪deriv u t, deriv δu t⟫_ℝ)) +
          s ^ 2 * (-(rho / 2) * ‖deriv δu t‖ ^ 2) := funext fun t ↦ by
      have hadd : deriv (fun τ ↦ u τ + s • δu τ) t = deriv u t + s • deriv δu t :=
        ((hu.differentiable two_ne_zero).differentiableAt.hasDerivAt.add
          ((hδu.differentiable two_ne_zero).differentiableAt.hasDerivAt.const_smul s)).deriv
      rw [hadd, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs]; ring
    rw [hpt, intervalIntegral.integral_add (hc0.add ((hi2.const_mul (-rho)).const_mul s))
      (hc2.const_mul (s ^ 2)), intervalIntegral.integral_add hc0
      ((hi2.const_mul (-rho)).const_mul s), intervalIntegral.integral_const_mul s,
      intervalIntegral.integral_const_mul (s ^ 2)]
  rw [hpoly, hibp]
  exact (((hasDerivAt_const (0 : ℝ) _).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const _)).fun_add
    (((hasDerivAt_pow 2 (0 : ℝ)).mul_const _))).congr_deriv (by ring)
/-- Localization of continuous time-integrated weak momentum stationarity on `[t₁, t₂]`. -/
theorem weakMomentumResidual_eq_zero_of_action_stationary {Ω : Opens (Euc(d))}
    (U : Submodule ℝ (SobolevH1Vec Ω)) (mat : Euc(d) → ElastoplasticMaterial) {t1 t2 : ℝ}
    (ht : t1 < t2) (uDDot fb : ℝ → Euc(d) → Euc(d)) (u : ℝ → SobolevH1Vec Ω)
    (εp : ℝ → Euc(d) → Mat(d)) (a : ℝ → H1(Ω)) (traction : ℝ → (SobolevH1Vec Ω →L[ℝ] ℝ))
    (hcont : ∀ δu ∈ U, ContinuousOn (fun t ↦ weakMomentumResidual Ω mat (uDDot t) (fb t) (u t)
      (εp t) (a t) (traction t) δu) (Icc t1 t2))
    (hstat : ∀ δu ∈ U, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo t1 t2 → ∫ t in t1..t2, φ t * weakMomentumResidual Ω mat (uDDot t) (fb t)
        (u t) (εp t) (a t) (traction t) δu = 0) : ∀ t ∈ Icc t1 t2, ∀ δu ∈ U,
      weakMomentumResidual Ω mat (uDDot t) (fb t) (u t) (εp t) (a t) (traction t) δu = 0 := by
  intro t₀ ht₀ δu hδu
  set R := fun t ↦ weakMomentumResidual Ω mat (uDDot t) (fb t) (u t) (εp t) (a t) (traction t) δu
  have hIoo := (hcont δu hδu).mono Ioo_subset_Icc_self
  have hae : ∀ᵐ t : ℝ, t ∈ Ioo t1 t2 → R t = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hIoo.locallyIntegrableOn measurableSet_Ioo) fun φ hφ hsupp hsub ↦ ?_
    rw [show (∫ t, φ t • R t) = ∫ t in t1..t2, φ t * R t by
      rw [intervalIntegral.integral_of_le ht.le, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      by_cases htIoc : t ∈ Ioc t1 t2
      · simp [htIoc]
      · simp [htIoc, image_eq_zero_of_notMem_tsupport
          fun m ↦ htIoc (Ioo_subset_Ioc_self (hsub m))]]
    exact hstat δu hδu φ hφ hsupp hsub
  have hzero : ∀ t ∈ Ioo t1 t2, R t = 0 := fun t ht_in ↦ by
    by_contra hne
    rcases Metric.continuousWithinAt_iff.mp (hIoo t ht_in) (|R t| / 2)
      (div_pos (abs_pos.mpr hne) zero_lt_two) with ⟨δ, hδ, hball⟩
    refine ((Metric.isOpen_ball.inter isOpen_Ioo).measure_pos volume
      ⟨t, Metric.mem_ball_self hδ, ht_in⟩).ne' (measure_mono_null (fun s hs ↦ ?_) (ae_iff.mp hae))
    intro hall; have hd := hball hs.2 hs.1; change |R s - R t| < |R t| / 2 at hd
    rw [hall hs.2, zero_sub, abs_neg] at hd; linarith [abs_pos.mpr hne]
  rcases mem_closure_iff_seq_limit.mp (show t₀ ∈ closure (Ioo t1 t2) by rwa [closure_Ioo ht.ne])
    with ⟨seq, hseq_mem, hseq_lim⟩
  exact tendsto_nhds_unique ((hcont δu hδu t₀ ht₀).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_lim
      (Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hseq_mem n))))
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (hzero _ (hseq_mem n)).symm))
/-- Continuous linear Fréchet derivative of `damageNonlocalEnergy` at `a : W^{1,2}(Ω)`. -/
noncomputable def damageNonlocalEnergyFDeriv (Ω : Opens (Euc(d)))
    (hfin : volume (Ω : Set (Euc(d))) < ⊤) (gc ell cw w1 : ℝ) (a : H1(Ω)) : H1(Ω) →L[ℝ] ℝ :=
  (gc * w1 / (4 * cw * ell)) • (innerSL ℝ (W1p.value (constW1p hfin 1))).comp W1p.valueL +
    (gc * (1 - w1) / (4 * cw * ell)) • ((2 : ℕ) • (innerSL ℝ (W1p.valueL a)).comp W1p.valueL) +
    (gc * ell / (4 * cw)) • ((2 : ℕ) • (innerSL ℝ (W1p.gradientL a)).comp W1p.gradientL)
theorem damageNonlocalEnergyFDeriv_def (Ω : Opens (Euc(d))) (hfin : volume (Ω : Set (Euc(d))) < ⊤)
    (gc ell cw w1 : ℝ) (a : H1(Ω)) : damageNonlocalEnergyFDeriv Ω hfin gc ell cw w1 a =
  (gc * w1 / (4 * cw * ell)) • (innerSL ℝ (W1p.value (constW1p hfin 1))).comp W1p.valueL +
  (gc * (1 - w1) / (4 * cw * ell)) • ((2 : ℕ) • (innerSL ℝ (W1p.valueL a)).comp W1p.valueL) +
  (gc * ell / (4 * cw)) • ((2 : ℕ) • (innerSL ℝ (W1p.gradientL a)).comp W1p.gradientL) := by rfl
/-- Integral representation of `damageNonlocalEnergyFDeriv` applied to `δa`. -/
theorem damageNonlocalEnergyFDeriv_apply {Ω : Opens (Euc(d))}
    (hfin : volume (Ω : Set (Euc(d))) < ⊤) {gc ell cw : ℝ} (hcw : cw ≠ 0) (hell : ell ≠ 0)
    (w1 : ℝ) (a δa : H1(Ω)) : damageNonlocalEnergyFDeriv Ω hfin gc ell cw w1 a δa = ∫ x in ↑Ω,
      ((gc * ell / (2 * cw)) * ⟪W1p.gradient a x, W1p.gradient δa x⟫_ℝ +
        (gc / (4 * cw * ell)) * damageHardeningDeriv w1 (W1p.value a x) * W1p.value δa x) := by
  have : IsFiniteMeasure μDom(d, Ω) := ⟨by simpa using hfin⟩
  have hδval := (Lp.memLp (W1p.value δa)).integrable one_le_two
  have hmul := lp2_mul_int (W1p.value a) (W1p.value δa)
  have hginn : Integrable (fun x ↦ ⟪W1p.gradient a x, W1p.gradient δa x⟫_ℝ) μDom(d, Ω) :=
    (Lp.memLp (W1p.gradient a)).integrable_inner (Lp.memLp (W1p.gradient δa))
  let c1 := gc * w1 / (4 * cw * ell); let c2 := 2 * (gc * (1 - w1) / (4 * cw * ell))
  let c3 := 2 * (gc * ell / (4 * cw))
  have hsplit : (fun x ↦ (gc * ell / (2 * cw)) * ⟪W1p.gradient a x, W1p.gradient δa x⟫_ℝ +
      (gc / (4 * cw * ell)) * damageHardeningDeriv w1 (W1p.value a x) * W1p.value δa x) =
    fun x ↦ (c1 * W1p.value δa x + c2 * (W1p.value a x * W1p.value δa x)) +
      c3 * ⟪W1p.gradient a x, W1p.gradient δa x⟫_ℝ := funext fun _ ↦ by
    dsimp only [c1, c2, c3]; rw [damageHardeningDeriv_def]; field_simp [hcw, hell]; ring
  rw [hsplit, integral_add ((hδval.const_mul _).fun_add (hmul.const_mul _)) (hginn.const_mul _),
    integral_add (hδval.const_mul _) (hmul.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, damageNonlocalEnergyFDeriv_def]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    W1p.valueL_apply, W1p.gradientL_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    inner_constW1p_one hfin δa, W1p.inner_value_eq_setIntegral,
    L2.inner_def (W1p.gradient a) (W1p.gradient δa)]; ring
/-- Fréchet differentiability of `damageNonlocalEnergy` on `W^{1,2}(Ω)` for finite-measure `Ω`. -/
theorem hasFDerivAt_damageNonlocalEnergy {Ω : Opens (Euc(d))}
    (hfin : volume (Ω : Set (Euc(d))) < ⊤) (gc ell cw w1 : ℝ) (a : H1(Ω)) :
    HasFDerivAt (damageNonlocalEnergy Ω gc ell cw w1)
      (damageNonlocalEnergyFDeriv Ω hfin gc ell cw w1 a) a := by
  rw [show damageNonlocalEnergy Ω gc ell cw w1 = fun b ↦
      (gc * w1 / (4 * cw * ell)) * ⟪W1p.value (constW1p hfin 1), W1p.valueL b⟫_ℝ +
        (gc * (1 - w1) / (4 * cw * ell)) * ‖W1p.valueL b‖ ^ 2 + (gc * ell / (4 * cw)) *
          ‖W1p.gradientL b‖ ^ 2 by funext b; simp [damageNonlocalEnergy_eq_hilbertForm hfin],
    damageNonlocalEnergyFDeriv_def]
  exact (((((innerSL ℝ (W1p.value (constW1p hfin 1))).comp W1p.valueL).hasFDerivAt
    (x := a)).const_smul (gc * w1 / (4 * cw * ell))).add
    (((W1p.valueL.hasFDerivAt (x := a)).norm_sq).const_smul (gc * (1 - w1) / (4 * cw * ell)))).add
    (((W1p.gradientL.hasFDerivAt (x := a)).norm_sq).const_smul (gc * ell / (4 * cw)))
end ActionAndStationarity

/-! ### Augmented Lagrangian and Continuous ADMM Equivalence (Eqs. (16), (17a)–(17c), (18)) -/
section AugmentedLagrangianADMM
variable {d : ℕ}
/-- Pointwise local damage driving force combining elastic, plastic, and fracture derivatives. -/
noncomputable def localDamageDrivingForce (p : ElastoplasticMaterial) (ε εp : Mat(d))
    (q intG αVal : ℝ) : ℝ := elasticEnergyDerivDamage p ε εp αVal +
  degradationDeriv p.residualStiffness αVal * (plasticPotential p q + intG) +
  (p.toughness / (4 * p.cw * p.lengthScale)) * damageHardeningDeriv p.damageLinearWeight αVal
theorem localDamageDrivingForce_def (p : ElastoplasticMaterial) (ε εp : Mat(d))
    (q intG αVal : ℝ) : localDamageDrivingForce p ε εp q intG αVal =
  elasticEnergyDerivDamage p ε εp αVal + degradationDeriv p.residualStiffness αVal *
    (plasticPotential p q + intG) + (p.toughness / (4 * p.cw * p.lengthScale)) *
    damageHardeningDeriv p.damageLinearWeight αVal := by rfl
/-- Augmented Lagrangian `L²` penalty and multiplier coupling `(r / 2) ‖a - α‖² + ⟪λ, a - α⟫`. -/
noncomputable def admmCouplingEnergy (Ω : Opens (Euc(d))) (r : ℝ) (a : H1(Ω))
    (α lam : L2Dom(d, Ω)) : ℝ := (r / 2) * ‖W1p.value a - α‖ ^ 2 + ⟪lam, W1p.value a - α⟫_ℝ
theorem admmCouplingEnergy_def (Ω : Opens (Euc(d))) (r : ℝ) (a : H1(Ω)) (α lam : L2Dom(d, Ω)) :
    admmCouplingEnergy Ω r a α lam =
  (r / 2) * ‖W1p.value a - α‖ ^ 2 + ⟪lam, W1p.value a - α⟫_ℝ := by rfl
@[simp, grind =] theorem admmCouplingEnergy_self (Ω : Opens (Euc(d))) (r : ℝ) (a : H1(Ω))
    (lam : L2Dom(d, Ω)) : admmCouplingEnergy Ω r a (W1p.value a) lam = 0 := by
  simp [admmCouplingEnergy_def]
/-- Spatial integral representation of `admmCouplingEnergy` over `Ω`. -/
theorem admmCouplingEnergy_eq_setIntegral (Ω : Opens (Euc(d))) (r : ℝ) (a : H1(Ω))
    (α lam : L2Dom(d, Ω)) : admmCouplingEnergy Ω r a α lam =
  ∫ x in ↑Ω, ((r / 2) * (W1p.value a x - α x) ^ 2 + lam x * (W1p.value a x - α x)) := by
  have hsq_int : Integrable (fun x ↦ (W1p.value a x - α x) ^ 2) μDom(d, Ω) :=
    (lp2_sub_mul_int (W1p.value a) α (W1p.value a - α)).congr
      ((Lp.coeFn_sub (W1p.value a) α).mono fun _ hx ↦ by dsimp only; rw [hx, Pi.sub_apply, sq])
  have hmul_int : Integrable (fun x ↦ lam x * (W1p.value a x - α x)) μDom(d, Ω) :=
    (lp2_sub_mul_int (W1p.value a) α lam).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hsq_eq : ‖W1p.value a - α‖ ^ 2 = ∫ x in ↑Ω, (W1p.value a x - α x) ^ 2 :=
    (Lp.integral_norm_sq_eq_norm_sq _).symm.trans (integral_congr_ae ((Lp.coeFn_sub (W1p.value a)
      α).mono fun _ hx ↦ by dsimp only; rw [hx, Pi.sub_apply, Real.norm_eq_abs, sq_abs]))
  have hinn_eq : ⟪lam, W1p.value a - α⟫_ℝ = ∫ x in ↑Ω, lam x * (W1p.value a x - α x) :=
    (real_inner_comm _ _).trans ((lp2_sub_inner_eq _ _ _).trans
      (integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)))
  rw [admmCouplingEnergy_def, hsq_eq, hinn_eq, integral_add (hsq_int.const_mul _) hmul_int,
    integral_const_mul]
/-- Operator-split augmented incremental energy evaluating local terms at `α` and `∇a`. -/
noncomputable def augmentedIncrementalEnergy (Ω : Opens (Euc(d)))
    (mat : Euc(d) → ElastoplasticMaterial) (r : ℝ) (u : SobolevH1Vec Ω) (εp : Euc(d) → Mat(d))
    (q intG intPsi : Euc(d) → ℝ) (a : H1(Ω)) (α lam : L2Dom(d, Ω)) : ℝ :=
  (∫ x in ↑Ω, incrementalEnergyDensity (mat x) (strainMatrixAt u x) (εp x) (q x) (intG x) (α x)
    (W1p.gradient a x) (intPsi x)) + admmCouplingEnergy Ω r a α lam
theorem augmentedIncrementalEnergy_def (Ω : Opens (Euc(d))) (mat : Euc(d) → ElastoplasticMaterial)
    (r : ℝ) (u : SobolevH1Vec Ω) (εp : Euc(d) → Mat(d)) (q intG intPsi : Euc(d) → ℝ) (a : H1(Ω))
    (α lam : L2Dom(d, Ω)) : augmentedIncrementalEnergy Ω mat r u εp q intG intPsi a α lam =
  (∫ x in ↑Ω, incrementalEnergyDensity (mat x) (strainMatrixAt u x) (εp x) (q x) (intG x) (α x)
    (W1p.gradient a x) (intPsi x)) + admmCouplingEnergy Ω r a α lam := by rfl
/-- Global `a`-dependent nonlocal gradient and ADMM coupling functional. -/
noncomputable def augmentedDamageGlobalEnergy (Ω : Opens (Euc(d))) (gc ell cw r : ℝ) (a : H1(Ω))
    (α lam : L2Dom(d, Ω)) : ℝ :=
  (∫ x in ↑Ω, (gc * ell / (4 * cw)) * ‖W1p.gradient a x‖ ^ 2) + admmCouplingEnergy Ω r a α lam
theorem augmentedDamageGlobalEnergy_def (Ω : Opens (Euc(d))) (gc ell cw r : ℝ) (a : H1(Ω))
    (α lam : L2Dom(d, Ω)) : augmentedDamageGlobalEnergy Ω gc ell cw r a α lam =
  (∫ x in ↑Ω, (gc * ell / (4 * cw)) * ‖W1p.gradient a x‖ ^ 2) +
    admmCouplingEnergy Ω r a α lam := by rfl
/-- Continuous linear Fréchet derivative of `augmentedDamageGlobalEnergy` with respect to `a`. -/
noncomputable def augmentedDamageGlobalEnergyFDerivA (Ω : Opens (Euc(d))) (gc ell cw r : ℝ)
    (a : H1(Ω)) (α lam : L2Dom(d, Ω)) : H1(Ω) →L[ℝ] ℝ :=
  (gc * ell / (4 * cw)) • ((2 : ℕ) • (innerSL ℝ (W1p.gradientL a)).comp W1p.gradientL) +
  ((r / 2) • ((2 : ℕ) • (innerSL ℝ (W1p.valueL a - α)).comp W1p.valueL) +
    (innerSL ℝ lam).comp W1p.valueL)
theorem augmentedDamageGlobalEnergyFDerivA_def (Ω : Opens (Euc(d))) (gc ell cw r : ℝ) (a : H1(Ω))
    (α lam : L2Dom(d, Ω)) : augmentedDamageGlobalEnergyFDerivA Ω gc ell cw r a α lam =
  (gc * ell / (4 * cw)) • ((2 : ℕ) • (innerSL ℝ (W1p.gradientL a)).comp W1p.gradientL) +
  ((r / 2) • ((2 : ℕ) • (innerSL ℝ (W1p.valueL a - α)).comp W1p.valueL) +
    (innerSL ℝ lam).comp W1p.valueL) := by rfl
/-- Spatial integral representation of `augmentedDamageGlobalEnergyFDerivA` applied to `δa`. -/
theorem augmentedDamageGlobalEnergyFDerivA_apply (Ω : Opens (Euc(d))) {gc ell cw : ℝ}
    (hcw : cw ≠ 0) (r : ℝ) (a : H1(Ω)) (α lam : L2Dom(d, Ω)) (δa : H1(Ω)) :
    augmentedDamageGlobalEnergyFDerivA Ω gc ell cw r a α lam δa = ∫ x in ↑Ω,
      ((gc * ell / (2 * cw)) * ⟪W1p.gradient a x, W1p.gradient δa x⟫_ℝ +
        r * (W1p.value a x - α x) * W1p.value δa x + lam x * W1p.value δa x) := by
  have hginn : Integrable (fun x ↦ ⟪W1p.gradient a x, W1p.gradient δa x⟫_ℝ) μDom(d, Ω) :=
    (Lp.memLp (W1p.gradient a)).integrable_inner (Lp.memLp (W1p.gradient δa))
  have hdiff_int := lp2_sub_mul_int (W1p.value a) α (W1p.value δa)
  have hlam_int := lp2_mul_int lam (W1p.value δa)
  let c := 2 * (gc * ell / (4 * cw))
  have hsplit : (fun x ↦ (gc * ell / (2 * cw)) * ⟪W1p.gradient a x, W1p.gradient δa x⟫_ℝ +
      r * (W1p.value a x - α x) * W1p.value δa x + lam x * W1p.value δa x) =
    fun x ↦ (c * ⟪W1p.gradient a x, W1p.gradient δa x⟫_ℝ +
      r * ((W1p.value a x - α x) * W1p.value δa x)) + lam x * W1p.value δa x := funext fun _ ↦ by
    dsimp only [c]; field_simp [hcw]; ring
  rw [hsplit, integral_add ((hginn.const_mul _).fun_add (hdiff_int.const_mul r)) hlam_int,
    integral_add (hginn.const_mul _) (hdiff_int.const_mul r), integral_const_mul,
    integral_const_mul, augmentedDamageGlobalEnergyFDerivA_def]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    W1p.gradientL_apply, W1p.valueL_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    L2.inner_def (W1p.gradient a) (W1p.gradient δa),
    lp2_sub_inner_eq (W1p.value a) α (W1p.value δa), lp2_inner_eq lam (W1p.value δa)]; ring
/-- Fréchet derivative of `augmentedDamageGlobalEnergy` wrt `a : W^{1,2}(Ω)`. -/
theorem hasFDerivAt_augmentedDamageGlobalEnergy_a (Ω : Opens (Euc(d))) (gc ell cw r : ℝ)
    (a : H1(Ω)) (α lam : L2Dom(d, Ω)) :
    HasFDerivAt (fun a' ↦ augmentedDamageGlobalEnergy Ω gc ell cw r a' α lam)
      (augmentedDamageGlobalEnergyFDerivA Ω gc ell cw r a α lam) a := by
  rw [show (fun a' ↦ augmentedDamageGlobalEnergy Ω gc ell cw r a' α lam) = fun a' : H1(Ω) ↦
      (gc * ell / (4 * cw)) * ‖W1p.gradientL a'‖ ^ 2 +
        ((r / 2) * ‖W1p.valueL a' - α‖ ^ 2 + (⟪lam, W1p.valueL a'⟫_ℝ - ⟪lam, α⟫_ℝ)) by
    funext a'; rw [augmentedDamageGlobalEnergy_def, admmCouplingEnergy_def, integral_const_mul,
      W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, W1p.gradientL_apply, W1p.valueL_apply,
      inner_sub_right], augmentedDamageGlobalEnergyFDerivA_def]
  exact (((W1p.gradientL.hasFDerivAt (x := a)).norm_sq).const_smul (gc * ell / (4 * cw))).add
    (((((W1p.valueL.hasFDerivAt (x := a)).sub_const α).norm_sq).const_smul (r / 2)).add
      ((((innerSL ℝ lam).comp W1p.valueL).hasFDerivAt (x := a)).sub_const ⟪lam, α⟫_ℝ))
/-- Fréchet derivative of `augmentedDamageGlobalEnergy` wrt `λ : L²(Ω)` and its weak form. -/
theorem hasFDerivAt_augmentedDamageGlobalEnergy_lam (Ω : Opens (Euc(d))) (gc ell cw r : ℝ)
    (a : H1(Ω)) (α lam : L2Dom(d, Ω)) :
    HasFDerivAt (fun lam' ↦ augmentedDamageGlobalEnergy Ω gc ell cw r a α lam')
      (innerSL ℝ (W1p.value a - α)) lam ∧
    ∀ δlam : L2Dom(d, Ω), innerSL ℝ (W1p.value a - α) δlam =
      ∫ x in ↑Ω, (W1p.value a x - α x) * δlam x := by
  refine ⟨?_, fun δlam ↦ by rw [innerSL_apply_apply, lp2_sub_inner_eq]⟩
  rw [show (fun lam' ↦ augmentedDamageGlobalEnergy Ω gc ell cw r a α lam') = fun lam' ↦
      ((∫ x in ↑Ω, (gc * ell / (4 * cw)) * ‖W1p.gradient a x‖ ^ 2) +
        (r / 2) * ‖W1p.value a - α‖ ^ 2) + innerSL ℝ (W1p.value a - α) lam' by
    funext lam'; rw [augmentedDamageGlobalEnergy_def, admmCouplingEnergy_def, innerSL_apply_apply,
      real_inner_comm, add_assoc]]
  exact ((innerSL ℝ (W1p.value a - α)).hasFDerivAt (x := lam)).const_add _
/-- Riesz `L²` characterization of the ADMM Lagrange-multiplier constraint equation. -/
theorem admm_multiplier_constraint_iff_eq (Ω : Opens (Euc(d))) (a : H1(Ω)) (α : L2Dom(d, Ω)) :
    (∀ δlam : L2Dom(d, Ω), ∫ x in ↑Ω, (W1p.value a x - α x) * δlam x = 0) ↔ W1p.value a = α := by
  have hriesz := (hasFDerivAt_augmentedDamageGlobalEnergy_lam Ω 0 0 0 0 a α 0).2
  refine ⟨fun h ↦ ?_, fun h δlam ↦ by rw [← hriesz δlam, h, sub_self, map_zero, zero_apply]⟩
  have hself : innerSL ℝ (W1p.value a - α) (W1p.value a - α) = 0 := by rw [hriesz]; exact h _
  rw [innerSL_apply_apply, inner_self_eq_zero] at hself; exact sub_eq_zero.mp hself
/-- Continuous ADMM operator-splitting equivalence: solving the local inclusion, global weak `H¹`
equation, and `L²` multiplier constraint implies `a = α` in `L²(Ω)`, collapse of the augmented
energy, rate nonnegativity, the unsplit damage VI, and complementarity. -/
theorem admm_split_equivalence {Ω : Opens (Euc(d))} (A : Submodule ℝ H1(Ω))
    (mat : Euc(d) → ElastoplasticMaterial) (r : ℝ) (u : SobolevH1Vec Ω) (εp : Euc(d) → Mat(d))
    (q intG intPsi αDot : Euc(d) → ℝ) (a : H1(Ω)) (α lam : L2Dom(d, Ω))
    (hκ_meas : AEStronglyMeasurable
      (fun x ↦ (mat x).toughness * (mat x).lengthScale / (2 * (mat x).cw)) μDom(d, Ω))
    (hκ_bdd : ∃ M : ℝ, ∀ᵐ x ∂μDom(d, Ω),
      ‖(mat x).toughness * (mat x).lengthScale / (2 * (mat x).cw)‖ ≤ M)
    (hfloc : MemLp (fun x ↦ localDamageDrivingForce (mat x) (strainMatrixAt u x) (εp x)
        (q x) (intG x) (W1p.value a x)) 2 μDom(d, Ω))
    (hlocal : ∀ᵐ x ∂μDom(d, Ω), lam x + r * (W1p.value a x - α x) -
      localDamageDrivingForce (mat x) (strainMatrixAt u x) (εp x) (q x) (intG x) (α x) ∈
        subdifferential (LinearMap.mul ℝ ℝ) rateIndepDamageRatePot (αDot x))
    (hglobal : ∀ δa ∈ A, ∫ x in ↑Ω,
      (((mat x).toughness * (mat x).lengthScale / (2 * (mat x).cw)) *
          ⟪W1p.gradient a x, W1p.gradient δa x⟫_ℝ +
        r * (W1p.value a x - α x) * W1p.value δa x + lam x * W1p.value δa x) = 0)
    (hmult : ∀ δlam : L2Dom(d, Ω), ∫ x in ↑Ω, (W1p.value a x - α x) * δlam x = 0) :
    W1p.value a = α ∧ (W1p.value a : Euc(d) → ℝ) =ᵐ[μDom(d, Ω)] α ∧
    admmCouplingEnergy Ω r a α lam = 0 ∧
    augmentedIncrementalEnergy Ω mat r u εp q intG intPsi a α lam =
      incrementalEnergy Ω mat u εp q intG a intPsi ∧ (∀ᵐ x ∂μDom(d, Ω), 0 ≤ αDot x) ∧
    (∀ δa ∈ A, (∀ᵐ x ∂μDom(d, Ω), 0 ≤ W1p.value δa x) → 0 ≤ ∫ x in ↑Ω,
      (localDamageDrivingForce (mat x) (strainMatrixAt u x) (εp x) (q x) (intG x)
          (W1p.value a x) * W1p.value δa x + ((mat x).toughness * (mat x).lengthScale /
            (2 * (mat x).cw)) * ⟪W1p.gradient a x, W1p.gradient δa x⟫_ℝ)) ∧
    (∀ aDot ∈ A, (W1p.value aDot : Euc(d) → ℝ) =ᵐ[μDom(d, Ω)] αDot → 0 = ∫ x in ↑Ω,
      (localDamageDrivingForce (mat x) (strainMatrixAt u x) (εp x) (q x) (intG x)
          (W1p.value a x) * W1p.value aDot x + ((mat x).toughness * (mat x).lengthScale /
            (2 * (mat x).cw)) * ⟪W1p.gradient a x, W1p.gradient aDot x⟫_ℝ)) := by
  have heq : W1p.value a = α := (admm_multiplier_constraint_iff_eq Ω a α).mp hmult; subst heq
  let F (x : Euc(d)) :=
    localDamageDrivingForce (mat x) (strainMatrixAt u x) (εp x) (q x) (intG x) (W1p.value a x)
  have hcoupl := admmCouplingEnergy_self Ω r a lam
  have hkkt : ∀ᵐ x ∂μDom(d, Ω), 0 ≤ αDot x ∧ lam x ≤ F x ∧ αDot x * (lam x - F x) = 0 :=
    hlocal.mono fun x hx ↦ by
      rw [sub_self, mul_zero, add_zero, mem_subdifferential_rateIndepDamageRatePot_iff] at hx
      exact ⟨hx.1, sub_nonpos.mp hx.2.1, hx.2.2⟩
  rcases hκ_bdd with ⟨M, hM⟩
  have hgi (δa : H1(Ω)) :=
    ((Lp.memLp (W1p.gradient a)).integrable_inner (Lp.memLp (W1p.gradient δa))).bdd_mul hκ_meas hM
  have hli (δa : H1(Ω)) := lp2_mul_int lam (W1p.value δa)
  have hfi (δa : H1(Ω)) : Integrable (fun x ↦ F x * W1p.value δa x) μDom(d, Ω) :=
    hfloc.integrable_mul (Lp.memLp (W1p.value δa))
  have hlam_eq : ∀ δa ∈ A, ∫ x in ↑Ω, lam x * W1p.value δa x = -(∫ x in ↑Ω,
      ((mat x).toughness * (mat x).lengthScale / (2 * (mat x).cw)) *
        ⟪W1p.gradient a x, W1p.gradient δa x⟫_ℝ) := fun δa hδa ↦ by
    have hg := hglobal δa hδa; simp only [sub_self, mul_zero, zero_mul, add_zero] at hg
    rw [integral_add (hgi δa) (hli δa)] at hg; exact eq_neg_of_add_eq_zero_right hg
  refine ⟨rfl, EventuallyEq.rfl, hcoupl, by rw [augmentedIncrementalEnergy_def, hcoupl, add_zero,
      incrementalEnergy_def], hkkt.mono fun _ h ↦ h.1, fun δa hδa hnonneg ↦ ?_,
    fun aDot haDot hae_rate ↦ ?_⟩
  · have hle := integral_mono_ae (hli δa) (hfi δa)
      (hkkt.and hnonneg |>.mono fun _ ⟨hx, hδx⟩ ↦ mul_le_mul_of_nonneg_right hx.2.1 hδx)
    rw [hlam_eq δa hδa] at hle; rw [integral_add (hfi δa) (hgi δa)]; linarith
  · have heq_int : ∫ x in ↑Ω, lam x * W1p.value aDot x = ∫ x in ↑Ω, F x * W1p.value aDot x :=
      integral_congr_ae ((hkkt.and hae_rate).mono fun _ ⟨hx, hrate⟩ ↦ by
        dsimp only; rw [hrate]; nlinarith [hx.2.2])
    rw [integral_add (hfi aDot) (hgi aDot), ← heq_int, hlam_eq aDot haDot]; ring
end AugmentedLagrangianADMM

/-! ### Concrete Three-Dimensional Benchmark Non-Vacuity on `B(0, 1)` (Table 1) -/
section BenchmarkNonVacuity
/-- Open three-dimensional unit ball `B(0, 1) ⊂ ℝ³`. -/
noncomputable def unitBall3D : Opens (Euc(3)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
theorem unitBall3D_def : unitBall3D = ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ := by rfl
private noncomputable def uniaxialMat3D : Mat(3) :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (1 / 100 : ℝ) else 0
private noncomputable def proj0Dual : StrongDual ℝ (Euc(3)) := EuclideanSpace.proj (𝕜 := ℝ) 0
private noncomputable def e0Vec3D : Euc(3) := (InnerProductSpace.toDual ℝ _).symm proj0Dual
private lemma e0Vec3D_inner (z : Euc(3)) : ⟪e0Vec3D, z⟫_ℝ = z 0 :=
  InnerProductSpace.toDual_symm_apply
private noncomputable def unitBall3DUniaxialDisp (v0 : H1(unitBall3D)) :
    SobolevH1Vec unitBall3D :=
  WithLp.toLp 2 fun i : Fin 3 ↦ if i = 0 then (1 / 100 : ℝ) • v0 else 0
private noncomputable def unitBall3DDamage (hfin : volume (unitBall3D : Set (Euc(3))) < ⊤)
    (v0 : H1(unitBall3D)) : H1(unitBall3D) := (1 / 4 : ℝ) • v0 + constW1p hfin (1 / 4 : ℝ)
private lemma table1_uniaxialMat3D_stored : (table1Material.bulkModulus / 2) *
    tracePos uniaxialMat3D ^ 2 + table1Material.shearModulus *
      ‖Elasticity.deviatoric uniaxialMat3D‖ ^ 2 = 21 / 624000 := by
  have htr : uniaxialMat3D.trace = 1 / 100 := by simp [uniaxialMat3D, Matrix.trace]
  have hdev_ij (i j : Fin 3) : Elasticity.deviatoric uniaxialMat3D i j =
      if i = 0 ∧ j = 0 then (2 / 300 : ℝ) else if i = j then (-1 / 300 : ℝ) else 0 := by
    rw [Elasticity.deviatoric_apply, htr]; fin_cases i <;> fin_cases j <;>
      simp [uniaxialMat3D] <;> norm_num
  have hdev_sq : ‖Elasticity.deviatoric uniaxialMat3D‖ ^ 2 = 1 / 15000 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [hdev_ij, Fin.sum_univ_three]; norm_num
  rw [(tracePos_of_nonneg (by rw [htr]; norm_num)).trans htr, hdev_sq, table1Material_bulkModulus,
    table1Material_shearModulus, isotropicBulk3D_def, isotropicShear_def]; norm_num
private lemma unitBall3DUniaxialDisp_props (v0 : H1(unitBall3D))
    (hv0_grad : W1p.gradient v0 =ᵐ[μDom(3, unitBall3D)] fun _ ↦ e0Vec3D)
    (hvol_pos : 0 < (volume (unitBall3D : Set (Euc(3)))).toReal) :
    0 < ‖sobolevSymmStrainL (unitBall3DUniaxialDisp v0)‖ ∧ ∀ᵐ x ∂μDom(3, unitBall3D),
      strainMatrixAt (unitBall3DUniaxialDisp v0) x = uniaxialMat3D := by
  set u := unitBall3DUniaxialDisp v0
  have hu_pd (i m : Fin 3) : ∀ᵐ x ∂μDom(3, unitBall3D),
      w1pPartialDerivL m (u i) x = if i = 0 ∧ m = 0 then (1 / 100 : ℝ) else 0 := by
    fin_cases i
    · change ∀ᵐ x ∂_, (w1pPartialDerivL m ((1 / 100 : ℝ) • v0)) x = _; rw [map_smul]
      filter_upwards [Lp.coeFn_smul (1 / 100 : ℝ) (w1pPartialDerivL m v0),
        w1pPartialDerivL_apply_ae m v0, hv0_grad] with x hs hp hg
      rw [hs, Pi.smul_apply, hp, hg, e0Vec3D_inner, PiLp.single_apply, smul_eq_mul]
      fin_cases m <;> norm_num
    all_goals
      change ∀ᵐ x ∂_, (w1pPartialDerivL m 0) x = _; rw [map_zero]
      filter_upwards [Lp.coeFn_zero ℝ 2 μDom(3, unitBall3D)] with x hz
      rw [hz, Pi.zero_apply]; norm_num
  have hu_ae (i j : Fin 3) : ∀ᵐ x ∂μDom(3, unitBall3D),
      sobolevSymmStrainL u i j x = if i = 0 ∧ j = 0 then (1 / 100 : ℝ) else 0 := by
    rw [sobolevSymmStrainL_apply]
    filter_upwards [lp_half_add_ae (w1pPartialDerivL j (u i)) (w1pPartialDerivL i (u j)),
      hu_pd i j, hu_pd j i] with x h1 h2 h3
    rw [h1, h2, h3]; fin_cases i <;> fin_cases j <;> norm_num
  refine ⟨?_, (ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hu_ae i j).mono fun x hx ↦
    Matrix.ext fun i j ↦ hx i j⟩
  set S := sobolevSymmStrainL u
  have h00_sq : ‖(S.ofLp 0).ofLp 0‖ ^ 2 =
      (1 / 10000 : ℝ) * (volume (unitBall3D : Set (Euc(3)))).toReal := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, integral_congr_ae ((hu_ae 0 0).mono fun x hx ↦
      show ‖(S.ofLp 0).ofLp 0 x‖ ^ 2 = (1 / 10000 : ℝ) by rw [hx]; norm_num),
      setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
  exact (by nlinarith [norm_nonneg ((S.ofLp 0).ofLp 0), h00_sq, hvol_pos] :
    0 < ‖(S.ofLp 0).ofLp 0‖).trans_le
      ((PiLp.norm_apply_le (S.ofLp 0) 0).trans (PiLp.norm_apply_le S 0))
private lemma unitBall3DDamage_props (hfin : volume (unitBall3D : Set (Euc(3))) < ⊤)
    (hvol_pos : 0 < (volume (unitBall3D : Set (Euc(3)))).toReal) (v0 : H1(unitBall3D))
    (hv0_val : W1p.value v0 =ᵐ[μDom(3, unitBall3D)] proj0Dual)
    (hv0_grad : W1p.gradient v0 =ᵐ[μDom(3, unitBall3D)] fun _ ↦ e0Vec3D) :
    (∀ᵐ x ∂μDom(3, unitBall3D), 0 < W1p.value (unitBall3DDamage hfin v0) x ∧
      W1p.value (unitBall3DDamage hfin v0) x < 1 / 2) ∧
    (W1p.gradient (unitBall3DDamage hfin v0) =ᵐ[μDom(3, unitBall3D)]
      fun _ ↦ (1 / 4 : ℝ) • e0Vec3D) ∧ 0 < ‖W1p.gradient (unitBall3DDamage hfin v0)‖ ∧
    0 < damageNonlocalEnergy unitBall3D table1Material.toughness table1Material.lengthScale
          table1Material.cw table1Material.damageLinearWeight (unitBall3DDamage hfin v0) := by
  have : IsFiniteMeasure μDom(3, unitBall3D) := ⟨by simpa using hfin⟩
  set a := unitBall3DDamage hfin v0
  have ha_bounds : ∀ᵐ x ∂μDom(3, unitBall3D), 0 < W1p.value a x ∧ W1p.value a x < 1 / 2 := by
    filter_upwards [W1p.value_add_ae ((1 / 4 : ℝ) • v0) (constW1p hfin (1 / 4 : ℝ)),
      W1p.value_smul_ae (1 / 4 : ℝ) v0, hv0_val, value_constW1p_ae hfin (1 / 4 : ℝ),
      ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hadd hsmul hx0 hc hx
    have hx0_abs : |x 0| < 1 := (Real.norm_eq_abs (x 0) ▸ PiLp.norm_apply_le x 0).trans_lt
      (by simpa [unitBall3D] using hx)
    rw [abs_lt] at hx0_abs; dsimp only [a, unitBall3DDamage, proj0Dual] at hx0 ⊢
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hx0, hc, smul_eq_mul]
    change 0 < (1 / 4 : ℝ) * x 0 + 1 / 4 ∧ (1 / 4 : ℝ) * x 0 + 1 / 4 < 1 / 2
    exact ⟨by linarith, by linarith⟩
  have ha_grad : W1p.gradient a =ᵐ[μDom(3, unitBall3D)] fun _ ↦ (1 / 4 : ℝ) • e0Vec3D := by
    have hga : W1p.gradient a = (1 / 4 : ℝ) • W1p.gradient v0 := by
      dsimp only [a, unitBall3DDamage]; rw [W1p.gradient_add, gradient_constW1p, add_zero,
        ← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]
    rw [hga]; filter_upwards [Lp.coeFn_smul (1 / 4 : ℝ) (W1p.gradient v0), hv0_grad] with x hs hg
    rw [hs, Pi.smul_apply, hg]
  have he0_pos : 0 < ‖e0Vec3D‖ := norm_pos_iff.mpr fun h0 ↦ by
    have h1 := e0Vec3D_inner (WithLp.toLp 2 ![1, 0, 0])
    rw [h0, inner_zero_left] at h1; norm_num at h1
  have hgrad_pos : 0 < ‖W1p.gradient a‖ := by
    have hsq : ‖W1p.gradient a‖ ^ 2 =
        ((1 / 4 : ℝ) * ‖e0Vec3D‖) ^ 2 * (volume (unitBall3D : Set (Euc(3)))).toReal := by
      rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, integral_congr_ae (ha_grad.mono
        fun x hx ↦ show ‖W1p.gradient a x‖ ^ 2 = ((1 / 4 : ℝ) * ‖e0Vec3D‖) ^ 2 by
          rw [hx, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]),
        setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
    nlinarith [norm_nonneg (W1p.gradient a), (by rw [hsq]; positivity : 0 < ‖W1p.gradient a‖ ^ 2)]
  refine ⟨ha_bounds, ha_grad, hgrad_pos, ?_⟩; rw [damageNonlocalEnergy_eq_hilbertForm hfin]
  have hval_in : 0 ≤ ⟪W1p.value (constW1p hfin 1), W1p.value a⟫_ℝ :=
    (inner_constW1p_one hfin a).symm ▸ integral_nonneg_of_ae (ha_bounds.mono fun _ h ↦ h.1.le)
  simp only [table1Material_toughness, table1Material_lengthScale, table1Material_cw,
    table1Material_damageLinearWeight]
  nlinarith [sq_pos_of_pos hgrad_pos, sq_nonneg ‖W1p.value a‖]
private lemma unitBall3D_table1_vi (hfin : volume (unitBall3D : Set (Euc(3))) < ⊤)
    (u : SobolevH1Vec unitBall3D) (a : H1(unitBall3D))
    (hu_mat_ae : ∀ᵐ x ∂μDom(3, unitBall3D), strainMatrixAt u x = uniaxialMat3D)
    (ha_bounds : ∀ᵐ x ∂μDom(3, unitBall3D), 0 < W1p.value a x ∧ W1p.value a x < 1 / 2)
    (ha_grad : W1p.gradient a =ᵐ[μDom(3, unitBall3D)] fun _ ↦ (1 / 4 : ℝ) • e0Vec3D) :
    ∀ δa ∈ admissibleDamageDirichlet unitBall3D, (∀ᵐ x ∂μDom(3, unitBall3D), 0 ≤ W1p.value δa x) →
      0 ≤ ∫ x in ↑unitBall3D,
        (localDamageDrivingForce table1Material (strainMatrixAt u x) 0 0 0 (W1p.value a x) *
            W1p.value δa x +
          (table1Material.toughness * table1Material.lengthScale / (2 * table1Material.cw)) *
            ⟪W1p.gradient a x, W1p.gradient δa x⟫_ℝ) := by
  have : IsFiniteMeasure μDom(3, unitBall3D) := ⟨by simpa using hfin⟩
  let cD := table1Material.toughness / (4 * table1Material.cw * table1Material.lengthScale)
  have hfloc_ae : ∀ᵐ x ∂μDom(3, unitBall3D),
      localDamageDrivingForce table1Material (strainMatrixAt u x) 0 0 0 (W1p.value a x) =
        degradationDeriv table1Material.residualStiffness (W1p.value a x) * (21 / 624000 : ℝ) +
        cD * damageHardeningDeriv table1Material.damageLinearWeight (W1p.value a x) :=
    hu_mat_ae.mono fun x hx ↦ by
      rw [localDamageDrivingForce_def, hx, elasticEnergyDerivDamage_def, sub_zero,
        table1_uniaxialMat3D_stored, plasticPotential_zero table1Material (by simp), add_zero,
        mul_zero, add_zero]
  have hfloc_mem : MemLp (fun x ↦ localDamageDrivingForce table1Material (strainMatrixAt u x)
        0 0 0 (W1p.value a x)) 2 μDom(3, unitBall3D) :=
    ((memLp_const (-2 * (21 / 624000 : ℝ) + cD * table1Material.damageLinearWeight)).add
      ((Lp.memLp (W1p.value a)).const_mul ((2 + 2 * table1Material.residualStiffness) *
        (21 / 624000 : ℝ) + 2 * (1 - table1Material.damageLinearWeight) * cD))).ae_eq
      (hfloc_ae.mono fun x hx ↦ by
        dsimp only; rw [Pi.add_apply, hx, degradationDeriv_def, damageHardeningDeriv_def]; ring)
  have hlocal : ∀ᵐ x ∂μDom(3, unitBall3D),
      (0 : L2Dom(3, unitBall3D)) x + (1 : ℝ) * (W1p.value a x - W1p.value a x) -
        localDamageDrivingForce table1Material (strainMatrixAt u x) 0 0 0 (W1p.value a x) ∈
          subdifferential (LinearMap.mul ℝ ℝ) rateIndepDamageRatePot 0 := by
    filter_upwards [Lp.coeFn_zero ℝ 2 μDom(3, unitBall3D), hfloc_ae, ha_bounds] with x hz hfl hbd
    rw [hz, Pi.zero_apply, sub_self, mul_zero, add_zero, zero_sub,
      mem_subdifferential_rateIndepDamageRatePot_iff]
    refine ⟨le_rfl, ?_, zero_mul _⟩; rw [hfl]; dsimp only [cD]
    rw [degradationDeriv_def, damageHardeningDeriv_def, table1Material_residualStiffness,
      table1Material_toughness, table1Material_cw, table1Material_lengthScale,
      table1Material_damageLinearWeight]; norm_num; linarith [hbd.1, hbd.2]
  have hglobal : ∀ δa ∈ admissibleDamageDirichlet unitBall3D, ∫ x in ↑unitBall3D,
      ((table1Material.toughness * table1Material.lengthScale / (2 * table1Material.cw)) *
          ⟪W1p.gradient a x, W1p.gradient δa x⟫_ℝ + (1 : ℝ) * (W1p.value a x - W1p.value a x) *
            W1p.value δa x + (0 : L2Dom(3, unitBall3D)) x * W1p.value δa x) = 0 := fun δa hδa ↦ by
    let δa0 : W1p0 volume unitBall3D 2 := ⟨δa, hδa⟩
    rw [integral_congr_ae ((ha_grad.and (Lp.coeFn_zero ℝ 2 μDom(3, unitBall3D))).mono fun x
      ⟨hga, hz⟩ ↦ show _ = (table1Material.toughness * table1Material.lengthScale /
        (2 * table1Material.cw)) * ⟪W1p.gradient (δa0 : H1(unitBall3D)) x,
          (1 / 4 : ℝ) • e0Vec3D⟫_ℝ by
      rw [hga, hz, Pi.zero_apply, sub_self, mul_zero, zero_mul, add_zero, add_zero,
        real_inner_comm]), integral_const_mul,
      W1p0.setIntegral_inner_gradient_eq_zero (mu := volume) (Omega := unitBall3D) (p := 2)
        Metric.isBounded_ball δa0 ((1 / 4 : ℝ) • e0Vec3D), mul_zero]
  exact (admm_split_equivalence (admissibleDamageDirichlet unitBall3D) (fun _ ↦ table1Material)
    1 u 0 0 0 0 0 a (W1p.value a) 0 aestronglyMeasurable_const
    ⟨‖table1Material.toughness * table1Material.lengthScale / (2 * table1Material.cw)‖,
      Eventually.of_forall fun _ ↦ le_rfl⟩ hfloc_mem hlocal hglobal
    (fun _ ↦ by simp only [sub_self, zero_mul, integral_zero])).2.2.2.2.2.1
/-- Non-vacuity check on `unitBall3D` with nontrivial admissible variations, positive strain
and gradient norms, positive nonlocal energy, and ADMM damage variational inequality. -/
theorem table1_unitBall3D_forward_variational_nonvacuity :
    0 < volume (unitBall3D : Set (Euc(3))) ∧ volume (unitBall3D : Set (Euc(3))) < ⊤ ∧
    table1Material.IsPhysical ∧
    (∃ δa ∈ admissibleDamageDirichlet unitBall3D, W1p.value δa ≠ 0) ∧
    ∃ (u : SobolevH1Vec unitBall3D) (a : H1(unitBall3D)),
      0 < ‖sobolevSymmStrainL u‖ ∧ 0 < ‖W1p.gradient a‖ ∧
      0 < damageNonlocalEnergy unitBall3D table1Material.toughness table1Material.lengthScale
            table1Material.cw table1Material.damageLinearWeight a ∧
      (∀ᵐ x ∂μDom(3, unitBall3D), 0 < W1p.value a x ∧ W1p.value a x < 1 / 2) ∧
      (∀ δa ∈ admissibleDamageDirichlet unitBall3D,
        (∀ᵐ x ∂μDom(3, unitBall3D), 0 ≤ W1p.value δa x) → 0 ≤ ∫ x in ↑unitBall3D,
          (localDamageDrivingForce table1Material (strainMatrixAt u x) 0 0 0 (W1p.value a x) *
              W1p.value δa x +
            (table1Material.toughness * table1Material.lengthScale / (2 * table1Material.cw)) *
              ⟪W1p.gradient a x, W1p.gradient δa x⟫_ℝ)) := by
  have hpos := Metric.measure_ball_pos volume (0 : Euc(3)) zero_lt_one
  have hfin : volume (unitBall3D : Set (Euc(3))) < ⊤ := measure_ball_lt_top
  rcases W1p0.exists_value_ne_zero (mu := volume) (Omega := unitBall3D) (p := 2)
      ⟨0, Metric.mem_ball_self zero_lt_one⟩ with ⟨w, hw⟩
  rcases W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (Omega := unitBall3D)
      (p := 2) Metric.isBounded_ball proj0Dual with ⟨v0, hv0_val, hv0_grad⟩
  have hvol_pos := ENNReal.toReal_pos hpos.ne' hfin.ne
  rcases unitBall3DUniaxialDisp_props v0 hv0_grad hvol_pos with ⟨hstrain_pos, hu_mat_ae⟩
  rcases unitBall3DDamage_props hfin hvol_pos v0 hv0_val hv0_grad with
    ⟨ha_bounds, ha_grad, hgrad_pos, hdne_pos⟩
  exact ⟨hpos, hfin, table1Material_isPhysical, ⟨(w : H1(unitBall3D)), w.property, hw⟩,
    unitBall3DUniaxialDisp v0, unitBall3DDamage hfin v0, hstrain_pos, hgrad_pos, hdne_pos,
    ha_bounds, unitBall3D_table1_vi hfin (unitBall3DUniaxialDisp v0)
      (unitBall3DDamage hfin v0) hu_mat_ae ha_bounds ha_grad⟩
end BenchmarkNonVacuity
end Papers.arxiv_2207_09678
