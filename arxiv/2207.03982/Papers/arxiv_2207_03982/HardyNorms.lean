module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael W. Fisher, Gabriela Hug, Florian
   Dörfler, "Approximation by Simple Poles -- Part I: Density and Geometric Convergence Rate in
   Hardy Space", arXiv:2207.03982 (v1), https://arxiv.org/abs/2207.03982. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.Disk
public import Papers.arxiv_2207_03982.TransferFunction

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.RatFunc.Degree

/-!
# Matrix and Scalar Hardy Space Norms, Definiteness, and Metrics

Formalizes scalar and matrix $\mathcal{H}_\infty$ and $\mathcal{H}_2$ Hardy norms on
`Complex.unitCircleSet`, exterior-disk Hardy space membership (`Complex.IsInExtDiskHardyZero`) for
strictly proper stable real rational transfer functions, norm definiteness via Cauchy boundary
uniqueness, and the induced $\mathcal{H}_\infty$ and $\mathcal{H}_2$ metric space structures on
$\frac{1}{z}\mathcal{R}\mathcal{H}_\infty$ (`arXiv:2207.03982v1`), under standard Lean axioms.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Polynomial Set Topology
open scoped BigOperators ComplexConjugate Matrix Pointwise Real

namespace Papers.arxiv_2207_03982

private lemma eval_map_ofReal (p : ℝ[X]) (z : ℂ) :
    (p.map Complex.ofRealHom).eval z = Polynomial.aeval z p := by
  rw [Polynomial.eval_map]; congr 1

private lemma matrix_real_smul_eq {mHat nHat : Type*} (c : ℝ) (A : Matrix mHat nHat ℂ) :
    (c • A : Matrix mHat nHat ℂ) = (c : ℂ) • A := by ext i j; simp [Complex.real_smul]

/-! ### 1. Scalar Hardy Space Norms -/

section ScalarHardyNorms

private lemma integrable_unitCircleMeasure_of_continuousOn {E : Type*} [TopologicalSpace E]
    {g : E → ℝ} (hg : Continuous g) {f : ℂ → E} (hf : ContinuousOn f Complex.unitCircleSet) :
    Integrable (fun z ↦ g (f z)) Complex.unitCircleMeasure := by
  rw [Complex.integrable_unitCircleMeasure_iff]
  exact (hg.continuousOn.comp (hf.comp Complex.continuous_unitCircleParam.continuousOn
    fun θ _ ↦ Complex.unitCircleParam_mem_unitCircleSet θ)
    (Set.mapsTo_univ _ _)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

/-- The scalar $\mathcal{H}_\infty$ norm of a complex-valued function on `Complex.unitCircleSet`. -/
def scalarHardyHInfNorm (f : ℂ → ℂ) : ℝ := sSup ((fun z : ℂ ↦ ‖f z‖) '' Complex.unitCircleSet)
/-- Definitional expansion of `scalarHardyHInfNorm`. -/
theorem scalarHardyHInfNorm_def (f : ℂ → ℂ) :
    scalarHardyHInfNorm f = sSup ((fun z : ℂ ↦ ‖f z‖) '' Complex.unitCircleSet) := by rfl
/-- The scalar $\mathcal{H}_2$ norm of a complex-valued function on `Complex.unitCircleSet`. -/
def scalarHardyH2Norm (f : ℂ → ℂ) : ℝ := Real.sqrt (∫ z, ‖f z‖ ^ 2 ∂Complex.unitCircleMeasure)
/-- Definitional expansion of `scalarHardyH2Norm`. -/
theorem scalarHardyH2Norm_def (f : ℂ → ℂ) :
    scalarHardyH2Norm f = Real.sqrt (∫ z, ‖f z‖ ^ 2 ∂Complex.unitCircleMeasure) := by rfl
/-- Nonnegativity of `scalarHardyHInfNorm`. -/
theorem scalarHardyHInfNorm_nonneg (f : ℂ → ℂ) : 0 ≤ scalarHardyHInfNorm f :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _
/-- Scalar $\mathcal{H}_\infty$ norm of the zero function. -/
@[simp] theorem scalarHardyHInfNorm_zero : scalarHardyHInfNorm (fun _ : ℂ ↦ (0 : ℂ)) = 0 :=
  le_antisymm (csSup_le ⟨0, ⟨1, by simp, by simp⟩⟩ fun _ ⟨_, _, h⟩ ↦ h ▸ by simp)
    (scalarHardyHInfNorm_nonneg _)
/-- Pointwise upper bound on `Complex.unitCircleSet` bounds `scalarHardyHInfNorm`. -/
theorem scalarHardyHInfNorm_le_of_forall {f : ℂ → ℂ} {M : ℝ}
    (hf : ∀ z ∈ Complex.unitCircleSet, ‖f z‖ ≤ M) : scalarHardyHInfNorm f ≤ M :=
  csSup_le ⟨‖f 1‖, ⟨1, by simp, rfl⟩⟩ fun _ ⟨z, hz, h⟩ ↦ h ▸ hf z hz
/-- Pointwise modulus on `Complex.unitCircleSet` is bounded by `scalarHardyHInfNorm` under
continuity. -/
theorem norm_le_scalarHardyHInfNorm_of_continuousOn {f : ℂ → ℂ}
    (hf : ContinuousOn f Complex.unitCircleSet) {z : ℂ} (hz : z ∈ Complex.unitCircleSet) :
    ‖f z‖ ≤ scalarHardyHInfNorm f :=
  le_csSup (Complex.isCompact_unitCircleSet.image_of_continuousOn
    (continuous_norm.continuousOn.comp hf (Set.mapsTo_image _ _))).bddAbove ⟨z, hz, rfl⟩
/-- Nonnegativity of `scalarHardyH2Norm`. -/
theorem scalarHardyH2Norm_nonneg (f : ℂ → ℂ) : 0 ≤ scalarHardyH2Norm f := Real.sqrt_nonneg _
/-- Scalar $\mathcal{H}_2$ norm of the zero function. -/
@[simp] theorem scalarHardyH2Norm_zero : scalarHardyH2Norm (fun _ : ℂ ↦ (0 : ℂ)) = 0 := by
  simp [scalarHardyH2Norm_def]
/-- Squared `scalarHardyH2Norm` equals the normalized unit-circle integral of `‖f z‖ ^ 2`. -/
theorem scalarHardyH2Norm_sq_eq_integral (f : ℂ → ℂ) :
    scalarHardyH2Norm f ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂Complex.unitCircleMeasure :=
  Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

end ScalarHardyNorms

/-! ### 2. Matrix Hardy Space Norms and Bridges -/

section HardyNorms

variable {mHat nHat : Type*} [Fintype mHat] [Fintype nHat]

/-- The $\mathcal{H}_\infty$ norm of a matrix-valued function on `Complex.unitCircleSet`. -/
def hardyHInfNorm (f : ℂ → Matrix mHat nHat ℂ) : ℝ :=
  sSup ((fun z : ℂ ↦ matrixOpNorm (f z)) '' Complex.unitCircleSet)
/-- Definitional expansion of `hardyHInfNorm`. -/
theorem hardyHInfNorm_def (f : ℂ → Matrix mHat nHat ℂ) :
    hardyHInfNorm f = sSup ((fun z : ℂ ↦ matrixOpNorm (f z)) '' Complex.unitCircleSet) := by rfl
/-- The $\mathcal{H}_2$ norm of a matrix-valued function on `Complex.unitCircleSet`. -/
def hardyH2Norm (f : ℂ → Matrix mHat nHat ℂ) : ℝ :=
  Real.sqrt (∫ z, matrixFrobNorm (f z) ^ 2 ∂Complex.unitCircleMeasure)
/-- Definitional expansion of `hardyH2Norm`. -/
theorem hardyH2Norm_def (f : ℂ → Matrix mHat nHat ℂ) :
    hardyH2Norm f = Real.sqrt (∫ z, matrixFrobNorm (f z) ^ 2 ∂Complex.unitCircleMeasure) := by rfl
/-- Nonnegativity of `hardyHInfNorm`. -/
theorem hardyHInfNorm_nonneg (f : ℂ → Matrix mHat nHat ℂ) : 0 ≤ hardyHInfNorm f :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ matrixOpNorm_nonneg _
/-- Matrix $\mathcal{H}_\infty$ norm of the zero function. -/
@[simp] theorem hardyHInfNorm_zero : hardyHInfNorm (fun _ : ℂ ↦ (0 : Matrix mHat nHat ℂ)) = 0 :=
  le_antisymm (csSup_le ⟨0, ⟨1, by simp, by simp⟩⟩ fun _ ⟨_, _, h⟩ ↦ h ▸ by simp)
    (hardyHInfNorm_nonneg _)
/-- Negation invariance of `hardyHInfNorm`. -/
@[simp] theorem hardyHInfNorm_neg (f : ℂ → Matrix mHat nHat ℂ) :
    hardyHInfNorm (fun z ↦ -f z) = hardyHInfNorm f := by
  simp only [hardyHInfNorm_def, matrixOpNorm_neg]
/-- Pointwise spectral-norm bound on `Complex.unitCircleSet` bounds `hardyHInfNorm`. -/
theorem hardyHInfNorm_le_of_forall {f : ℂ → Matrix mHat nHat ℂ} {M : ℝ}
    (hf : ∀ z ∈ Complex.unitCircleSet, matrixOpNorm (f z) ≤ M) : hardyHInfNorm f ≤ M :=
  csSup_le ⟨matrixOpNorm (f 1), ⟨1, by simp, rfl⟩⟩ fun _ ⟨z, hz, h⟩ ↦ h ▸ hf z hz
/-- Pointwise spectral norm on `Complex.unitCircleSet` is bounded by `hardyHInfNorm` under
continuity. -/
theorem matrixOpNorm_le_hardyHInfNorm_of_continuousOn {f : ℂ → Matrix mHat nHat ℂ}
    (hf : ContinuousOn f Complex.unitCircleSet) {z : ℂ} (hz : z ∈ Complex.unitCircleSet) :
    matrixOpNorm (f z) ≤ hardyHInfNorm f :=
  le_csSup (Complex.isCompact_unitCircleSet.image_of_continuousOn
    (continuous_matrixOpNorm.continuousOn.comp hf (Set.mapsTo_image _ _))).bddAbove ⟨z, hz, rfl⟩
/-- Complex scalar homogeneity of `hardyHInfNorm`. -/
theorem hardyHInfNorm_smul (c : ℂ) (f : ℂ → Matrix mHat nHat ℂ) :
    hardyHInfNorm (fun z ↦ c • f z) = ‖c‖ * hardyHInfNorm f := by
  simp_rw [hardyHInfNorm_def, matrixOpNorm_smul]
  rw [show (fun z : ℂ ↦ ‖c‖ * matrixOpNorm (f z)) '' Complex.unitCircleSet =
      ‖c‖ • ((fun z : ℂ ↦ matrixOpNorm (f z)) '' Complex.unitCircleSet) by
    ext y; simp [Set.mem_smul_set], Real.sSup_smul_of_nonneg (norm_nonneg c), smul_eq_mul]
/-- Real scalar homogeneity of `hardyHInfNorm`. -/
theorem hardyHInfNorm_real_smul (c : ℝ) (f : ℂ → Matrix mHat nHat ℂ) :
    hardyHInfNorm (fun z ↦ c • f z) = |c| * hardyHInfNorm f := by
  simp_rw [matrix_real_smul_eq, hardyHInfNorm_smul, Complex.norm_real, Real.norm_eq_abs]
/-- Triangle inequality for `hardyHInfNorm` on continuous matrix-valued functions. -/
theorem hardyHInfNorm_add_le_of_continuousOn {f g : ℂ → Matrix mHat nHat ℂ}
    (hf : ContinuousOn f Complex.unitCircleSet) (hg : ContinuousOn g Complex.unitCircleSet) :
    hardyHInfNorm (fun z ↦ f z + g z) ≤ hardyHInfNorm f + hardyHInfNorm g :=
  hardyHInfNorm_le_of_forall fun z hz ↦ (matrixOpNorm_add_le (f z) (g z)).trans
    (add_le_add (matrixOpNorm_le_hardyHInfNorm_of_continuousOn hf hz)
      (matrixOpNorm_le_hardyHInfNorm_of_continuousOn hg hz))
/-- Factorization of `hardyHInfNorm` for a scalar function multiplying a constant matrix. -/
theorem hardyHInfNorm_smul_matrix (f : ℂ → ℂ) (C : Matrix mHat nHat ℂ) :
    hardyHInfNorm (fun z ↦ f z • C) = scalarHardyHInfNorm f * matrixOpNorm C := by
  simp_rw [hardyHInfNorm_def, scalarHardyHInfNorm_def, matrixOpNorm_smul,
    mul_comm _ (matrixOpNorm C)]
  rw [show (fun z : ℂ ↦ matrixOpNorm C * ‖f z‖) '' Complex.unitCircleSet =
      matrixOpNorm C • ((fun z : ℂ ↦ ‖f z‖) '' Complex.unitCircleSet) by
    ext y; simp [Set.mem_smul_set], Real.sSup_smul_of_nonneg (matrixOpNorm_nonneg C), smul_eq_mul,
    mul_comm]
/-- Nonnegativity of `hardyH2Norm`. -/
theorem hardyH2Norm_nonneg (f : ℂ → Matrix mHat nHat ℂ) : 0 ≤ hardyH2Norm f := Real.sqrt_nonneg _
/-- Matrix $\mathcal{H}_2$ norm of the zero function. -/
@[simp] theorem hardyH2Norm_zero : hardyH2Norm (fun _ : ℂ ↦ (0 : Matrix mHat nHat ℂ)) = 0 := by
  simp [hardyH2Norm_def]
/-- Negation invariance of `hardyH2Norm`. -/
@[simp] theorem hardyH2Norm_neg (f : ℂ → Matrix mHat nHat ℂ) :
    hardyH2Norm (fun z ↦ -f z) = hardyH2Norm f := by simp only [hardyH2Norm_def, matrixFrobNorm_neg]
/-- Squared `hardyH2Norm` equals the normalized unit-circle integral of squared Frobenius norm. -/
theorem hardyH2Norm_sq_eq_integral (f : ℂ → Matrix mHat nHat ℂ) :
    hardyH2Norm f ^ 2 = ∫ z, matrixFrobNorm (f z) ^ 2 ∂Complex.unitCircleMeasure :=
  Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Sharp comparison bound between `hardyH2Norm` and `hardyHInfNorm`. -/
theorem hardyH2Norm_le_sqrt_min_mul_hardyHInfNorm_of_continuousOn
    {f : ℂ → Matrix mHat nHat ℂ} (hf : ContinuousOn f Complex.unitCircleSet) :
    hardyH2Norm f ≤
      Real.sqrt (min (Fintype.card mHat) (Fintype.card nHat) : ℝ) * hardyHInfNorm f := by
  set s : ℝ := min (Fintype.card mHat : ℝ) (Fintype.card nHat : ℝ)
  have hs0 : 0 ≤ s := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hae : ∀ᵐ z ∂Complex.unitCircleMeasure,
      matrixFrobNorm (f z) ^ 2 ≤ s * hardyHInfNorm f ^ 2 := by
    filter_upwards [Complex.ae_mem_unitCircleSet] with z hz
    have h2 := pow_le_pow_left₀ (matrixFrobNorm_nonneg _)
      ((matrixFrobNorm_le_sqrt_min_mul_matrixOpNorm (f z)).trans
        (mul_le_mul_of_nonneg_left (matrixOpNorm_le_hardyHInfNorm_of_continuousOn hf hz)
          (Real.sqrt_nonneg _))) 2
    rwa [mul_pow, Real.sq_sqrt hs0] at h2
  let : IsProbabilityMeasure Complex.unitCircleMeasure :=
    Complex.isProbabilityMeasure_unitCircleMeasure
  have hint := integral_mono_ae
    (integrable_unitCircleMeasure_of_continuousOn (g := fun A ↦ matrixFrobNorm A ^ 2)
      (continuous_matrixFrobNorm.pow 2) hf) (integrable_const _) hae
  simp only [integral_const, probReal_univ, one_smul] at hint
  rw [hardyH2Norm_def, ← Real.sqrt_sq (hardyHInfNorm_nonneg f), ← Real.sqrt_mul hs0]
  exact Real.sqrt_le_sqrt hint

/-- When `mHat` or `nHat` has cardinality `1`, `hardyH2Norm f ≤ hardyHInfNorm f`. -/
theorem hardyH2Norm_le_hardyHInfNorm_of_continuousOn {f : ℂ → Matrix mHat nHat ℂ}
    (hf : ContinuousOn f Complex.unitCircleSet)
    (hdim : Fintype.card mHat = 1 ∨ Fintype.card nHat = 1) :
    hardyH2Norm f ≤ hardyHInfNorm f := by
  have hmin : (min (Fintype.card mHat) (Fintype.card nHat) : ℝ) ≤ 1 := by
    rcases hdim with hm | hn
    · exact_mod_cast (min_le_left _ _).trans_eq hm
    · exact_mod_cast (min_le_right _ _).trans_eq hn
  exact (hardyH2Norm_le_sqrt_min_mul_hardyHInfNorm_of_continuousOn hf).trans
    ((mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hmin) (hardyHInfNorm_nonneg f)).trans_eq
      (by simp))

/-- Complex scalar homogeneity of `hardyH2Norm`. -/
theorem hardyH2Norm_smul (c : ℂ) (f : ℂ → Matrix mHat nHat ℂ) :
    hardyH2Norm (fun z ↦ c • f z) = ‖c‖ * hardyH2Norm f := by
  simp only [hardyH2Norm_def, matrixFrobNorm_smul, mul_pow, integral_const_mul]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]
/-- Real scalar homogeneity of `hardyH2Norm`. -/
theorem hardyH2Norm_real_smul (c : ℝ) (f : ℂ → Matrix mHat nHat ℂ) :
    hardyH2Norm (fun z ↦ c • f z) = |c| * hardyH2Norm f := by
  simp_rw [matrix_real_smul_eq, hardyH2Norm_smul, Complex.norm_real, Real.norm_eq_abs]
/-- Factorization of `hardyH2Norm` for a scalar function multiplying a constant matrix. -/
theorem hardyH2Norm_smul_matrix (f : ℂ → ℂ) (C : Matrix mHat nHat ℂ) :
    hardyH2Norm (fun z ↦ f z • C) = scalarHardyH2Norm f * matrixFrobNorm C := by
  simp only [hardyH2Norm_def, scalarHardyH2Norm_def, matrixFrobNorm_smul, mul_pow,
    integral_mul_const]
  rw [Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _), Real.sqrt_sq (matrixFrobNorm_nonneg C)]

/-- Triangle inequality for `hardyH2Norm` on continuous matrix-valued functions. -/
theorem hardyH2Norm_add_le_of_continuousOn {f g : ℂ → Matrix mHat nHat ℂ}
    (hf : ContinuousOn f Complex.unitCircleSet) (hg : ContinuousOn g Complex.unitCircleSet) :
    hardyH2Norm (fun z ↦ f z + g z) ≤ hardyH2Norm f + hardyH2Norm g := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set a := hardyH2Norm f + ε / 2; set b := hardyH2Norm g + ε / 2
  have ha : 0 < a := add_pos_of_nonneg_of_pos (hardyH2Norm_nonneg f) (half_pos hε)
  have hb : 0 < b := add_pos_of_nonneg_of_pos (hardyH2Norm_nonneg g) (half_pos hε)
  have hu2 := integrable_unitCircleMeasure_of_continuousOn (g := fun A ↦ matrixFrobNorm A ^ 2)
    (continuous_matrixFrobNorm.pow 2) hf
  have hv2 := integrable_unitCircleMeasure_of_continuousOn (g := fun A ↦ matrixFrobNorm A ^ 2)
    (continuous_matrixFrobNorm.pow 2) hg
  have hm := integral_mono (f := fun z ↦ matrixFrobNorm (f z + g z) ^ 2)
    (g := fun z ↦ (1 + b / a) * matrixFrobNorm (f z) ^ 2 + (1 + a / b) * matrixFrobNorm (g z) ^ 2)
    (integrable_unitCircleMeasure_of_continuousOn (g := fun A ↦ matrixFrobNorm A ^ 2)
      (continuous_matrixFrobNorm.pow 2) (hf.add hg))
    ((hu2.const_mul (1 + b / a)).add (hv2.const_mul (1 + a / b))) fun z ↦ by
      have h0 : 0 ≤ (b * matrixFrobNorm (f z) - a * matrixFrobNorm (g z)) ^ 2 / (a * b) :=
        div_nonneg (sq_nonneg _) (mul_pos ha hb).le
      have hid : (1 + b / a) * matrixFrobNorm (f z) ^ 2 +
          (1 + a / b) * matrixFrobNorm (g z) ^ 2 -
          (matrixFrobNorm (f z) + matrixFrobNorm (g z)) ^ 2 =
          (b * matrixFrobNorm (f z) - a * matrixFrobNorm (g z)) ^ 2 / (a * b) := by
        field_simp [ha.ne', hb.ne']; ring
      nlinarith [matrixFrobNorm_add_le (f z) (g z), matrixFrobNorm_nonneg (f z + g z),
        matrixFrobNorm_nonneg (f z), matrixFrobNorm_nonneg (g z)]
  rw [integral_add (f := fun z ↦ (1 + b / a) * matrixFrobNorm (f z) ^ 2)
      (g := fun z ↦ (1 + a / b) * matrixFrobNorm (g z) ^ 2)
      (hu2.const_mul _) (hv2.const_mul _),
    integral_const_mul, integral_const_mul, ← hardyH2Norm_sq_eq_integral f,
    ← hardyH2Norm_sq_eq_integral g] at hm
  have hbound : (1 + b / a) * hardyH2Norm f ^ 2 + (1 + a / b) * hardyH2Norm g ^ 2 ≤
      (a + b) ^ 2 := by
    have hfa := pow_le_pow_left₀ (hardyH2Norm_nonneg f)
      (le_add_of_nonneg_right (half_pos hε).le : hardyH2Norm f ≤ a) 2
    have hgb := pow_le_pow_left₀ (hardyH2Norm_nonneg g)
      (le_add_of_nonneg_right (half_pos hε).le : hardyH2Norm g ≤ b) 2
    refine (add_le_add (mul_le_mul_of_nonneg_left hfa (by positivity))
      (mul_le_mul_of_nonneg_left hgb (by positivity))).trans_eq ?_
    field_simp [ha.ne', hb.ne']; ring
  rw [hardyH2Norm_def, show hardyH2Norm f + hardyH2Norm g + ε = a + b by dsimp [a, b]; ring,
    ← Real.sqrt_sq (add_pos ha hb).le]
  exact Real.sqrt_le_sqrt (hm.trans hbound)

end HardyNorms

section FinOneHardyBridges

/-- Bridge identifying `hardyHInfNorm` on `1 × 1` matrices with `scalarHardyHInfNorm`. -/
theorem hardyHInfNorm_fin_one_eq_scalarHardyHInfNorm (f : ℂ → ℂ) :
    hardyHInfNorm (fun z ↦ Matrix.of fun (_ _ : Fin 1) ↦ f z) = scalarHardyHInfNorm f := by
  simp only [hardyHInfNorm_def, scalarHardyHInfNorm_def, matrixOpNorm_fin_one]
/-- Bridge identifying `hardyH2Norm` on `1 × 1` matrices with `scalarHardyH2Norm`. -/
theorem hardyH2Norm_fin_one_eq_scalarHardyH2Norm (f : ℂ → ℂ) :
    hardyH2Norm (fun z ↦ Matrix.of fun (_ _ : Fin 1) ↦ f z) = scalarHardyH2Norm f := by
  simp only [hardyH2Norm_def, scalarHardyH2Norm_def, matrixFrobNorm_fin_one]
/-- Dominance of `scalarHardyHInfNorm` over `scalarHardyH2Norm` for continuous functions on the
unit circle. -/
theorem scalarHardyH2Norm_le_scalarHardyHInfNorm_of_continuousOn {f : ℂ → ℂ}
    (hf : ContinuousOn f Complex.unitCircleSet) :
    scalarHardyH2Norm f ≤ scalarHardyHInfNorm f := by
  rw [← hardyH2Norm_fin_one_eq_scalarHardyH2Norm, ← hardyHInfNorm_fin_one_eq_scalarHardyHInfNorm]
  exact hardyH2Norm_le_hardyHInfNorm_of_continuousOn
    (continuousOn_pi.mpr fun _ ↦ continuousOn_pi.mpr fun _ ↦ hf) (Or.inl (Fintype.card_fin 1))
/-- Triangle inequality for `scalarHardyHInfNorm` on continuous functions. -/
theorem scalarHardyHInfNorm_add_le_of_continuousOn {f g : ℂ → ℂ}
    (hf : ContinuousOn f Complex.unitCircleSet) (hg : ContinuousOn g Complex.unitCircleSet) :
    scalarHardyHInfNorm (fun z ↦ f z + g z) ≤ scalarHardyHInfNorm f + scalarHardyHInfNorm g := by
  rw [← hardyHInfNorm_fin_one_eq_scalarHardyHInfNorm,
    ← hardyHInfNorm_fin_one_eq_scalarHardyHInfNorm f,
    ← hardyHInfNorm_fin_one_eq_scalarHardyHInfNorm g]
  exact hardyHInfNorm_add_le_of_continuousOn
    (continuousOn_pi.mpr fun _ ↦ continuousOn_pi.mpr fun _ ↦ hf)
    (continuousOn_pi.mpr fun _ ↦ continuousOn_pi.mpr fun _ ↦ hg)
/-- Triangle inequality for `scalarHardyH2Norm` on continuous functions. -/
theorem scalarHardyH2Norm_add_le_of_continuousOn {f g : ℂ → ℂ}
    (hf : ContinuousOn f Complex.unitCircleSet) (hg : ContinuousOn g Complex.unitCircleSet) :
    scalarHardyH2Norm (fun z ↦ f z + g z) ≤ scalarHardyH2Norm f + scalarHardyH2Norm g := by
  rw [← hardyH2Norm_fin_one_eq_scalarHardyH2Norm,
    ← hardyH2Norm_fin_one_eq_scalarHardyH2Norm f,
    ← hardyH2Norm_fin_one_eq_scalarHardyH2Norm g]
  exact hardyH2Norm_add_le_of_continuousOn
    (continuousOn_pi.mpr fun _ ↦ continuousOn_pi.mpr fun _ ↦ hf)
    (continuousOn_pi.mpr fun _ ↦ continuousOn_pi.mpr fun _ ↦ hg)

end FinOneHardyBridges

/-! ### 3. Exterior-Disk Hardy Membership, Definiteness, and Metrics -/

section HardyMetrics

private lemma ratFunc_eval_norm_le_div {x : RatFunc ℝ}
    (hstab : x.denom.HasRootsInUnitDisk) (hdeg : x.num.degree < x.denom.degree) :
    ∃ C : ℝ, ∀ z : ℂ, 1 ≤ ‖z‖ → ‖RatFunc.eval Complex.ofRealHom z x‖ ≤ C / ‖z‖ := by
  classical
  by_cases hx : x = 0; · exact ⟨0, fun z _ ↦ by simp [hx]⟩
  let f : ℂ[X] := x.num.map Complex.ofRealHom; let D : ℂ[X] := x.denom.map Complex.ofRealHom
  have hD_monic : D.Monic := (RatFunc.monic_denom x).map Complex.ofRealHom
  have hfd : x.num.natDegree < x.denom.natDegree := by
    rwa [Polynomial.degree_eq_natDegree (RatFunc.num_ne_zero hx),
      Polynomial.degree_eq_natDegree (RatFunc.denom_ne_zero x), Nat.cast_lt] at hdeg
  let d : ℕ := D.natDegree
  have hD_deg : D.natDegree = x.denom.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective _
  have hd_pos : 1 ≤ d := by omega
  have hD_prod : D = ∏ w ∈ D.roots.toFinset, (X - C w) ^ D.rootMultiplicity w := by
    have hcnt := Finset.prod_multiset_map_count D.roots (fun w : ℂ ↦ X - C w)
    conv_lhs => rw [(IsAlgClosed.splits D).eq_prod_roots_of_monic hD_monic, hcnt]
    exact Finset.prod_congr rfl fun w _ ↦ by rw [Polynomial.count_roots D]
  have hd_sum : d = ∑ w ∈ D.roots.toFinset, D.rootMultiplicity w := by
    have hdeg_eq := congrArg Polynomial.natDegree hD_prod
    rw [Polynomial.natDegree_prod_of_monic _ _ fun w _ ↦ (Polynomial.monic_X_sub_C w).pow _]
      at hdeg_eq
    simpa [d, Polynomial.natDegree_X_sub_C] using hdeg_eq
  let Cnum : ℝ := ∑ k ∈ Finset.range d, ‖f.coeff k‖
  let Cden : ℝ := ∏ w ∈ D.roots.toFinset, (1 - ‖w‖) ^ D.rootMultiplicity w
  have hw_lt : ∀ w ∈ D.roots.toFinset, ‖w‖ < 1 := fun w hw ↦
    hstab w ((eval_map_ofReal _ _).symm.trans
      ((Polynomial.mem_roots hD_monic.ne_zero).mp (Multiset.mem_toFinset.mp hw)))
  have hCden_pos : 0 < Cden := Finset.prod_pos fun w hw ↦ pow_pos (sub_pos.mpr (hw_lt w hw)) _
  refine ⟨Cnum / Cden, fun z hz ↦ ?_⟩
  have hz_pos : 0 < ‖z‖ := zero_lt_one.trans_le hz
  have hf_bound : ‖f.eval z‖ ≤ Cnum * ‖z‖ ^ (d - 1) := by
    rw [Polynomial.eval_eq_sum_range'
      (lt_of_le_of_lt Polynomial.natDegree_map_le (by omega : x.num.natDegree < d))]
    refine (norm_sum_le _ _).trans ?_; rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k hk ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hz (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk))) (norm_nonneg _)
  have hD_bound : Cden * ‖z‖ ^ d ≤ ‖D.eval z‖ := by
    calc Cden * ‖z‖ ^ d
        = ∏ w ∈ D.roots.toFinset, ((1 - ‖w‖) * ‖z‖) ^ D.rootMultiplicity w := by
          rw [hd_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]; simp_rw [mul_pow]
      _ ≤ ∏ w ∈ D.roots.toFinset, ‖((X - C w) ^ D.rootMultiplicity w).eval z‖ := by
          gcongr with w hw
          · intro w hw
            exact pow_nonneg (mul_nonneg (sub_nonneg.mpr (hw_lt w hw).le) (norm_nonneg z)) _
          · rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
              norm_pow]
            exact pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr (hw_lt w hw).le) (norm_nonneg z))
              ((by nlinarith [norm_nonneg w] : (1 - ‖w‖) * ‖z‖ ≤ ‖z‖ - ‖w‖).trans
                (norm_sub_norm_le z w)) _
      _ = ‖D.eval z‖ := by conv_rhs => rw [hD_prod, Polynomial.eval_prod, norm_prod]
  rw [show RatFunc.eval Complex.ofRealHom z x = f.eval z / D.eval z by
      simp [RatFunc.eval, f, D, Polynomial.eval_map], norm_div]
  refine (div_le_div₀ (by positivity) hf_bound (mul_pos hCden_pos (pow_pos hz_pos d))
    hD_bound).trans_eq ?_
  nth_rw 2 [(Nat.sub_add_cancel hd_pos).symm]; rw [pow_succ]; field_simp [hCden_pos.ne', hz_pos.ne']

variable {mHat nHat : Type*} [Fintype mHat] [Fintype nHat]

/-- Continuity of `S.eval` on the complement `{z : ℂ | 1 ≤ ‖z‖}` of the open unit disk. -/
theorem StrictlyProperTransferFun.continuousOn_eval_compl_openUnitDisk
    (S : StrictlyProperTransferFun mHat nHat) : ContinuousOn S.eval {z : ℂ | 1 ≤ ‖z‖} := by
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  simp only [StrictlyProperTransferFun.eval_apply, RatFunc.eval, ← Polynomial.eval_map]
  refine ContinuousOn.div ((S.entry i j).num.map Complex.ofRealHom).continuous.continuousOn
    ((S.entry i j).denom.map Complex.ofRealHom).continuous.continuousOn fun z hz h0 ↦ ?_
  linarith [S.stable i j z ((eval_map_ofReal _ _).symm.trans h0), show (1 : ℝ) ≤ ‖z‖ from hz]

/-- Continuity of `S.eval` on `Complex.unitCircleSet`. -/
theorem StrictlyProperTransferFun.continuousOn_eval_unitCircleSet
    (S : StrictlyProperTransferFun mHat nHat) : ContinuousOn S.eval Complex.unitCircleSet :=
  S.continuousOn_eval_compl_openUnitDisk.mono fun _ hz ↦ (Complex.mem_unitCircleSet_iff.mp hz).ge

section ExteriorHardy
open scoped Matrix.Norms.Frobenius

/-- Every strictly proper stable real transfer function belongs to $h_{2,0}(\overline{\mathbb{D}}^c;
\mathbb{C}^{\hat{m} \times \hat{n}})$ under the Frobenius norm. -/
theorem StrictlyProperTransferFun.isInExtDiskHardyZero
    (S : StrictlyProperTransferFun mHat nHat) : Complex.IsInExtDiskHardyZero S.eval := by
  have hd : DifferentiableOn ℂ S.eval Complex.extUnitDisk := by
    refine differentiableOn_pi.mpr fun i ↦ differentiableOn_pi.mpr fun j ↦ ?_
    simp only [StrictlyProperTransferFun.eval_apply, RatFunc.eval, ← Polynomial.eval_map]
    refine DifferentiableOn.div ((S.entry i j).num.map Complex.ofRealHom).differentiableOn
      ((S.entry i j).denom.map Complex.ofRealHom).differentiableOn fun z hz h0 ↦ ?_
    linarith [S.stable i j z ((eval_map_ofReal _ _).symm.trans h0),
      Complex.mem_extUnitDisk_iff.mp hz]
  choose C hC using fun i j ↦ ratFunc_eval_norm_le_div (S.stable i j) (S.strictlyProper i j)
  refine Complex.isInExtDiskHardyZero_of_norm_le_div S.continuousOn_eval_compl_openUnitDisk hd
    ⟨∑ i, ∑ j, max (C i j) 0, fun z hz ↦ ?_⟩
  have hz0 : 0 < ‖z‖ := zero_lt_one.trans_le hz
  have hsq : ‖S.eval z‖ ^ 2 ≤ ((∑ i, ∑ j, max (C i j) 0) / ‖z‖) ^ 2 := by
    rw [← matrixFrobNorm_def, matrixFrobNorm_sq_eq_sum]
    simp_rw [StrictlyProperTransferFun.eval_apply]
    calc ∑ i, ∑ j, ‖RatFunc.eval Complex.ofRealHom z (S.entry i j)‖ ^ 2
        ≤ ∑ i, ∑ j, (max (C i j) 0 / ‖z‖) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _)
            ((hC i j z hz).trans (div_le_div_of_nonneg_right (le_max_left _ _) hz0.le)) 2
      _ = (∑ i, ∑ j, max (C i j) 0 ^ 2) / ‖z‖ ^ 2 := by simp_rw [div_pow, ← Finset.sum_div]
      _ ≤ (∑ i, ∑ j, max (C i j) 0) ^ 2 / ‖z‖ ^ 2 := div_le_div_of_nonneg_right
          ((Finset.sum_le_sum fun i _ ↦
            Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ le_max_right _ _).trans
            (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦
              Finset.sum_nonneg fun j _ ↦ le_max_right _ _)) (sq_nonneg _)
      _ = ((∑ i, ∑ j, max (C i j) 0) / ‖z‖) ^ 2 := (div_pow _ _ 2).symm
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- Definiteness of the $\mathcal{H}_2$ norm on $\frac{1}{z}\mathcal{R}\mathcal{H}_\infty$. -/
@[simp] theorem hardyH2Norm_eval_eq_zero_iff (S : StrictlyProperTransferFun mHat nHat) :
    hardyH2Norm S.eval = 0 ↔ S = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have hint0 : ∫ z, matrixFrobNorm (S.eval z) ^ 2 ∂Complex.unitCircleMeasure = 0 := by
      simpa [h0] using (hardyH2Norm_sq_eq_integral S.eval).symm
    have hae_eval : S.eval =ᵐ[Complex.unitCircleMeasure] 0 := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
        (integrable_unitCircleMeasure_of_continuousOn (g := fun A ↦ matrixFrobNorm A ^ 2)
          (continuous_matrixFrobNorm.pow 2) S.continuousOn_eval_unitCircleSet)).mp hint0] with z hz
      exact (matrixFrobNorm_eq_zero_iff (S.eval z)).mp
        (by dsimp at hz; nlinarith [matrixFrobNorm_nonneg (S.eval z)])
    have hext : ∀ z : ℂ, 1 < ‖z‖ → S.eval z = 0 := by
      have hH := S.isInExtDiskHardyZero
      let G := Complex.extDiskInvFlip S.eval 0
      have hG : Complex.IsInUnitDiskHardy G := by
        have h1 := hH.1.isInUnitDiskHardy_invFlip; rwa [hH.2] at h1
      have hG_ae : G =ᵐ[Complex.unitCircleMeasure] 0 := by
        filter_upwards [Complex.ae_ne_zero_unitCircleMeasure,
          Complex.ae_star_eq_inv_unitCircleMeasure,
          Complex.measurePreserving_star_unitCircleMeasure.quasiMeasurePreserving.ae_eq_comp
            hae_eval] with z hz0 hst hsz
        simpa only [G, Function.comp_apply, Pi.zero_apply,
          Complex.extDiskInvFlip_of_ne_zero _ _ hz0, hst] using hsz
      intro z hz
      have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hform := Complex.integral_inv_one_sub_mul_star_smul_unitCircleMeasure hG
        (w := z⁻¹) (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz)
      rw [← show G z⁻¹ = S.eval z by
          simp [G, Complex.extDiskInvFlip_of_ne_zero _ _ (inv_ne_zero hz0)], ← hform]
      refine integral_eq_zero_of_ae ?_; filter_upwards [hG_ae] with w hw0; simp [hw0]
    ext i j; simp only [StrictlyProperTransferFun.zero_entry, Matrix.zero_apply]
    have hnum0 : (S.entry i j).num.map Complex.ofRealHom = 0 := by
      by_contra hne
      let P : ℂ[X] := (S.entry i j).num.map Complex.ofRealHom
      let seq : ℕ → ℂ := fun n ↦ ((n + 2 : ℕ) : ℂ)
      have hinj : Function.Injective seq := fun a b hab ↦ Nat.add_right_cancel
        (Nat.cast_injective (by simpa [seq] using congrArg Complex.re hab :
          ((a + 2 : ℕ) : ℝ) = ((b + 2 : ℕ) : ℝ)))
      have hsub : Set.range seq ⊆ (P.roots.toFinset : Set ℂ) := by
        rintro _ ⟨n, rfl⟩
        have hgt : 1 < ‖seq n‖ := by
          simp only [seq, Complex.norm_natCast]; exact_mod_cast (by omega : 1 < n + 2)
        have hev0 := congrFun (congrFun (hext (seq n) hgt) i) j
        simp only [StrictlyProperTransferFun.eval_apply, RatFunc.eval, ← Polynomial.eval_map,
          Matrix.zero_apply] at hev0
        have hden0 : ((S.entry i j).denom.map Complex.ofRealHom).eval (seq n) ≠ 0 := fun hd ↦ by
          linarith [S.stable i j (seq n) ((eval_map_ofReal _ _).symm.trans hd)]
        exact Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots hne).mpr ((div_eq_zero_iff.mp hev0).resolve_right hden0))
      exact (Set.infinite_range_of_injective hinj).not_finite
        (P.roots.toFinset.finite_toSet.subset hsub)
    exact RatFunc.num_eq_zero_iff.mp
      (Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective (by simpa using hnum0))
  · rw [h0, show (0 : StrictlyProperTransferFun mHat nHat).eval = fun _ ↦ 0 from
      funext StrictlyProperTransferFun.eval_zero, hardyH2Norm_zero]

end ExteriorHardy

/-- Definiteness of the $\mathcal{H}_\infty$ norm on $\frac{1}{z}\mathcal{R}\mathcal{H}_\infty$. -/
@[simp] theorem hardyHInfNorm_eval_eq_zero_iff (S : StrictlyProperTransferFun mHat nHat) :
    hardyHInfNorm S.eval = 0 ↔ S = 0 := by
  refine ⟨fun h0 ↦ (hardyH2Norm_eval_eq_zero_iff S).mp ?_, fun h0 ↦ ?_⟩
  · have hle := hardyH2Norm_le_sqrt_min_mul_hardyHInfNorm_of_continuousOn
      S.continuousOn_eval_unitCircleSet
    rw [h0, mul_zero] at hle; exact le_antisymm hle (hardyH2Norm_nonneg S.eval)
  · rw [h0, show (0 : StrictlyProperTransferFun mHat nHat).eval = fun _ ↦ 0 from
      funext StrictlyProperTransferFun.eval_zero, hardyHInfNorm_zero]

/-- The $\mathcal{H}_\infty$ distance between two strictly proper transfer functions. -/
def distHInf (S₁ S₂ : StrictlyProperTransferFun mHat nHat) : ℝ :=
  hardyHInfNorm (fun z ↦ S₁.eval z - S₂.eval z)
/-- Definitional expansion of `distHInf`. -/
theorem distHInf_def (S₁ S₂ : StrictlyProperTransferFun mHat nHat) :
    distHInf S₁ S₂ = hardyHInfNorm (fun z ↦ S₁.eval z - S₂.eval z) := by rfl
/-- `distHInf S₁ S₂` equals `hardyHInfNorm (S₁ - S₂).eval`. -/
theorem distHInf_eq_hardyHInfNorm_sub (S₁ S₂ : StrictlyProperTransferFun mHat nHat) :
    distHInf S₁ S₂ = hardyHInfNorm (S₁ - S₂).eval := by
  simp only [distHInf_def, hardyHInfNorm_def]; congr 1; ext y; simp only [Set.mem_image]
  exact exists_congr fun z ↦ and_congr_right fun hz ↦ by
    rw [S₁.eval_sub_of_one_le_norm S₂ (Complex.mem_unitCircleSet_iff.mp hz).ge]
/-- The $\mathcal{H}_2$ distance between two strictly proper transfer functions. -/
def distH2 (S₁ S₂ : StrictlyProperTransferFun mHat nHat) : ℝ :=
  hardyH2Norm (fun z ↦ S₁.eval z - S₂.eval z)
/-- Definitional expansion of `distH2`. -/
theorem distH2_def (S₁ S₂ : StrictlyProperTransferFun mHat nHat) :
    distH2 S₁ S₂ = hardyH2Norm (fun z ↦ S₁.eval z - S₂.eval z) := by rfl
/-- `distH2 S₁ S₂` equals `hardyH2Norm (S₁ - S₂).eval`. -/
theorem distH2_eq_hardyH2Norm_sub (S₁ S₂ : StrictlyProperTransferFun mHat nHat) :
    distH2 S₁ S₂ = hardyH2Norm (S₁ - S₂).eval := by
  rw [distH2_def, hardyH2Norm_def, hardyH2Norm_def]; congr 1; refine integral_congr_ae ?_
  filter_upwards [Complex.ae_norm_eq_one_unitCircleMeasure] with z hz
  rw [S₁.eval_sub_of_one_le_norm S₂ hz.ge]

/-- Explicit `MetricSpace` structure on $\frac{1}{z}\mathcal{R}\mathcal{H}_\infty$ induced by
the $\mathcal{H}_\infty$ norm. -/
@[instance_reducible]
def hInfMetricSpace : MetricSpace (StrictlyProperTransferFun mHat nHat) where
  dist := distHInf
  dist_self S := by simp [distHInf_def]
  edist_dist _ _ := rfl
  dist_comm S₁ S₂ := by rw [distHInf_def, distHInf_def, ← hardyHInfNorm_neg]; simp only [neg_sub]
  dist_triangle S₁ S₂ S₃ := by
    rw [distHInf_def, distHInf_def, distHInf_def, show (fun z ↦ S₁.eval z - S₃.eval z) =
      fun z ↦ (S₁.eval z - S₂.eval z) + (S₂.eval z - S₃.eval z) by
      ext z i j; simp only [Matrix.sub_apply, Matrix.add_apply]; abel]
    exact hardyHInfNorm_add_le_of_continuousOn
      (S₁.continuousOn_eval_unitCircleSet.sub S₂.continuousOn_eval_unitCircleSet)
      (S₂.continuousOn_eval_unitCircleSet.sub S₃.continuousOn_eval_unitCircleSet)
  eq_of_dist_eq_zero {S₁ S₂} h := by
    rwa [distHInf_eq_hardyHInfNorm_sub, hardyHInfNorm_eval_eq_zero_iff, sub_eq_zero] at h
/-- Distance in `hInfMetricSpace` equals `distHInf`. -/
@[simp] theorem hInfMetricSpace_dist (S₁ S₂ : StrictlyProperTransferFun mHat nHat) :
    @Dist.dist _ hInfMetricSpace.toDist S₁ S₂ = distHInf S₁ S₂ := by rfl

/-- Explicit `MetricSpace` structure on $\frac{1}{z}\mathcal{R}\mathcal{H}_\infty$ induced by
the $\mathcal{H}_2$ norm. -/
@[instance_reducible]
def h2MetricSpace : MetricSpace (StrictlyProperTransferFun mHat nHat) where
  dist := distH2
  dist_self S := by simp [distH2_def]
  edist_dist _ _ := rfl
  dist_comm S₁ S₂ := by rw [distH2_def, distH2_def, ← hardyH2Norm_neg]; simp only [neg_sub]
  dist_triangle S₁ S₂ S₃ := by
    rw [distH2_def, distH2_def, distH2_def, show (fun z ↦ S₁.eval z - S₃.eval z) =
      fun z ↦ (S₁.eval z - S₂.eval z) + (S₂.eval z - S₃.eval z) by
      ext z i j; simp only [Matrix.sub_apply, Matrix.add_apply]; abel]
    exact hardyH2Norm_add_le_of_continuousOn
      (S₁.continuousOn_eval_unitCircleSet.sub S₂.continuousOn_eval_unitCircleSet)
      (S₂.continuousOn_eval_unitCircleSet.sub S₃.continuousOn_eval_unitCircleSet)
  eq_of_dist_eq_zero {S₁ S₂} h := by
    rwa [distH2_eq_hardyH2Norm_sub, hardyH2Norm_eval_eq_zero_iff, sub_eq_zero] at h
/-- Distance in `h2MetricSpace` equals `distH2`. -/
@[simp] theorem h2MetricSpace_dist (S₁ S₂ : StrictlyProperTransferFun mHat nHat) :
    @Dist.dist _ h2MetricSpace.toDist S₁ S₂ = distH2 S₁ S₂ := by rfl

end HardyMetrics

end Papers.arxiv_2207_03982
