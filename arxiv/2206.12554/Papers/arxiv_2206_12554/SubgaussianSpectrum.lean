module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lu Cheng, Benjamin Jarman, Deanna Needell,
   Elizaveta Rebrova, "On block accelerations of quantile randomized Kaczmarz for corrupted
   systems of linear equations", arXiv:2206.12554, https://arxiv.org/abs/2206.12554, DOI:
   https://doi.org/10.1088/1361-6420/aca78a. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.UniformSphere
public import Papers.arxiv_2206_12554.SpectralModel

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Group.Cover

/-!
# Subgaussian Random Matrix Spectra and Uniform-Sphere Realizations

High-probability spectral bounds and random-matrix realizations for subgaussian-type measurement
matrices in quantile-filtered Kaczmarz methods under standard Lean axioms (`arXiv:2206.12554`):
1. **Density bound & sphere models** (`\label{def:subgausstype}`): `1 / 6 ≤ D` on nonempty systems
   and `m × 3` uniform-sphere realizations (`K = 3`, `D = 1 / 2` and `1 / (2 * √3)`).
2. **Largest singular value** (`\label{thm:boundonsmax}`, Theorem 3.7): sphere-net Bernstein bound
   `‖A ω‖ ^ 2 ≤ (1 + C K^2)(m/n)` for `n ≤ m`, plus disproofs without `n ≤ m` or independence.
3. **Restricted smallest singular values** (`\label{prop:haddprop1}`, Proposition 3.5 & Corollary):
   small-ball Chernoff plus sphere-net perturbation over all `|τ| ≥ δ m`, `δ = q - β`, joint
   high-probability bounds, and sharpness counterexamples.

## Main declarations

* `IsSubgaussianType.one_div_six_le_D`, `uniformSphereProductMeasure3`,
  `uniformSphereRandomMatrix3`, `isSubgaussianType_uniformSphereRandomMatrix3_sharp`,
  `isSubgaussianType_uniformSphereRandomMatrix3`, `repeatedSphereRandomMatrix3`,
  `isSubgaussianTypeLiteral_repeatedSphereRandomMatrix3`.
* `opNorm_le_of_isCover_sphere_rowMatrix`, `subgaussianOpNormC`, `subgaussianOpNormRate`,
  `subgaussian_opNorm_sq_le_prob`, `opNorm_sq_eq_one_of_card_eq_one_hasUnitNormRows`,
  `not_subgaussian_opNorm_without_tallness`, `not_subgaussian_opNorm_of_literal_without_indep`.
* `haddockPropC1`, `haddockPropC2`, `subgaussian_restrictedMinSingularValue_ge_prob`,
  `subgaussian_restrictedMinSingularValue_ge_prob_of_exp_le`,
  `subgaussian_restrictedMinSingularValueSq_ge_prob`,
  `subgaussian_restrictedMinSingularValueSq_sub_ge_prob`,
  `subgaussian_restrictedMinSingularValueSq_sub_ge_prob_of_exp_le`,
  `subgaussian_joint_spectral_bounds_prob`, `not_haddock_prop_of_literal_without_indep`,
  `not_haddock_prop_unguarded_neg_log`.

## Source correspondence

`arxiv_new.tex` (`arXiv:2206.12554`): `\label{def:subgausstype}`,
`\label{prop:haddprop1}`, its Corollary in `\label{sec:proof_subgaus}`, `\label{thm:boundonsmax}`.

## Formalization notes

1. `\label{thm:boundonsmax}` requires `n ≤ m` (`not_subgaussian_opNorm_without_tallness`) and
   independent rows (`not_subgaussian_opNorm_of_literal_without_indep`).
2. `\label{prop:haddprop1}` prints `1 - 3 exp(C_2 δ m)` (a vacuous sign typo for
   `1 - 3 exp(-C_2 δ m)`), requires independent rows (`not_haddock_prop_of_literal_without_indep`),
   and requires `max 1 (log(D K / δ))` (`not_haddock_prop_unguarded_neg_log`).
-/

public section

namespace Papers.arxiv_2206_12554

open Matrix MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix.Norms.L2Operator NNReal ProbabilityTheory

private lemma two_div_three_le_log_two : (2 / 3 : ℝ) ≤ Real.log 2 := by
  have hexp2 : Real.exp 2 < (2 : ℝ) ^ 3 := by
    rw [show Real.exp 2 = (Real.exp 1) ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hlog := Real.log_le_log (Real.exp_pos 2) hexp2.le
  rw [Real.log_exp, Real.log_pow] at hlog; norm_num at hlog; linarith

/-! ### 1. Universal Parameter Lower Bound and Uniform-Sphere Realizations -/

section SubgaussianRealizations
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma smul_volume_mono {D D' : ℝ} (hD : D ≤ D') (n : ℕ) :
    ENNReal.ofReal (D * Real.sqrt (n : ℝ)) • (volume : Measure ℝ) ≤
      ENNReal.ofReal (D' * Real.sqrt (n : ℝ)) • volume := fun s ↦ by
  simp only [smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hD (Real.sqrt_nonneg _))) zero_le

private lemma isSubgaussianTypeLiteral_mono {m n : ℕ} {A : Ω → Matrix (Fin m) (Fin n) ℝ}
    {K K' D D' : ℝ} (h : IsSubgaussianTypeLiteral μ A K D) (hK : K ≤ K') (hD : D ≤ D') :
    IsSubgaussianTypeLiteral μ A K' D' :=
  ⟨h.K_pos.trans_le hK, h.D_pos.trans_le hD, h.measurable_entry, h.norm_rowLp,
    h.integral_entry_eq_zero, h.isotropic_rowLp,
    fun i x hx ↦ (h.subgaussian_rowLp i x hx).trans (ENNReal.ofReal_le_ofReal hK),
    fun i j ↦ (h.map_entry_le i j).trans (smul_volume_mono hD n)⟩

/-- Monotonicity of `IsSubgaussianType` in `K` and `D`. -/
theorem IsSubgaussianType.mono {m n : ℕ} {A : Ω → Matrix (Fin m) (Fin n) ℝ} {K K' D D' : ℝ}
    (h : IsSubgaussianType μ A K D) (hK : K ≤ K') (hD : D ≤ D') : IsSubgaussianType μ A K' D' := by
  exact ⟨h.K_pos.trans_le hK, h.D_pos.trans_le hD, h.measurable_entry, h.norm_rowLp,
    h.integral_entry_eq_zero, h.isotropic_rowLp,
    fun i x hx ↦ (h.subgaussian_rowLp i x hx).trans (ENNReal.ofReal_le_ofReal hK), h.indep_rowLp,
    fun i x hx ↦ (h.map_inner_le i x hx).trans (smul_volume_mono hD n)⟩

/-- Every nonempty `IsSubgaussianTypeLiteral` matrix satisfies `1 / 6 ≤ D`. -/
theorem IsSubgaussianTypeLiteral.one_div_six_le_D {m n : ℕ} {A : Ω → Matrix (Fin m) (Fin n) ℝ}
    {K D : ℝ} (h : IsSubgaussianTypeLiteral μ A K D) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (1 / 6 : ℝ) ≤ D := by
  let i₀ : Fin m := ⟨0, hm⟩; let j₀ : Fin n := ⟨0, hn⟩
  have hD_pos : 0 < D := h.D_pos; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  set Y : Ω → ℝ := fun ω ↦ A ω i₀ j₀; have hY_meas : Measurable Y := h.measurable_entry i₀ j₀
  have hiso : (n : ℝ) * ∫ ω, (Y ω) ^ 2 ∂μ = 1 := by
    have h0 := h.isotropic_rowLp i₀ (EuclideanSpace.single j₀ 1)
    have hx₀ : ‖(EuclideanSpace.single j₀ 1 : EuclideanSpace ℝ (Fin n))‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 j₀
    have hpt (ω : Ω) : ⟪Real.sqrt (n : ℝ) • (A ω).rowLp i₀, EuclideanSpace.single j₀ 1⟫_ℝ ^ 2 =
        (n : ℝ) * (Y ω) ^ 2 := by
      simp [Y, EuclideanSpace.inner_single_right, Matrix.rowLp_apply, mul_pow,
        Real.sq_sqrt hn_pos.le]
    rwa [integral_congr_ae (ae_of_all _ hpt), integral_const_mul, hx₀, one_pow] at h0
  have hY_sq_int : Integrable (fun ω ↦ (Y ω) ^ 2) μ :=
    Integrable.of_integral_ne_zero fun h0 ↦ by simp [h0] at hiso
  set R : ℝ := 1 / (4 * D * Real.sqrt (n : ℝ)); have hR_pos : 0 < R := by positivity
  set S : Set Ω := {ω | |Y ω| ≤ R}
  have hS_pre : S = Y ⁻¹' Set.Icc (-R) R := by ext ω; simp [S, abs_le]
  have hS_meas : MeasurableSet S := hS_pre ▸ measurableSet_Icc.preimage hY_meas
  have hS_map : μ S ≤ ENNReal.ofReal (1 / 2) := by
    rw [hS_pre, ← Measure.map_apply hY_meas measurableSet_Icc]
    refine (h.map_entry_le i₀ j₀ (Set.Icc (-R) R)).trans_eq ?_
    rw [smul_apply, smul_eq_mul, Real.volume_Icc, show R - -R = 2 * R by ring,
      ← ENNReal.ofReal_mul (by positivity)]; congr 1
    dsimp only [R]; field_simp [hD_pos.ne', hsqn_pos.ne']; ring
  have hS_real : μ.real S ≤ 1 / 2 := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hS_map).trans_eq
    (ENNReal.toReal_ofReal (by norm_num))
  have hSc_real : 1 / 2 ≤ μ.real Sᶜ := by linarith [probReal_compl_eq_one_sub (μ := μ) hS_meas]
  have hm0 := integral_mono ((integrable_const (R ^ 2)).indicator hS_meas.compl) hY_sq_int fun ω ↦
    by by_cases hω : ω ∈ Sᶜ
       · rw [Set.indicator_of_mem hω, ← sq_abs (Y ω)]
         exact pow_le_pow_left₀ hR_pos.le (not_le.mp hω).le 2
       · rw [Set.indicator_of_notMem hω]; exact sq_nonneg _
  rw [integral_indicator_const _ hS_meas.compl, smul_eq_mul, mul_comm] at hm0
  have hmul : 1 / (32 * D ^ 2) ≤ 1 :=
    (show (n : ℝ) * (R ^ 2 * (1 / 2)) = 1 / (32 * D ^ 2) by
      dsimp only [R]; field_simp [hD_pos.ne', hsqn_pos.ne']; rw [Real.sq_sqrt hn_pos.le]; ring) ▸
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSc_real (sq_nonneg R)) hn_pos.le).trans
      ((mul_le_mul_of_nonneg_left hm0 hn_pos.le).trans_eq hiso)
  rw [div_le_one (by positivity)] at hmul; nlinarith

/-- Every nonempty `IsSubgaussianType` matrix satisfies `1 / 6 ≤ D`. -/
theorem IsSubgaussianType.one_div_six_le_D {m n : ℕ} {A : Ω → Matrix (Fin m) (Fin n) ℝ} {K D : ℝ}
    (h : IsSubgaussianType μ A K D) (hm : 1 ≤ m) (hn : 1 ≤ n) : (1 / 6 : ℝ) ≤ D := by
  exact h.isSubgaussianTypeLiteral.one_div_six_le_D hm hn

/-- Product sample space of `m` unit vectors on `S² ⊂ EuclideanSpace ℝ (Fin 3)`. -/
abbrev uniformSphereSampleSpace3 (m : ℕ) : Type :=
  Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Product uniform probability measure on `uniformSphereSampleSpace3 m`. -/
noncomputable def uniformSphereProductMeasure3 (m : ℕ) : Measure (uniformSphereSampleSpace3 m) :=
  Measure.pi fun _ ↦ ProbabilityTheory.unitSphereUniformMeasure3
theorem uniformSphereProductMeasure3_def (m : ℕ) : uniformSphereProductMeasure3 m =
    Measure.pi fun _ ↦ ProbabilityTheory.unitSphereUniformMeasure3 := by rfl
instance isProbabilityMeasure_uniformSphereProductMeasure3 (m : ℕ) :
    IsProbabilityMeasure (uniformSphereProductMeasure3 m) := by
  rw [uniformSphereProductMeasure3_def]; infer_instance

/-- Random `m × 3` matrix whose rows are independent uniform vectors on `S² ⊂ ℝ³`. -/
noncomputable def uniformSphereRandomMatrix3 (m : ℕ) (ω : uniformSphereSampleSpace3 m) :
    Matrix (Fin m) (Fin 3) ℝ := Matrix.of fun i j ↦ (ω i : EuclideanSpace ℝ (Fin 3)) j
theorem uniformSphereRandomMatrix3_def (m : ℕ) (ω : uniformSphereSampleSpace3 m) :
    uniformSphereRandomMatrix3 m ω = .of fun i j ↦ (ω i : EuclideanSpace ℝ (Fin 3)) j := by rfl
@[simp, grind =] theorem uniformSphereRandomMatrix3_apply (m : ℕ) (ω : uniformSphereSampleSpace3 m)
    (i : Fin m) (j : Fin 3) :
    uniformSphereRandomMatrix3 m ω i j = (ω i : EuclideanSpace ℝ (Fin 3)) j := by rfl
@[simp, grind =] theorem rowLp_uniformSphereRandomMatrix3 (m : ℕ) (ω : uniformSphereSampleSpace3 m)
    (i : Fin m) : (uniformSphereRandomMatrix3 m ω).rowLp i = (ω i : EuclideanSpace ℝ (Fin 3)) := by
  ext j; simp
theorem hasUnitNormRows_uniformSphereRandomMatrix3 (m : ℕ) (ω : uniformSphereSampleSpace3 m) :
    (uniformSphereRandomMatrix3 m ω).HasUnitNormRows := by
  refine Matrix.hasUnitNormRows_iff.mpr fun i ↦ ?_
  rw [rowLp_uniformSphereRandomMatrix3]; exact norm_eq_of_mem_sphere (ω i)

/-- Degenerate `m × 3` random matrix repeating one uniform-sphere vector across all `m` rows. -/
noncomputable def repeatedSphereRandomMatrix3 (m : ℕ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : Matrix (Fin m) (Fin 3) ℝ :=
  Matrix.of fun _ j ↦ (u : EuclideanSpace ℝ (Fin 3)) j
@[simp, grind =] theorem rowLp_repeatedSphereRandomMatrix3 (m : ℕ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (i : Fin m) :
    (repeatedSphereRandomMatrix3 m u).rowLp i = (u : EuclideanSpace ℝ (Fin 3)) := by
  ext j; simp [repeatedSphereRandomMatrix3]

private lemma sphere3_rows_props {m : ℕ}
    (row : Fin m → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hmp : ∀ i, MeasurePreserving (row i) μ ProbabilityTheory.unitSphereUniformMeasure3) :
    let A : Ω → Matrix (Fin m) (Fin 3) ℝ := fun ω ↦ .of fun i j ↦ (row i ω : EuclideanSpace ℝ _) j
    (∀ i j, Measurable fun ω ↦ A ω i j) ∧ (∀ ω i, ‖(A ω).rowLp i‖ = 1) ∧
      (∀ i j, ∫ ω, A ω i j ∂μ = 0) ∧
      (∀ i x, ∫ ω, ⟪Real.sqrt ((3 : ℕ) : ℝ) • (A ω).rowLp i, x⟫_ℝ ^ 2 ∂μ = ‖x‖ ^ 2) ∧
      (∀ i x, ‖x‖ = 1 → MeasureTheory.eLuxemburgNorm (ProbabilityTheory.expPowerYoung 2)
        (fun ω ↦ ⟪Real.sqrt ((3 : ℕ) : ℝ) • (A ω).rowLp i, x⟫_ℝ) μ ≤ ENNReal.ofReal 3) ∧
      (∀ i x, ‖x‖ = 1 → Measure.map (fun ω ↦ ⟪(A ω).rowLp i, x⟫_ℝ) μ ≤
        ENNReal.ofReal ((1 / (2 * Real.sqrt 3)) * Real.sqrt ((3 : ℕ) : ℝ)) • volume) := by
  intro A
  have hmeas (i : Fin m) (j : Fin 3) : Measurable fun ω ↦ A ω i j :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp continuous_subtype_val).measurable.comp
      (hmp i).measurable
  have hrow (ω : Ω) (i : Fin m) : (A ω).rowLp i = (row i ω : EuclideanSpace ℝ (Fin 3)) := by
    ext j; simp [A]
  have hnorm (ω : Ω) (i : Fin m) : ‖(A ω).rowLp i‖ = 1 := by
    rw [hrow]; exact norm_eq_of_mem_sphere (row i ω)
  have hexp13 : Real.exp (1 / 3 : ℝ) ≤ 2 := (Real.exp_le_exp.mpr
    (by linarith [two_div_three_le_log_two] : (1 / 3 : ℝ) ≤ Real.log 2)).trans_eq
    (Real.exp_log two_pos)
  refine ⟨hmeas, hnorm, fun i j ↦ ?_, ?_, fun i x hx ↦ ?_, fun i x hx ↦ ?_⟩
  · have hc : Continuous fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ProbabilityTheory.unitSphereCoordVec3 u j :=
      (PiLp.continuous_apply 2 _ j).comp continuous_subtype_val
    simp_rw [show ∀ ω, A ω i j = ProbabilityTheory.unitSphereCoordVec3 (row i ω) j from
      fun _ ↦ rfl, ← integral_map (hmp i).measurable.aemeasurable hc.aestronglyMeasurable,
      (hmp i).map_eq]; exact ProbabilityTheory.integral_unitSphereCoordVec3 j
  · refine (isotropic_rowLp_iff_integral_mul_entry μ hmeas hnorm).mpr fun i j k ↦ ?_
    let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ := fun u ↦
      (Real.sqrt 3 • ProbabilityTheory.unitSphereCoordVec3 u) j *
        (Real.sqrt 3 • ProbabilityTheory.unitSphereCoordVec3 u) k
    have hg : Continuous g :=
      ((continuous_const.mul ((PiLp.continuous_apply 2 _ j).comp continuous_subtype_val)).mul
        (continuous_const.mul ((PiLp.continuous_apply 2 _ k).comp continuous_subtype_val)))
    rw [Nat.cast_ofNat]
    simp_rw [show ∀ ω, Real.sqrt 3 * A ω i j * (Real.sqrt 3 * A ω i k) = g (row i ω) from
      fun _ ↦ rfl, ← integral_map (hmp i).measurable.aemeasurable hg.aestronglyMeasurable,
      (hmp i).map_eq]
    exact ProbabilityTheory.integral_mul_sqrt_three_smul_unitSphereCoordVec3 j k
  · set Z : Ω → ℝ := fun ω ↦ ⟪Real.sqrt (3 : ℝ) • (A ω).rowLp i, x⟫_ℝ
    have hZ_meas : Measurable Z := (continuous_id.inner continuous_const).measurable.comp <|
      (continuous_const_smul (Real.sqrt (3 : ℝ))).measurable.comp
        (by simp_rw [hrow]; exact measurable_subtype_coe.comp (hmp i).measurable)
    rw [Nat.cast_ofNat, show ENNReal.ofReal (3 : ℝ) = ((3 : ℝ≥0) : ℝ≥0∞) by norm_num,
      MeasureTheory.eLuxemburgNorm_le_coe_iff
        (ProbabilityTheory.isYoungFunction_expPowerYoung one_le_two) hZ_meas.aestronglyMeasurable
        (by norm_num)]
    refine (lintegral_mono (g := fun _ ↦ (1 : ℝ≥0∞)) fun ω ↦ ?_).trans
      (by rw [lintegral_const, measure_univ, mul_one])
    have hZ_le : |Z ω| ≤ Real.sqrt 3 := by
      simpa [Z, real_inner_smul_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), hnorm ω i, hx]
        using mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ((A ω).rowLp i) x)
          (Real.sqrt_nonneg 3)
    have hdiv_sq : (|Z ω| / 3) ^ (2 : ℝ) ≤ 1 / 3 := by
      rw [Real.rpow_two, div_pow]
      linarith [(pow_le_pow_left₀ (abs_nonneg _) hZ_le 2).trans_eq (Real.sq_sqrt (by norm_num))]
    rw [ProbabilityTheory.expPowerYoung_apply, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs,
      NNReal.coe_ofNat, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.exp_le_exp.mpr hdiv_sq, hexp13])
  · let φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
      fun u ↦ ⟪x, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ
    have hφ : Measurable φ :=
      (continuous_const.inner continuous_id).measurable.comp measurable_subtype_coe
    rw [Nat.cast_ofNat, show (fun ω ↦ ⟪(A ω).rowLp i, x⟫_ℝ) = φ ∘ row i by
      ext ω; simp [hrow, φ, real_inner_comm], ← Measure.map_map hφ (hmp i).measurable,
      (hmp i).map_eq, ProbabilityTheory.unitSphereUniformMeasure3_def,
      ProbabilityTheory.map_inner_uniformSphereMeasure_of_finrank_eq_three (by simp) hx,
      ProbabilityTheory.uniformMeasure_eq_cond_Icc, ProbabilityTheory.cond, Real.volume_Icc]
    have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [show (ENNReal.ofReal (1 - (-1 : ℝ)))⁻¹ =
        ENNReal.ofReal ((1 / (2 * Real.sqrt 3)) * Real.sqrt 3) by
      rw [show (1 : ℝ) - (-1 : ℝ) = 2 by norm_num,
        show (1 / (2 * Real.sqrt 3)) * Real.sqrt 3 = (2 : ℝ)⁻¹ by field_simp [hsq3],
        ENNReal.ofReal_inv_of_pos two_pos]]
    intro s; simp only [smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (Measure.restrict_le_self (s := Set.Icc (-1 : ℝ) 1) s) zero_le

/-- Sharp `IsSubgaussianType` realization for `uniformSphereRandomMatrix3 m` (`D = 1/(2 * √3)`). -/
theorem isSubgaussianType_uniformSphereRandomMatrix3_sharp (m : ℕ) :
    IsSubgaussianType (uniformSphereProductMeasure3 m) (uniformSphereRandomMatrix3 m)
      3 (1 / (2 * Real.sqrt 3)) := by
  have hmp (i : Fin m) : MeasurePreserving (Function.eval i) (uniformSphereProductMeasure3 m)
      ProbabilityTheory.unitSphereUniformMeasure3 := by
    rw [uniformSphereProductMeasure3_def]
    exact measurePreserving_eval (μ := fun _ : Fin m ↦ ProbabilityTheory.unitSphereUniformMeasure3)
      i
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    sphere3_rows_props (μ := uniformSphereProductMeasure3 m) Function.eval hmp
  refine ⟨by norm_num, by positivity, h1, h2, h3, h4, h5, ?_, h6⟩
  rw [uniformSphereProductMeasure3_def, show (fun (i : Fin m) (ω : uniformSphereSampleSpace3 m) ↦
    (uniformSphereRandomMatrix3 m ω).rowLp i) = fun i ω ↦ (ω i : EuclideanSpace ℝ (Fin 3)) by
      ext i ω j; simp]
  exact ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_subtype_coe.aemeasurable

/-- Standard `IsSubgaussianType` realization for `uniformSphereRandomMatrix3 m` (`D = 1 / 2`). -/
theorem isSubgaussianType_uniformSphereRandomMatrix3 (m : ℕ) :
    IsSubgaussianType (uniformSphereProductMeasure3 m) (uniformSphereRandomMatrix3 m)
      3 (1 / 2) := by
  have h1 : (1 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num)
  exact (isSubgaussianType_uniformSphereRandomMatrix3_sharp m).mono le_rfl
    (div_le_div_of_nonneg_left zero_le_one two_pos (by linarith))

/-- `repeatedSphereRandomMatrix3 m` satisfies `IsSubgaussianTypeLiteral` (`K = 3, D = 1 / 2`). -/
theorem isSubgaussianTypeLiteral_repeatedSphereRandomMatrix3 (m : ℕ) :
    IsSubgaussianTypeLiteral ProbabilityTheory.unitSphereUniformMeasure3
      (repeatedSphereRandomMatrix3 m) 3 (1 / 2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sphere3_rows_props
    (μ := ProbabilityTheory.unitSphereUniformMeasure3) (fun _ : Fin m ↦ id) fun _ ↦ .id _
  have hsq : (1 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num)
  refine isSubgaussianTypeLiteral_mono (K := 3) (D := 1 / (2 * Real.sqrt 3))
    ⟨by norm_num, by positivity, h1, h2, h3, h4, h5, fun i j ↦ ?_⟩ le_rfl
    (div_le_div_of_nonneg_left zero_le_one two_pos (by linarith))
  rw [show (fun u ↦ repeatedSphereRandomMatrix3 m u i j) =
    fun u ↦ ⟪(repeatedSphereRandomMatrix3 m u).rowLp i, EuclideanSpace.single j (1 : ℝ)⟫_ℝ by
      ext u; simp [repeatedSphereRandomMatrix3, EuclideanSpace.inner_single_right]]
  exact h6 i _ ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 j)

end SubgaussianRealizations

/-! ### 2. Subgaussian Largest Singular Value Bound (`\label{thm:boundonsmax}`) -/

section SubgaussianOpNorm
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **One-sided Euclidean sphere-net operator-norm bound** (`η < 1`). -/
theorem opNorm_le_of_isCover_sphere_rowMatrix {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) {η : NNReal}
    (hη : (η : ℝ) < 1) {N : Finset (EuclideanSpace ℝ (Fin n))}
    (hcover : Metric.IsCover η (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (N : Set _))
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hN : ∀ u ∈ N, ‖B.toEuclideanLin u‖ ≤ M₀) :
    ‖B‖ ≤ (1 - (η : ℝ))⁻¹ * M₀ := by
  have h1η : 0 < 1 - (η : ℝ) := sub_pos.mpr hη
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [B.l2_opNorm_eq_singularValues_zero, B.toEuclideanLin.singularValues_of_finrank_le (by simp)]
    positivity
  · let i₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨0, by simpa using hn_pos⟩
    obtain ⟨v, hv_mem, hBv⟩ : ∃ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖B.toEuclideanLin v‖ = ‖B‖ := ⟨B.toEuclideanLin.rightSingularBasis i₀,
      by simp [B.toEuclideanLin.rightSingularBasis.norm_eq_one i₀],
      B.l2_opNorm_eq_singularValues_zero ▸ B.toEuclideanLin.norm_apply_rightSingularBasis i₀⟩
    obtain ⟨u, huN, hvu⟩ := hcover.exists_norm_sub_le hv_mem
    have hstep : ‖B‖ ≤ M₀ + ‖B‖ * (η : ℝ) := calc
      ‖B‖ = ‖B.toEuclideanLin u + B.toEuclideanLin (v - u)‖ := by
          rw [← hBv, ← map_add, add_sub_cancel]
      _ ≤ M₀ + ‖B‖ * (η : ℝ) := ((norm_add_le _ _).trans (add_le_add (hN u (Finset.mem_coe.mp huN))
          (B.l2_opNorm_mulVec (v - u)))).trans (by gcongr)
    have hmul : (1 - (η : ℝ)) * ‖B‖ ≤ M₀ := by linarith
    rwa [← le_div_iff₀' h1η, div_eq_inv_mul] at hmul

/-- Explicit upper-tail constant `C = 433` for the largest singular value bound
(`\label{thm:boundonsmax}`). -/
noncomputable def subgaussianOpNormC : ℝ := 433
theorem subgaussianOpNormC_def : subgaussianOpNormC = 433 := by rfl

/-- Explicit exponential rate constant `c = 1` for the largest singular value bound
(`\label{thm:boundonsmax}`). -/
noncomputable def subgaussianOpNormRate : ℝ := 1
theorem subgaussianOpNormRate_def : subgaussianOpNormRate = 1 := by rfl

private lemma exists_measurableSet_opNorm_sq_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hnm : n ≤ m)
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} {K D : ℝ} (h : IsSubgaussianType μ A K D) :
    ∃ Bad : Set Ω, MeasurableSet Bad ∧ μ.real Bad ≤ 2 * Real.exp (-subgaussianOpNormRate * m) ∧
      ∀ ω ∈ Badᶜ, ‖A ω‖ ^ 2 ≤ (1 + subgaussianOpNormC * K ^ 2) * ((m : ℝ) / (n : ℝ)) := by
  have hK_pos : 0 < K := h.K_pos; have hK2_ge : 1 ≤ K ^ 2 := by have := h.one_le_K hm hn; nlinarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let η : NNReal := 1 / 4; have hη_coe : (η : ℝ) = 1 / 4 := by norm_num [η]
  obtain ⟨N, hN_sub, hN_cov, hN_card⟩ :=
    ProbabilityTheory.exists_finset_isCover_sphere_euclideanSpace n (by norm_num [η] : η ≠ 0)
  have hN_card_m : (N.card : ℝ) ≤ 9 ^ m := hN_card.trans
    ((by rw [hη_coe]; norm_num : (1 + 2 / (η : ℝ)) ^ n = 9 ^ n).trans_le
      (pow_le_pow_right₀ (by norm_num) hnm))
  let Z (u : EuclideanSpace ℝ (Fin n)) (i : Fin m) (ω : Ω) : ℝ :=
    ⟪Real.sqrt (n : ℝ) • (A ω).rowLp i, u⟫_ℝ
  let X (u : EuclideanSpace ℝ (Fin n)) (i : Fin m) (ω : Ω) : ℝ := (Z u i ω) ^ 2 - 1
  let badU (u : EuclideanSpace ℝ (Fin n)) : Set Ω :=
    {ω | 216 * K ^ 2 ≤ |(m : ℝ)⁻¹ * ∑ i : Fin m, X u i ω|}
  have hZ_meas (u : EuclideanSpace ℝ (Fin n)) (i : Fin m) : Measurable (Z u i) := by
    rw [show Z u i = fun ω ↦ Real.sqrt (n : ℝ) * ⟪(A ω).rowLp i, u⟫_ℝ from
      funext fun _ ↦ real_inner_smul_left _ _ _]; exact (h.measurable_inner_rowLp i u).const_mul _
  have hX_meas (u : EuclideanSpace ℝ (Fin n)) (i : Fin m) : Measurable (X u i) :=
    ((hZ_meas u i).pow_const 2).sub measurable_const
  have hbadU_prob {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ N) :
      μ.real (badU u) ≤ 2 * Real.exp (-(4 * (m : ℝ))) := by
    have hu_norm : ‖u‖ = 1 := norm_eq_of_mem_sphere ⟨u, hN_sub hu⟩
    have hindep : ProbabilityTheory.iIndepFun (X u) μ :=
      h.indep_rowLp.comp (fun _ r ↦ ⟪Real.sqrt (n : ℝ) • r, u⟫_ℝ ^ 2 - 1) fun _ ↦
        (((continuous_id.inner continuous_const).comp (continuous_const_smul _)).pow 2).sub
          continuous_const |>.measurable
    have hmean (i : Fin m) : ∫ ω, X u i ω ∂μ = 0 := by
      have hZ2_eq : ∫ ω, (Z u i ω) ^ 2 ∂μ = 1 := by simpa [Z, hu_norm] using h.isotropic_rowLp i u
      rw [show X u i = fun ω ↦ (Z u i ω) ^ 2 - 1 from rfl, integral_sub
        (Integrable.of_integral_ne_zero (by rw [hZ2_eq]; exact one_ne_zero)) (integrable_const 1),
        hZ2_eq]; simp
    have horlicz (i : Fin m) : MeasureTheory.eLuxemburgNorm (ProbabilityTheory.expPowerYoung 1)
        (X u i) μ ≤ ENNReal.ofReal (3 * K ^ 2) := by
      have hsub := h.subgaussian_rowLp i u hu_norm
      have hm1 := (ProbabilityTheory.eLuxemburgNorm_expPowerYoung_one_mul_le (μ := μ)
        (hZ_meas u i).aestronglyMeasurable (hZ_meas u i).aestronglyMeasurable).trans
        (mul_le_mul hsub hsub zero_le zero_le)
      rw [← ENNReal.ofReal_mul hK_pos.le] at hm1
      have hconst_le : MeasureTheory.eLuxemburgNorm (ProbabilityTheory.expPowerYoung 1)
          (fun _ : Ω ↦ (-1 : ℝ)) μ ≤ ENNReal.ofReal 2 :=
        (ProbabilityTheory.eLuxemburgNorm_expPowerYoung_one_const (μ := μ) (-1)).trans <|
          ENNReal.ofReal_le_ofReal <| by
            rw [abs_neg, abs_one, div_le_iff₀ (Real.log_pos one_lt_two)]
            linarith [two_div_three_le_log_two]
      rw [show X u i = (fun ω ↦ (Z u i ω) ^ 2) + fun _ ↦ (-1 : ℝ) by
        ext ω; simp [X, sub_eq_add_neg]]
      exact ((MeasureTheory.eLuxemburgNorm_add_le
        (ProbabilityTheory.isYoungFunction_expPowerYoung le_rfl)
        ((hZ_meas u i).pow_const 2).aestronglyMeasurable aestronglyMeasurable_const).trans
        (add_le_add (by simpa only [sq] using hm1) hconst_le)).trans
        ((ENNReal.ofReal_add (sq_nonneg K) zero_le_two).symm.trans_le
          (ENNReal.ofReal_le_ofReal (by linarith)))
    have hbern := ProbabilityTheory.bernstein_orliczPsi1_tail_le hm (by positivity)
      (show 0 < 4 * (m : ℝ) by positivity) hindep (fun i ↦ (hX_meas u i).aestronglyMeasurable)
      hmean horlicz
    have hconst_eq : 12 * (3 * K ^ 2) *
        (Real.sqrt (4 * (m : ℝ) / (m : ℝ)) + 4 * (m : ℝ) / (m : ℝ)) = 216 * K ^ 2 := by
      rw [mul_div_cancel_right₀ 4 hm_pos.ne', show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq zero_le_two]; ring
    simpa only [badU, hconst_eq] using hbern
  set Bad : Set Ω := ⋃ u ∈ N, badU u
  have hBad_prob : μ.real Bad ≤ 2 * Real.exp (-subgaussianOpNormRate * (m : ℝ)) := by
    have h9_le : (9 : ℝ) ≤ Real.exp 3 := by
      have h1 := pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9] : (2.71 : ℝ) < Real.exp 1)
        (by norm_num) (by norm_num : 3 ≠ 0)
      linarith [show (Real.exp 1) ^ 3 = Real.exp 3 by rw [← Real.exp_nat_mul]; norm_num,
        show (9 : ℝ) < (2.71 : ℝ) ^ 3 by norm_num]
    have hpow_le : (9 : ℝ) ^ m ≤ Real.exp (3 * (m : ℝ)) := (pow_le_pow_left₀ (by norm_num) h9_le
      m).trans_eq ((Real.exp_nat_mul 3 m).symm.trans (by ring_nf))
    refine (measureReal_biUnion_finset_le N badU).trans
      ((Finset.sum_le_sum fun _ hu ↦ hbadU_prob hu).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (hN_card_m.trans hpow_le) (by positivity)).trans_eq <| by
      rw [subgaussianOpNormRate_def, mul_comm _ (2 * _), mul_assoc, ← Real.exp_add]; congr 2; ring
  refine ⟨Bad, N.measurableSet_biUnion fun u _ ↦ measurableSet_Ici.preimage
    (continuous_abs.measurable.comp
      ((Finset.measurable_sum Finset.univ fun i _ ↦ hX_meas u i).const_mul _)),
    hBad_prob, fun ω hω ↦ ?_⟩
  have hu_bound : ∀ u ∈ N,
      ‖(A ω).toEuclideanLin u‖ ≤ Real.sqrt ((1 + 216 * K ^ 2) * ((m : ℝ) / (n : ℝ))) :=
    fun u hu ↦ by
      have hmul := mul_le_mul_of_nonneg_left ((le_abs_self _).trans
        (not_le.mp fun hm0 ↦ hω (Set.mem_biUnion hu hm0)).le) hm_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul] at hmul
      have hsum_Z : ∑ i : Fin m, (Z u i ω) ^ 2 = (m : ℝ) + ∑ i : Fin m, X u i ω := by
        simp_rw [show ∀ i, (Z u i ω) ^ 2 = 1 + X u i ω from fun _ ↦ by simp [X],
          Finset.sum_add_distrib]; simp
      have hnorm_sq : (n : ℝ) * ‖(A ω).toEuclideanLin u‖ ^ 2 = ∑ i : Fin m, (Z u i ω) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [toEuclideanLin_apply_eq_inner_rowLp, Real.norm_eq_abs, sq_abs]
        simp [Z, real_inner_smul_left, mul_pow, Real.sq_sqrt hn_pos.le]
      refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
      rw [Real.sq_sqrt (by positivity), mul_div_assoc', le_div_iff₀ hn_pos]; linarith
  have hop_sq := pow_le_pow_left₀ (norm_nonneg _) (opNorm_le_of_isCover_sphere_rowMatrix (A ω)
    (by rw [hη_coe]; norm_num) hN_cov (Real.sqrt_nonneg _) hu_bound) 2
  rw [hη_coe, mul_pow, Real.sq_sqrt (by positivity), ← mul_assoc] at hop_sq
  exact hop_sq.trans (mul_le_mul_of_nonneg_right (by rw [subgaussianOpNormC_def]; nlinarith)
    (by positivity))

/-- **Subgaussian largest singular value bound** (`\label{thm:boundonsmax}`, Theorem 3.7). -/
theorem subgaussian_opNorm_sq_le_prob {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hnm : n ≤ m)
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} {K D : ℝ} (h : IsSubgaussianType μ A K D) :
    1 - 2 * Real.exp (-subgaussianOpNormRate * (m : ℝ)) ≤
      μ.real {ω | ‖A ω‖ ^ 2 ≤ (1 + subgaussianOpNormC * K ^ 2) * ((m : ℝ) / (n : ℝ))} := by
  obtain ⟨Bad, hBad_meas, hBad_prob, hBad_good⟩ := exists_measurableSet_opNorm_sq_le hm hn hnm h
  have hcompl : 1 - 2 * Real.exp (-subgaussianOpNormRate * (m : ℝ)) ≤ μ.real Badᶜ := by
    rw [probReal_compl_eq_one_sub hBad_meas]; linarith
  exact hcompl.trans (measureReal_mono hBad_good)

private lemma one_le_opNorm_sq_of_hasUnitNormRows {m n : ℕ} (hm : 1 ≤ m)
    {B : Matrix (Fin m) (Fin n) ℝ} (hB : B.HasUnitNormRows) : 1 ≤ ‖B‖ ^ 2 := by
  let i₀ : Fin m := ⟨0, hm⟩; let x : EuclideanSpace ℝ (Fin n) := B.rowLp i₀
  have hx : ‖x‖ = 1 := Matrix.hasUnitNormRows_iff.mp hB i₀
  have h1 : 1 ≤ ‖B.toEuclideanLin x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, show (1 : ℝ) = ‖(B.toEuclideanLin x) i₀‖ ^ 2 by
      rw [toEuclideanLin_apply_eq_inner_rowLp, show B.rowLp i₀ = x from rfl,
        real_inner_self_eq_norm_sq, hx, one_pow, norm_one, one_pow]]
    exact Finset.single_le_sum (f := fun i : Fin m ↦ ‖(B.toEuclideanLin x) i‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
  exact h1.trans ((pow_le_pow_left₀ (norm_nonneg _) (B.l2_opNorm_mulVec x) 2).trans_eq
    (by rw [hx, mul_one]))

/-- Every `1 × n` matrix with unit-norm rows satisfies `‖B‖ ^ 2 = 1`. -/
theorem opNorm_sq_eq_one_of_card_eq_one_hasUnitNormRows {n : ℕ} {B : Matrix (Fin 1) (Fin n) ℝ}
    (hB : B.HasUnitNormRows) : ‖B‖ ^ 2 = 1 := by
  refine le_antisymm ?_ (one_le_opNorm_sq_of_hasUnitNormRows le_rfl hB)
  exact (pow_le_pow_left₀ (norm_nonneg _) B.opNorm_le_frobLp 2).trans_eq (by simp [hB.frobLp_sq])

/-- **Necessity of tallness (`n ≤ m`) in Theorem 3.7** on `uniformSphereRandomMatrix3 1`. -/
theorem not_subgaussian_opNorm_without_tallness {C c : ℝ} (hC : C < 2 / 9) (hc : Real.log 2 < c) :
    IsSubgaussianType (uniformSphereProductMeasure3 1) (uniformSphereRandomMatrix3 1) 3 (1 / 2) ∧
      (∀ ω, ‖uniformSphereRandomMatrix3 1 ω‖ ^ 2 = 1) ∧ (uniformSphereProductMeasure3 1).real
        {ω | ‖uniformSphereRandomMatrix3 1 ω‖ ^ 2 ≤ (1 + C * 3 ^ 2) * ((1 : ℝ) / 3)} <
        1 - 2 * Real.exp (-c * (1 : ℝ)) := by
  have hall (ω : uniformSphereSampleSpace3 1) : ‖uniformSphereRandomMatrix3 1 ω‖ ^ 2 = 1 :=
    opNorm_sq_eq_one_of_card_eq_one_hasUnitNormRows (hasUnitNormRows_uniformSphereRandomMatrix3 1 ω)
  refine ⟨isSubgaussianType_uniformSphereRandomMatrix3 1, hall, ?_⟩
  rw [show {ω | ‖uniformSphereRandomMatrix3 1 ω‖ ^ 2 ≤ (1 + C * 3 ^ 2) * ((1 : ℝ) / 3)} = ∅ by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, hall ω]; linarith,
    measureReal_empty, mul_one]
  have hlt : -c < Real.log (1 / 2) := by
    rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub]; linarith
  linarith [(Real.exp_lt_exp.mpr hlt).trans_eq (Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2))]

private lemma opNorm_sq_repeatedSphereRandomMatrix3 (m : ℕ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ‖repeatedSphereRandomMatrix3 m u‖ ^ 2 = (m : ℝ) := by
  have hu : ‖(u : EuclideanSpace ℝ (Fin 3))‖ = 1 := norm_eq_of_mem_sphere u
  have hnorm_row : (repeatedSphereRandomMatrix3 m u).HasUnitNormRows :=
    Matrix.hasUnitNormRows_iff.mpr fun _ ↦ by rw [rowLp_repeatedSphereRandomMatrix3]; exact hu
  refine le_antisymm ((pow_le_pow_left₀ (norm_nonneg _)
    (repeatedSphereRandomMatrix3 m u).opNorm_le_frobLp 2).trans_eq (by simp [hnorm_row.frobLp_sq]))
    ?_
  have hval : ‖(repeatedSphereRandomMatrix3 m u).toEuclideanLin (u : EuclideanSpace ℝ _)‖ ^ 2 =
      (m : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [toEuclideanLin_apply_eq_inner_rowLp, rowLp_repeatedSphereRandomMatrix3,
      real_inner_self_eq_norm_sq, hu, one_pow, norm_one, one_pow]; simp
  exact hval.symm.trans_le ((pow_le_pow_left₀ (norm_nonneg _)
    ((repeatedSphereRandomMatrix3 m u).l2_opNorm_mulVec _) 2).trans_eq (by rw [hu, mul_one]))

/-- **Necessity of row independence in Theorem 3.7 even when `n ≤ m`**. -/
theorem not_subgaussian_opNorm_of_literal_without_indep {C c : ℝ} (hC : C < 2 / 9) (hc : 0 < c) :
    ∃ m : ℕ, 3 ≤ m ∧ IsSubgaussianTypeLiteral ProbabilityTheory.unitSphereUniformMeasure3
      (repeatedSphereRandomMatrix3 m) 3 (1 / 2) ∧ ProbabilityTheory.unitSphereUniformMeasure3.real
        {u | ‖repeatedSphereRandomMatrix3 m u‖ ^ 2 ≤ (1 + C * 3 ^ 2) * ((m : ℝ) / 3)} <
      1 - 2 * Real.exp (-c * (m : ℝ)) := by
  let m : ℕ := max 3 (Nat.ceil (1 / c) + 1)
  have hm3 : 3 ≤ m := le_max_left _ _; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hcm_gt : 1 < c * (m : ℝ) := ((div_lt_iff₀ hc).mp ((Nat.le_ceil (1 / c)).trans_lt
    (lt_of_lt_of_le (lt_add_one _) (by exact_mod_cast le_max_right 3 _)))).trans_eq (mul_comm _ _)
  refine ⟨m, hm3, isSubgaussianTypeLiteral_repeatedSphereRandomMatrix3 m, ?_⟩
  rw [show {u | ‖repeatedSphereRandomMatrix3 m u‖ ^ 2 ≤ (1 + C * 3 ^ 2) * ((m : ℝ) / 3)} = ∅ by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      opNorm_sq_repeatedSphereRandomMatrix3 m u]; nlinarith, measureReal_empty]
  have h2 : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith [Real.exp_one_gt_d9]
  linarith [Real.exp_lt_exp.mpr (by linarith : -c * (m : ℝ) < -1)]

end SubgaussianOpNorm

/-! ### 3. Restricted Minimum Singular Value Bounds (`\label{prop:haddprop1}` & Corollary) -/

section RestrictedMinSingularValueSubgaussian
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Explicit aspect-ratio constant `C_1 = 288` in `\label{prop:haddprop1}`. -/
noncomputable def haddockPropC1 : ℝ := 288
theorem haddockPropC1_def : haddockPropC1 = 288 := by rfl

/-- Explicit exponential decay constant `C_2 = 1 / 24` in `\label{prop:haddprop1}`. -/
noncomputable def haddockPropC2 : ℝ := 1 / 24
theorem haddockPropC2_def : haddockPropC2 = 1 / 24 := by rfl

private lemma smallBall_chernoff_tail_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} {K D δ : ℝ} (h : IsSubgaussianType μ A K D) (hδ0 : 0 < δ)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    let t : ℝ := δ / (8 * D * Real.sqrt (n : ℝ))
    let I : Fin m → Ω → ℝ := fun i ω ↦ if |⟪(A ω).rowLp i, u⟫_ℝ| ≤ t then 1 else 0
    MeasurableSet {ω | (δ / 2) * (m : ℝ) < ∑ i : Fin m, I i ω} ∧
      μ.real {ω | (δ / 2) * (m : ℝ) < ∑ i : Fin m, I i ω} ≤ Real.exp (-(1 / 12) * δ * m) := by
  intro t I; have hD_pos : 0 < D := h.D_pos; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have ht_pos : 0 < t := by positivity
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun r ↦ if |⟪r, u⟫_ℝ| ≤ t then 1 else 0
  have hg_meas : Measurable g := Measurable.ite (measurableSet_le
    (continuous_abs.comp (continuous_id.inner continuous_const)).measurable measurable_const)
    measurable_const measurable_const
  have hI_meas (i : Fin m) : Measurable (I i) := hg_meas.comp (h.measurable_rowLp i)
  have hE_meas : MeasurableSet {ω | (δ / 2) * (m : ℝ) < ∑ i : Fin m, I i ω} :=
    measurableSet_Ioi.preimage (Finset.measurable_sum Finset.univ fun i _ ↦ hI_meas i)
  let F : Fin m → Ω → ℝ := fun i ω ↦ Real.exp (Real.log 2 * I i ω)
  have hF_indep : ProbabilityTheory.iIndepFun F μ := h.indep_rowLp.comp
    (fun _ r ↦ Real.exp (Real.log 2 * g r)) fun _ ↦ Real.continuous_exp.measurable.comp
      (hg_meas.const_mul _)
  have hF_meas (i : Fin m) : Measurable (F i) :=
    Real.continuous_exp.measurable.comp ((hI_meas i).const_mul _)
  have hF_int_le (i : Fin m) : ∫ ω, F i ω ∂μ ≤ Real.exp (δ / 4) := by
    let Si : Set Ω := {ω | |⟪(A ω).rowLp i, u⟫_ℝ| ≤ t}
    have hSi_meas : MeasurableSet Si :=
      measurableSet_Iic.preimage (continuous_abs.measurable.comp (h.measurable_inner_rowLp i u))
    have hF_eq (ω : Ω) : F i ω = 1 + Si.indicator (fun _ ↦ (1 : ℝ)) ω := by
      by_cases hc : |⟪(A ω).rowLp i, u⟫_ℝ| ≤ t <;>
        simp [F, I, Si, hc, Real.exp_log two_pos]; norm_num
    have h1 : ∫ ω, F i ω ∂μ = 1 + μ.real Si := by
      rw [integral_congr_ae (ae_of_all _ hF_eq), integral_add (integrable_const 1)
        ((integrable_const 1).indicator hSi_meas), integral_const,
        integral_indicator_const _ hSi_meas]; simp
    have hSi_le : μ.real Si ≤ δ / 4 := (h.measureReal_abs_inner_le i hu ht_pos.le).trans_eq <| by
      dsimp only [t]; field_simp [hD_pos.ne', hsqn_pos.ne']; ring
    linarith [Real.add_one_le_exp (δ / 4)]
  have hprod_int : ∫ ω, (∏ i : Fin m, F i ω) ∂μ ≤ Real.exp ((δ / 4) * (m : ℝ)) := by
    rw [hF_indep.integral_fun_prod_eq_prod_integral fun i ↦ (hF_meas i).aestronglyMeasurable]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ Real.exp_nonneg _)
      fun i _ ↦ hF_int_le i).trans_eq (by simp [← Real.exp_nat_mul]; ring_nf)
  have hprod_intble : Integrable (fun ω ↦ ∏ i : Fin m, F i ω) μ := Integrable.of_bound
    (Finset.measurable_prod Finset.univ fun i _ ↦ hF_meas i).aestronglyMeasurable (2 ^ m) <|
    ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _)]
      refine (Finset.prod_le_prod₀ (g := fun _ ↦ (2 : ℝ)) (fun _ _ ↦ Real.exp_nonneg _)
        fun i _ ↦ ?_).trans_eq (by simp)
      by_cases hω : |⟪(A ω).rowLp i, u⟫_ℝ| ≤ t <;> simp [I, hω, Real.exp_log two_pos]
  set E : Set Ω := {ω | (δ / 2) * (m : ℝ) < ∑ i : Fin m, I i ω}
  set L : ℝ := Real.exp (Real.log 2 * ((δ / 2) * (m : ℝ)))
  have hm0 := integral_mono ((integrable_const L).indicator hE_meas) hprod_intble fun ω ↦ by
    simp only [F, ← Real.exp_sum, ← Finset.mul_sum]
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]; exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (le_of_lt hω) (Real.log_pos one_lt_two).le)
    · rw [Set.indicator_of_notMem hω]; exact Real.exp_nonneg _
  rw [integral_indicator_const _ hE_meas, smul_eq_mul, mul_comm] at hm0; refine ⟨hE_meas, ?_⟩
  calc μ.real E = Real.exp (-(Real.log 2 * ((δ / 2) * (m : ℝ)))) * (L * μ.real E) := by
          dsimp only [L]; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(Real.log 2 / 2 - 1 / 4) * δ * (m : ℝ)) :=
          (mul_le_mul_of_nonneg_left (hm0.trans hprod_int) (Real.exp_nonneg _)).trans_eq
            (by rw [← Real.exp_add]; congr 1; ring)
    _ ≤ Real.exp (-(1 / 12) * δ * (m : ℝ)) := Real.exp_le_exp.mpr <| by
          nlinarith [two_div_three_le_log_two, mul_pos hδ0 hm_pos]

private lemma log_one_add_two_div_eta_le {K D δ : ℝ} (hD6 : (1 / 6 : ℝ) ≤ D) (hK1 : 1 ≤ K)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    Real.log (1 + 2 / (δ ^ (3 / 2 : ℝ) / (24 * D * Real.sqrt (1 + subgaussianOpNormC * K ^ 2)))) ≤
      12 * max 1 (Real.log (D * K / δ)) := by
  set η_real := δ ^ (3 / 2 : ℝ) / (24 * D * Real.sqrt (1 + subgaussianOpNormC * K ^ 2))
  have hD_pos : 0 < D := by linarith
  have hK_pos : 0 < K := by linarith
  have hC_pos : 0 < subgaussianOpNormC := by norm_num [subgaussianOpNormC]
  have hsqrt_le : Real.sqrt (1 + subgaussianOpNormC * K ^ 2) ≤ 21 * K := by
    rw [subgaussianOpNormC_def]; exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hrpow_ge : δ ^ 2 ≤ δ ^ (3 / 2 : ℝ) :=
    Real.rpow_two δ ▸ Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 (by norm_num)
  have hδ32_pos : 0 < δ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hδ0 _
  set w : ℝ := D * K / δ; set W : ℝ := max 1 w; have hW_ge1 : 1 ≤ W := le_max_left 1 w
  have hDK_le : D * K ≤ W * δ := (div_le_iff₀ hδ0).mp (le_max_right 1 w)
  have htwo_div_le : 2 / η_real ≤ 6048 * W ^ 2 := by
    rw [show 2 / η_real = 48 * D * Real.sqrt (1 + subgaussianOpNormC * K ^ 2) / δ ^ (3 / 2 : ℝ) by
      dsimp only [η_real]; field_simp [hδ32_pos.ne']; ring, div_le_iff₀ hδ32_pos]
    have h1 : 48 * D * Real.sqrt (1 + subgaussianOpNormC * K ^ 2) ≤ 1008 * (D * K) := by nlinarith
    have h6DK : 1 ≤ 6 * (D * K) := by nlinarith
    have h2 : 1008 * (D * K) ≤ 6048 * (D * K) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h6DK) (mul_nonneg hD_pos.le hK_pos.le)]
    have h3 : (D * K) ^ 2 ≤ (W * δ) ^ 2 := pow_le_pow_left₀ (by positivity) hDK_le 2
    have h4 : (W * δ) ^ 2 ≤ W ^ 2 * δ ^ (3 / 2 : ℝ) := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hrpow_ge (sq_nonneg W)
    linarith
  have hη_pos : 0 < η_real := by dsimp only [η_real]; positivity
  have hlog6049 : Real.log 6049 ≤ 10 := by
    have h1 := pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9] : (2.71 : ℝ) < Real.exp 1)
      (by norm_num) (by norm_num : 10 ≠ 0)
    exact (Real.log_le_log (by norm_num) (by
      linarith [show (Real.exp 1) ^ 10 = Real.exp 10 by rw [← Real.exp_nat_mul]; norm_num,
        show (6049 : ℝ) < 2.71 ^ 10 by norm_num] : (6049 : ℝ) ≤ Real.exp 10)).trans_eq
      (Real.log_exp 10)
  have hlogW_le : Real.log W ≤ max 1 (Real.log w) := by
    rcases le_or_gt w 1 with hw1 | hw1
    · rw [show W = 1 from max_eq_left hw1, Real.log_one]; exact zero_le_one.trans (le_max_left 1 _)
    · rw [show W = w from max_eq_right hw1.le]; exact le_max_right 1 _
  calc Real.log (1 + 2 / η_real) ≤ Real.log (6049 * W ^ 2) :=
          Real.log_le_log (by positivity) (by nlinarith)
    _ = Real.log 6049 + 2 * Real.log W := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; ring
    _ ≤ 12 * max 1 (Real.log w) := by linarith [le_max_left 1 (Real.log w)]

private lemma exists_measurableSet_joint_spectral {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) {A : Ω → Matrix (Fin m) (Fin n) ℝ} {K D : ℝ}
    (h : IsSubgaussianType μ A K D)
    (hratio : haddockPropC1 * (1 / δ) * max 1 (Real.log (D * K / δ)) < (m : ℝ) / (n : ℝ)) :
    ∃ Bad₁ Bad₂ : Set Ω, MeasurableSet Bad₁ ∧ MeasurableSet Bad₂ ∧
      μ.real Bad₁ ≤ Real.exp (-haddockPropC2 * δ * (m : ℝ)) ∧
      μ.real Bad₂ ≤ 2 * Real.exp (-subgaussianOpNormRate * (m : ℝ)) ∧
      ∀ ω ∈ (Bad₁ ∪ Bad₂)ᶜ, ‖A ω‖ ^ 2 ≤ (1 + subgaussianOpNormC * K ^ 2) * ((m : ℝ) / (n : ℝ)) ∧
        ∀ τ : Finset (Fin m), δ * (m : ℝ) ≤ (τ.card : ℝ) →
          (δ ^ (3 / 2 : ℝ) / (24 * D)) * Real.sqrt ((m : ℝ) / (n : ℝ)) ≤
            ((A ω).finsetRowSubmatrix τ).minSingularValue := by
  have hδ0 : 0 < δ := hδ.1; have hδ1 : δ ≤ 1 := hδ.2
  have hD_pos : 0 < D := h.D_pos; have hK_pos : 0 < K := h.K_pos
  have hC_pos : 0 < subgaussianOpNormC := by norm_num [subgaussianOpNormC]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnm : n ≤ m := by
    have hgt1 : 1 < (m : ℝ) / (n : ℝ) := lt_of_lt_of_le
      (by rw [haddockPropC1_def]; norm_num : (1 : ℝ) < haddockPropC1 * 1 * 1)
      ((mul_le_mul (mul_le_mul_of_nonneg_left (one_le_one_div hδ0 hδ1)
        (by rw [haddockPropC1_def]; positivity)) (le_max_left 1 _) zero_le_one
        (by rw [haddockPropC1_def]; positivity)).trans hratio.le)
    exact Nat.cast_le (α := ℝ) |>.mp ((one_lt_div hn_pos).mp hgt1).le
  obtain ⟨Bad₂, hBad₂_meas, hBad₂_prob, hBad₂_good⟩ :=
    exists_measurableSet_opNorm_sq_le hm hn hnm h
  set η_real : ℝ := δ ^ (3 / 2 : ℝ) / (24 * D * Real.sqrt (1 + subgaussianOpNormC * K ^ 2))
  have hδ32_pos : 0 < δ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hδ0 _
  have hη_pos : 0 < η_real := by dsimp only [η_real]; positivity
  set η : NNReal := Real.toNNReal η_real; have hη_coe : (η : ℝ) = η_real :=
    Real.coe_toNNReal η_real hη_pos.le
  obtain ⟨N, hN_sub, hN_cov, hN_card⟩ :=
    ProbabilityTheory.exists_finset_isCover_sphere_euclideanSpace n
      (Real.toNNReal_pos.mpr hη_pos).ne'
  have hN_card_exp : (N.card : ℝ) ≤ Real.exp ((1 / 24) * δ * (m : ℝ)) := by
    have hlog_le : Real.log (1 + 2 / η_real) ≤ 12 * max 1 (Real.log (D * K / δ)) :=
      log_one_add_two_div_eta_le (h.one_div_six_le_D hm hn) (h.one_le_K hm hn) hδ0 hδ1
    have hr' : 288 * (1 / δ) * max 1 (Real.log (D * K / δ)) * (n : ℝ) < (m : ℝ) := by
      rwa [haddockPropC1_def, lt_div_iff₀ hn_pos] at hratio
    have hexp_le : (n : ℝ) * Real.log (1 + 2 / η_real) ≤ (1 / 24) * δ * (m : ℝ) := calc
      (n : ℝ) * Real.log (1 + 2 / η_real) ≤ (n : ℝ) * (12 * max 1 (Real.log (D * K / δ))) :=
            mul_le_mul_of_nonneg_left hlog_le hn_pos.le
      _ = (1 / 24) * δ * (288 * (1 / δ) * max 1 (Real.log (D * K / δ)) * (n : ℝ)) := by
            field_simp [hδ0.ne']; ring
      _ ≤ (1 / 24) * δ * (m : ℝ) := mul_le_mul_of_nonneg_left hr'.le (by positivity)
    exact hN_card.trans ((by rw [hη_coe, Real.exp_nat_mul, Real.exp_log (by positivity)] :
      (1 + 2 / (η : ℝ)) ^ n = Real.exp ((n : ℝ) * Real.log (1 + 2 / η_real))).symm ▸
      Real.exp_le_exp.mpr hexp_le)
  let t : ℝ := δ / (8 * D * Real.sqrt (n : ℝ))
  let I (u : EuclideanSpace ℝ (Fin n)) (i : Fin m) (ω : Ω) : ℝ :=
    if |⟪(A ω).rowLp i, u⟫_ℝ| ≤ t then 1 else 0
  let E (u : EuclideanSpace ℝ (Fin n)) : Set Ω := {ω | (δ / 2) * (m : ℝ) < ∑ i : Fin m, I u i ω}
  set Bad₁ : Set Ω := ⋃ u ∈ N, E u
  have hE_info : ∀ u ∈ N, MeasurableSet (E u) ∧
      μ.real (E u) ≤ Real.exp (-(1 / 12) * δ * (m : ℝ)) := fun u hu ↦
    smallBall_chernoff_tail_le hm hn h hδ0 (norm_eq_of_mem_sphere ⟨u, hN_sub hu⟩)
  have hBad₁_prob : μ.real Bad₁ ≤ Real.exp (-haddockPropC2 * δ * (m : ℝ)) := by
    refine (measureReal_biUnion_finset_le N E).trans
      ((Finset.sum_le_sum fun u hu ↦ (hE_info u hu).2).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hN_card_exp (Real.exp_nonneg _)).trans_eq
      (by rw [haddockPropC2_def, ← Real.exp_add]; congr 1; ring)
  refine ⟨Bad₁, Bad₂, N.measurableSet_biUnion fun u hu ↦ (hE_info u hu).1, hBad₂_meas,
    hBad₁_prob, hBad₂_prob, fun ω hω ↦ ?_⟩
  have hop_sq : ‖A ω‖ ^ 2 ≤ (1 + subgaussianOpNormC * K ^ 2) * ((m : ℝ) / (n : ℝ)) :=
    hBad₂_good ω fun h2 ↦ hω (Or.inr h2)
  have hop_le : ‖A ω‖ ≤ Real.sqrt (1 + subgaussianOpNormC * K ^ 2) *
      Real.sqrt ((m : ℝ) / (n : ℝ)) := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    (by rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; exact hop_sq)
  have hδ3 : (δ ^ (3 / 2 : ℝ)) ^ 2 = δ ^ 3 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hδ0.le]; norm_num
  refine ⟨hop_sq, fun τ hτ ↦ ?_⟩
  let Bτ : Matrix τ (Fin n) ℝ := (A ω).finsetRowSubmatrix τ
  let idx_last : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨n - 1, by simp; omega⟩
  obtain ⟨v, hv_mem, hBτ_v⟩ : ∃ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖Bτ.toEuclideanLin v‖ = Bτ.minSingularValue :=
    ⟨Bτ.toEuclideanLin.rightSingularBasis idx_last,
      by simp [Bτ.toEuclideanLin.rightSingularBasis.norm_eq_one idx_last],
      by rw [Matrix.minSingularValue_def, Fintype.card_fin]
         exact Bτ.toEuclideanLin.norm_apply_rightSingularBasis idx_last⟩
  obtain ⟨u, huN_set, hvu⟩ := hN_cov.exists_norm_sub_le hv_mem
  have hsum_τ : ∑ i ∈ τ, I u i ω ≤ (δ / 2) * (m : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ τ) fun i _ _ ↦ by
      by_cases hc : |⟪(A ω).rowLp i, u⟫_ℝ| ≤ t <;> simp [I, hc]).trans
      (not_lt.mp fun hm0 ↦ hω (Or.inl (Set.mem_biUnion (Finset.mem_coe.mp huN_set) hm0)))
  have ht_pos : 0 < t := by positivity
  have hBτ_u : (δ ^ (3 / 2 : ℝ) / (12 * D)) * Real.sqrt ((m : ℝ) / (n : ℝ)) ≤
      ‖Bτ.toEuclideanLin u‖ := by
    refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
    have h1 : ((δ ^ (3 / 2 : ℝ) / (12 * D)) * Real.sqrt ((m : ℝ) / (n : ℝ))) ^ 2 ≤
        ((δ / 2) * (m : ℝ)) * t ^ 2 := by
      rw [show ((δ ^ (3 / 2 : ℝ) / (12 * D)) * Real.sqrt ((m : ℝ) / (n : ℝ))) ^ 2 =
          (δ ^ 3 * (m : ℝ)) / (144 * D ^ 2 * (n : ℝ)) by
            rw [mul_pow, div_pow, hδ3, Real.sq_sqrt (by positivity)]; ring,
        show ((δ / 2) * (m : ℝ)) * t ^ 2 = (δ ^ 3 * (m : ℝ)) / (128 * D ^ 2 * (n : ℝ)) by
          dsimp only [t]; rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hn_pos.le]; ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    have hcard_sub : (δ / 2) * (m : ℝ) ≤ (τ.card : ℝ) - ∑ i ∈ τ, I u i ω := by
      linarith only [hτ, hsum_τ]
    have hsum_ge : ((τ.card : ℝ) - ∑ i ∈ τ, I u i ω) * t ^ 2 ≤ ∑ i ∈ τ, ⟪(A ω).rowLp i, u⟫_ℝ ^ 2 :=
      calc ((τ.card : ℝ) - ∑ i ∈ τ, I u i ω) * t ^ 2
          = ∑ i ∈ τ, (1 - I u i ω) * t ^ 2 := by
            simp [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
        _ ≤ ∑ i ∈ τ, ⟪(A ω).rowLp i, u⟫_ℝ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            by_cases hc : |⟪(A ω).rowLp i, u⟫_ℝ| ≤ t
            · simp [I, hc, sq_nonneg]
            · simp only [I, hc, ↓reduceIte, sub_zero, one_mul, ← sq_abs ⟪(A ω).rowLp i, u⟫_ℝ]
              exact pow_le_pow_left₀ ht_pos.le (not_le.mp hc).le 2
    rw [(A ω).norm_finsetRowSubmatrix_toEuclideanLin_sq τ u]
    exact h1.trans ((mul_le_mul_of_nonneg_right hcard_sub (sq_nonneg t)).trans hsum_ge)
  have hsqrt_ne : Real.sqrt (1 + subgaussianOpNormC * K ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have hBτ_diff : ‖Bτ.toEuclideanLin (v - u)‖ ≤
      (δ ^ (3 / 2 : ℝ) / (24 * D)) * Real.sqrt ((m : ℝ) / (n : ℝ)) :=
    ((Bτ.l2_opNorm_mulVec (v - u)).trans (mul_le_mul ((A ω).opNorm_finsetRowSubmatrix_le τ)
      (hvu.trans_eq hη_coe) (norm_nonneg _) (norm_nonneg _))).trans
      ((mul_le_mul_of_nonneg_right hop_le hη_pos.le).trans_eq
        (by dsimp only [η_real]; field_simp [hsqrt_ne, hD_pos.ne']))
  have htri : ‖Bτ.toEuclideanLin u‖ - ‖Bτ.toEuclideanLin (v - u)‖ ≤ ‖Bτ.toEuclideanLin v‖ := by
    rw [sub_le_iff_le_add, show Bτ.toEuclideanLin u =
      Bτ.toEuclideanLin v - Bτ.toEuclideanLin (v - u) by rw [← map_sub, sub_sub_cancel]]
    exact norm_sub_le _ _
  exact (show (δ ^ (3 / 2 : ℝ) / (24 * D)) * Real.sqrt ((m : ℝ) / (n : ℝ)) =
      (δ ^ (3 / 2 : ℝ) / (12 * D)) * Real.sqrt ((m : ℝ) / (n : ℝ)) -
        (δ ^ (3 / 2 : ℝ) / (24 * D)) * Real.sqrt ((m : ℝ) / (n : ℝ)) by ring) ▸
    (sub_le_sub hBτ_u hBτ_diff).trans (hBτ_v ▸ htri)

/-- **Uniform submatrix minimum singular value bound** (`\label{prop:haddprop1}`). -/
theorem subgaussian_restrictedMinSingularValue_ge_prob {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {δ : ℝ}
    (hδ : δ ∈ Set.Ioc 0 1) {A : Ω → Matrix (Fin m) (Fin n) ℝ} {K D : ℝ}
    (h : IsSubgaussianType μ A K D)
    (hratio : haddockPropC1 * (1 / δ) * max 1 (Real.log (D * K / δ)) < (m : ℝ) / (n : ℝ)) :
    1 - 3 * Real.exp (-haddockPropC2 * δ * (m : ℝ)) ≤ μ.real {ω | ∀ τ : Finset (Fin m),
      δ * (m : ℝ) ≤ (τ.card : ℝ) → (δ ^ (3 / 2 : ℝ) / (24 * D)) * Real.sqrt ((m : ℝ) / (n : ℝ)) ≤
        ((A ω).finsetRowSubmatrix τ).minSingularValue} := by
  obtain ⟨Bad₁, Bad₂, hB₁, hB₂, hp₁, hp₂, hgood⟩ :=
    exists_measurableSet_joint_spectral hm hn hδ h hratio
  have hp₂' : μ.real Bad₂ ≤ 2 * Real.exp (-haddockPropC2 * δ * (m : ℝ)) :=
    hp₂.trans <| mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr <| by
      rw [subgaussianOpNormRate_def, haddockPropC2_def]
      nlinarith [hδ.1, hδ.2, Nat.cast_nonneg (α := ℝ) m]) zero_le_two
  have hcompl : 1 - 3 * Real.exp (-haddockPropC2 * δ * (m : ℝ)) ≤ μ.real (Bad₁ ∪ Bad₂)ᶜ := by
    rw [probReal_compl_eq_one_sub (hB₁.union hB₂)]
    linarith [measureReal_union_le (μ := μ) Bad₁ Bad₂]
  exact hcompl.trans (measureReal_mono fun ω hω ↦ (hgood ω hω).2)

/-- Printed-display form of Proposition 3.5 (`\label{prop:haddprop1}`) when `e ≤ D * K / δ`. -/
theorem subgaussian_restrictedMinSingularValue_ge_prob_of_exp_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) {A : Ω → Matrix (Fin m) (Fin n) ℝ} {K D : ℝ}
    (h : IsSubgaussianType μ A K D) (hexp : Real.exp 1 ≤ D * K / δ)
    (hratio : haddockPropC1 * (1 / δ) * Real.log (D * K / δ) < (m : ℝ) / (n : ℝ)) :
    1 - 3 * Real.exp (-haddockPropC2 * δ * (m : ℝ)) ≤ μ.real {ω | ∀ τ : Finset (Fin m),
      δ * (m : ℝ) ≤ (τ.card : ℝ) → (δ ^ (3 / 2 : ℝ) / (24 * D)) * Real.sqrt ((m : ℝ) / (n : ℝ)) ≤
        ((A ω).finsetRowSubmatrix τ).minSingularValue} := by
  have h1 : 1 ≤ Real.log (D * K / δ) := Real.log_exp 1 ▸ Real.log_le_log (Real.exp_pos 1) hexp
  exact subgaussian_restrictedMinSingularValue_ge_prob hm hn hδ h (by rwa [max_eq_right h1])

private lemma sq_submatrix_bound_imp_restricted {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) {δ D : ℝ}
    (hδ : δ ∈ Set.Ioc 0 1) (hD_pos : 0 < D) (hsub : ∀ τ : Finset (Fin m), δ * (m : ℝ) ≤ τ.card →
      (δ ^ (3 / 2 : ℝ) / (24 * D)) * Real.sqrt ((m : ℝ) / (n : ℝ)) ≤
        (B.finsetRowSubmatrix τ).minSingularValue) :
    (δ ^ 3 / (24 * D) ^ 2) * ((m : ℝ) / (n : ℝ)) ≤ restrictedMinSingularValueSq B δ := by
  have hδ0 : 0 < δ := hδ.1; have hδ3 : (δ ^ (3 / 2 : ℝ)) ^ 2 = δ ^ 3 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hδ0.le]; norm_num
  refine (le_restrictedMinSingularValueSq_iff B hδ.2).mpr fun τ hτ ↦ ?_
  have hsq := pow_le_pow_left₀ (by positivity) (hsub τ (by simpa using hτ)) 2
  rwa [mul_pow, div_pow, hδ3, Real.sq_sqrt (by positivity)] at hsq

/-- Squared `restrictedMinSingularValueSq` form of Proposition 3.5 (`\label{prop:haddprop1}`). -/
theorem subgaussian_restrictedMinSingularValueSq_ge_prob {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {δ : ℝ}
    (hδ : δ ∈ Set.Ioc 0 1) {A : Ω → Matrix (Fin m) (Fin n) ℝ} {K D : ℝ}
    (h : IsSubgaussianType μ A K D)
    (hratio : haddockPropC1 * (1 / δ) * max 1 (Real.log (D * K / δ)) < (m : ℝ) / (n : ℝ)) :
    1 - 3 * Real.exp (-haddockPropC2 * δ * (m : ℝ)) ≤
      μ.real {ω | (δ ^ 3 / (24 * D) ^ 2) * ((m : ℝ) / (n : ℝ)) ≤
        restrictedMinSingularValueSq (A ω) δ} := by
  exact (subgaussian_restrictedMinSingularValue_ge_prob hm hn hδ h hratio).trans
    (measureReal_mono fun ω hω ↦ sq_submatrix_bound_imp_restricted (A ω) hδ h.D_pos hω)

/-- **Corollary to Proposition 3.5** (`\label{sec:proof_subgaus}`, `δ = q - β`). -/
theorem subgaussian_restrictedMinSingularValueSq_sub_ge_prob {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {β q : ℝ} (hβq : β < q) (hqβ1 : q - β ≤ 1) {A : Ω → Matrix (Fin m) (Fin n) ℝ} {K D : ℝ}
    (h : IsSubgaussianType μ A K D) (hratio : haddockPropC1 * (1 / (q - β)) *
      max 1 (Real.log (D * K / (q - β))) < (m : ℝ) / (n : ℝ)) :
    1 - 3 * Real.exp (-haddockPropC2 * (q - β) * (m : ℝ)) ≤ μ.real
      {ω | ((q - β) ^ 3 / (24 * D) ^ 2) * ((m : ℝ) / (n : ℝ)) ≤
        restrictedMinSingularValueSq (A ω) (q - β)} := by
  exact subgaussian_restrictedMinSingularValueSq_ge_prob hm hn ⟨sub_pos.mpr hβq, hqβ1⟩ h hratio

/-- Printed-display form of the Corollary to Proposition 3.5 when `e ≤ D * K / (q - β)`. -/
theorem subgaussian_restrictedMinSingularValueSq_sub_ge_prob_of_exp_le {m n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) {β q : ℝ} (hβq : β < q) (hqβ1 : q - β ≤ 1) {A : Ω → Matrix (Fin m) (Fin n) ℝ}
    {K D : ℝ} (h : IsSubgaussianType μ A K D) (hexp : Real.exp 1 ≤ D * K / (q - β))
    (hratio : haddockPropC1 * (1 / (q - β)) * Real.log (D * K / (q - β)) < (m : ℝ) / (n : ℝ)) :
    1 - 3 * Real.exp (-haddockPropC2 * (q - β) * (m : ℝ)) ≤ μ.real
      {ω | ((q - β) ^ 3 / (24 * D) ^ 2) * ((m : ℝ) / (n : ℝ)) ≤
        restrictedMinSingularValueSq (A ω) (q - β)} := by
  have h1 : 1 ≤ Real.log (D * K / (q - β)) :=
    Real.log_exp 1 ▸ Real.log_le_log (Real.exp_pos 1) hexp
  exact subgaussian_restrictedMinSingularValueSq_sub_ge_prob hm hn hβq hqβ1 h
    (by rwa [max_eq_right h1])

/-- **Joint high-probability subgaussian spectral bounds** combining Theorem 3.7 and Prop. 3.5. -/
theorem subgaussian_joint_spectral_bounds_prob {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {δ : ℝ}
    (hδ : δ ∈ Set.Ioc 0 1) {A : Ω → Matrix (Fin m) (Fin n) ℝ} {K D : ℝ}
    (h : IsSubgaussianType μ A K D)
    (hratio : haddockPropC1 * (1 / δ) * max 1 (Real.log (D * K / δ)) < (m : ℝ) / (n : ℝ)) :
    1 - 2 * Real.exp (-subgaussianOpNormRate * (m : ℝ)) -
      3 * Real.exp (-haddockPropC2 * δ * (m : ℝ)) ≤ μ.real
        {ω | ‖A ω‖ ^ 2 ≤ (1 + subgaussianOpNormC * K ^ 2) * ((m : ℝ) / (n : ℝ)) ∧
          (δ ^ 3 / (24 * D) ^ 2) * ((m : ℝ) / (n : ℝ)) ≤ restrictedMinSingularValueSq (A ω) δ} := by
  obtain ⟨Bad₁, Bad₂, hB₁, hB₂, hp₁, hp₂, hgood⟩ :=
    exists_measurableSet_joint_spectral hm hn hδ h hratio
  have hcompl : 1 - 2 * Real.exp (-subgaussianOpNormRate * (m : ℝ)) -
      3 * Real.exp (-haddockPropC2 * δ * (m : ℝ)) ≤ μ.real (Bad₁ ∪ Bad₂)ᶜ := by
    rw [probReal_compl_eq_one_sub (hB₁.union hB₂)]
    linarith [measureReal_union_le (μ := μ) Bad₁ Bad₂, Real.exp_pos (-haddockPropC2 * δ * (m : ℝ))]
  exact hcompl.trans (measureReal_mono fun ω hω ↦
    ⟨(hgood ω hω).1, sq_submatrix_bound_imp_restricted (A ω) hδ h.D_pos (hgood ω hω).2⟩)

private lemma restrictedMinSingularValueSq_repeatedSphereRandomMatrix3_eq_zero (m : ℕ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {δ : ℝ} (hδ1 : δ ≤ 1) :
    restrictedMinSingularValueSq (repeatedSphereRandomMatrix3 m u) δ = 0 := by
  refine le_antisymm ?_ (restrictedMinSingularValueSq_nonneg _ _)
  have hle := restrictedMinSingularValueSq_le_of_card_ge (repeatedSphereRandomMatrix3 m u)
    (δ := δ) (τ := Finset.univ) (by
      rw [Finset.card_univ]; exact mul_le_of_le_one_left (Nat.cast_nonneg _) hδ1)
  let Bτ := (repeatedSphereRandomMatrix3 m u).finsetRowSubmatrix Finset.univ
  have hzero : Bτ.minSingularValue = 0 := by
    by_contra hne
    have hinj := (Bτ.minSingularValue_pos_iff.mp
      (lt_of_le_of_ne Bτ.minSingularValue_nonneg (Ne.symm hne))).2
    have hφ_inj : Function.Injective ((innerSL ℝ (u : EuclideanSpace ℝ (Fin 3))).toLinearMap) :=
      fun x y hxy ↦ hinj <| by
        ext i; rw [toEuclideanLin_apply_eq_inner_rowLp, toEuclideanLin_apply_eq_inner_rowLp,
          rowLp_finsetRowSubmatrix, rowLp_repeatedSphereRandomMatrix3]; simpa using hxy
    have hdim := LinearMap.finrank_le_finrank_of_injective hφ_inj; simp at hdim
  simpa [Bτ, hzero] using hle

/-- **Necessity of row independence in Proposition 3.5 and its Corollary**. -/
theorem not_haddock_prop_of_literal_without_indep (C₁ : ℝ) {C₂ δ : ℝ} (hC₂ : 0 < C₂)
    (hδ : δ ∈ Set.Ioc 0 1) :
    ∃ m : ℕ, 3 ≤ m ∧ IsSubgaussianTypeLiteral ProbabilityTheory.unitSphereUniformMeasure3
      (repeatedSphereRandomMatrix3 m) 3 (1 / 2) ∧
      C₁ * (1 / δ) * max 1 (Real.log ((1 / 2 : ℝ) * 3 / δ)) < (m : ℝ) / 3 ∧
      ProbabilityTheory.unitSphereUniformMeasure3.real {u | (δ ^ 3 / (24 * (1 / 2 : ℝ)) ^ 2) *
        ((m : ℝ) / 3) ≤ restrictedMinSingularValueSq (repeatedSphereRandomMatrix3 m u) δ} <
        1 - 3 * Real.exp (-C₂ * δ * (m : ℝ)) := by
  have hδ0 : 0 < δ := hδ.1
  let B₁ : ℝ := 3 * (C₁ * (1 / δ) * max 1 (Real.log ((1 / 2 : ℝ) * 3 / δ)))
  let B₂ : ℝ := 2 / (C₂ * δ); let m : ℕ := max 3 (Nat.ceil (max B₁ B₂) + 1)
  have hm3 : 3 ≤ m := le_max_left _ _; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_gt_max : max B₁ B₂ < (m : ℝ) := (Nat.le_ceil _).trans_lt
    (lt_of_lt_of_le (lt_add_one _) (by exact_mod_cast le_max_right 3 _))
  have hratio : C₁ * (1 / δ) * max 1 (Real.log ((1 / 2 : ℝ) * 3 / δ)) < (m : ℝ) / 3 :=
    (lt_div_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr
      (by simpa only [B₁, mul_comm (3 : ℝ)] using (le_max_left B₁ B₂).trans_lt hm_gt_max)
  have hexp_arg : 2 < C₂ * δ * (m : ℝ) :=
    ((div_lt_iff₀ (mul_pos hC₂ hδ0)).mp ((le_max_right B₁ B₂).trans_lt hm_gt_max)).trans_eq
      (mul_comm (m : ℝ) _)
  refine ⟨m, hm3, isSubgaussianTypeLiteral_repeatedSphereRandomMatrix3 m, hratio, ?_⟩
  rw [show {u | (δ ^ 3 / (24 * (1 / 2 : ℝ)) ^ 2) * ((m : ℝ) / 3) ≤
      restrictedMinSingularValueSq (repeatedSphereRandomMatrix3 m u) δ} = ∅ by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      restrictedMinSingularValueSq_repeatedSphereRandomMatrix3_eq_zero m u hδ.2, not_le]
    positivity, measureReal_empty]
  have h2 : Real.exp (-2) < 1 / 3 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num),
      show Real.exp 2 = (Real.exp 1) ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
    nlinarith [Real.exp_one_gt_d9, Real.exp_pos 1]
  linarith [Real.exp_lt_exp.mpr (by linarith : -C₂ * δ * (m : ℝ) < -2)]

/-- **Necessity of guarding `log(D K / δ)` from below in Proposition 3.5** (`m = 1, n = 3`). -/
theorem not_haddock_prop_unguarded_neg_log {C₁ : ℝ} (hC₁ : 0 < C₁) :
    let K : ℝ := 3; let D : ℝ := 1 / (2 * Real.sqrt 3)
    IsSubgaussianType (uniformSphereProductMeasure3 1) (uniformSphereRandomMatrix3 1) K D ∧
      C₁ * (1 / (1 : ℝ)) * Real.log (D * K / 1) < (1 : ℝ) / 3 ∧
      (∀ ω, restrictedMinSingularValueSq (uniformSphereRandomMatrix3 1 ω) 1 = 0) ∧
      (uniformSphereProductMeasure3 1).real {ω | ((1 : ℝ) ^ 3 / (24 * D) ^ 2) * ((1 : ℝ) / 3) ≤
        restrictedMinSingularValueSq (uniformSphereRandomMatrix3 1 ω) 1} = 0 := by
  intro K D; have hDK_pos : 0 < D * K / 1 := by dsimp only [D, K]; positivity
  have hDK_lt1 : D * K / 1 < 1 := by
    dsimp only [D, K]; have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have heq : 1 / (2 * Real.sqrt 3) * 3 / 1 = Real.sqrt 3 / 2 := by
      field_simp [hsq3_pos.ne']; rw [sq, Real.mul_self_sqrt (by norm_num)]
    linarith [(Real.sqrt_lt' two_pos).mpr (by norm_num : (3 : ℝ) < 2 ^ 2)]
  have hratio : C₁ * (1 / (1 : ℝ)) * Real.log (D * K / 1) < (1 : ℝ) / 3 :=
    (mul_neg_of_pos_of_neg (by positivity : 0 < C₁ * (1 / (1 : ℝ)))
      (Real.log_neg hDK_pos hDK_lt1)).trans (by norm_num)
  have hall_zero (ω : uniformSphereSampleSpace3 1) :
      restrictedMinSingularValueSq (uniformSphereRandomMatrix3 1 ω) 1 = 0 := by
    rw [show uniformSphereRandomMatrix3 1 ω = repeatedSphereRandomMatrix3 1 (ω 0) by
      ext i j; fin_cases i; rfl]
    exact restrictedMinSingularValueSq_repeatedSphereRandomMatrix3_eq_zero 1 (ω 0) le_rfl
  exact ⟨isSubgaussianType_uniformSphereRandomMatrix3_sharp 1, hratio, hall_zero, by
    rw [show {ω | ((1 : ℝ) ^ 3 / (24 * D) ^ 2) * ((1 : ℝ) / 3) ≤
        restrictedMinSingularValueSq (uniformSphereRandomMatrix3 1 ω) 1} = ∅ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, hall_zero ω, not_le]
      dsimp only [D]; positivity, measureReal_empty]⟩

end RestrictedMinSingularValueSubgaussian

end Papers.arxiv_2206_12554
