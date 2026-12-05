module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Owen Shen, "Online Regenerative Learning", arXiv:2209.08657 (v1), https://arxiv.org/abs/2209.08657.
Original paper copyright (c) 2022 Owen Shen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Probability.Concentration.MatrixChernoff
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Sample Second-Moment Matrix and Matrix Chernoff Concentration

Formalization of rank-one outer products, empirical sample second-moment matrices, the spectral
quadratic-form lower bound, the repaired Matrix Chernoff lower-tail bound (Lemma A.5), and the
counterexample to the verbatim exponent in Owen Shen, *Online Regenerative Learning*
(`arXiv:2209.08657v1`).

## Main declarations
- Outer products & sample second moment: `outerProd`, `outerProd_def`, `outerProd_apply`,
  `outerProd_isSymm`, `outerProd_mulVec_dotProduct`, `outerProd_posSemidef`, `norm_outerProd_le`,
  `continuous_outerProd`, `integrable_outerProd`, `integral_outerProd_isSymm`,
  `sampleSecondMoment`, `sampleSecondMoment_def`, `sampleSecondMoment_isSymm`,
  `sampleSecondMoment_posSemidef`, `lambdaMin_le_quadForm`.
- Concentration & counterexample: `lemma_A5_matrix_chernoff`, `not_lemmaA5_verbatim`.

## Source correspondence
- Appendix Lemma `\ref{A 5}` (L1738–1745 of `main.tex`,
  `arXiv:2209.08657v1`): `outerProd`, `sampleSecondMoment`, `lambdaMin_le_quadForm`,
  `lemma_A5_matrix_chernoff`, `not_lemmaA5_verbatim`.

## Formalization notes
- Lemma `\ref{A 5}` (L1742) writes `\exp(-n \lambda_{\min}^2 / (4 \bar{a}^2))` instead of
  `\exp(-n \lambda_{\min} / (8 \bar{a}^2))`. Refuted on `m = 2, n = 3` in `not_lemmaA5_verbatim`
  and repaired in `lemma_A5_matrix_chernoff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_08657

open Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

variable {m n : ℕ}

private lemma inner_eq_sum_mc (u v : EuclideanSpace ℝ (Fin m)) : ⟪u, v⟫_ℝ = ∑ i, u i * v i := by
  rw [PiLp.inner_apply]; exact sum_congr rfl fun i _ ↦ by simp [mul_comm]

private lemma dotProduct_self_eq_norm_sq (x : EuclideanSpace ℝ (Fin m)) :
    x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
  simpa only [RCLike.ofReal_real_eq_id, id_eq, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial] using inner_self_eq_norm_sq_to_K (𝕜 := ℝ) x

/-- Rank-one outer product matrix `v vᵀ` of `v : EuclideanSpace ℝ (Fin m)`. -/
def outerProd (v : EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ v i * v j

theorem outerProd_def (v : EuclideanSpace ℝ (Fin m)) :
    outerProd v = Matrix.of fun i j ↦ v i * v j := by rfl

@[simp, grind =]
theorem outerProd_apply (v : EuclideanSpace ℝ (Fin m)) (i j : Fin m) :
    outerProd v i j = v i * v j := by rfl

/-- Symmetry of the rank-one outer product `outerProd v`. -/
theorem outerProd_isSymm (v : EuclideanSpace ℝ (Fin m)) : (outerProd v).IsSymm := by
  ext i j; simp [outerProd_apply, mul_comm]

/-- Quadratic form identity `(outerProd v) *ᵥ x ⬝ᵥ x = ⟪v, x⟫_ℝ ^ 2`. -/
theorem outerProd_mulVec_dotProduct (v x : EuclideanSpace ℝ (Fin m)) :
    (outerProd v).mulVec x.ofLp ⬝ᵥ x.ofLp = ⟪v, x⟫_ℝ ^ 2 := by
  simp only [outerProd_def, Matrix.mulVec, dotProduct, Matrix.of_apply, inner_eq_sum_mc]
  simp_rw [show ∀ i : Fin m, (∑ j : Fin m, v i * v j * x j) * x i =
    (v i * x i) * ∑ j : Fin m, v j * x j from fun i ↦ by simp_rw [mul_assoc, ← mul_sum]; ring,
    ← sum_mul, sq]

/-- Positive semidefiniteness of `outerProd v`. -/
theorem outerProd_posSemidef (v : EuclideanSpace ℝ (Fin m)) : (outerProd v).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (outerProd_isSymm v)) fun x ↦ by
      rw [star_trivial, dotProduct_comm]
      exact (outerProd_mulVec_dotProduct v (WithLp.toLp 2 x)).symm ▸ sq_nonneg _

/-- Operator norm bound `‖outerProd v‖ ≤ ‖v‖ ^ 2` in `Matrix.Norms.L2Operator`. -/
theorem norm_outerProd_le (v : EuclideanSpace ℝ (Fin m)) : ‖outerProd v‖ ≤ ‖v‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Subsingleton.elim (outerProd v) 0]
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    rw [← (outerProd_posSemidef v).lambdaMax_eq_norm,
      (outerProd_isSymm v).lambdaMax_le_iff_le_smul_one, Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr
      ((Matrix.isSymm_one.smul (‖v‖ ^ 2)).sub (outerProd_isSymm v))) fun x ↦ ?_
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, dotProduct_comm x ((outerProd v) *ᵥ x),
      outerProd_mulVec_dotProduct v (WithLp.toLp 2 x), dotProduct_self_eq_norm_sq (WithLp.toLp 2 x)]
    have hcs : ⟪v, WithLp.toLp 2 x⟫_ℝ ^ 2 ≤ ‖v‖ ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 := by
      rw [← sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v _) 2
    linarith

/-- Continuity of `v ↦ outerProd v`. -/
theorem continuous_outerProd : Continuous (outerProd (m := m)) :=
  continuous_matrix fun i j ↦ (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).mul
    (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j)

/-- Bochner integrability of `ω ↦ outerProd (a ω)` for a.s. norm-bounded `a`. -/
theorem integrable_outerProd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {a : Ω → EuclideanSpace ℝ (Fin m)} (ha_meas : AEMeasurable a μ)
    {abar : ℝ} (ha_bdd : ∀ᵐ ω ∂μ, ‖a ω‖ ≤ abar) : Integrable (fun ω ↦ outerProd (a ω)) μ :=
  Integrable.of_bound
    (continuous_outerProd.measurable.comp_aemeasurable ha_meas).aestronglyMeasurable (abar ^ 2)
    (ha_bdd.mono fun _ hω ↦ (norm_outerProd_le _).trans (pow_le_pow_left₀ (norm_nonneg _) hω 2))

/-- Symmetry of the Bochner integral `∫ ω, outerProd (a ω) ∂μ`. -/
theorem integral_outerProd_isSymm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → EuclideanSpace ℝ (Fin m)}
    (ha_int : Integrable (fun ω ↦ outerProd (a ω)) μ) : (∫ ω, outerProd (a ω) ∂μ).IsSymm := by
  let T : Matrix (Fin m) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
    LinearMap.toContinuousLinearMap
      ⟨⟨Matrix.transpose, Matrix.transpose_add⟩, Matrix.transpose_smul⟩
  change T (∫ ω, outerProd (a ω) ∂μ) = _
  rw [← T.integral_comp_comm ha_int]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ outerProd_isSymm (a ω))

/-- Empirical sample second-moment matrix `(1 / n) • ∑ j, outerProd (a j)`. -/
def sampleSecondMoment (a : Fin n → EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  (1 / (n : ℝ)) • ∑ j : Fin n, outerProd (a j)

theorem sampleSecondMoment_def (a : Fin n → EuclideanSpace ℝ (Fin m)) :
    sampleSecondMoment a = (1 / (n : ℝ)) • ∑ j : Fin n, outerProd (a j) := by rfl

/-- Symmetry of `sampleSecondMoment a`. -/
theorem sampleSecondMoment_isSymm (a : Fin n → EuclideanSpace ℝ (Fin m)) :
    (sampleSecondMoment a).IsSymm := by
  rw [sampleSecondMoment_def]; refine Matrix.IsSymm.smul ?_ _
  ext i j; simp only [Matrix.transpose_apply, Matrix.sum_apply, outerProd_apply, mul_comm]

/-- Positive semidefiniteness of `sampleSecondMoment a`. -/
theorem sampleSecondMoment_posSemidef (a : Fin n → EuclideanSpace ℝ (Fin m)) :
    (sampleSecondMoment a).PosSemidef :=
  Matrix.PosSemidef.smul (Finset.sum_induction (fun j ↦ outerProd (a j)) Matrix.PosSemidef
    (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.PosSemidef.zero fun j _ ↦ outerProd_posSemidef (a j))
    (by positivity)

/-- Spectral quadratic-form lower bound `M.lambdaMin * ‖x‖ ^ 2 ≤ M *ᵥ x ⬝ᵥ x` for symmetric `M`. -/
theorem lambdaMin_le_quadForm {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsSymm)
    (x : EuclideanSpace ℝ (Fin m)) : M.lambdaMin * ‖x‖ ^ 2 ≤ M.mulVec x.ofLp ⬝ᵥ x.ofLp := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [dotProduct]
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have hq := (Matrix.le_iff.mp ((hM.le_lambdaMin_iff_smul_one_le _).mp
      le_rfl)).re_dotProduct_nonneg x.ofLp
    simp only [RCLike.re_to_real, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      dotProduct_self_eq_norm_sq x, sub_nonneg] at hq
    rwa [dotProduct_comm]

/-- **Repaired Lemma A.5 (Matrix Chernoff lower tail for `M_n`)**: for independent `a j` with
`‖a j‖ ≤ abar` a.s. and `lamMin ≤ E[M_n].lambdaMin`,
`ℙ(λ_min(M_n) ≤ lamMin / 2) ≤ m * exp(-n * lamMin / (8 * abar ^ 2))`. -/
theorem lemma_A5_matrix_chernoff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hm : 0 < m) (hn : 0 < n) (a : Fin n → Ω → EuclideanSpace ℝ (Fin m))
    (ha_ind : iIndepFun a μ) (ha_meas : ∀ j, AEMeasurable (a j) μ) {abar lamMin : ℝ}
    (habar : 0 < abar) (ha_bdd : ∀ j, ∀ᵐ ω ∂μ, ‖a j ω‖ ≤ abar)
    (hM : lamMin ≤ ((1 / (n : ℝ)) • ∑ j : Fin n, ∫ ω, outerProd (a j ω) ∂μ).lambdaMin) :
    μ.real {ω | (sampleSecondMoment (fun j ↦ a j ω)).lambdaMin ≤ lamMin / 2} ≤
      (m : ℝ) * Real.exp (-(n : ℝ) * lamMin / (8 * abar ^ 2)) := by
  by_cases hlam_nn : 0 ≤ lamMin
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    let X : Fin n → Ω → Matrix (Fin m) (Fin m) ℝ := fun j ω ↦ outerProd (a j ω)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hE_symm : ((1 / (n : ℝ)) • ∑ j : Fin n, ∫ ω, X j ω ∂μ).IsSymm := by
      ext i k
      simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦
        (integral_outerProd_isSymm (integrable_outerProd (ha_meas j) (ha_bdd j))).apply i k
    have hM_sum : (n : ℝ) * lamMin ≤ (∑ j ∈ Finset.univ, ∫ ω, X j ω ∂μ).lambdaMin := by
      rw [show ∑ j ∈ Finset.univ, ∫ ω, X j ω ∂μ = (n : ℝ) • ((1 / (n : ℝ)) • ∑ j, ∫ ω, X j ω ∂μ)
          by rw [smul_smul, mul_one_div, div_self hn_pos.ne', one_smul],
        hE_symm.lambdaMin_smul hn_pos.le]
      exact mul_le_mul_of_nonneg_left hM hn_pos.le
    have hmc := Matrix.matrix_chernoff_lambdaMin_le
      (ha_ind.comp (fun _ ↦ outerProd) fun _ ↦ continuous_outerProd.measurable)
      (fun j ↦ continuous_outerProd.measurable.comp_aemeasurable (ha_meas j)) (s := Finset.univ)
      (fun j _ ↦ Filter.Eventually.of_forall fun ω ↦ outerProd_posSemidef (a j ω))
      (sq_pos_of_pos habar) (fun j _ ↦ (ha_bdd j).mono fun _ hω ↦ (norm_outerProd_le _).trans
        (pow_le_pow_left₀ (norm_nonneg _) hω 2)) hM_sum (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    have hev : {ω | (sampleSecondMoment (fun j ↦ a j ω)).lambdaMin ≤ lamMin / 2} =
        {ω | (∑ j ∈ Finset.univ, X j ω).lambdaMin ≤ (1 - 1 / 2) * ((n : ℝ) * lamMin)} := by
      ext ω; simp only [Set.mem_ofPred_eq, sampleSecondMoment_def]
      have hs : (∑ j : Fin n, X j ω).IsSymm := by
        ext i k; simp only [Matrix.transpose_apply, Matrix.sum_apply, X, outerProd_apply, mul_comm]
      rw [hs.lambdaMin_smul (by positivity)]
      exact ⟨fun h ↦ by
          have h1 := mul_le_mul_of_nonneg_left h hn_pos.le
          rw [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] at h1; linarith,
        fun h ↦ by
          have h1 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
          have h2 : 1 / (n : ℝ) * ((1 - 1 / 2) * ((n : ℝ) * lamMin)) = lamMin / 2 := by
            field_simp [hn_pos.ne']; ring
          linarith⟩
    have hrate : (1 / 8 : ℝ) ≤ Matrix.chernoffLowerRate (1 / 2) := by
      rw [Matrix.chernoffLowerRate_eq_bennettRate_neg]
      linarith [ProbabilityTheory.sq_div_two_le_bennettRate_neg
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
    have hexp_le : -((n : ℝ) * lamMin / abar ^ 2) * Matrix.chernoffLowerRate (1 / 2) ≤
        -(n : ℝ) * lamMin / (8 * abar ^ 2) := by
      have := mul_le_mul_of_nonneg_left hrate (by positivity : 0 ≤ (n : ℝ) * lamMin / abar ^ 2)
      linarith [show -(n : ℝ) * lamMin / (8 * abar ^ 2) = -((n : ℝ) * lamMin / abar ^ 2 * (1 / 8))
        by ring]
    rw [hev]; refine hmc.trans ?_
    simpa only [Fintype.card_fin] using
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (Nat.cast_nonneg m)
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hexp1 : 1 ≤ Real.exp (-(n : ℝ) * lamMin / (8 * abar ^ 2)) :=
      Real.one_le_exp (div_nonneg (mul_nonneg_of_nonpos_of_nonpos
        (neg_nonpos.mpr (Nat.cast_nonneg n)) (lt_of_not_ge hlam_nn).le) (by positivity))
    have hle : μ.real {ω | (sampleSecondMoment (fun j ↦ a j ω)).lambdaMin ≤ lamMin / 2} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq (probReal_univ (μ := μ))
    nlinarith

/-- **Source-statement counterexample for Lemma A.5 (L1742)**: on `m = 2`, `n = 3` with
`a_j ∈ {(10, 0), (0, 10)}` i.i.d. uniform (`abar = 10`, `λ_min = 50`),
`ℙ(λ_min(M_3) ≤ 25) ≥ 1 / 4 > 2 * exp(-3 * 50^2 / (4 * 10^2))`. -/
theorem not_lemmaA5_verbatim :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (a : Fin 3 → Ω → EuclideanSpace ℝ (Fin 2)), iIndepFun a μ ∧ (∀ j, Measurable (a j)) ∧
      (∀ j ω, ‖a j ω‖ ≤ (10 : ℝ)) ∧
      (∀ j, ∫ ω, outerProd (a j ω) ∂μ = (50 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      ((50 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).lambdaMin = 50 ∧
      (1 / 4 : ℝ) ≤ μ.real {ω | (sampleSecondMoment (fun j ↦ a j ω)).lambdaMin ≤ 25} ∧
      (2 : ℝ) * Real.exp (-(3 : ℝ) * 50 ^ 2 / (4 * 10 ^ 2)) <
        μ.real {ω | (sampleSecondMoment (fun j ↦ a j ω)).lambdaMin ≤ 25} := by
  let ν : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have hν : IsProbabilityMeasure ν := ⟨by
    simp only [ν, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat, ENat.toENNReal_ofNat]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  let Ω := Fin 3 → Fin 2; let μ : Measure Ω := Measure.pi fun _ : Fin 3 ↦ ν
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦ EuclideanSpace.single k 10
  let a : Fin 3 → Ω → EuclideanSpace ℝ (Fin 2) := fun j ω ↦ e (ω j)
  let ωc : Fin 2 → Ω := fun k _ ↦ k
  have hω_mem (k : Fin 2) : ωc k ∈ {ω | (sampleSecondMoment (fun j ↦ a j ω)).lambdaMin ≤ 25} := by
    have hq := lambdaMin_le_quadForm (outerProd_isSymm (e k)) (EuclideanSpace.single (1 - k) 1)
    have hin : ⟪e k, EuclideanSpace.single (1 - k) (1 : ℝ)⟫_ℝ = 0 := by
      rw [inner_eq_sum_mc, Fin.sum_univ_two]; fin_cases k <;> norm_num [e, PiLp.single_apply]
    rw [outerProd_mulVec_dotProduct, hin, zero_pow (by norm_num), PiLp.norm_single, norm_one,
      one_pow, mul_one] at hq
    rw [Set.mem_ofPred_eq, show sampleSecondMoment (fun j ↦ a j (ωc k)) = outerProd (e k) by
      rw [sampleSecondMoment_def]; simp [a, ωc, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]]
    linarith
  have hsing (ω : Ω) : μ.real {ω} = 1 / 8 := by
    rw [Measure.real, show μ = Measure.pi fun _ : Fin 3 ↦ ν from rfl, Measure.pi_singleton]
    simp [show ∀ j : Fin 3, ν {ω j} = (2 : ℝ≥0∞)⁻¹ from fun j ↦ by simp [ν]]; norm_num
  have hprob : (1 / 4 : ℝ) ≤ μ.real {ω | (sampleSecondMoment (fun j ↦ a j ω)).lambdaMin ≤ 25} :=
    (show μ.real ({ωc 0, ωc 1} : Set Ω) = 1 / 4 by
      rw [← Set.singleton_union, measureReal_union (Set.disjoint_singleton.mpr fun h ↦ by
        simpa [ωc] using congrFun h 0) MeasurableSet.of_discrete, hsing _, hsing _]; norm_num
      ).symm.le.trans (measureReal_mono fun _ h ↦ by rcases h with rfl | rfl <;> exact hω_mem _)
  have hexp_lt : (2 : ℝ) * Real.exp (-(3 : ℝ) * 50 ^ 2 / (4 * 10 ^ 2)) < 1 / 4 := by
    have heinv : Real.exp (-(75 / 4 : ℝ)) < 1 / 8 := by
      rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (by norm_num)
        (by linarith [Real.add_one_lt_exp (by norm_num : (75 / 4 : ℝ) ≠ 0)])
    rw [show -(3 : ℝ) * 50 ^ 2 / (4 * 10 ^ 2) = -(75 / 4 : ℝ) by norm_num]; linarith
  refine ⟨Ω, inferInstance, μ, inferInstance, a,
    (iIndepFun_pi (μ := fun _ : Fin 3 ↦ ν) (X := fun _ (k : Fin 2) ↦ k)
      fun _ ↦ measurable_id.aemeasurable).comp (fun _ k ↦ e k) fun _ ↦ measurable_of_finite _,
    fun j ↦ (measurable_of_finite e).comp (measurable_pi_apply j),
    fun j ω ↦ by simp [a, e, PiLp.norm_single], fun j ↦ ?_,
    by rw [Matrix.isSymm_one.lambdaMin_smul (by norm_num), Matrix.lambdaMin_one, mul_one],
    hprob, hexp_lt.trans_le hprob⟩
  have hmap := integral_map (μ := μ) (φ := fun ω : Ω ↦ ω j) (measurable_pi_apply j).aemeasurable
    (measurable_of_finite (fun k : Fin 2 ↦ outerProd (e k))).aestronglyMeasurable
  rw [(measurePreserving_eval (fun _ : Fin 3 ↦ ν) j).map_eq] at hmap
  rw [← hmap, integral_fintype Integrable.of_finite]; ext i k
  simp only [Fin.sum_univ_two, show ∀ c : Fin 2, ν.real {c} = 1 / 2 from fun c ↦ by
    simp [ν, Measure.real]]
  fin_cases i <;> fin_cases k <;> norm_num [outerProd_apply, e, PiLp.single_apply, Matrix.one_apply]

end Papers.arxiv_2209_08657

end
