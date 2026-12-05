module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asma BenSaber, Sophie Dabo-Niang,
   Abderrazek Karoui, "Multivariate nonparametric regression by least squares Jacobi polynomials
   approximations", arXiv:2202.01283, https://arxiv.org/abs/2202.01283. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2202_01283.Defs

import PaperLib.Probability.Concentration.MatrixChernoff
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2202_01283.ErrorAnalysis
import Papers.arxiv_2202_01283.SobolevBridge
import Papers.arxiv_2202_01283.Stability

/-!
# Source Erratum Counterexample for Theorem 3

Formalizes an explicit overdetermined counterexample refuting the unguarded literal statement of
Theorem 3 in BenSaber, Dabo-Niang, and Karoui (`arXiv:2202.01283v1`, Section 3).

## Main declarations

* `not_theorem3_literal_missing_gamma`: counterexample at `d = 1, N = 1, α = -1 / 2, n = 100000`,
  `M_f = 1, σ = 1 / 10` (`ε_i ∈ {±1 / 10}`) refuting literal `\eqref{L2risk}` (which omits
  `γ_{α, d}` before `σ²` and inserts `η_α²` and `B_α ≤ 1`) for every `B ∈ (0, 1]`.

## Source correspondence
(`Multivariate_Regression_Final_02-02-2022.tex`)

* Theorem 3 (, `\eqref{Eq0.3}`): `not_theorem3_literal_missing_gamma`.

## Formalization notes

See `Papers/arxiv_2202_01283/README.md` (`## Formalization Notes`, §4) for exact statement
discrepancies and repaired versions in `Papers/arxiv_2202_01283/ErrorAnalysis.lean`.
-/

public section
noncomputable section

open Finset MeasureTheory Polynomial ProbabilityTheory Set
open scoped ENNReal NNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2202_01283

private lemma iIndepFun_comp_measurePreserving {Ω Ω' ι β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace β] {μ : Measure Ω} {ν : Measure Ω'} {g : Ω → Ω'}
    (hmp : MeasurePreserving g μ ν) {f : ι → Ω' → β} (hf : ∀ i, Measurable (f i))
    (hind : iIndepFun f ν) : iIndepFun (fun i ω ↦ f i (g ω)) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢; intro S s hs
  have hmS : MeasurableSet (⋂ i ∈ S, f i ⁻¹' s i) :=
    MeasurableSet.biInter S.countable_toSet fun i hi ↦ hf i (hs i hi)
  rw [show (⋂ i ∈ S, (fun ω ↦ f i (g ω)) ⁻¹' s i) = g ⁻¹' (⋂ i ∈ S, f i ⁻¹' s i) by ext; simp,
    hmp.measure_preimage hmS.nullMeasurableSet, hind S hs]
  exact Finset.prod_congr rfl fun i hi ↦
    (hmp.measure_preimage (hf i (hs i hi)).nullMeasurableSet).symm

private lemma inv_diag_ge_of_loewner {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix κ κ ℝ} (hAs : A.IsSymm) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hlo : (1 - δ) • (1 : Matrix κ κ ℝ) ≤ A) (hhi : A ≤ (1 + δ) • (1 : Matrix κ κ ℝ)) (m : κ) :
    1 / (1 + δ) ≤ A⁻¹ m m := by
  have hpd := (posDef_and_l2CondNumber_le_of_loewner hAs hδ0 hδ1 hlo hhi).1
  have hunit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hpd.isUnit
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hunit
  let e : κ → ℝ := Pi.single m 1
  let u : κ → ℝ := A⁻¹ *ᵥ e
  let v : κ → ℝ := e - (1 + δ) • u
  have hAu : A *ᵥ u = e := by
    dsimp only [u]; rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  have hpsd_nn : 0 ≤ v ⬝ᵥ (A *ᵥ v) := by
    have h := hpd.posSemidef.re_dotProduct_nonneg v
    simpa only [RCLike.re_to_real, star_trivial] using h
  have hhi_e : e ⬝ᵥ (A *ᵥ e) ≤ 1 + δ := by
    have hpsd := (Matrix.le_iff.mp hhi).re_dotProduct_nonneg e
    simp only [RCLike.re_to_real, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      show e ⬝ᵥ e = 1 by simp [e]] at hpsd
    linarith
  have huAe : u ⬝ᵥ (A *ᵥ e) = 1 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAs.eq, hAu]
    simp [e]
  have hve : v ⬝ᵥ (A *ᵥ v) = e ⬝ᵥ (A *ᵥ e) - 2 * (1 + δ) + (1 + δ) ^ 2 * A⁻¹ m m := by
    have hue : u ⬝ᵥ e = A⁻¹ m m := by
      rw [dotProduct_comm, show e ⬝ᵥ (A⁻¹ *ᵥ e) = A⁻¹ m m by simp [e]]
    have hAv : A *ᵥ v = A *ᵥ e - (1 + δ) • e := by
      simp only [v, Matrix.mulVec_sub, Matrix.mulVec_smul, hAu]
    rw [hAv]
    simp only [v, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [show e ⬝ᵥ e = 1 by simp [e], huAe, hue]
    ring
  have h1d : 0 < 1 + δ := by linarith
  have hle : (1 + δ) ≤ (1 + δ) ^ 2 * A⁻¹ m m := by linarith
  rw [div_le_iff₀' h1d]
  exact le_of_mul_le_mul_left (by nlinarith) h1d

private lemma sum_sq_inv_mul_trans_eq_inv_diag {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (F : Matrix (Fin n) κ ℝ)
    (hG_sym : (ProbabilityTheory.gramMatrix F).IsSymm)
    (hG_u : IsUnit (ProbabilityTheory.gramMatrix F).det) (c : ℝ) (m : κ) :
    ∑ i : Fin n, (c * ∑ k : κ, (ProbabilityTheory.gramMatrix F)⁻¹ m k * F i k) ^ 2 =
      c ^ 2 * (ProbabilityTheory.gramMatrix F)⁻¹ m m := by
  set G := ProbabilityTheory.gramMatrix F
  have hGinv_sym : G⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hG_sym.eq]
  have hmul : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hG_u
  simp_rw [mul_pow, ← Finset.mul_sum]
  congr 1
  calc ∑ i : Fin n, (∑ k : κ, G⁻¹ m k * F i k) ^ 2
      = ∑ i : Fin n, ∑ k₁ : κ, ∑ k₂ : κ, G⁻¹ m k₁ * F i k₁ * (G⁻¹ m k₂ * F i k₂) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sq, Finset.sum_mul_sum]
    _ = ∑ k₁ : κ, G⁻¹ m k₁ * ∑ k₂ : κ, (∑ i : Fin n, F i k₁ * F i k₂) * G⁻¹ m k₂ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ k₁ : κ, G⁻¹ m k₁ * ∑ k₂ : κ, G k₁ k₂ * G⁻¹ k₂ m := by
          refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
          congr 1; refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
          rw [← ProbabilityTheory.gramMatrix_apply, show G⁻¹ m k₂ = G⁻¹ k₂ m from by
            have h := congrFun (congrFun hGinv_sym.eq k₂) m
            simpa [Matrix.transpose_apply] using h]
    _ = ∑ k₁ : κ, G⁻¹ m k₁ * (1 : Matrix κ κ ℝ) k₁ m := by
          refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
          congr 1; simpa [Matrix.mul_apply] using congrFun (congrFun hmul k₁) m
    _ = G⁻¹ m m := by
          simp [Matrix.one_apply]

private lemma sum_tensorJacobiBasis_sq_one_d_le {α : ℝ} (hα : -1 / 2 ≤ α) (N : ℕ)
    {z : Fin 1 → ℝ} (hz : z ∈ unitCube 1) :
    ∑ m : Fin 1 → Fin (N + 1), (tensorJacobiBasis 1 α (fun j ↦ (m j).val) z) ^ 2 ≤
      (christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 2)) / gammaConst 1 α := by
  have hα_gt : -1 < α := by linarith
  have hγ_pos := gammaConst_pos 1 hα_gt
  rw [le_div_iff₀' hγ_pos, gammaConst_def, pow_one]
  have hsum1 :
      ∑ m : Fin 1 → Fin (N + 1), (tensorJacobiBasis 1 α (fun j ↦ (m j).val) z) ^ 2 =
        ∑ k : Fin (N + 1), (normShiftedJacobi α k.val (z 0)) ^ 2 := by
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (N + 1))) _ _ fun m ↦ ?_
    simp [tensorJacobiBasis_def]
  have hsum :
      ∑ m : Fin 1 → Fin (N + 1), (tensorJacobiBasis 1 α (fun j ↦ (m j).val) z) ^ 2 =
        ∑ k ∈ Finset.range (N + 1),
          ((shiftedJacobiPoly ℝ (α + 1) (α + 1) k).eval (z 0)) ^ 2 /
            shiftedJacobiNormSq (α + 1) (α + 1) k := by
    rw [hsum1, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (normShiftedJacobi α k (z 0)) ^ 2)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [normShiftedJacobi_def, div_pow,
      Real.sq_sqrt (shiftedJacobiNormSq_pos (by linarith) (by linarith) k).le]
  rw [hsum, christoffelConstant_def]
  exact Polynomial.beta_mul_sum_shiftedJacobi_sq_le hα N (mem_unitCube_iff.mp hz 0)

private lemma integrableOn_tensorWeight_one_d {α : ℝ} (hα : -1 < α) :
    IntegrableOn (tensorWeight 1 α) (unitCube 1) volume := by
  have ha : 0 < α + 1 := by linarith
  rw [IntegrableOn, unitCube_def, MeasureTheory.volume_pi, MeasureTheory.Measure.restrict_pi_pi]
  have h1 : Integrable (fun t : ℝ ↦ t ^ ((α + 1) - 1) * (1 - t) ^ ((α + 1) - 1))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    simpa [IntegrableOn, add_sub_cancel_right] using
      (integrableOn_Icc_betaWeight_mul (f := fun _ ↦ (1 : ℝ)) ha ha continuousOn_const)
  have hp := Integrable.fintype_prod (f := fun (_ : Fin 1) (t : ℝ) ↦
    t ^ ((α + 1) - 1) * (1 - t) ^ ((α + 1) - 1))
    (μ := fun _ : Fin 1 ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) fun _ ↦ h1
  refine hp.congr (ae_of_all _ fun x ↦ ?_)
  simp [tensorWeight_def, omegaWeight_def, add_sub_cancel_right]

private lemma integral_rankOneGram_neg_half_one :
    ∫ x : Fin 1 → ℝ, rankOneGram (-1 / 2) 1 1 x ∂betaProdMeasure 1 (-1 / 2) = 1 := by
  have hα : (-1 : ℝ) < -1 / 2 := by norm_num
  have : IsProbabilityMeasure (betaProdMeasure 1 (-1 / 2)) :=
    isProbabilityMeasure_betaProdMeasure 1 hα
  have hmeas : Measurable (rankOneGram (d := 1) (-1 / 2) 1 1) := by
    rw [show rankOneGram (d := 1) (-1 / 2) 1 1 = fun x ↦ Matrix.of fun m₁ m₂ ↦
        (gammaConst 1 (-1 / 2) / ((1 : ℕ) : ℝ)) *
          tensorJacobiBasis 1 (-1 / 2) (fun j ↦ (m₁ j).val) x *
          tensorJacobiBasis 1 (-1 / 2) (fun j ↦ (m₂ j).val) x from
        _root_.funext (rankOneGram_def (d := 1) (-1 / 2) 1 1)]
    fun_prop
  have hbdd : ∀ᵐ x ∂betaProdMeasure 1 (-1 / 2),
      ‖rankOneGram (d := 1) (-1 / 2) 1 1 x‖ ≤
        (christoffelConstant (-1 / 2) * ((1 : ℝ) + 1) ^ (2 * (-1 / 2 : ℝ) + 2)) ^ 1 :=
    (ae_mem_unitCube_betaProdMeasure 1 hα).mono fun _ hx ↦ by
      simpa only [Nat.cast_one, div_one] using rankOneGram_opNorm_le (by norm_num) 1 Nat.one_pos hx
  have hint := Integrable.of_bound hmeas.aestronglyMeasurable _ hbdd
  ext m₁ m₂
  let ev : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M m₁ m₂, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [show (∫ x, rankOneGram (-1 / 2) 1 1 x ∂betaProdMeasure 1 (-1 / 2)) m₁ m₂ =
      ∫ x, rankOneGram (-1 / 2) 1 1 x m₁ m₂ ∂betaProdMeasure 1 (-1 / 2) from
        (ev.integral_comp_comm hint).symm,
    show (fun x ↦ rankOneGram (-1 / 2) 1 1 x m₁ m₂) = fun x ↦ gammaConst 1 (-1 / 2) *
      (tensorJacobiBasis 1 (-1 / 2) (fun j ↦ (m₁ j).val) x *
        tensorJacobiBasis 1 (-1 / 2) (fun j ↦ (m₂ j).val) x) by
      ext x; simp only [rankOneGram_apply, Nat.cast_one, div_one, mul_assoc],
    integral_const_mul, integral_betaProdMeasure_tensorJacobiBasis_mul hα]
  by_cases hm : m₁ = m₂
  · subst hm; simp [Matrix.one_apply_eq, mul_inv_cancel₀ (gammaConst_pos 1 hα).ne']
  · have hval : (fun j : Fin 1 ↦ (m₁ j).val) ≠ fun j ↦ (m₂ j).val :=
      fun h ↦ hm (funext fun j ↦ Fin.ext (congrFun h j))
    simp [hm, hval, Matrix.one_apply_ne]

/-- **Source Erratum Disproof (Theorem 3, `\eqref{L2risk}` missing `γ_{α, d}` before `σ²`)**:
at `d = 1, N = 1, α = -1/2` (`γ_{-1/2, 1} = π`), `f = 0, M_f = 1`, scaled Rademacher noise
`ε_i ∈ {±1/10}` (`σ = 1/10`), `δ = 1/10`, `n = 100000`, the expected `L²`-risk strictly
exceeds the literal RHS of `\eqref{L2risk}` for every `B ∈ (0, 1]`. -/
theorem not_theorem3_literal_missing_gamma :
    let α : ℝ := -1 / 2; let N : ℕ := 1; let n : ℕ := 100000
    let δ : ℝ := 1 / 10; let M_f : ℝ := 1; let σ : ℝ := 1 / 10
    let f : (Fin 1 → ℝ) → ℝ := fun _ ↦ 0
    let νX : Measure (Fin n → Fin 1 → ℝ) := Measure.pi fun _ : Fin n ↦ betaProdMeasure 1 α
    let rad : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) •
      Measure.dirac false
    let νε : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ rad
    let μ : Measure ((Fin n → Fin 1 → ℝ) × (Fin n → Bool)) := νX.prod νε
    let X : Fin n → ((Fin n → Fin 1 → ℝ) × (Fin n → Bool)) → Fin 1 → ℝ := fun i ω ↦ ω.1 i
    let ε : Fin n → ((Fin n → Fin 1 → ℝ) × (Fin n → Bool)) → ℝ :=
      fun i ω ↦ if ω.2 i then 1 / 10 else -1 / 10
    let Y : Fin n → ((Fin n → Fin 1 → ℝ) × (Fin n → Bool)) → ℝ := fun i ω ↦ f (X i ω) + ε i ω
    IsProbabilityMeasure μ ∧ 1 ≤ N ∧ -1 / 2 ≤ α ∧ 0 < δ ∧ δ < 1 ∧ 0 < M_f ∧ 0 < σ ∧
    (∀ i, HasLaw (X i) (betaProdMeasure 1 α) μ) ∧ iIndepFun X μ ∧ iIndepFun ε μ ∧
    IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ ε i ω) μ ∧ (∀ i, MemLp (ε i) 2 μ) ∧
    (∀ i, ∫ ω, ε i ω ∂μ = 0) ∧ (∀ i, ∫ ω, (ε i ω) ^ 2 ∂μ = σ ^ 2) ∧
    (∀ x, |f x| ≤ M_f) ∧
    ∀ B : ℝ, 0 < B → B ≤ 1 →
      (((N + 1) ^ 1 : ℕ) : ℝ) / ((n : ℝ) * (1 - δ) ^ 2) *
          (σ ^ 2 + (etaConstant α ^ 2 * ((N : ℝ) + 1) ^ (2 * α + 1)) ^ 1 *
            jacobiWeightedNormSq 1 α (fun x ↦ f x - jacobiProj 1 α N f x)) +
        jacobiWeightedNormSq 1 α (fun x ↦ f x - jacobiProj 1 α N f x) +
        4 * M_f ^ 2 * (((N + 1) ^ 1 : ℕ) : ℝ) * gammaConst 1 α *
          Real.exp (- (n : ℝ) * δ ^ 2 / (2 * (B * ((N : ℝ) + 1) ^ (2 * α + 2)) ^ 1)) <
      ∫ ω, jacobiWeightedNormSq 1 α
        (fun x ↦ f x - truncJacobiEstimator α N M_f (X · ω) (Y · ω) x) ∂μ := by
  intro α N n δ M_f σ f νX rad νε μ X ε Y
  have hα : -1 < α := by norm_num [α]
  have hα_ge : -1 / 2 ≤ α := by norm_num [α]
  have hn_pos : 0 < n := by norm_num [n]
  have hδ0 : 0 < δ := by norm_num [δ]
  have hδ1 : δ < 1 := by norm_num [δ]
  have hMf : 0 ≤ M_f := by norm_num [M_f]
  have : IsProbabilityMeasure (betaProdMeasure 1 α) := isProbabilityMeasure_betaProdMeasure 1 hα
  have : IsProbabilityMeasure rad := ⟨by
    simp only [rad, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, one_div, mul_one]; exact ENNReal.inv_two_add_inv_two⟩
  have hνX_prob : IsProbabilityMeasure νX := by dsimp [νX]; infer_instance
  have hνε_prob : IsProbabilityMeasure νε := by dsimp [νε]; infer_instance
  have hμ_prob : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hγ : gammaConst 1 α = Real.pi := by
    rw [gammaConst_def, pow_one, ProbabilityTheory.beta, show α + 1 = 1 / 2 by norm_num [α],
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.Gamma_one_half_eq, Real.Gamma_one, div_one,
      Real.mul_self_sqrt Real.pi_pos.le]
  let epsVal : Bool → ℝ := fun b ↦ if b then 1 / 10 else -1 / 10
  have hepsVal_sq : ∀ b : Bool, epsVal b ^ 2 = 1 / 100 := fun b ↦ by
    cases b <;> norm_num [epsVal]
  have hX_ind := iIndepFun_comp_measurePreserving (MeasureTheory.measurePreserving_fst (μ := νX)
    (ν := νε)) (fun i ↦ measurable_pi_apply i) (ProbabilityTheory.iIndepFun_pi fun _ ↦
      aemeasurable_id)
  have hε_ind := iIndepFun_comp_measurePreserving (MeasureTheory.measurePreserving_snd (μ := νX)
    (ν := νε)) (fun i ↦ (measurable_of_countable epsVal).comp (measurable_pi_apply i))
    (ProbabilityTheory.iIndepFun_pi fun _ ↦ (measurable_of_countable epsVal).aemeasurable)
  have hε_m : ∀ i, Measurable (ε i) :=
    fun i ↦ (measurable_of_countable epsVal).comp ((measurable_pi_apply i).comp measurable_snd)
  have hε_bdd : ∀ i ω, |ε i ω| = 1 / 10 := fun i ω ↦ by
    dsimp only [ε]; split_ifs <;> norm_num
  have hε_L2 : ∀ i, MemLp (ε i) 2 μ := fun i ↦ MemLp.of_bound (hε_m i).aestronglyMeasurable
    (1 / 10) (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, hε_bdd i ω])
  have hε_mean : ∀ i, ∫ ω, ε i ω ∂μ = 0 := fun i ↦ by
    have hlaw : HasLaw (fun ω : (Fin n → Fin 1 → ℝ) × (Fin n → Bool) ↦ ω.2 i) rad μ :=
      ((MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ rad) i).comp
        (MeasureTheory.measurePreserving_snd (μ := νX) (ν := νε))).hasLaw
    have hc := hlaw.integral_comp (measurable_of_countable epsVal).aestronglyMeasurable
    dsimp only [Function.comp_def, ε, epsVal] at hc ⊢
    rw [hc, integral_fintype (f := fun b : Bool ↦ if b then (1 / 10 : ℝ) else -1 / 10)
      Integrable.of_finite]
    simp [rad, Measure.real]; norm_num
  have hε_var : ∀ i, ∫ ω, (ε i ω) ^ 2 ∂μ = σ ^ 2 := fun i ↦ by
    simp_rw [show ∀ ω, (ε i ω) ^ 2 = (1 / 10 : ℝ) ^ 2 from fun ω ↦ by
      rw [← sq_abs, hε_bdd i ω]]
    simp [σ]
  refine ⟨hμ_prob, le_rfl, hα_ge, hδ0, hδ1, by norm_num [M_f], by norm_num [σ],
    fun i ↦ ((MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ betaProdMeasure 1 α)
      i).comp MeasureTheory.measurePreserving_fst).hasLaw, hX_ind, hε_ind,
    ProbabilityTheory.indepFun_prod (μ := νX) (ν := νε) measurable_id (Measurable.of_eval fun i ↦
      (measurable_of_countable epsVal).comp (measurable_pi_apply i)),
    hε_L2, hε_mean, hε_var, fun _ ↦ by norm_num [f, M_f], fun B hB0 hB1 ↦ ?_⟩
  have hnorm0 : jacobiWeightedNormSq 1 α (fun x ↦ f x - jacobiProj 1 α N f x) = 0 := by
    simp [jacobiWeightedNormSq_def, jacobiProj_def, jacobiCoeff_def, jacobiWeightedInner_def, f]
  let κ := Fin 1 → Fin (N + 1)
  let G_mat : (Fin n → Fin 1 → ℝ) → Matrix κ κ ℝ :=
    fun x ↦ ProbabilityTheory.gramMatrix (designMatrix α N x)
  let Ω_G : Set (Fin n → Fin 1 → ℝ) :=
    {x | (1 - δ) • (1 : Matrix κ κ ℝ) ≤ G_mat x ∧ G_mat x ≤ (1 + δ) • (1 : Matrix κ κ ℝ)}
  have hG_sym : ∀ x, (G_mat x).IsSymm := fun x ↦ ProbabilityTheory.gramMatrix_isSymm _
  have hΩ_G_eq : Ω_G = {x | ‖G_mat x - 1‖ ≤ δ} := by
    ext x
    exact ((hG_sym x).norm_sub_one_le_iff_loewner δ).symm
  have hG_cont : Continuous G_mat := by
    refine continuous_pi fun m₁ ↦ continuous_pi fun m₂ ↦ ?_
    simp only [G_mat, ProbabilityTheory.gramMatrix_apply, designMatrix_apply]
    fun_prop
  have hΩ_G_meas : MeasurableSet Ω_G := by
    rw [hΩ_G_eq]
    exact measurableSet_le (continuous_norm.comp (hG_cont.sub continuous_const)).measurable
      measurable_const
  let Z : Fin n → (Fin n → Fin 1 → ℝ) → Matrix κ κ ℝ := fun i x ↦ rankOneGram α N 1 (x i)
  have hR1_cont : Continuous (rankOneGram (d := 1) α N 1) := by
    rw [show rankOneGram (d := 1) α N 1 = fun z ↦ Matrix.of fun m₁ m₂ ↦
        (gammaConst 1 α / ((1 : ℕ) : ℝ)) * tensorJacobiBasis 1 α (fun j ↦ (m₁ j).val) z *
          tensorJacobiBasis 1 α (fun j ↦ (m₂ j).val) z from
      _root_.funext (rankOneGram_def (d := 1) α N 1)]
    fun_prop
  have hZ_ind : iIndepFun Z νX := ProbabilityTheory.iIndepFun_pi
    (μ := fun _ : Fin n ↦ betaProdMeasure 1 α) (X := fun _ z ↦ rankOneGram α N 1 z)
    fun _ ↦ hR1_cont.measurable.aemeasurable
  have hZ_meas : ∀ i, AEMeasurable (Z i) νX := fun i ↦
    (hR1_cont.measurable.comp (measurable_pi_apply i)).aemeasurable
  have hZ_psd : ∀ i, ∀ᵐ x ∂νX, (Z i x).PosSemidef := fun i ↦
    Filter.Eventually.of_forall fun x ↦ rankOneGram_posSemidef hα N 1 (x i)
  set K : ℝ := (christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 2)) ^ 1
  have hK_val : K = 4 := by
    rw [show K = christoffelConstant α * ((1 : ℝ) + 1) ^ (2 * (-1 / 2 : ℝ) + 2) by simp [K, N, α],
      christoffelConstant_def, ite_eq_right (by norm_num [α])]; norm_num
  have hK_pos : 0 < K := by rw [hK_val]; norm_num
  have hZ_bdd : ∀ i, ∀ᵐ x ∂νX, ‖Z i x‖ ≤ K := fun i ↦ by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ betaProdMeasure 1 α) i
    have hlaw : νX.map (fun x : Fin n → Fin 1 → ℝ ↦ x i) = betaProdMeasure 1 α := hmp.map_eq
    filter_upwards [(ae_map_iff (measurable_pi_apply i).aemeasurable (measurableSet_unitCube 1)).mp
      (hlaw ▸ ae_mem_unitCube_betaProdMeasure 1 hα)] with x hx
    simpa only [Z, Nat.cast_one, div_one] using rankOneGram_opNorm_le hα_ge N Nat.one_pos hx
  have hZ_mean : ∀ i, ∫ x, Z i x ∂νX = 1 := fun i ↦ by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ betaProdMeasure 1 α) i
    change ∫ x, (rankOneGram (d := 1) α N 1 ∘ Function.eval i) x
      ∂(Measure.pi fun _ ↦ betaProdMeasure 1 α) = 1
    rw [hmp.hasLaw.integral_comp hR1_cont.aestronglyMeasurable]
    exact integral_rankOneGram_neg_half_one
  have havg_eq : ∀ x, (n : ℝ)⁻¹ • ∑ i : Fin n, Z i x = G_mat x := fun x ↦ by
    change (n : ℝ)⁻¹ • ∑ i : Fin n, rankOneGram α N 1 (x i) =
      ProbabilityTheory.gramMatrix (designMatrix α N x)
    rw [gramMatrix_designMatrix_eq_sum hα N x]; ext m₁ m₂
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum,
      rankOneGram_apply, Nat.cast_one, div_one]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hchern := Matrix.matrix_chernoff_loewner_avg hn_pos hZ_ind hZ_meas hZ_psd hK_pos hZ_bdd
    hZ_mean hδ0 hδ1
  simp_rw [havg_eq] at hchern
  have hΩ_prob_ge : (63 / 64 : ℝ) ≤ νX.real Ω_G := by
    have hexp_bound : Real.exp (-(n : ℝ) * Matrix.chernoffUpperRate δ / K) < 1 / 256 := by
      have hrate := sq_div_three_le_chernoffUpperRate hδ0.le hδ1.le
      have harg : -(n : ℝ) * Matrix.chernoffUpperRate δ / K ≤ -8 := by
        rw [hK_val]
        have h1 : (n : ℝ) * (δ ^ 2 / 3) / 4 ≤ (n : ℝ) * Matrix.chernoffUpperRate δ / 4 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrate (Nat.cast_nonneg n))
            (by norm_num)
        nlinarith [show (8 : ℝ) ≤ (n : ℝ) * (δ ^ 2 / 3) / 4 by norm_num [n, δ]]
      have h2 : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
      have h8 : Real.exp (-8 : ℝ) < 1 / 256 := by
        rw [show (-8 : ℝ) = (8 : ℕ) * (-1 : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_neg,
          ← one_div]
        exact (pow_lt_pow_left₀ (one_div_lt_one_div_of_lt (by norm_num) h2)
          (by positivity) (by norm_num)).trans_eq (by norm_num)
      exact (Real.exp_le_exp.mpr harg).trans_lt h8
    have hcard : Fintype.card κ = 2 := by simp [κ, N]
    rw [hcard] at hchern
    change 1 - 2 * ((2 : ℕ) : ℝ) * Real.exp (-(n : ℝ) * Matrix.chernoffUpperRate δ / K) ≤
      νX.real Ω_G at hchern
    linarith
  let L : ((Fin n → Fin 1 → ℝ) × (Fin n → Bool)) → ℝ := fun ω ↦
    jacobiWeightedNormSq 1 α (fun z ↦ f z - truncJacobiEstimator α N M_f (X · ω) (Y · ω) z)
  have hw_meas : Measurable (tensorWeight 1 α) := by
    have heq : tensorWeight 1 α = fun z ↦ ∏ j : Fin 1, (z j ^ α * (1 - z j) ^ α) := by
      ext z; simp [tensorWeight_def, omegaWeight_def]
    rw [heq]; fun_prop
  have hL_bdd : ∀ ω, 0 ≤ L ω ∧ L ω ≤ Real.pi := fun ω ↦ by
    refine ⟨jacobiWeightedNormSq_nonneg _, ?_⟩
    rw [show L ω = jacobiWeightedNormSq 1 α (fun z ↦ f z - truncJacobiEstimator α N M_f
      (X · ω) (Y · ω) z) from rfl, jacobiWeightedNormSq_def, ← hγ,
      ← integral_unitCube_tensorWeight 1 hα]
    refine setIntegral_mono_on ?_ (integrableOn_tensorWeight_one_d hα) (measurableSet_unitCube 1)
      fun z hz ↦ ?_
    · have hcont :
          Continuous (fun z ↦ (f z - truncJacobiEstimator α N M_f (X · ω) (Y · ω) z) ^ 2) := by
        simp only [f, zero_sub, neg_sq, truncJacobiEstimator_eq_clamp α N hMf,
          jacobiOlsEstimator_def]
        fun_prop
      exact (integrableOn_tensorWeight_one_d hα).mono'
        ((hcont.aestronglyMeasurable).mul hw_meas.aestronglyMeasurable)
        ((ae_restrict_mem (measurableSet_unitCube 1)).mono fun z hz ↦ by
          have habs : |truncJacobiEstimator α N M_f (X · ω) (Y · ω) z| ≤ 1 := by
            simpa only [M_f] using abs_truncJacobiEstimator_le α N hMf (X · ω) (Y · ω) z
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (tensorWeight_nonneg hz))]
          dsimp only [f]
          simp only [zero_sub, neg_sq]
          have hsq : truncJacobiEstimator α N M_f (X · ω) (Y · ω) z ^ 2 ≤ 1 := by
            rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (one_pow 2)
          exact (mul_le_mul_of_nonneg_right hsq (tensorWeight_nonneg hz)).trans_eq (one_mul _))
    · have habs : |truncJacobiEstimator α N M_f (X · ω) (Y · ω) z| ≤ 1 := by
        simpa only [M_f] using abs_truncJacobiEstimator_le α N hMf (X · ω) (Y · ω) z
      have hsq : (f z - truncJacobiEstimator α N M_f (X · ω) (Y · ω) z) ^ 2 ≤ 1 := by
        dsimp only [f]
        rw [zero_sub, neg_sq, ← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (one_pow 2)
      exact (mul_le_mul_of_nonneg_right hsq (tensorWeight_nonneg hz)).trans_eq (one_mul _)
  have hL_int : Integrable L μ := by
    let F_int : (κ → ℝ) → (Fin 1 → ℝ) → ℝ := fun c z ↦
      (max (-M_f) (min M_f (∑ m : κ, c m * tensorJacobiBasis 1 α (fun j ↦ (m j).val) z))) ^ 2 *
        tensorWeight 1 α z
    have hF_dom : ∀ c : κ → ℝ, ∀ᵐ z ∂volume.restrict (unitCube 1),
        ‖F_int c z‖ ≤ tensorWeight 1 α z := fun c ↦
      (ae_restrict_mem (measurableSet_unitCube 1)).mono fun z hz ↦ by
        have hclamp : |max (-M_f) (min M_f (∑ m : κ, c m *
            tensorJacobiBasis 1 α (fun j ↦ (m j).val) z))| ≤ 1 :=
          abs_le.mpr ⟨by linarith [le_max_left (-M_f) (min M_f (∑ m : κ, c m *
            tensorJacobiBasis 1 α (fun j ↦ (m j).val) z))],
            max_le (by norm_num [M_f]) ((min_le_left _ _).trans (by norm_num [M_f]))⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (tensorWeight_nonneg hz))]
        have hsq : max (-M_f) (min M_f (∑ m : κ, c m *
            tensorJacobiBasis 1 α (fun j ↦ (m j).val) z)) ^ 2 ≤ 1 := by
          rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hclamp 2).trans_eq (one_pow 2)
        exact (mul_le_mul_of_nonneg_right hsq (tensorWeight_nonneg hz)).trans_eq (one_mul _)
    have hF_meas : ∀ c : κ → ℝ, AEStronglyMeasurable (F_int c) (volume.restrict (unitCube 1)) :=
      fun c ↦ ((by fun_prop : Continuous fun z ↦ (max (-M_f) (min M_f (∑ m : κ, c m *
        tensorJacobiBasis 1 α (fun j ↦ (m j).val) z))) ^ 2).aestronglyMeasurable).mul
        hw_meas.aestronglyMeasurable
    have hL_c : Continuous (fun c : κ → ℝ ↦ ∫ z in unitCube 1, F_int c z) :=
      MeasureTheory.continuous_of_dominated hF_meas hF_dom (integrableOn_tensorWeight_one_d hα)
        (ae_of_all _ fun _ ↦ by dsimp only [F_int]; fun_prop)
    have hF_m : Measurable (fun ω : (Fin n → Fin 1 → ℝ) × (Fin n → Bool) ↦
        designMatrix α N (X · ω)) := Measurable.of_eval fun i ↦ Measurable.of_eval fun m ↦ by
      simp only [designMatrix_apply]
      exact measurable_const.mul ((continuous_tensorJacobiBasis 1 α _).measurable.comp
        ((measurable_pi_apply i).comp measurable_fst))
    have hG_m : Measurable (fun ω : (Fin n → Fin 1 → ℝ) × (Fin n → Bool) ↦
        ProbabilityTheory.gramMatrix (designMatrix α N (X · ω))) :=
      Measurable.of_eval fun m₁ ↦ Measurable.of_eval fun m₂ ↦ by
        simp only [ProbabilityTheory.gramMatrix_apply]
        exact Finset.measurable_sum Finset.univ fun i _ ↦
          ((measurable_pi_apply m₁).comp ((measurable_pi_apply i).comp hF_m)).mul
            ((measurable_pi_apply m₂).comp ((measurable_pi_apply i).comp hF_m))
    have hGinv_m : Measurable (fun ω : (Fin n → Fin 1 → ℝ) × (Fin n → Bool) ↦
        (ProbabilityTheory.gramMatrix (designMatrix α N (X · ω)))⁻¹) := by
      classical
      refine Measurable.of_eval fun m₁ ↦ Measurable.of_eval fun m₂ ↦ ?_
      simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul]
      exact ((Continuous.matrix_det continuous_id).measurable.inv.comp hG_m).mul
        (((continuous_apply m₂).comp ((continuous_apply m₁).comp
          (Continuous.matrix_adjugate continuous_id))).measurable.comp hG_m)
    have hY_m : ∀ i, Measurable (Y i) := fun i ↦ by
      simp only [Y, f, zero_add]; exact hε_m i
    have hc_m : Measurable (fun ω ↦ jacobiOlsCoeffs α N (X · ω) (Y · ω)) := by
      classical
      refine Measurable.of_eval fun m₁ ↦ ?_
      simp only [jacobiOlsCoeffs_def, ProbabilityTheory.multipleOlsEstimate_apply, Matrix.mulVec,
        dotProduct, Matrix.transpose_apply]
      exact Finset.measurable_sum Finset.univ fun m₂ _ ↦ (((measurable_pi_apply m₂).comp
        ((measurable_pi_apply m₁).comp hGinv_m)).mul (Finset.measurable_sum Finset.univ fun i _ ↦
          (((measurable_pi_apply m₂).comp ((measurable_pi_apply i).comp hF_m)).mul
            ((hY_m i).const_mul _))))
    have hL_eq : L = fun ω ↦ ∫ z in unitCube 1, F_int (jacobiOlsCoeffs α N (X · ω) (Y · ω)) z := by
      ext ω
      simp only [L, jacobiWeightedNormSq_def, F_int, f, zero_sub, neg_sq,
        truncJacobiEstimator_eq_clamp α N hMf, jacobiOlsEstimator_def]
      rfl
    rw [hL_eq]
    refine Integrable.of_mem_Icc 0 Real.pi (hL_c.measurable.comp hc_m).aemeasurable
      (ae_of_all _ fun ω ↦ by rw [← congrFun hL_eq ω]; exact hL_bdd ω)
  have hinner_ge : ∀ x ∈ Ω_G,
      (20 / 11 : ℝ) * Real.pi / (100 * (n : ℝ)) ≤ ∫ b : Fin n → Bool, L (x, b) ∂νε := by
    intro x hx
    have hpd : (G_mat x).PosDef :=
      (posDef_and_l2CondNumber_le_of_loewner (hG_sym x) hδ0 hδ1 hx.1 hx.2).1
    have hunit : IsUnit (G_mat x).det := (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
    let F := designMatrix α N x
    have hF_mul : G_mat x * (G_mat x)⁻¹ = 1 := Matrix.mul_nonsing_inv (G_mat x) hunit
    have htrunc_eq : ∀ b : Fin n → Bool,
        L (x, b) = ∑ m : κ, (jacobiOlsCoeffs α N x (fun i ↦ epsVal (b i)) m) ^ 2 := by
      intro b
      set c := jacobiOlsCoeffs α N x (fun i ↦ epsVal (b i))
      set y : Fin n → ℝ := fun i ↦ Real.sqrt (gammaConst 1 α / (n : ℝ)) * epsVal (b i)
      have hGc : G_mat x *ᵥ c = Fᵀ *ᵥ y := by
        simp only [c, jacobiOlsCoeffs_def, ProbabilityTheory.multipleOlsEstimate_def]
        change G_mat x *ᵥ ((G_mat x)⁻¹ *ᵥ (Fᵀ *ᵥ y)) = Fᵀ *ᵥ y
        rw [Matrix.mulVec_mulVec, hF_mul, Matrix.one_mulVec]
      have hy_sq : y ⬝ᵥ y = Real.pi / 100 := by
        have hterm : ∀ i : Fin n, y i * y i = Real.pi / (100 * (n : ℝ)) := fun i ↦ by
          dsimp only [y]
          rw [show (Real.sqrt (gammaConst 1 α / (n : ℝ)) * epsVal (b i)) *
              (Real.sqrt (gammaConst 1 α / (n : ℝ)) * epsVal (b i)) =
            (Real.sqrt (gammaConst 1 α / (n : ℝ))) ^ 2 * (epsVal (b i)) ^ 2 by ring,
            Real.sq_sqrt (div_nonneg (gammaConst_pos 1 hα).le (Nat.cast_nonneg n)), hγ,
            hepsVal_sq]
          ring
        simp only [dotProduct, hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp [show (n : ℝ) ≠ 0 by norm_num [n]]
      have hc_norm_le : c ⬝ᵥ c ≤ Real.pi / 90 := by
        have hdot : c ⬝ᵥ (G_mat x *ᵥ c) = (F *ᵥ c) ⬝ᵥ (F *ᵥ c) := by
          rw [show G_mat x = ProbabilityTheory.gramMatrix F from rfl,
            ProbabilityTheory.dotProduct_gramMatrix_mulVec F c, dotProduct]
          exact Finset.sum_congr rfl fun _ _ ↦ sq _
        have hdot_y : (F *ᵥ c) ⬝ᵥ (F *ᵥ c) = (F *ᵥ c) ⬝ᵥ y := by
          rw [← hdot, hGc, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        have hdiff_nn : 0 ≤ (F *ᵥ c - y) ⬝ᵥ (F *ᵥ c - y) :=
          Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
        have hFc_le : (F *ᵥ c) ⬝ᵥ (F *ᵥ c) ≤ y ⬝ᵥ y := by
          have hsub : (F *ᵥ c - y) ⬝ᵥ (F *ᵥ c - y) =
              (F *ᵥ c) ⬝ᵥ (F *ᵥ c) - 2 * ((F *ᵥ c) ⬝ᵥ y) + y ⬝ᵥ y := by
            simp only [dotProduct_sub, sub_dotProduct, dotProduct_comm y (F *ᵥ c)]; ring
          linarith
        have hlo : (1 - δ) * (c ⬝ᵥ c) ≤ c ⬝ᵥ (G_mat x *ᵥ c) := by
          have hpsd := (Matrix.le_iff.mp hx.1).re_dotProduct_nonneg c
          simp only [RCLike.re_to_real, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
            Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hpsd
          linarith
        have h90 : (9 / 10 : ℝ) * (c ⬝ᵥ c) ≤ Real.pi / 100 := by
          rw [show (1 - δ : ℝ) = 9 / 10 by norm_num [δ]] at hlo
          linarith
        linarith
      have hest_bdd : ∀ z ∈ unitCube 1, |jacobiOlsEstimator α N x (fun i ↦ epsVal (b i)) z| ≤ 1 :=
        fun z hz ↦ by
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c
            (fun m : κ ↦ tensorJacobiBasis 1 α (fun j ↦ (m j).val) z)
          have hphi := sum_tensorJacobiBasis_sq_one_d_le hα_ge N hz
          rw [christoffelConstant_def, ite_eq_right (by norm_num [α]), hγ,
            show ((N : ℝ) + 1) ^ (2 * α + 2) = 2 by norm_num [N, α]] at hphi
          have hc_sq : ∑ m : κ, c m ^ 2 = c ⬝ᵥ c := by
            rw [dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ sq _
          have hest_sq : jacobiOlsEstimator α N x (fun i ↦ epsVal (b i)) z ^ 2 ≤ 1 ^ 2 := by
            rw [jacobiOlsEstimator_def]
            refine hcs.trans ?_
            rw [hc_sq]
            have hmul := mul_le_mul hc_norm_le hphi (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              (by positivity)
            have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
            have hbound : (Real.pi / 90) * ((2 * 2) / Real.pi) ≤ 1 ^ 2 := by
              rw [show (Real.pi / 90) * ((2 * 2) / Real.pi) = 4 / 90 by field_simp [hpi_ne]; ring]
              norm_num
            exact hmul.trans hbound
          exact abs_le.mpr (abs_le_of_sq_le_sq' hest_sq (by norm_num))
      have hL_eq_ols : L (x, b) =
          jacobiWeightedNormSq 1 α (jacobiOlsEstimator α N x (fun i ↦ epsVal (b i))) := by
        simp only [L, jacobiWeightedNormSq_def, Y, f, zero_sub, zero_add, neg_sq]
        refine setIntegral_congr_fun (measurableSet_unitCube 1) fun z hz ↦ ?_
        have hb := abs_le.mp (hest_bdd z hz)
        rw [truncJacobiEstimator_eq_clamp α N hMf]
        dsimp only [M_f]
        rw [min_eq_right hb.2, max_eq_right hb.1]
      rw [hL_eq_ols, show jacobiOlsEstimator α N x (fun i ↦ epsVal (b i)) = fun z ↦
          ∑ m : κ, c m * tensorJacobiBasis 1 α (fun j ↦ (m j).val) z from
        _root_.funext (jacobiOlsEstimator_def α N x _)]
      exact jacobiWeightedNormSq_linComb hα N c
    simp_rw [htrunc_eq]
    have hcoeff : ∀ m : κ,
        Integrable (fun b : Fin n → Bool ↦
          (jacobiOlsCoeffs α N x (fun i ↦ epsVal (b i)) m) ^ 2) νε ∧
        ∫ b : Fin n → Bool, (jacobiOlsCoeffs α N x (fun i ↦ epsVal (b i)) m) ^ 2 ∂νε =
          (1 / 100 : ℝ) * (Real.pi / (n : ℝ)) * (G_mat x)⁻¹ m m := fun m ↦ by
      let A : Fin n → ℝ := fun i ↦
        Real.sqrt (Real.pi / (n : ℝ)) * ∑ k : κ, (G_mat x)⁻¹ m k * F i k
      let W : Fin n → (Fin n → Bool) → ℝ := fun i b ↦ A i * epsVal (b i)
      have hW_eq : ∀ b, jacobiOlsCoeffs α N x (fun i ↦ epsVal (b i)) m = ∑ i : Fin n, W i b :=
        fun b ↦ by
          simp only [jacobiOlsCoeffs_def, ProbabilityTheory.multipleOlsEstimate_apply,
            Matrix.mulVec, dotProduct, Matrix.transpose_apply, hγ]
          calc ∑ k : κ, (G_mat x)⁻¹ m k * ∑ i : Fin n, F i k *
                (Real.sqrt (Real.pi / (n : ℝ)) * epsVal (b i))
              = ∑ i : Fin n, ∑ k : κ, (G_mat x)⁻¹ m k * F i k *
                  (Real.sqrt (Real.pi / (n : ℝ)) * epsVal (b i)) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k _ ↦ by ring
            _ = ∑ i : Fin n, W i b := Finset.sum_congr rfl fun i _ ↦ by
                  dsimp only [W, A]
                  rw [Finset.mul_sum, Finset.sum_mul]
                  exact Finset.sum_congr rfl fun k _ ↦ by ring
      simp_rw [hW_eq]
      have hW_ind : iIndepFun W νε :=
        (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n ↦ rad)
          (X := fun _ t ↦ epsVal t) fun _ ↦
            (measurable_of_countable epsVal).aemeasurable).comp
          (fun i v ↦ A i * v) fun i ↦ measurable_const.mul measurable_id
      have hW_L2 : ∀ i, MemLp (W i) 2 νε := fun i ↦
        MemLp.of_bound ((measurable_const.mul ((measurable_of_countable epsVal).comp
          (measurable_pi_apply i))).aestronglyMeasurable) (|A i| * (1 / 10))
          (ae_of_all _ fun b ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            cases b i <;> norm_num [epsVal])
      have hW_mean : ∀ i, ∫ b, W i b ∂νε = 0 := fun i ↦ by
        have hlaw : HasLaw (fun b : Fin n → Bool ↦ b i) rad νε :=
          (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ rad) i).hasLaw
        have hc := hlaw.integral_comp (measurable_of_countable epsVal).aestronglyMeasurable
        dsimp only [Function.comp_def, W] at hc ⊢
        rw [integral_const_mul, hc, integral_fintype (f := epsVal) Integrable.of_finite]
        simp [rad, Measure.real, epsVal]; norm_num
      have hW_var : ∀ i, ∫ b, (W i b) ^ 2 ∂νε = (1 / 100 : ℝ) * (A i) ^ 2 := fun i ↦ by
        simp_rw [show ∀ b, (W i b) ^ 2 = (1 / 100 : ℝ) * (A i) ^ 2 from fun b ↦ by
          dsimp only [W]; rw [mul_pow, hepsVal_sq (b i)]; ring]
        simp
      refine ⟨(memLp_finsetSum Finset.univ fun i _ ↦ hW_L2 i).integrable_sq, ?_⟩
      rw [integral_sum_sq_eq_sum_of_iIndepFun hW_ind hW_L2 hW_mean]
      simp_rw [hW_var, ← Finset.mul_sum, mul_assoc]
      have hs := sum_sq_inv_mul_trans_eq_inv_diag F (hG_sym x) hunit
        (Real.sqrt (Real.pi / (n : ℝ))) m
      rw [Real.sq_sqrt (div_nonneg Real.pi_pos.le (Nat.cast_nonneg n))] at hs
      exact congrArg ((1 / 100 : ℝ) * ·) hs
    rw [integral_finsetSum Finset.univ fun m _ ↦ (hcoeff m).1]
    simp_rw [fun m ↦ (hcoeff m).2]
    have hterm_ge : ∀ m : κ, (1 / 100 : ℝ) * (Real.pi / (n : ℝ)) * (1 / (1 + δ)) ≤
        (1 / 100 : ℝ) * (Real.pi / (n : ℝ)) * (G_mat x)⁻¹ m m := fun m ↦
      mul_le_mul_of_nonneg_left (inv_diag_ge_of_loewner (hG_sym x) hδ0 hδ1 hx.1 hx.2 m)
        (by positivity)
    have hsum_ge :
        ∑ m : κ, (1 / 100 : ℝ) * (Real.pi / (n : ℝ)) * (1 / (1 + δ)) ≤
          ∑ m : κ, (1 / 100 : ℝ) * (Real.pi / (n : ℝ)) * (G_mat x)⁻¹ m m :=
      Finset.sum_le_sum fun m _ ↦ hterm_ge m
    have hcard : (Fintype.card κ : ℝ) = 2 := by simp [κ, N]
    have hconst_sum :
        (∑ m : κ, (1 / 100 : ℝ) * (Real.pi / (n : ℝ)) * (1 / (1 + δ))) =
          (20 / 11 : ℝ) * Real.pi / (100 * (n : ℝ)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      norm_num [δ]
      ring
    exact hconst_sum ▸ hsum_ge
  have hprod_eq : ∫ ω, L ω ∂μ = ∫ x : Fin n → Fin 1 → ℝ, (∫ b : Fin n → Bool, L (x, b) ∂νε) ∂νX :=
    MeasureTheory.integral_prod L hL_int
  have houter_int : Integrable (fun x : Fin n → Fin 1 → ℝ ↦ ∫ b : Fin n → Bool, L (x, b) ∂νε) νX :=
    hL_int.integral_prod_left
  have houter_nn : ∀ x : Fin n → Fin 1 → ℝ, 0 ≤ ∫ b : Fin n → Bool, L (x, b) ∂νε := fun x ↦
    integral_nonneg fun b ↦ (hL_bdd (x, b)).1
  have hset_le :
      ∫ x in Ω_G, (∫ b : Fin n → Bool, L (x, b) ∂νε) ∂νX ≤
        ∫ x : Fin n → Fin 1 → ℝ, (∫ b : Fin n → Bool, L (x, b) ∂νε) ∂νX :=
    setIntegral_le_integral houter_int (ae_of_all _ houter_nn)
  have hconst_int : IntegrableOn (fun _ : Fin n → Fin 1 → ℝ ↦
      (20 / 11 : ℝ) * Real.pi / (100 * (n : ℝ))) Ω_G νX := integrableOn_const
  have hmono_set :
      νX.real Ω_G * ((20 / 11 : ℝ) * Real.pi / (100 * (n : ℝ))) ≤
        ∫ x in Ω_G, (∫ b : Fin n → Bool, L (x, b) ∂νε) ∂νX := by
    refine (setIntegral_mono_on hconst_int houter_int.integrableOn hΩ_G_meas hinner_ge).trans_eq'
      ?_
    rw [setIntegral_const, smul_eq_mul]
  have hrisk_ge : (63 / 64 : ℝ) * ((20 / 11 : ℝ) * Real.pi / (100 * (n : ℝ))) ≤ ∫ ω, L ω ∂μ := by
    rw [hprod_eq]
    have hmul := mul_le_mul_of_nonneg_right hΩ_prob_ge
      (by positivity : 0 ≤ (20 / 11 : ℝ) * Real.pi / (100 * (n : ℝ)))
    exact hmul.trans (hmono_set.trans hset_le)
  have hexp_B : Real.exp (- (n : ℝ) * δ ^ 2 / (2 * (B * ((N : ℝ) + 1) ^ (2 * α + 2)) ^ 1)) <
      1 / 10 ^ 12 := by
    rw [show ((N : ℝ) + 1) ^ (2 * α + 2) = 2 by norm_num [N, α], pow_one]
    have harg : -(n : ℝ) * δ ^ 2 / (2 * (B * 2)) ≤ -40 := by
      have hB2_pos : 0 < 2 * (B * 2) := by positivity
      have hB2_le : 2 * (B * 2) ≤ 4 := by linarith
      have hdiv : (n : ℝ) * δ ^ 2 / 4 ≤ (n : ℝ) * δ ^ 2 / (2 * (B * 2)) :=
        div_le_div_of_nonneg_left (by positivity) hB2_pos hB2_le
      have hnum : (40 : ℝ) ≤ (n : ℝ) * δ ^ 2 / 4 := by norm_num [n, δ]
      rw [neg_mul, neg_div]
      linarith
    have h2 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have h40 : Real.exp (-40 : ℝ) < (1 / 2 : ℝ) ^ 40 := by
      rw [show (-40 : ℝ) = (40 : ℕ) * (-1 : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_neg,
        ← one_div]
      exact pow_lt_pow_left₀ (one_div_lt_one_div_of_lt (by norm_num) h2) (by positivity)
        (by norm_num)
    exact ((Real.exp_le_exp.mpr harg).trans_lt h40).trans (by norm_num)
  rw [hnorm0, hγ]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  change _ < ∫ ω, L ω ∂μ
  have hnum_lhs :
      (((N + 1) ^ 1 : ℕ) : ℝ) / ((n : ℝ) * (1 - δ) ^ 2) *
          (σ ^ 2 + (etaConstant α ^ 2 * ((N : ℝ) + 1) ^ (2 * α + 1)) ^ 1 * 0) + 0 +
        4 * M_f ^ 2 * (((N + 1) ^ 1 : ℕ) : ℝ) * Real.pi *
          Real.exp (- (n : ℝ) * δ ^ 2 / (2 * (B * ((N : ℝ) + 1) ^ (2 * α + 2)) ^ 1)) <
      (63 / 64 : ℝ) * ((20 / 11 : ℝ) * Real.pi / (100 * (n : ℝ))) := by
    norm_num [N, n, δ, M_f, σ] at hexp_B ⊢
    nlinarith
  exact hnum_lhs.trans_le hrisk_ge

end Papers.arxiv_2202_01283
