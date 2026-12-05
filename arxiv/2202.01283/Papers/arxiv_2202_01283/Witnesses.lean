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
public import Papers.arxiv_2202_01283.SobolevBridge

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2202_01283.ErrorAnalysis
import Papers.arxiv_2202_01283.MinimaxRate
import Papers.arxiv_2202_01283.SobolevApprox
import Papers.arxiv_2202_01283.Stability
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Joint Non-Vacuity Witness for Theorems 1–4 and Corollary 1

Verifies that all hypotheses of Theorems 1–4, Remark 2, and Corollary 1 of BenSaber, Dabo-Niang,
and Karoui (`arXiv:2202.01283v1`) are simultaneously satisfied on a concrete non-degenerate
regression model: `d = 1`, `α = -1 / 2`, `s = 1`, `N = 8`, `n = 10 ^ 8`, the non-polynomial real
periodic Sobolev function `f(x) = 2 + cos(2π x)` (`‖π₈ f‖_{-1/2}² ≥ π > 3`), i.i.d. arcsine
design `betaProdMeasure 1 (-1 / 2)`, and independent Rademacher noise `ε_i ∈ {±1}`.

## Main declarations

* `joint_theorems_nonvacuity_witness`: simultaneous instantiation of Theorem 1 (and Remark 2),
  Theorem 2, Theorem 3, Theorem 4 (`L²` and `L^∞`), and Corollary 1 on a single intended-domain
  model with strictly positive probability bounds.

## Source correspondence
(`Multivariate_Regression_Final_02-02-2022.tex`)

* Section 3 (Theorems 1–4, Remark 2, Corollary 1): `joint_theorems_nonvacuity_witness`.

## Formalization Notes

None in this witness module.
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial ProbabilityTheory Set
open scoped ENNReal Matrix

namespace Papers.arxiv_2202_01283

private lemma iIndepFun_comp_mp {Ω Ω' ι β : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace β] {μ : Measure Ω} {ν : Measure Ω'} {g : Ω → Ω'}
    (hmp : MeasurePreserving g μ ν) {f : ι → Ω' → β} (hf : ∀ i, Measurable (f i))
    (hind : iIndepFun f ν) : iIndepFun (fun i ω ↦ f i (g ω)) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
  intro S s hs
  have hmS : MeasurableSet (⋂ i ∈ S, f i ⁻¹' s i) :=
    MeasurableSet.biInter S.countable_toSet fun i hi ↦ hf i (hs i hi)
  rw [show (⋂ i ∈ S, (fun ω ↦ f i (g ω)) ⁻¹' s i) = g ⁻¹' (⋂ i ∈ S, f i ⁻¹' s i) by ext; simp,
    hmp.measure_preimage hmS.nullMeasurableSet, hind S hs]
  exact Finset.prod_congr rfl fun i hi ↦
    (hmp.measure_preimage (hf i (hs i hi)).nullMeasurableSet).symm

private lemma exp_neg_nat_lt_inv_two_pow {t : ℝ} {k : ℕ} (hk : 1 ≤ k) (ht : (k : ℝ) ≤ t) :
    Real.exp (-t) < (1 / 2 : ℝ) ^ k := by
  have h2 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexp_k : Real.exp (-t) ≤ (Real.exp 1)⁻¹ ^ k :=
    (Real.exp_le_exp.mpr (neg_le_neg ht)).trans_eq (by
      rw [Real.exp_neg, ← mul_one (k : ℝ), Real.exp_nat_mul, inv_pow])
  have hinv_lt : (Real.exp 1)⁻¹ < (1 / 2 : ℝ) := by
    rw [one_div, inv_lt_inv₀ (Real.exp_pos 1) two_pos]
    exact h2
  exact hexp_k.trans_lt
    (pow_lt_pow_left₀ hinv_lt (inv_nonneg.mpr (Real.exp_pos 1).le) (by omega))

/-- **Joint Non-Vacuity Witness**: simultaneous realization of Theorem 1 (and Remark 2),
Theorem 2, Theorem 3, Theorem 4 (`L²` and `L^∞`), and Corollary 1 for `d = 1`, `α = -1 / 2`,
`s = 1`, `N = 8`, `n = 10 ^ 8`, `f(x) = 2 + cos(2π x)`, i.i.d. `betaProdMeasure 1 (-1 / 2)`
design points, and independent Rademacher `±1` noises (`σ = 1`). -/
theorem joint_theorems_nonvacuity_witness :
    let d : ℕ := 1; let α : ℝ := -1 / 2; let s : ℝ := 1; let N : ℕ := 8
    let M_f : ℝ := 3; let σ : ℝ := 1; let n : ℕ := 10 ^ 8
    let u₀ : PeriodicBox.PeriodicBoxSobolev (unitLen d) (s + (d : ℝ) / 2) :=
      PeriodicBox.single (unitLen d) (s + (d : ℝ) / 2) 0 (2 : ℂ) +
      PeriodicBox.single (unitLen d) (s + (d : ℝ) / 2) (fun _ ↦ 1) (1 / 2 : ℂ) +
      PeriodicBox.single (unitLen d) (s + (d : ℝ) / 2) (fun _ ↦ -1) (1 / 2 : ℂ)
    let νX : Measure (Fin n → Fin d → ℝ) := Measure.pi fun _ : Fin n ↦ betaProdMeasure d α
    let rad : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let νε : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ rad
    let μ : Measure ((Fin n → Fin d → ℝ) × (Fin n → Bool)) := νX.prod νε
    let X : Fin n → ((Fin n → Fin d → ℝ) × (Fin n → Bool)) → Fin d → ℝ := fun i ω ↦ ω.1 i
    let ε : Fin n → ((Fin n → Fin d → ℝ) × (Fin n → Bool)) → ℝ :=
      fun i ω ↦ if ω.2 i then 1 else -1
    let Y : Fin n → ((Fin n → Fin d → ℝ) × (Fin n → Bool)) → ℝ :=
      fun i ω ↦ realBoxEval u₀ (X i ω) + ε i ω
    let G : ((Fin n → Fin d → ℝ) × (Fin n → Bool)) →
        Matrix (Fin d → Fin (N + 1)) (Fin d → Fin (N + 1)) ℝ :=
      fun ω ↦ ProbabilityTheory.gramMatrix (designMatrix α N (X · ω))
    IsProbabilityMeasure μ ∧
    PeriodicBox.conj u₀ = u₀ ∧
    (∀ x : Fin d → ℝ, realBoxEval u₀ x = 2 + Real.cos (2 * Real.pi * x 0)) ∧
    (1 / 2 : ℝ) ≤ μ.real {ω | (G ω).PosDef ∧ (G ω).l2CondNumber ≤ 3} ∧
    (1 / 4 : ℝ) ≤ μ.real {ω | (G ω).PosDef ∧
      jacobiWeightedNorm d α
          (fun x ↦ realBoxEval u₀ x - jacobiOlsEstimator α N (X · ω) (Y · ω) x) ≤
        jacobiWeightedNorm d α
          (fun x ↦ realBoxEval u₀ x - jacobiProj d α N (realBoxEval u₀) x) +
          Real.sqrt ((G ω).l2CondNumber) *
            Real.sqrt (jacobiWeightedNormSq d α
                (fun x ↦ realBoxEval u₀ x - jacobiProj d α N (realBoxEval u₀) x) +
              gammaConst d α * σ ^ 2 + 1) /
            Real.sqrt (1 - 1 / jacobiWeightedNormSq d α (jacobiProj d α N (realBoxEval u₀)))} ∧
    (∫ ω, jacobiWeightedNormSq d α
        (fun x ↦ realBoxEval u₀ x - truncJacobiEstimator α N M_f (X · ω) (Y · ω) x) ∂μ ≤
      (((N + 1) ^ d : ℕ) : ℝ) / ((n : ℝ) * (1 - (1 / 2 : ℝ)) ^ 2) *
        (gammaConst d α * σ ^ 2 +
          (christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 1)) ^ d *
            jacobiWeightedNormSq d α
              (fun x ↦ realBoxEval u₀ x - jacobiProj d α N (realBoxEval u₀) x)) +
      jacobiWeightedNormSq d α
        (fun x ↦ realBoxEval u₀ x - jacobiProj d α N (realBoxEval u₀) x) +
      4 * M_f ^ 2 * (((N + 1) ^ d : ℕ) : ℝ) * gammaConst d α *
        Real.exp (- (n : ℝ) * (1 / 2 : ℝ) ^ 2 /
          (2 * (christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 2)) ^ d))) ∧
    (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      jacobiWeightedNorm d α
          (fun x ↦ realBoxEval u₀ x - jacobiProj d α N (realBoxEval u₀) x) ≤
        C₁ * Real.exp s * Real.sqrt ((d : ℝ) / (2 * s)) * (N : ℝ) ^ (-s) * ‖u₀‖ ∧
      ∀ x ∈ unitCube d,
        |realBoxEval u₀ x - jacobiProj d α N (realBoxEval u₀) x| ≤
          C₂ * Real.exp s * Real.sqrt ((d : ℝ) / (2 * s)) *
            (N : ℝ) ^ (-s + (d : ℝ) * (α + 1)) * ‖u₀‖) ∧
    (let N_seq : ℕ → ℕ := fun m ↦ Nat.ceil ((m : ℝ) ^ (1 / (2 * s + (d : ℝ))))
      ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ m ≥ n₀,
        ∀ {Ω : Type} [MeasurableSpace Ω] {μ' : Measure Ω}
          {X' : Fin m → Ω → Fin d → ℝ} {ε' : Fin m → Ω → ℝ},
          iIndepFun X' μ' →
          (∀ i : Fin m, HasLaw (X' i) (betaProdMeasure d α) μ') →
          iIndepFun ε' μ' →
          IndepFun (fun ω i ↦ X' i ω) (fun ω i ↦ ε' i ω) μ' →
          (∀ i : Fin m, MemLp (ε' i) 2 μ') →
          (∀ i : Fin m, ∫ ω, ε' i ω ∂μ' = 0) →
          (∀ i : Fin m, ∫ ω, (ε' i ω) ^ 2 ∂μ' = σ ^ 2) →
          let Y' : Fin m → Ω → ℝ := fun i ω ↦ realBoxEval u₀ (X' i ω) + ε' i ω
          ∫ ω, jacobiWeightedNormSq d α
              (fun x ↦ realBoxEval u₀ x -
                truncJacobiEstimator α (N_seq m) M_f (X' · ω) (Y' · ω) x) ∂μ' ≤
            C * (m : ℝ) ^ (-(2 * s) / (2 * s + (d : ℝ)))) := by
  intro d α s N M_f σ n u₀ νX rad νε μ X ε Y G
  have hα : -1 / 2 ≤ α := by norm_num [α]
  have hα_gt : -1 < α := by norm_num [α]
  have : IsProbabilityMeasure (betaProdMeasure d α) := isProbabilityMeasure_betaProdMeasure d hα_gt
  have : IsProbabilityMeasure νX := by dsimp [νX]; infer_instance
  have : IsProbabilityMeasure rad := ⟨by
    simp only [rad, add_apply, smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, one_div, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  have : IsProbabilityMeasure νε := by dsimp [νε]; infer_instance
  have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hconj : PeriodicBox.conj u₀ = u₀ := by
    ext k
    simp only [u₀, PeriodicBox.conj_coeff, PeriodicBox.add_coeff, PeriodicBox.single_coeff]
    have h12 : (starRingEnd ℂ) (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
    have h2 : (starRingEnd ℂ) (2 : ℂ) = (2 : ℂ) := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
    have ht0 : (if -k = 0 then (2 : ℂ) else 0) = if k = 0 then (2 : ℂ) else 0 := by
      simp [neg_eq_zero]
    have ht1 :
        (if -k = (fun _ : Fin d ↦ (1 : ℤ)) then (1 / 2 : ℂ) else 0) +
          (if -k = (fun _ : Fin d ↦ (-1 : ℤ)) then (1 / 2 : ℂ) else 0) =
        (if k = (fun _ : Fin d ↦ (1 : ℤ)) then (1 / 2 : ℂ) else 0) +
          (if k = (fun _ : Fin d ↦ (-1 : ℤ)) then (1 / 2 : ℂ) else 0) := by
      have he1 : (-k = fun _ : Fin d ↦ (1 : ℤ)) ↔ (k = fun _ : Fin d ↦ (-1 : ℤ)) := by
        simp [funext_iff, neg_eq_iff_eq_neg]
      have he2 : (-k = fun _ : Fin d ↦ (-1 : ℤ)) ↔ (k = fun _ : Fin d ↦ (1 : ℤ)) := by
        simp [funext_iff, neg_eq_iff_eq_neg]
      simp only [he1, he2]; ring
    have hc_ite : ∀ {c : ℂ}, (starRingEnd ℂ) c = c → ∀ (P : Prop) [Decidable P],
        (starRingEnd ℂ) (if P then c else 0) = if P then c else 0 := fun hc P _ ↦ by
      split_ifs <;> simp [hc]
    rw [map_add, map_add, hc_ite h2, hc_ite h12, hc_ite h12, ht0]
    linear_combination ht1
  have hr : (d : ℝ) / 2 < s + (d : ℝ) / 2 := by norm_num [s, d]
  have heval0 : ∀ x : Fin d → ℝ, realBoxEval u₀ x = 2 + Real.cos (2 * Real.pi * x 0) := fun x ↦ by
    have htu : toUnitBox u₀ =
        PeriodicBox.single (fun j ↦ unitLen d j - zeroVec d j) (s + (d : ℝ) / 2) 0 (2 : ℂ) +
        PeriodicBox.single (fun j ↦ unitLen d j - zeroVec d j) (s + (d : ℝ) / 2)
          (fun _ ↦ 1) (1 / 2 : ℂ) +
        PeriodicBox.single (fun j ↦ unitLen d j - zeroVec d j) (s + (d : ℝ) / 2)
          (fun _ ↦ -1) (1 / 2 : ℂ) := by
      ext k; simp [u₀, toUnitBox_coeff, PeriodicBox.add_coeff, PeriodicBox.single_coeff]
    rw [realBoxEval_def, htu, PeriodicBox.eval_add (zeroVec d) (unitLen d) hr,
      PeriodicBox.eval_add (zeroVec d) (unitLen d) hr,
      PeriodicBox.eval_single, PeriodicBox.eval_single, PeriodicBox.eval_single,
      boxChar_eq_prod_1d, boxChar_eq_prod_1d, boxChar_eq_prod_1d,
      Fin.prod_univ_one, Fin.prod_univ_one, Fin.prod_univ_one]
    simp only [Pi.zero_apply, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      Complex.add_re, Complex.mul_re]
    have h2 : (2 : ℂ).re = 2 := by norm_num
    have h12 : (1 / 2 : ℂ).re = 1 / 2 ∧ (1 / 2 : ℂ).im = 0 := by norm_num
    rw [h2, h12.1, h12.2, zero_mul, sub_zero, zero_mul, sub_zero,
      show 2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (x 0 : ℂ) =
        ((2 * Real.pi * x 0 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show 2 * Real.pi * Complex.I * ((-1 : ℤ) : ℂ) * (x 0 : ℂ) =
        ((-(2 * Real.pi * x 0) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    ring
  let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hX_meas : ∀ i : Fin n, Measurable (X i) :=
    fun i ↦ (measurable_pi_apply i).comp measurable_fst
  have hX_ind : iIndepFun X μ := iIndepFun_comp_mp (MeasureTheory.measurePreserving_fst (μ := νX)
    (ν := νε)) (fun i ↦ measurable_pi_apply i)
    (ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id)
  have hX_law : ∀ i : Fin n, HasLaw (X i) (betaProdMeasure d α) μ := fun i ↦
    ((MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ betaProdMeasure d α) i).comp
      (MeasureTheory.measurePreserving_fst (μ := νX) (ν := νε))).hasLaw
  have hX_law_eq : ∀ i : Fin n, μ.map (X i) = betaProdMeasure d α :=
    fun i ↦ (hX_law i).map_eq
  have hε_ind : iIndepFun ε μ := iIndepFun_comp_mp (MeasureTheory.measurePreserving_snd (μ := νX)
    (ν := νε)) (fun i ↦ (measurable_of_countable sgn).comp (measurable_pi_apply i))
    (ProbabilityTheory.iIndepFun_pi fun _ ↦ (measurable_of_countable sgn).aemeasurable)
  have hXε_ind : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ ε i ω) μ :=
    ProbabilityTheory.indepFun_prod (μ := νX) (ν := νε) measurable_id
      (Measurable.of_eval fun i ↦ (measurable_of_countable sgn).comp (measurable_pi_apply i))
  have hε_m : ∀ i : Fin n, Measurable (ε i) :=
    fun i ↦ (measurable_of_countable sgn).comp ((measurable_pi_apply i).comp measurable_snd)
  have hε_bdd : ∀ i ω, |ε i ω| = 1 := fun i ω ↦ by dsimp only [ε]; split_ifs <;> norm_num
  have hε_memLp : ∀ i : Fin n, MemLp (ε i) 2 μ := fun i ↦
    MemLp.of_bound (hε_m i).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, hε_bdd i ω])
  have hε_mean : ∀ i : Fin n, ∫ ω, ε i ω ∂μ = 0 := fun i ↦ by
    have hlaw : HasLaw (fun ω : (Fin n → Fin d → ℝ) × (Fin n → Bool) ↦ ω.2 i) rad μ :=
      ((MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ rad) i).comp
        (MeasureTheory.measurePreserving_snd (μ := νX) (ν := νε))).hasLaw
    have hc := hlaw.integral_comp (measurable_of_countable sgn).aestronglyMeasurable
    dsimp only [Function.comp_def, ε, sgn] at hc ⊢
    rw [hc, integral_fintype (f := fun b : Bool ↦ if b then (1 : ℝ) else -1) Integrable.of_finite]
    simp [rad, Measure.real]
  have hε_var : ∀ i : Fin n, ∫ ω, (ε i ω) ^ 2 ∂μ = σ ^ 2 := fun i ↦ by
    simp_rw [show ∀ ω, (ε i ω) ^ 2 = 1 from fun ω ↦ by rw [← sq_abs, hε_bdd i ω, one_pow]]
    simp [σ]
  have hε_tail : ∀ i : Fin n, μ.real {ω | (1 : ℝ) < |ε i ω|} ≤ 0 := fun i ↦ by
    have hem : {ω | (1 : ℝ) < |ε i ω|} = ∅ := by
      ext ω; simp [hε_bdd i ω]
    rw [hem, measureReal_empty]
  have hchr_val : christoffelConstant α = 2 := by
    rw [christoffelConstant_def, ite_eq_right_iff.mpr (by norm_num [α])]
  have hgamma_val : gammaConst d α = Real.pi := by
    rw [gammaConst_def, pow_one, ProbabilityTheory.beta, show α + 1 = 1 / 2 by norm_num [α],
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.Gamma_one_half_eq, Real.Gamma_one, div_one,
      Real.mul_self_sqrt Real.pi_pos.le]
  have htailG_lt :
      2 * (((N + 1) ^ d : ℕ) : ℝ) * Real.exp (- (n : ℝ) * (1 / 2 : ℝ) ^ 2 /
        (3 * (christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 2)) ^ d)) < 1 / 16 := by
    have hpow_ge : (10 : ℝ) ≤ (n : ℝ) * (1 / 2 : ℝ) ^ 2 /
        (3 * (christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 2)) ^ d) := by
      rw [hchr_val]; norm_num [d, α, N, n]
    have hexp := exp_neg_nat_lt_inv_two_pow (k := 10) (by norm_num)
      (by linarith : (10 : ℝ) ≤
        (n : ℝ) * (1 / 2 : ℝ) ^ 2 /
          (3 * (christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 2)) ^ d))
    have hmul : 2 * (((N + 1) ^ d : ℕ) : ℝ) * Real.exp (- (n : ℝ) * (1 / 2 : ℝ) ^ 2 /
          (3 * (christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 2)) ^ d)) <
        2 * (((N + 1) ^ d : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 10 := by
      refine mul_lt_mul_of_pos_left ?_ (by positivity)
      simpa only [neg_mul, neg_div] using hexp
    exact hmul.trans (by norm_num [d, N])
  have hthm1 : (1 / 2 : ℝ) ≤ μ.real {ω | (G ω).PosDef ∧ (G ω).l2CondNumber ≤ 3} := by
    have hp := gramMatrix_posDef_and_l2CondNumber_le_prob (hn := by norm_num [n]) hα N
      (δ := 1 / 2) (by norm_num) (by norm_num) hX_ind hX_meas hX_law_eq
    have h3 : (1 + (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ)) = 3 := by norm_num
    rw [h3] at hp
    refine le_trans ?_ hp
    linarith
  have hu_cont : ContinuousOn (realBoxEval u₀) (unitCube d) :=
    (continuous_realBoxEval hr u₀).continuousOn
  have hu_bdd : ∀ x, |realBoxEval u₀ x| ≤ M_f := fun x ↦ by
    rw [heval0 x]
    exact (abs_add_le _ _).trans (by
      have h2 : |(2 : ℝ)| = 2 := by norm_num
      linarith [Real.abs_cos_le_one (2 * Real.pi * x 0)])
  have hproj_bdd : ∀ x ∈ unitCube d, |jacobiProj d α N (realBoxEval u₀) x| ≤ 15 := fun x hx ↦ by
    have hle := abs_jacobiProj_le_of_sup hα (by norm_num : (0 : ℝ) ≤ M_f) N hu_cont
      (fun y _ ↦ hu_bdd y) hx
    have hpow9 : ((N : ℝ) + 1) ^ ((d : ℝ) * (α + 1)) = 3 := by
      rw [show (d : ℝ) * (α + 1) = 1 / 2 by norm_num [d, α], show (N : ℝ) + 1 = 9 by norm_num [N],
        ← Real.sqrt_eq_rpow, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hchr_val, pow_one, hpow9] at hle
    have hsqrt2 : Real.sqrt 2 < 5 / 3 := by
      nlinarith [Real.sqrt_nonneg 2, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [show Real.sqrt 2 * 3 * M_f = 9 * Real.sqrt 2 by dsimp [M_f]; ring]
  have herr_bdd : ∀ x ∈ unitCube d,
      |realBoxEval u₀ x - jacobiProj d α N (realBoxEval u₀) x| ≤ 18 := fun x hx ↦
    (abs_sub _ _).trans (by linarith [hu_bdd x, hproj_bdd x hx])
  have hproj_norm_gt : (1 : ℝ) < jacobiWeightedNormSq d α (jacobiProj d α N (realBoxEval u₀)) := by
    rw [jacobiWeightedNormSq_jacobiProj hα_gt N (realBoxEval u₀)]
    have h0_eq : (fun j : Fin d ↦ ((0 : Fin d → Fin (N + 1)) j).val) = 0 := rfl
    have hb0 : ∀ x : Fin d → ℝ, tensorJacobiBasis d α 0 x = (Real.sqrt Real.pi)⁻¹ := fun x ↦ by
      rw [tensorJacobiBasis_def, Fin.prod_univ_one, Pi.zero_apply, normShiftedJacobi_def,
        show α + 1 = 1 / 2 by norm_num [α], shiftedJacobiPoly_zero, eval_one, one_div]
      have h0 : shiftedJacobiNormSq (1 / 2) (1 / 2) 0 = ProbabilityTheory.beta (1 / 2) (1 / 2) := by
        simp [shiftedJacobiNormSq_def, ProbabilityTheory.beta]
      rw [h0, ProbabilityTheory.beta, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
        Real.Gamma_one_half_eq, Real.Gamma_one, div_one, Real.mul_self_sqrt Real.pi_pos.le]
    have hcoeff_ge : Real.sqrt Real.pi ≤ jacobiCoeff d α (realBoxEval u₀) 0 := by
      rw [jacobiCoeff_def, jacobiWeightedInner_def]
      have hlb : ∫ x in unitCube d, ((Real.sqrt Real.pi)⁻¹ : ℝ) * tensorWeight d α x ≤
          ∫ x in unitCube d, realBoxEval u₀ x * tensorJacobiBasis d α 0 x *
            tensorWeight d α x := by
        refine setIntegral_mono_on
          (integrableOn_mul_tensorWeight hα_gt continuousOn_const)
          (integrableOn_mul_tensorWeight hα_gt
            (hu_cont.mul (continuous_tensorJacobiBasis d α 0).continuousOn))
          (measurableSet_unitCube d) fun x hx ↦ ?_
        rw [hb0 x]
        have hx1 : (1 : ℝ) ≤ realBoxEval u₀ x := by
          rw [heval0 x]; linarith [Real.neg_one_le_cos (2 * Real.pi * x 0)]
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left (inv_nonneg.mpr (Real.sqrt_nonneg Real.pi)) hx1)
          (tensorWeight_nonneg hx)
      rw [integral_const_mul, integral_unitCube_tensorWeight d hα_gt, hgamma_val] at hlb
      have hsqrt_eq : (Real.sqrt Real.pi)⁻¹ * Real.pi = Real.sqrt Real.pi := by
        have hne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        calc (Real.sqrt Real.pi)⁻¹ * Real.pi
            = (Real.sqrt Real.pi)⁻¹ * (Real.sqrt Real.pi * Real.sqrt Real.pi) := by
              rw [Real.mul_self_sqrt Real.pi_pos.le]
          _ = Real.sqrt Real.pi := by field_simp [hne]
      rwa [hsqrt_eq] at hlb
    have hsq_pi : Real.pi ≤ (jacobiCoeff d α (realBoxEval u₀) 0) ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hcoeff_ge 2
      rwa [Real.sq_sqrt Real.pi_pos.le] at hsq
    have hterm_le := Finset.single_le_sum
      (f := fun m : Fin d → Fin (N + 1) ↦
        (jacobiCoeff d α (realBoxEval u₀) (fun j ↦ (m j).val)) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin d → Fin (N + 1)))
    rw [h0_eq] at hterm_le
    linarith [Real.pi_gt_three]
  have hthm2 : (1 / 4 : ℝ) ≤ μ.real {ω | (G ω).PosDef ∧
      jacobiWeightedNorm d α
          (fun x ↦ realBoxEval u₀ x - jacobiOlsEstimator α N (X · ω) (Y · ω) x) ≤
        jacobiWeightedNorm d α
          (fun x ↦ realBoxEval u₀ x - jacobiProj d α N (realBoxEval u₀) x) +
          Real.sqrt ((G ω).l2CondNumber) *
            Real.sqrt (jacobiWeightedNormSq d α
                (fun x ↦ realBoxEval u₀ x - jacobiProj d α N (realBoxEval u₀) x) +
              gammaConst d α * σ ^ 2 + 1) /
            Real.sqrt (1 - 1 / jacobiWeightedNormSq d α (jacobiProj d α N (realBoxEval u₀)))} := by
    have hp := jacobiOlsEstimator_weighted_error_prob_posDef (hn := by norm_num [n]) hα N
      (M_N := 15) (M_err := 18) (M_ε := 1) (p_ε := 0) (σ := σ) (δ := 1) (δ_G := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (hu_cont.aestronglyMeasurable (measurableSet_unitCube d)) (by norm_num) hproj_norm_gt
      ((ae_restrict_mem (measurableSet_unitCube d)).mono hproj_bdd)
      ((ae_restrict_mem (measurableSet_unitCube d)).mono herr_bdd)
      hX_ind hX_law hε_ind hXε_ind hε_memLp hε_var hε_tail
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have htail1 : Real.exp (-2 * (n : ℝ) * (1 : ℝ) ^ 2 /
        (gammaConst d α ^ 2 * (15 : ℝ) ^ 4)) < 1 / 16 := by
      have harg : (10 : ℝ) ≤ 2 * (n : ℝ) * (1 : ℝ) ^ 2 / (gammaConst d α ^ 2 * (15 : ℝ) ^ 4) := by
        rw [hgamma_val]
        have hden : Real.pi ^ 2 * (15 : ℝ) ^ 4 < 16 * (15 : ℝ) ^ 4 := by nlinarith [Real.pi_pos]
        exact le_trans (by norm_num)
          (div_le_div_of_nonneg_left (by norm_num [n]) (by positivity) hden.le)
      have hexp := exp_neg_nat_lt_inv_two_pow (k := 10) (by norm_num) harg
      refine (lt_trans ?_ (by norm_num : (1 / 2 : ℝ) ^ 10 < 1 / 16))
      simpa only [neg_mul, neg_div] using hexp
    have htail2 : Real.exp (- (n : ℝ) * (1 : ℝ) ^ 2 /
        (8 * gammaConst d α ^ 2 * max ((18 : ℝ) ^ 4) ((1 : ℝ) ^ 4))) < 1 / 16 := by
      have hmax : max ((18 : ℝ) ^ 4) ((1 : ℝ) ^ 4) = (18 : ℝ) ^ 4 := by norm_num
      have harg : (5 : ℝ) ≤ (n : ℝ) * (1 : ℝ) ^ 2 /
          (8 * gammaConst d α ^ 2 * max ((18 : ℝ) ^ 4) ((1 : ℝ) ^ 4)) := by
        rw [hgamma_val, hmax]
        have hden : 8 * Real.pi ^ 2 * (18 : ℝ) ^ 4 < 8 * 16 * (18 : ℝ) ^ 4 := by
          nlinarith [Real.pi_pos]
        exact le_trans (by norm_num [n])
          (div_le_div_of_nonneg_left (by norm_num [n]) (by positivity) hden.le)
      have hexp := exp_neg_nat_lt_inv_two_pow (k := 5) (by norm_num) harg
      refine (lt_trans ?_ (by norm_num : (1 / 2 : ℝ) ^ 5 < 1 / 16))
      simpa only [neg_mul, neg_div] using hexp
    have h1p : ((1 : ℝ) - 0) ^ n = 1 := by simp
    rw [h1p] at hp
    refine le_trans ?_ hp
    linarith
  have hthm3 := truncJacobiEstimator_l2_risk (hn := by norm_num [n]) hα N
    (δ := 1 / 2) (M_f := M_f) (σ := σ) (by norm_num) (by norm_num)
    (hu_cont.aestronglyMeasurable (measurableSet_unitCube d))
    ((ae_restrict_mem (measurableSet_unitCube d)).mono fun x _ ↦ hu_bdd x)
    hX_ind hX_law hε_ind hXε_ind hε_memLp hε_mean hε_var
  have hthm4 : ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      jacobiWeightedNorm d α
          (fun x ↦ realBoxEval u₀ x - jacobiProj d α N (realBoxEval u₀) x) ≤
        C₁ * Real.exp s * Real.sqrt ((d : ℝ) / (2 * s)) * (N : ℝ) ^ (-s) * ‖u₀‖ ∧
      ∀ x ∈ unitCube d,
        |realBoxEval u₀ x - jacobiProj d α N (realBoxEval u₀) x| ≤
          C₂ * Real.exp s * Real.sqrt ((d : ℝ) / (2 * s)) *
            (N : ℝ) ^ (-s + (d : ℝ) * (α + 1)) * ‖u₀‖ := by
    obtain ⟨C₁, C₂, hC₁, hC₂, hbd⟩ := sobolev_jacobiProj_error d hα
    have hlog : (s + (d : ℝ) + 1 / 2) / Real.log 2 ≤ (N : ℝ) / Real.log N := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hlog8 : Real.log (N : ℝ) = 3 * Real.log 2 := by
        rw [show (N : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num [N], Real.log_pow]
        norm_num
      rw [hlog8, div_le_div_iff₀ hlog2 (by positivity)]
      nlinarith [show s + (d : ℝ) + 1 / 2 = 5 / 2 by norm_num [s, d],
        show (N : ℝ) = 8 by norm_num [N]]
    obtain ⟨hL2, hsup⟩ := hbd (by norm_num [s]) (by norm_num [N]) hlog u₀
    exact ⟨C₁, C₂, hC₁, hC₂, hL2, hsup (by norm_num [d, α, s])⟩
  have hcor1 := truncJacobiEstimator_sobolev_minimax_rate_ceil d hα (by norm_num [s])
    (by norm_num [d, α, s]) (σ := σ) u₀ (fun x _ ↦ hu_bdd x)
  exact ⟨‹IsProbabilityMeasure μ›, hconj, heval0, hthm1, hthm2, hthm3, hthm4, hcor1⟩

end Papers.arxiv_2202_01283
