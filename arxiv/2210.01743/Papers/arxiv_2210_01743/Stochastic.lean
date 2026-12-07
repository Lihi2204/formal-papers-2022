module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isin M. Balci, Efstathios Bakolas,
   "Covariance Steering of Discrete-Time Linear Systems with Mixed Multiplicative and Additive
   Noise", arXiv:2210.01743, https://arxiv.org/abs/2210.01743. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2210_01743.Defs
import Mathlib.Probability.Independence.Integration

/-!
# Moment Dynamics and Expected Cost Equivalence from Independent Noise

This module derives the affine-policy mean and covariance recursions (Eqs. (6)–(7)) and the
expected quadratic running cost identity (Eqs. (8)–(9)) directly from the independent
square-integrable noise model `StochasticNoiseModel` (Section II, `main.tex:94-106`), and
establishes exact feasibility and cost equivalence between Problems 1–2 (`IsExactCSFeasible`,
`IsRelaxedCSFeasible`) restricted to affine policies (`toFeedbackPolicy`) and the deterministic
moment formulations (`IsAffineExactFeasible`, `IsAffineRelaxedFeasible`).

## Main declarations

- `stochStateTraj_moments`, `mean_stochStateTraj_eq_meanTraj`,
  `covMatrix_stochStateTraj_eq_covTraj`: derivation of Eqs. (6)–(7) from independent noise.
- `stochInputTraj_moments`: first and second moments of the closed-loop affine control process.
- `integral_quadraticRunningCost_stochStateTraj_eq_affineExpectedCost`: unconditional derivation
  of Eqs. (8)–(9) from `StochasticNoiseModel`.
- `isAdmissiblePolicy_toFeedbackPolicy`, `isExactCSFeasible_toFeedbackPolicy_iff`,
  `isRelaxedCSFeasible_toFeedbackPolicy_iff`: connection between general closed-loop Problems 1–2
  and the affine-policy moment problems.
- `stochasticNoiseModel_nonvacuous`: unconditional non-vacuity witness inhabiting
  `StochasticNoiseModel`.
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder ComplexOrder RealInnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2210_01743

section MomentDerivation

variable {n m M N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma continuous_euc_coord {d : ℕ} (i : Fin d) :
    Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous

/-- Boolean indicator for primitive noise indices strictly before stage `k`. -/
private def inPastNoise (k : ℕ) : NoiseSource M N → Bool
  | .init => true
  | .add j => decide (j.val < k)
  | .stateMult j _ => decide (j.val < k)
  | .ctrlMult j _ => decide (j.val < k)

/-- Set of primitive noise indices occurring strictly before stage `k`. -/
private def pastNoiseSet (M N : ℕ) (k : ℕ) : Finset (NoiseSource M N) :=
  Finset.univ.filter (fun s ↦ inPastNoise k s = true)

private lemma pastNoiseSet_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    pastNoiseSet M N k₁ ⊆ pastNoiseSet M N k₂ := by
  intro s hs
  simp only [pastNoiseSet, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
  cases s with
  | init => rfl
  | add j =>
      simp only [inPastNoise] at hs ⊢
      exact decide_eq_true (lt_of_lt_of_le (of_decide_eq_true hs) h)
  | stateMult j _ =>
      simp only [inPastNoise] at hs ⊢
      exact decide_eq_true (lt_of_lt_of_le (of_decide_eq_true hs) h)
  | ctrlMult j _ =>
      simp only [inPastNoise] at hs ⊢
      exact decide_eq_true (lt_of_lt_of_le (of_decide_eq_true hs) h)

private lemma add_notMem_pastNoiseSet (k : Fin N) :
    NoiseSource.add k ∉ pastNoiseSet M N k.val := by
  simp [pastNoiseSet, inPastNoise]

private lemma stateMult_notMem_pastNoiseSet (k : Fin N) (l : Fin M) :
    NoiseSource.stateMult k l ∉ pastNoiseSet M N k.val := by
  simp [pastNoiseSet, inPastNoise]

private lemma ctrlMult_notMem_pastNoiseSet (k : Fin N) (l : Fin M) :
    NoiseSource.ctrlMult k l ∉ pastNoiseSet M N k.val := by
  simp [pastNoiseSet, inPastNoise]

private lemma stochStateTraj_factors_past {dyn : LinearStochasticDynamics n m M N}
    {bdry : CovarianceBoundary n}
    (noise : StochasticNoiseModel n m M N dyn bdry P) (pol : AffineFeedbackPolicy n m N) :
    ∀ (k : ℕ) (hk : k < N + 1),
      ∃ g : ((s : pastNoiseSet M N k) → NoiseCodomain n s.1) → EuclideanSpace ℝ (Fin n),
        Measurable g ∧
        stochStateTraj dyn bdry.μ₀ pol noise.x₀ noise.δ noise.γ noise.w ⟨k, hk⟩ =
          fun ω ↦ g (fun s ↦ noise.eval s.1 ω) := by
  intro k
  induction k with
  | zero =>
      intro hk
      have h0 : NoiseSource.init ∈ pastNoiseSet M N 0 := by simp [pastNoiseSet, inPastNoise]
      refine ⟨fun tup ↦ tup ⟨.init, h0⟩, measurable_pi_apply _, ?_⟩
      ext ω i; simp only [stochStateTraj]; rfl
  | succ k ih =>
      intro hk
      have hkN : k < N := Nat.lt_of_succ_lt_succ hk
      let idx : Fin N := ⟨k, hkN⟩
      obtain ⟨gprev, hgprev_meas, hprev_eq⟩ := ih (Nat.lt_of_succ_lt hk)
      have hsub : pastNoiseSet M N k ⊆ pastNoiseSet M N (k + 1) :=
        pastNoiseSet_mono (Nat.le_succ k)
      have hadd_mem : NoiseSource.add idx ∈ pastNoiseSet M N (k + 1) := by
        simp [pastNoiseSet, inPastNoise, idx]
      have hsm_mem : ∀ l : Fin M, NoiseSource.stateMult idx l ∈ pastNoiseSet M N (k + 1) := by
        intro l; simp [pastNoiseSet, inPastNoise, idx]
      have hcm_mem : ∀ l : Fin M, NoiseSource.ctrlMult idx l ∈ pastNoiseSet M N (k + 1) := by
        intro l; simp [pastNoiseSet, inPastNoise, idx]
      let μk := meanTraj dyn bdry.μ₀ pol.uBar ⟨k, Nat.lt_of_succ_lt hk⟩
      let g : ((s : pastNoiseSet M N (k + 1)) → NoiseCodomain n s.1) →
          EuclideanSpace ℝ (Fin n) := fun tup ↦
        let xk := gprev (fun s ↦ tup ⟨s.1, hsub s.2⟩)
        let uk := pol.uBar idx + (pol.K idx).toEuclideanLin (xk - μk)
        (dyn.A idx).toEuclideanLin xk +
          (∑ l : Fin M, tup ⟨.stateMult idx l, hsm_mem l⟩ •
            (dyn.aMult idx l).toEuclideanLin xk) +
          (dyn.B idx).toEuclideanLin uk +
          (∑ l : Fin M, tup ⟨.ctrlMult idx l, hcm_mem l⟩ •
            (dyn.bMult idx l).toEuclideanLin uk) +
          tup ⟨.add idx, hadd_mem⟩ + dyn.d idx
      refine ⟨g, ?_, ?_⟩
      · have hproj : Measurable (fun (tup : (s : pastNoiseSet M N (k + 1)) → NoiseCodomain n s.1)
            (s : pastNoiseSet M N k) ↦ tup ⟨s.1, hsub s.2⟩) :=
          measurable_pi_iff.mpr fun s ↦
            measurable_pi_apply (⟨s.1, hsub s.2⟩ : pastNoiseSet M N (k + 1))
        have hxk : Measurable (fun tup : (s : pastNoiseSet M N (k + 1)) → NoiseCodomain n s.1 ↦
            gprev (fun s ↦ tup ⟨s.1, hsub s.2⟩)) :=
          hgprev_meas.comp hproj
        have huk : Measurable (fun tup : (s : pastNoiseSet M N (k + 1)) → NoiseCodomain n s.1 ↦
            pol.uBar idx + (pol.K idx).toEuclideanLin
              (gprev (fun s ↦ tup ⟨s.1, hsub s.2⟩) - μk)) :=
          measurable_const.add
            ((pol.K idx).toEuclideanLin.toContinuousLinearMap.measurable.comp
              (hxk.sub measurable_const))
        have hsum1 : Measurable (fun tup : (s : pastNoiseSet M N (k + 1)) → NoiseCodomain n s.1 ↦
            ∑ l : Fin M, tup ⟨.stateMult idx l, hsm_mem l⟩ •
              (dyn.aMult idx l).toEuclideanLin (gprev (fun s ↦ tup ⟨s.1, hsub s.2⟩))) := by
          refine Finset.measurable_sum _ fun l _ ↦ ?_
          exact (measurable_pi_apply ⟨.stateMult idx l, hsm_mem l⟩).smul
            ((dyn.aMult idx l).toEuclideanLin.toContinuousLinearMap.measurable.comp hxk)
        have hsum2 : Measurable (fun tup : (s : pastNoiseSet M N (k + 1)) → NoiseCodomain n s.1 ↦
            ∑ l : Fin M, tup ⟨.ctrlMult idx l, hcm_mem l⟩ •
              (dyn.bMult idx l).toEuclideanLin
                (pol.uBar idx + (pol.K idx).toEuclideanLin
                  (gprev (fun s ↦ tup ⟨s.1, hsub s.2⟩) - μk))) := by
          refine Finset.measurable_sum _ fun l _ ↦ ?_
          exact (measurable_pi_apply ⟨.ctrlMult idx l, hcm_mem l⟩).smul
            ((dyn.bMult idx l).toEuclideanLin.toContinuousLinearMap.measurable.comp huk)
        exact (((((dyn.A idx).toEuclideanLin.toContinuousLinearMap.measurable.comp hxk).add
          hsum1).add ((dyn.B idx).toEuclideanLin.toContinuousLinearMap.measurable.comp huk)).add
          hsum2).add
          (measurable_pi_apply (⟨.add idx, hadd_mem⟩ : pastNoiseSet M N (k + 1))) |>.add
          measurable_const
      · funext ω
        have hxk_eq :
            stochStateTraj dyn bdry.μ₀ pol noise.x₀ noise.δ noise.γ noise.w
              ⟨k, Nat.lt_of_succ_lt hk⟩ ω =
              gprev (fun s ↦ noise.eval s.1 ω) :=
          congr_fun hprev_eq ω
        simp only [stochStateTraj]
        dsimp only [g]
        rw [hxk_eq]
        rfl

private lemma memLp_smul_of_indep {f : Ω → ℝ} {g : Ω → EuclideanSpace ℝ (Fin n)}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) (hind : f ⟂ᵢ[P] g) :
    MemLp (fun ω ↦ f ω • g ω) 2 P := by
  have haesm : AEStronglyMeasurable (fun ω ↦ f ω • g ω) P :=
    hf.aestronglyMeasurable.smul hg.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm haesm]
  have hf2 : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hg2 : Integrable (fun ω ↦ ‖g ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hind2 : (fun ω ↦ ‖f ω‖ ^ 2) ⟂ᵢ[P] (fun ω ↦ ‖g ω‖ ^ 2) :=
    hind.comp (measurable_norm.pow_const 2) (measurable_norm.pow_const 2)
  refine (hind2.integrable_mul hf2 hg2).congr (.of_forall fun ω ↦ ?_)
  simp only [Pi.mul_apply, norm_smul, mul_pow]

private lemma memLp_finset_sum_euc {ι : Type*} (s : Finset ι)
    (f : ι → Ω → EuclideanSpace ℝ (Fin n)) (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact MemLp.zero
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma memLp_coord {d : ℕ} {v : Ω → EuclideanSpace ℝ (Fin d)} (hv : MemLp v 2 P)
    (i : Fin d) : MemLp (fun ω ↦ v ω i) 2 P := by
  simpa only [EuclideanSpace.coe_proj] using
    hv.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)

private lemma memLp_scalar_mul_of_indep {ξ Y : Ω → ℝ}
    (hξ : MemLp ξ 2 P) (hY : MemLp Y 2 P) (hξY : ξ ⟂ᵢ[P] Y) :
    MemLp (fun ω ↦ ξ ω * Y ω) 2 P := by
  have haesm : AEStronglyMeasurable (fun ω ↦ ξ ω * Y ω) P :=
    hξ.aestronglyMeasurable.mul hY.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq haesm]
  have hmul := (hξY.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)).integrable_mul
    ((memLp_two_iff_integrable_sq hξ.aestronglyMeasurable).mp hξ)
    ((memLp_two_iff_integrable_sq hY.aestronglyMeasurable).mp hY)
  refine hmul.congr (.of_forall fun ω ↦ ?_)
  simp [mul_pow]

private lemma cov_mul_left_eq_zero_of_indep [IsProbabilityMeasure P]
    {ξ Y Z : Ω → ℝ} (hξ : MemLp ξ 2 P) (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P)
    (hξY : ξ ⟂ᵢ[P] Y) (hξYZ : ξ ⟂ᵢ[P] (fun ω ↦ Y ω * Z ω))
    (hξ0 : (∫ ω, ξ ω ∂P) = 0) :
    cov[fun ω ↦ ξ ω * Y ω, Z; P] = 0 := by
  rw [covariance_eq_sub (memLp_scalar_mul_of_indep hξ hY hξY) hZ]
  have h1 : (∫ ω, ξ ω * Y ω ∂P) = 0 := by
    rw [hξY.integral_fun_mul_eq_mul_integral hξ.aestronglyMeasurable hY.aestronglyMeasurable,
      hξ0, zero_mul]
  have h2 : (∫ ω, (ξ ω * Y ω) * Z ω ∂P) = 0 := by
    have hYZ_aesm : AEStronglyMeasurable (fun ω ↦ Y ω * Z ω) P :=
      hY.aestronglyMeasurable.mul hZ.aestronglyMeasurable
    have heq : (fun ω ↦ (ξ ω * Y ω) * Z ω) = (fun ω ↦ ξ ω * (Y ω * Z ω)) := by ext ω; ring
    rw [heq, hξYZ.integral_fun_mul_eq_mul_integral hξ.aestronglyMeasurable hYZ_aesm,
      hξ0, zero_mul]
  change (∫ ω, (ξ ω * Y ω) * Z ω ∂P) - (∫ ω, ξ ω * Y ω ∂P) * (∫ ω, Z ω ∂P) = 0
  rw [h1, h2, zero_mul, sub_zero]

private lemma cov_mul_mul_eq_of_indep [IsProbabilityMeasure P]
    {ξ Y Z : Ω → ℝ} (hξ : MemLp ξ 2 P) (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P)
    (hξY : ξ ⟂ᵢ[P] Y) (hξZ : ξ ⟂ᵢ[P] Z) (hξYZ : ξ ⟂ᵢ[P] (fun ω ↦ Y ω * Z ω))
    (hξ0 : (∫ ω, ξ ω ∂P) = 0) (hξ1 : Var[ξ; P] = 1) :
    cov[fun ω ↦ ξ ω * Y ω, fun ω ↦ ξ ω * Z ω; P] =
      cov[Y, Z; P] + (∫ ω, Y ω ∂P) * (∫ ω, Z ω ∂P) := by
  have h1 : (∫ ω, ξ ω * Y ω ∂P) = 0 := by
    rw [hξY.integral_fun_mul_eq_mul_integral hξ.aestronglyMeasurable hY.aestronglyMeasurable,
      hξ0, zero_mul]
  have h2 : (∫ ω, ξ ω * Z ω ∂P) = 0 := by
    rw [hξZ.integral_fun_mul_eq_mul_integral hξ.aestronglyMeasurable hZ.aestronglyMeasurable,
      hξ0, zero_mul]
  have hξsq_int : (∫ ω, ξ ω ^ 2 ∂P) = 1 := by
    rw [← variance_of_integral_eq_zero hξ.aestronglyMeasurable.aemeasurable hξ0, hξ1]
  have hprod : (∫ ω, (ξ ω * Y ω) * (ξ ω * Z ω) ∂P) = ∫ ω, Y ω * Z ω ∂P := by
    have hξsq_aesm : AEStronglyMeasurable (fun ω ↦ ξ ω ^ 2) P :=
      hξ.aestronglyMeasurable.pow 2
    have hYZ_aesm : AEStronglyMeasurable (fun ω ↦ Y ω * Z ω) P :=
      hY.aestronglyMeasurable.mul hZ.aestronglyMeasurable
    have hξsq_ind : (fun ω ↦ ξ ω ^ 2) ⟂ᵢ[P] (fun ω ↦ Y ω * Z ω) :=
      hξYZ.comp (measurable_id.pow_const 2) measurable_id
    have heq : (fun ω ↦ (ξ ω * Y ω) * (ξ ω * Z ω)) = (fun ω ↦ ξ ω ^ 2 * (Y ω * Z ω)) := by
      ext ω; ring
    rw [heq, hξsq_ind.integral_fun_mul_eq_mul_integral hξsq_aesm hYZ_aesm]
    change (∫ ω, ξ ω ^ 2 ∂P) * (∫ ω, Y ω * Z ω ∂P) = ∫ ω, Y ω * Z ω ∂P
    rw [hξsq_int, one_mul]
  rw [covariance_eq_sub (memLp_scalar_mul_of_indep hξ hY hξY)
      (memLp_scalar_mul_of_indep hξ hZ hξZ),
    covariance_eq_sub hY hZ]
  change (∫ ω, (ξ ω * Y ω) * (ξ ω * Z ω) ∂P) -
      (∫ ω, ξ ω * Y ω ∂P) * (∫ ω, ξ ω * Z ω ∂P) =
    ((∫ ω, Y ω * Z ω ∂P) - (∫ ω, Y ω ∂P) * (∫ ω, Z ω ∂P)) +
      (∫ ω, Y ω ∂P) * (∫ ω, Z ω ∂P)
  rw [hprod, h1, h2]
  ring

private lemma covMatrix_map_toEuclideanLin {p q : ℕ} [IsProbabilityMeasure P]
    (C : Matrix (Fin p) (Fin q) ℝ) {z : Ω → EuclideanSpace ℝ (Fin q)} (hz : MemLp z 2 P) :
    TauCeti.covMatrix (P.map (fun ω ↦ C.toEuclideanLin (z ω))) =
      C * TauCeti.covMatrix (P.map z) * Cᵀ := by
  have hCz : MemLp (fun ω ↦ C.toEuclideanLin (z ω)) 2 P :=
    hz.continuousLinearMap_comp C.toEuclideanLin.toContinuousLinearMap
  ext i j
  rw [TauCeti.covMatrix_apply,
    covariance_map_fun (continuous_euc_coord i).aestronglyMeasurable
      (continuous_euc_coord j).aestronglyMeasurable hCz.aestronglyMeasurable.aemeasurable]
  have hexp : ∀ r : Fin p,
      (fun ω ↦ (C.toEuclideanLin (z ω)) r) = (fun ω ↦ ∑ a : Fin q, C r a * z ω a) := by
    intro r; ext ω
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  simp only [hexp]
  rw [covariance_fun_sum_fun_sum (fun a ↦ (memLp_coord hz a).const_mul (C i a))
    (fun b ↦ (memLp_coord hz b).const_mul (C j b))]
  simp only [covariance_const_mul_left, covariance_const_mul_right, Matrix.mul_apply,
    Matrix.transpose_apply, TauCeti.covMatrix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hcov_ab : cov[fun x ↦ x a, fun x ↦ x b; P.map z] =
      cov[fun ω ↦ z ω a, fun ω ↦ z ω b; P] :=
    covariance_map_fun (continuous_euc_coord a).aestronglyMeasurable
      (continuous_euc_coord b).aestronglyMeasurable hz.aestronglyMeasurable.aemeasurable
  rw [hcov_ab]
  ring

private lemma integral_coord_eq {d : ℕ} {z : Ω → EuclideanSpace ℝ (Fin d)}
    (hz : Integrable z P) (i : Fin d) :
    (∫ ω, z ω i ∂P) = (∫ ω, z ω ∂P) i := by
  have hproj : (fun ω ↦ z ω i) = (fun ω ↦ (EuclideanSpace.proj i : _ →L[ℝ] ℝ) (z ω)) := rfl
  rw [hproj, ContinuousLinearMap.integral_comp_comm _ hz]
  rfl

private lemma covMatrix_map_add_const [IsProbabilityMeasure P] {d : ℕ}
    (c : EuclideanSpace ℝ (Fin d)) {z : Ω → EuclideanSpace ℝ (Fin d)} (hz : MemLp z 2 P) :
    TauCeti.covMatrix (P.map (fun ω ↦ c + z ω)) = TauCeti.covMatrix (P.map z) := by
  ext i j
  have hcz : MemLp (fun ω ↦ c + z ω) 2 P := (memLp_const c).add hz
  rw [TauCeti.covMatrix_apply, TauCeti.covMatrix_apply,
    covariance_map_fun (continuous_euc_coord i).aestronglyMeasurable
      (continuous_euc_coord j).aestronglyMeasurable hcz.aestronglyMeasurable.aemeasurable,
    covariance_map_fun (continuous_euc_coord i).aestronglyMeasurable
      (continuous_euc_coord j).aestronglyMeasurable hz.aestronglyMeasurable.aemeasurable]
  simp only [PiLp.add_apply]
  rw [covariance_const_add_left ((memLp_coord hz i).integrable one_le_two),
    covariance_const_add_right ((memLp_coord hz j).integrable one_le_two)]

private lemma covMatrix_map_sub_const [IsProbabilityMeasure P] {d : ℕ}
    {z : Ω → EuclideanSpace ℝ (Fin d)} (hz : MemLp z 2 P) (c : EuclideanSpace ℝ (Fin d)) :
    TauCeti.covMatrix (P.map (fun ω ↦ z ω - c)) = TauCeti.covMatrix (P.map z) := by
  simpa [sub_eq_add_neg, add_comm] using covMatrix_map_add_const (-c) hz

private lemma cov_fun_add_left [IsFiniteMeasure P] {f g h : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) (hh : MemLp h 2 P) :
    cov[fun ω ↦ f ω + g ω, h; P] = cov[f, h; P] + cov[g, h; P] :=
  covariance_add_left hf hg hh

private lemma cov_fun_add_right [IsFiniteMeasure P] {f g h : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) (hh : MemLp h 2 P) :
    cov[f, fun ω ↦ g ω + h ω; P] = cov[f, g; P] + cov[f, h; P] :=
  covariance_add_right hf hg hh

private lemma indepFun_comp_fun {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {X : Ω → α} {Y : Ω → β}
    (hXY : X ⟂ᵢ[P] Y) {g : β → γ} (hg : Measurable g) :
    X ⟂ᵢ[P] (fun ω ↦ g (Y ω)) :=
  hXY.comp measurable_id hg

private lemma entry_mul_vecOuter_mul_transpose {p q : ℕ}
    (C : Matrix (Fin p) (Fin q) ℝ) (v : EuclideanSpace ℝ (Fin q)) (i j : Fin p) :
    (C.toEuclideanLin v) i * (C.toEuclideanLin v) j =
      (C * vecOuter v * Cᵀ) i j := by
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.transpose_apply, vecOuter_apply]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  ring

private lemma cov_sum_smul_toEuclideanLin_eq [IsProbabilityMeasure P] {n d M : ℕ}
    {ξ : Fin M → Ω → ℝ} {C : Fin M → Matrix (Fin n) (Fin d) ℝ}
    {z : Ω → EuclideanSpace ℝ (Fin d)}
    {β : Fin M → Type*} [∀ l, MeasurableSpace (β l)]
    {tup : ∀ l : Fin M, Ω → β l}
    (hξ_mem : ∀ l, MemLp (ξ l) 2 P)
    (hξ_mean : ∀ l, (∫ ω, ξ l ω ∂P) = 0)
    (hξ_var : ∀ l, Var[ξ l; P] = 1)
    (hz_mem : MemLp z 2 P)
    (hind : ∀ l, ξ l ⟂ᵢ[P] tup l)
    (hz_fac : ∀ l, ∃ gz : β l → EuclideanSpace ℝ (Fin d),
      Measurable gz ∧ z = fun ω ↦ gz (tup l ω))
    (hξ_fac : ∀ l l', l ≠ l' → ∃ gξ : β l' → ℝ,
      Measurable gξ ∧ ξ l = fun ω ↦ gξ (tup l' ω))
    (i j : Fin n) :
    cov[fun ω ↦ ∑ l : Fin M, (ξ l ω • (C l).toEuclideanLin (z ω)) i,
        fun ω ↦ ∑ l : Fin M, (ξ l ω • (C l).toEuclideanLin (z ω)) j; P] =
      (∑ l : Fin M, C l * (TauCeti.covMatrix (P.map z) + vecOuter (∫ ω, z ω ∂P)) * (C l)ᵀ)
        i j := by
  let term : Fin M → Ω → EuclideanSpace ℝ (Fin n) :=
    fun l ω ↦ ξ l ω • (C l).toEuclideanLin (z ω)
  have hterm_mem : ∀ l, MemLp (term l) 2 P := by
    intro l
    obtain ⟨gz, hgz_m, hgz_e⟩ := hz_fac l
    have hm : Measurable (fun b : β l ↦ (C l).toEuclideanLin (gz b)) :=
      (C l).toEuclideanLin.toContinuousLinearMap.measurable.comp hgz_m
    have hCz_ind : ξ l ⟂ᵢ[P] (fun ω ↦ (C l).toEuclideanLin (z ω)) := by
      have heq : (fun ω ↦ (C l).toEuclideanLin (z ω)) =
          fun ω ↦ (C l).toEuclideanLin (gz (tup l ω)) := by
        ext ω r; simp [hgz_e]
      rw [heq]; exact indepFun_comp_fun (hind l) hm
    have hCz_mem : MemLp (fun ω ↦ (C l).toEuclideanLin (z ω)) 2 P :=
      hz_mem.continuousLinearMap_comp (C l).toEuclideanLin.toContinuousLinearMap
    exact memLp_smul_of_indep (hξ_mem l) hCz_mem hCz_ind
  rw [covariance_fun_sum_fun_sum (fun l ↦ memLp_coord (hterm_mem l) i)
    (fun l ↦ memLp_coord (hterm_mem l) j)]
  simp only [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_eq_single l]
  · obtain ⟨gz, hgz_m, hgz_e⟩ := hz_fac l
    let Aω : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ (C l).toEuclideanLin (z ω)
    have hA_mem : MemLp Aω 2 P :=
      hz_mem.continuousLinearMap_comp (C l).toEuclideanLin.toContinuousLinearMap
    let Y : Ω → ℝ := fun ω ↦ Aω ω i
    let Z : Ω → ℝ := fun ω ↦ Aω ω j
    have hY_mem : MemLp Y 2 P := memLp_coord hA_mem i
    have hZ_mem : MemLp Z 2 P := memLp_coord hA_mem j
    have hmA : Measurable (fun b : β l ↦ (C l).toEuclideanLin (gz b)) :=
      (C l).toEuclideanLin.toContinuousLinearMap.measurable.comp hgz_m
    have hmY : Measurable (fun b : β l ↦ (C l).toEuclideanLin (gz b) i) :=
      (continuous_euc_coord i).measurable.comp hmA
    have hmZ : Measurable (fun b : β l ↦ (C l).toEuclideanLin (gz b) j) :=
      (continuous_euc_coord j).measurable.comp hmA
    have hY_ind : ξ l ⟂ᵢ[P] Y := by
      have heq : Y = fun ω ↦ (C l).toEuclideanLin (gz (tup l ω)) i := by
        ext ω; simp [Y, Aω, hgz_e]
      rw [heq]; exact indepFun_comp_fun (hind l) hmY
    have hZ_ind : ξ l ⟂ᵢ[P] Z := by
      have heq : Z = fun ω ↦ (C l).toEuclideanLin (gz (tup l ω)) j := by
        ext ω; simp [Z, Aω, hgz_e]
      rw [heq]; exact indepFun_comp_fun (hind l) hmZ
    have hYZ_ind : ξ l ⟂ᵢ[P] (fun ω ↦ Y ω * Z ω) := by
      have heq : (fun ω ↦ Y ω * Z ω) =
          fun ω ↦ (C l).toEuclideanLin (gz (tup l ω)) i *
            (C l).toEuclideanLin (gz (tup l ω)) j := by
        ext ω; simp [Y, Z, Aω, hgz_e]
      rw [heq]; exact indepFun_comp_fun (hind l) (hmY.mul hmZ)
    have hcov_YZ : cov[Y, Z; P] = (C l * TauCeti.covMatrix (P.map z) * (C l)ᵀ) i j := by
      have hM : TauCeti.covMatrix (P.map Aω) =
          C l * TauCeti.covMatrix (P.map z) * (C l)ᵀ :=
        covMatrix_map_toEuclideanLin (C l) hz_mem
      rw [← hM, TauCeti.covMatrix_apply,
        covariance_map_fun (continuous_euc_coord i).aestronglyMeasurable
          (continuous_euc_coord j).aestronglyMeasurable
          hA_mem.aestronglyMeasurable.aemeasurable]
    have hmean_A : (∫ ω, Aω ω ∂P) = (C l).toEuclideanLin (∫ ω, z ω ∂P) := by
      change (∫ ω, (C l).toEuclideanLin.toContinuousLinearMap (z ω) ∂P) = _
      rw [ContinuousLinearMap.integral_comp_comm _ (hz_mem.integrable one_le_two)]
      rfl
    have hY_int : (∫ ω, Y ω ∂P) = ((C l).toEuclideanLin (∫ ω, z ω ∂P)) i := by
      simpa [Y, hmean_A] using integral_coord_eq (hA_mem.integrable one_le_two) i
    have hZ_int : (∫ ω, Z ω ∂P) = ((C l).toEuclideanLin (∫ ω, z ω ∂P)) j := by
      simpa [Z, hmean_A] using integral_coord_eq (hA_mem.integrable one_le_two) j
    have hout : ((C l).toEuclideanLin (∫ ω, z ω ∂P)) i *
        ((C l).toEuclideanLin (∫ ω, z ω ∂P)) j =
        (C l * vecOuter (∫ ω, z ω ∂P) * (C l)ᵀ) i j :=
      entry_mul_vecOuter_mul_transpose (C l) (∫ ω, z ω ∂P) i j
    change cov[fun ω ↦ ξ l ω * Y ω, fun ω ↦ ξ l ω * Z ω; P] = _
    rw [cov_mul_mul_eq_of_indep (hξ_mem l) hY_mem hZ_mem hY_ind hZ_ind hYZ_ind
        (hξ_mean l) (hξ_var l),
      hcov_YZ, hY_int, hZ_int, hout, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
  · intro l' _ hne
    obtain ⟨gz', hgz'_m, hgz'_e⟩ := hz_fac l'
    obtain ⟨gξ, hgξ_m, hgξ_e⟩ := hξ_fac l l' hne.symm
    let Y' : Ω → ℝ := fun ω ↦ (C l').toEuclideanLin (z ω) j
    have hY'_mem : MemLp Y' 2 P :=
      memLp_coord (hz_mem.continuousLinearMap_comp (C l').toEuclideanLin.toContinuousLinearMap) j
    have hmY' : Measurable (fun b : β l' ↦ (C l').toEuclideanLin (gz' b) j) :=
      (continuous_euc_coord j).measurable.comp
        ((C l').toEuclideanLin.toContinuousLinearMap.measurable.comp hgz'_m)
    have hY'_ind : ξ l' ⟂ᵢ[P] Y' := by
      have heq : Y' = fun ω ↦ (C l').toEuclideanLin (gz' (tup l' ω)) j := by
        ext ω; simp [Y', hgz'_e]
      rw [heq]; exact indepFun_comp_fun (hind l') hmY'
    have hm_term : Measurable (fun b : β l' ↦
        gξ b * ((C l).toEuclideanLin (gz' b) i)) :=
      hgξ_m.mul ((continuous_euc_coord i).measurable.comp
        ((C l).toEuclideanLin.toContinuousLinearMap.measurable.comp hgz'_m))
    have hprod_ind : ξ l' ⟂ᵢ[P] (fun ω ↦ Y' ω * (term l ω i)) := by
      have heq : (fun ω ↦ Y' ω * (term l ω i)) =
          fun ω ↦ (C l').toEuclideanLin (gz' (tup l' ω)) j *
            (gξ (tup l' ω) * ((C l).toEuclideanLin (gz' (tup l' ω)) i)) := by
        ext ω; simp [Y', term, hgz'_e, hgξ_e]
      rw [heq]; exact indepFun_comp_fun (hind l') (hmY'.mul hm_term)
    rw [covariance_comm]
    change cov[fun ω ↦ ξ l' ω * Y' ω, fun ω ↦ term l ω i; P] = 0
    exact cov_mul_left_eq_zero_of_indep (hξ_mem l') hY'_mem
      (memLp_coord (hterm_mem l) i) hY'_ind hprod_ind (hξ_mean l')
  · intro hl; exact absurd (Finset.mem_univ l) hl

/-- Square-integrability of `stochStateTraj` together with **Eqs. (6)–(7)**: under independent
noise `StochasticNoiseModel`, the closed-loop mean and covariance trajectories satisfy `meanTraj`
and `covTraj`. -/
theorem stochStateTraj_moments [IsProbabilityMeasure P]
    (dyn : LinearStochasticDynamics n m M N) (bdry : CovarianceBoundary n)
    (noise : StochasticNoiseModel n m M N dyn bdry P) (pol : AffineFeedbackPolicy n m N) :
    ∀ t : Fin (N + 1),
      MemLp (stochStateTraj dyn bdry.μ₀ pol noise.x₀ noise.δ noise.γ noise.w t) 2 P ∧
      (∫ ω, stochStateTraj dyn bdry.μ₀ pol noise.x₀ noise.δ noise.γ noise.w t ω ∂P) =
        meanTraj dyn bdry.μ₀ pol.uBar t ∧
      TauCeti.covMatrix
        (P.map (stochStateTraj dyn bdry.μ₀ pol noise.x₀ noise.δ noise.γ noise.w t)) =
        covTraj dyn bdry pol t := by
  rintro ⟨k, hk⟩
  induction k with
  | zero =>
      simp only [stochStateTraj, meanTraj, meanTrajAux, covTraj, covTrajAux]
      exact ⟨noise.hx₀_mem, noise.hx₀_mean, noise.hx₀_cov⟩
  | succ k ih =>
      have hkt : k < N + 1 := Nat.lt_of_succ_lt hk
      have hkN : k < N := Nat.lt_of_succ_lt_succ hk
      let idx : Fin N := ⟨k, hkN⟩
      obtain ⟨hxk_mem, hxk_mean, hxk_cov⟩ := ih hkt
      let xk := stochStateTraj dyn bdry.μ₀ pol noise.x₀ noise.δ noise.γ noise.w ⟨k, hkt⟩
      let μk := meanTraj dyn bdry.μ₀ pol.uBar ⟨k, hkt⟩
      let covk := covTraj dyn bdry pol ⟨k, hkt⟩
      let uk : Ω → EuclideanSpace ℝ (Fin m) :=
        fun ω ↦ pol.uBar idx + (pol.K idx).toEuclideanLin (xk ω - μk)
      have huk_mem : MemLp uk 2 P :=
        (memLp_const _).add
          ((hxk_mem.sub (memLp_const μk)).continuousLinearMap_comp
            (pol.K idx).toEuclideanLin.toContinuousLinearMap)
      obtain ⟨gprev, hgprev_meas, hprev_eq⟩ := stochStateTraj_factors_past noise pol k hkt
      let allBut : NoiseSource M N → Finset (NoiseSource M N) := fun s ↦ Finset.univ.erase s
      have hind_eval : iIndepFun noise.eval P := by
        refine (iIndepFun_congr fun s ↦ Filter.EventuallyEq.of_eq ?_).mp noise.hindep
        cases s <;> rfl
      have hind_single : ∀ s : NoiseSource M N,
          noise.eval s ⟂ᵢ[P] (fun ω (i : allBut s) ↦ noise.eval i.1 ω) := by
        intro s
        have hdisj : Disjoint ({s} : Finset (NoiseSource M N)) (allBut s) :=
          Finset.disjoint_singleton_left.mpr (Finset.notMem_erase s Finset.univ)
        exact (hind_eval.indepFun_finset {s} (allBut s) hdisj noise.measurable_eval).comp
          (measurable_pi_apply ⟨s, Finset.mem_singleton_self s⟩) measurable_id
      have hind_w : noise.w idx ⟂ᵢ[P] (fun ω (i : allBut (.add idx)) ↦ noise.eval i.1 ω) :=
        hind_single (.add idx)
      have hind_δ : ∀ l, noise.δ idx l ⟂ᵢ[P]
          (fun ω (i : allBut (.stateMult idx l)) ↦ noise.eval i.1 ω) :=
        fun l ↦ hind_single (.stateMult idx l)
      have hind_γ : ∀ l, noise.γ idx l ⟂ᵢ[P]
          (fun ω (i : allBut (.ctrlMult idx l)) ↦ noise.eval i.1 ω) :=
        fun l ↦ hind_single (.ctrlMult idx l)
      have hfactor_allBut : ∀ s ∉ pastNoiseSet M N k,
          ∃ gp : ((i : allBut s) → NoiseCodomain n i.1) → EuclideanSpace ℝ (Fin n),
            Measurable gp ∧ xk = fun ω ↦ gp (fun i ↦ noise.eval i.1 ω) := by
        intro s hs
        have hsub : ∀ i : pastNoiseSet M N k, i.1 ∈ allBut s := fun i ↦
          Finset.mem_erase.mpr ⟨fun heq ↦ hs (heq ▸ i.2), Finset.mem_univ _⟩
        have hproj : Measurable (fun (tup : (i : allBut s) → NoiseCodomain n i.1)
            (i : pastNoiseSet M N k) ↦ tup ⟨i.1, hsub i⟩) :=
          measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (⟨i.1, hsub i⟩ : allBut s)
        refine ⟨fun tup ↦ gprev (fun i ↦ tup ⟨i.1, hsub i⟩), hgprev_meas.comp hproj, ?_⟩
        funext ω; exact congr_fun hprev_eq ω
      have hfactor_u_allBut : ∀ s ∉ pastNoiseSet M N k,
          ∃ gu : ((i : allBut s) → NoiseCodomain n i.1) → EuclideanSpace ℝ (Fin m),
            Measurable gu ∧ uk = fun ω ↦ gu (fun i ↦ noise.eval i.1 ω) := by
        intro s hs
        obtain ⟨gp, hgp_meas, hxk_eq⟩ := hfactor_allBut s hs
        refine ⟨fun tup ↦ pol.uBar idx + (pol.K idx).toEuclideanLin (gp tup - μk),
          measurable_const.add ((pol.K idx).toEuclideanLin.toContinuousLinearMap.measurable.comp
            (hgp_meas.sub measurable_const)), ?_⟩
        ext ω r; simp [uk, hxk_eq]
      have hind_eval_xk : ∀ s ∉ pastNoiseSet M N k, noise.eval s ⟂ᵢ[P] xk := by
        intro s hs
        obtain ⟨gp, hgp_meas, hxk_eq⟩ := hfactor_allBut s hs
        have hcomp : (fun ω ↦ gp (fun i ↦ noise.eval i.1 ω)) =
            gp ∘ (fun ω i ↦ noise.eval i.1 ω) := rfl
        rw [hxk_eq, hcomp]
        exact (hind_single s).comp measurable_id hgp_meas
      have hind_eval_uk : ∀ s ∉ pastNoiseSet M N k, noise.eval s ⟂ᵢ[P] uk := by
        intro s hs
        obtain ⟨gu, hgu_meas, huk_eq⟩ := hfactor_u_allBut s hs
        have hcomp : (fun ω ↦ gu (fun i ↦ noise.eval i.1 ω)) =
            gu ∘ (fun ω i ↦ noise.eval i.1 ω) := rfl
        rw [huk_eq, hcomp]
        exact (hind_single s).comp measurable_id hgu_meas
      have htermA_mem : ∀ l : Fin M,
          MemLp (fun ω ↦ noise.δ idx l ω • (dyn.aMult idx l).toEuclideanLin (xk ω)) 2 P := by
        intro l
        have ha : MemLp (fun ω ↦ (dyn.aMult idx l).toEuclideanLin (xk ω)) 2 P :=
          hxk_mem.continuousLinearMap_comp (dyn.aMult idx l).toEuclideanLin.toContinuousLinearMap
        have hind : noise.δ idx l ⟂ᵢ[P] (fun ω ↦ (dyn.aMult idx l).toEuclideanLin (xk ω)) :=
          (hind_eval_xk (.stateMult idx l) (stateMult_notMem_pastNoiseSet idx l)).comp
            measurable_id (dyn.aMult idx l).toEuclideanLin.toContinuousLinearMap.measurable
        exact memLp_smul_of_indep (noise.hδ_mem idx l) ha hind
      have htermB_mem : ∀ l : Fin M,
          MemLp (fun ω ↦ noise.γ idx l ω • (dyn.bMult idx l).toEuclideanLin (uk ω)) 2 P := by
        intro l
        have hb : MemLp (fun ω ↦ (dyn.bMult idx l).toEuclideanLin (uk ω)) 2 P :=
          huk_mem.continuousLinearMap_comp (dyn.bMult idx l).toEuclideanLin.toContinuousLinearMap
        have hind : noise.γ idx l ⟂ᵢ[P] (fun ω ↦ (dyn.bMult idx l).toEuclideanLin (uk ω)) :=
          (hind_eval_uk (.ctrlMult idx l) (ctrlMult_notMem_pastNoiseSet idx l)).comp
            measurable_id (dyn.bMult idx l).toEuclideanLin.toContinuousLinearMap.measurable
        exact memLp_smul_of_indep (noise.hγ_mem idx l) hb hind
      have hAx_mem : MemLp (fun ω ↦ (dyn.A idx).toEuclideanLin (xk ω)) 2 P :=
        hxk_mem.continuousLinearMap_comp (dyn.A idx).toEuclideanLin.toContinuousLinearMap
      have hBu_mem : MemLp (fun ω ↦ (dyn.B idx).toEuclideanLin (uk ω)) 2 P :=
        huk_mem.continuousLinearMap_comp (dyn.B idx).toEuclideanLin.toContinuousLinearMap
      have hsumA_mem : MemLp (fun ω ↦ ∑ l : Fin M,
          noise.δ idx l ω • (dyn.aMult idx l).toEuclideanLin (xk ω)) 2 P :=
        memLp_finset_sum_euc Finset.univ _ fun l _ ↦ htermA_mem l
      have hsumB_mem : MemLp (fun ω ↦ ∑ l : Fin M,
          noise.γ idx l ω • (dyn.bMult idx l).toEuclideanLin (uk ω)) 2 P :=
        memLp_finset_sum_euc Finset.univ _ fun l _ ↦ htermB_mem l
      have hx_succ_eq :
          stochStateTraj dyn bdry.μ₀ pol noise.x₀ noise.δ noise.γ noise.w ⟨k + 1, hk⟩ =
            fun ω ↦
              (dyn.A idx).toEuclideanLin (xk ω) +
                (∑ l : Fin M, noise.δ idx l ω • (dyn.aMult idx l).toEuclideanLin (xk ω)) +
                (dyn.B idx).toEuclideanLin (uk ω) +
                (∑ l : Fin M, noise.γ idx l ω • (dyn.bMult idx l).toEuclideanLin (uk ω)) +
                noise.w idx ω + dyn.d idx := by
        funext ω; simp only [stochStateTraj]; rfl
      have hmem : MemLp
          (stochStateTraj dyn bdry.μ₀ pol noise.x₀ noise.δ noise.γ noise.w ⟨k + 1, hk⟩) 2 P := by
        rw [hx_succ_eq]
        exact ((((hAx_mem.add hsumA_mem).add hBu_mem).add hsumB_mem).add
          (noise.hw_mem idx)).add (memLp_const _)
      have hint_uk : (∫ ω, uk ω ∂P) = pol.uBar idx := by
        have hdiff_mem : MemLp (fun ω ↦ xk ω - μk) 2 P := hxk_mem.sub (memLp_const μk)
        have hsub : (∫ ω, xk ω - μk ∂P) = 0 := by
          rw [integral_sub (hxk_mem.integrable one_le_two) (integrable_const μk),
            hxk_mean, integral_const, probReal_univ, one_smul, sub_self]
        have hlin : (∫ ω, (pol.K idx).toEuclideanLin (xk ω - μk) ∂P) = 0 := by
          have hc := ContinuousLinearMap.integral_comp_comm
            (pol.K idx).toEuclideanLin.toContinuousLinearMap (hdiff_mem.integrable one_le_two)
          change (∫ ω, (pol.K idx).toEuclideanLin.toContinuousLinearMap (xk ω - μk) ∂P) = 0
          rw [hc, hsub, map_zero]
        have hlin_mem : MemLp (fun ω ↦ (pol.K idx).toEuclideanLin (xk ω - μk)) 2 P :=
          hdiff_mem.continuousLinearMap_comp (pol.K idx).toEuclideanLin.toContinuousLinearMap
        change (∫ ω, pol.uBar idx + (pol.K idx).toEuclideanLin (xk ω - μk) ∂P) = pol.uBar idx
        rw [integral_add (integrable_const _) (hlin_mem.integrable one_le_two),
          hlin, add_zero, integral_const, probReal_univ, one_smul]
      have hmean : (∫ ω,
          stochStateTraj dyn bdry.μ₀ pol noise.x₀ noise.δ noise.γ noise.w ⟨k + 1, hk⟩ ω ∂P) =
          meanTraj dyn bdry.μ₀ pol.uBar ⟨k + 1, hk⟩ := by
        rw [hx_succ_eq]
        have h1 : (∫ ω, (dyn.A idx).toEuclideanLin (xk ω) ∂P) =
            (dyn.A idx).toEuclideanLin μk := by
          change (∫ ω, (dyn.A idx).toEuclideanLin.toContinuousLinearMap (xk ω) ∂P) = _
          rw [ContinuousLinearMap.integral_comp_comm _ (hxk_mem.integrable one_le_two), hxk_mean]
          rfl
        have h2 : (∫ ω, (dyn.B idx).toEuclideanLin (uk ω) ∂P) =
            (dyn.B idx).toEuclideanLin (pol.uBar idx) := by
          change (∫ ω, (dyn.B idx).toEuclideanLin.toContinuousLinearMap (uk ω) ∂P) = _
          rw [ContinuousLinearMap.integral_comp_comm _ (huk_mem.integrable one_le_two), hint_uk]
          rfl
        have h3 : (∫ ω, ∑ l : Fin M,
            noise.δ idx l ω • (dyn.aMult idx l).toEuclideanLin (xk ω) ∂P) = 0 := by
          rw [integral_finsetSum _ fun l _ ↦ (htermA_mem l).integrable one_le_two]
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          have ha_mem : MemLp (fun ω ↦ (dyn.aMult idx l).toEuclideanLin (xk ω)) 2 P :=
            hxk_mem.continuousLinearMap_comp (dyn.aMult idx l).toEuclideanLin.toContinuousLinearMap
          have hind : noise.δ idx l ⟂ᵢ[P] (fun ω ↦ (dyn.aMult idx l).toEuclideanLin (xk ω)) :=
            (hind_eval_xk (.stateMult idx l) (stateMult_notMem_pastNoiseSet idx l)).comp
              measurable_id (dyn.aMult idx l).toEuclideanLin.toContinuousLinearMap.measurable
          rw [hind.integral_fun_smul_eq_smul_integral (noise.hδ_mem idx l).aestronglyMeasurable
            ha_mem.aestronglyMeasurable, noise.hδ_mean idx l, zero_smul]
        have h4 : (∫ ω, ∑ l : Fin M,
            noise.γ idx l ω • (dyn.bMult idx l).toEuclideanLin (uk ω) ∂P) = 0 := by
          rw [integral_finsetSum _ fun l _ ↦ (htermB_mem l).integrable one_le_two]
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          have hb_mem : MemLp (fun ω ↦ (dyn.bMult idx l).toEuclideanLin (uk ω)) 2 P :=
            huk_mem.continuousLinearMap_comp (dyn.bMult idx l).toEuclideanLin.toContinuousLinearMap
          have hind : noise.γ idx l ⟂ᵢ[P] (fun ω ↦ (dyn.bMult idx l).toEuclideanLin (uk ω)) :=
            (hind_eval_uk (.ctrlMult idx l) (ctrlMult_notMem_pastNoiseSet idx l)).comp
              measurable_id (dyn.bMult idx l).toEuclideanLin.toContinuousLinearMap.measurable
          rw [hind.integral_fun_smul_eq_smul_integral (noise.hγ_mem idx l).aestronglyMeasurable
            hb_mem.aestronglyMeasurable, noise.hγ_mean idx l, zero_smul]
        have h_int_Ax : Integrable (fun ω ↦ (dyn.A idx).toEuclideanLin (xk ω)) P :=
          hAx_mem.integrable one_le_two
        have h_int_sA : Integrable (fun ω ↦ ∑ l : Fin M,
            noise.δ idx l ω • (dyn.aMult idx l).toEuclideanLin (xk ω)) P :=
          hsumA_mem.integrable one_le_two
        have h_int_Bu : Integrable (fun ω ↦ (dyn.B idx).toEuclideanLin (uk ω)) P :=
          hBu_mem.integrable one_le_two
        have h_int_sB : Integrable (fun ω ↦ ∑ l : Fin M,
            noise.γ idx l ω • (dyn.bMult idx l).toEuclideanLin (uk ω)) P :=
          hsumB_mem.integrable one_le_two
        have h_int_w : Integrable (noise.w idx) P := (noise.hw_mem idx).integrable one_le_two
        have h_int_01 : Integrable (fun ω ↦ (dyn.A idx).toEuclideanLin (xk ω) +
            ∑ l : Fin M, noise.δ idx l ω • (dyn.aMult idx l).toEuclideanLin (xk ω)) P :=
          h_int_Ax.add h_int_sA
        have h_int_02 : Integrable (fun ω ↦ (dyn.A idx).toEuclideanLin (xk ω) +
            (∑ l : Fin M, noise.δ idx l ω • (dyn.aMult idx l).toEuclideanLin (xk ω)) +
            (dyn.B idx).toEuclideanLin (uk ω)) P := h_int_01.add h_int_Bu
        have h_int_03 : Integrable (fun ω ↦ (dyn.A idx).toEuclideanLin (xk ω) +
            (∑ l : Fin M, noise.δ idx l ω • (dyn.aMult idx l).toEuclideanLin (xk ω)) +
            (dyn.B idx).toEuclideanLin (uk ω) +
            ∑ l : Fin M, noise.γ idx l ω • (dyn.bMult idx l).toEuclideanLin (uk ω)) P :=
          h_int_02.add h_int_sB
        have h_int_04 : Integrable (fun ω ↦ (dyn.A idx).toEuclideanLin (xk ω) +
            (∑ l : Fin M, noise.δ idx l ω • (dyn.aMult idx l).toEuclideanLin (xk ω)) +
            (dyn.B idx).toEuclideanLin (uk ω) +
            (∑ l : Fin M, noise.γ idx l ω • (dyn.bMult idx l).toEuclideanLin (uk ω)) +
            noise.w idx ω) P := h_int_03.add h_int_w
        rw [integral_add h_int_04 (integrable_const _), integral_add h_int_03 h_int_w,
          integral_add h_int_02 h_int_sB, integral_add h_int_01 h_int_Bu,
          integral_add h_int_Ax h_int_sA,
          h1, h2, h3, h4, noise.hw_mean idx, integral_const, probReal_univ, one_smul]
        simp only [add_zero, meanTraj, meanTrajAux, meanStep_def, idx, μk]
      refine ⟨hmem, hmean, ?_⟩
      -- Covariance step: Eq. (7)
      let c0 : Ω → EuclideanSpace ℝ (Fin n) :=
        fun ω ↦ (dyn.A idx + dyn.B idx * pol.K idx).toEuclideanLin (xk ω - μk)
      let c1 : Ω → EuclideanSpace ℝ (Fin n) := noise.w idx
      let c2 : Fin M → Ω → EuclideanSpace ℝ (Fin n) :=
        fun l ω ↦ noise.δ idx l ω • (dyn.aMult idx l).toEuclideanLin (xk ω)
      let c3 : Fin M → Ω → EuclideanSpace ℝ (Fin n) :=
        fun l ω ↦ noise.γ idx l ω • (dyn.bMult idx l).toEuclideanLin (uk ω)
      let μnext := meanTraj dyn bdry.μ₀ pol.uBar ⟨k + 1, hk⟩
      have hsplit : stochStateTraj dyn bdry.μ₀ pol noise.x₀ noise.δ noise.γ noise.w ⟨k + 1, hk⟩ =
          fun ω ↦ μnext + (c0 ω + c1 ω + (∑ l : Fin M, c2 l ω) + (∑ l : Fin M, c3 l ω)) := by
        ext ω i
        have hlinAB : (dyn.A idx + dyn.B idx * pol.K idx).toEuclideanLin (xk ω - μk) =
            (dyn.A idx).toEuclideanLin (xk ω) - (dyn.A idx).toEuclideanLin μk +
              (dyn.B idx).toEuclideanLin ((pol.K idx).toEuclideanLin (xk ω - μk)) := by
          rw [map_add Matrix.toEuclideanLin, Matrix.toLpLin_mul (q := 2)]
          simp [map_sub]
          abel
        have hBu : (dyn.B idx).toEuclideanLin (uk ω) =
            (dyn.B idx).toEuclideanLin (pol.uBar idx) +
              (dyn.B idx).toEuclideanLin ((pol.K idx).toEuclideanLin (xk ω - μk)) := by
          dsimp [uk]; rw [map_add]
        have hμnext : μnext =
            (dyn.A idx).toEuclideanLin μk + (dyn.B idx).toEuclideanLin (pol.uBar idx) +
              dyn.d idx := rfl
        have hval : stochStateTraj dyn bdry.μ₀ pol noise.x₀ noise.δ noise.γ noise.w ⟨k + 1, hk⟩ ω =
            μnext + (c0 ω + c1 ω + (∑ l : Fin M, c2 l ω) + (∑ l : Fin M, c3 l ω)) := by
          rw [hx_succ_eq]
          dsimp only [c0, c1, c2, c3]
          rw [hlinAB, hBu, hμnext]
          abel
        rw [hval]
      have hc0_mem : MemLp c0 2 P :=
        (hxk_mem.sub (memLp_const μk)).continuousLinearMap_comp
          (dyn.A idx + dyn.B idx * pol.K idx).toEuclideanLin.toContinuousLinearMap
      have hc1_mem : MemLp c1 2 P := noise.hw_mem idx
      have hc2_mem : ∀ l, MemLp (c2 l) 2 P := htermA_mem
      have hc3_mem : ∀ l, MemLp (c3 l) 2 P := htermB_mem
      have hsumc2_mem : MemLp (fun ω ↦ ∑ l : Fin M, c2 l ω) 2 P := hsumA_mem
      have hsumc3_mem : MemLp (fun ω ↦ ∑ l : Fin M, c3 l ω) 2 P := hsumB_mem
      -- Factorizations through `allBut s` for zero cross-covariance
      have hmeas_c0 : ∀ s ∉ pastNoiseSet M N k,
          ∃ gc : ((i : allBut s) → NoiseCodomain n i.1) → EuclideanSpace ℝ (Fin n),
            Measurable gc ∧ c0 = fun ω ↦ gc (fun i ↦ noise.eval i.1 ω) := by
        intro s hs
        obtain ⟨gp, hgp_meas, hxk_eq⟩ := hfactor_allBut s hs
        refine ⟨fun tup ↦ (dyn.A idx + dyn.B idx * pol.K idx).toEuclideanLin (gp tup - μk),
          (dyn.A idx + dyn.B idx * pol.K idx).toEuclideanLin.toContinuousLinearMap.measurable.comp
            (hgp_meas.sub measurable_const), ?_⟩
        ext ω r; simp [c0, hxk_eq]
      have hmeas_c1 : ∀ s, s ≠ .add idx →
          ∃ gc : ((i : allBut s) → NoiseCodomain n i.1) → EuclideanSpace ℝ (Fin n),
            Measurable gc ∧ c1 = fun ω ↦ gc (fun i ↦ noise.eval i.1 ω) := by
        intro s hs
        have hmem : NoiseSource.add idx ∈ allBut s :=
          Finset.mem_erase.mpr ⟨hs.symm, Finset.mem_univ _⟩
        exact ⟨fun tup ↦ tup ⟨.add idx, hmem⟩, measurable_pi_apply _, rfl⟩
      have hmeas_c2 : ∀ l s, s ∉ pastNoiseSet M N k → s ≠ .stateMult idx l →
          ∃ gc : ((i : allBut s) → NoiseCodomain n i.1) → EuclideanSpace ℝ (Fin n),
            Measurable gc ∧ c2 l = fun ω ↦ gc (fun i ↦ noise.eval i.1 ω) := by
        intro l s hs hne
        obtain ⟨gp, hgp_meas, hxk_eq⟩ := hfactor_allBut s hs
        have hmem : NoiseSource.stateMult idx l ∈ allBut s :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
        have hm : Measurable (fun tup : (i : allBut s) → NoiseCodomain n i.1 ↦
            tup ⟨.stateMult idx l, hmem⟩ • (dyn.aMult idx l).toEuclideanLin (gp tup)) :=
          (measurable_pi_apply (⟨.stateMult idx l, hmem⟩ : allBut s)).smul
            ((dyn.aMult idx l).toEuclideanLin.toContinuousLinearMap.measurable.comp hgp_meas)
        refine ⟨fun tup ↦ tup ⟨.stateMult idx l, hmem⟩ •
            (dyn.aMult idx l).toEuclideanLin (gp tup), hm, ?_⟩
        ext ω r; simp [c2, hxk_eq, StochasticNoiseModel.eval]
      have hmeas_c3 : ∀ l s, s ∉ pastNoiseSet M N k → s ≠ .ctrlMult idx l →
          ∃ gc : ((i : allBut s) → NoiseCodomain n i.1) → EuclideanSpace ℝ (Fin n),
            Measurable gc ∧ c3 l = fun ω ↦ gc (fun i ↦ noise.eval i.1 ω) := by
        intro l s hs hne
        obtain ⟨gu, hgu_meas, huk_eq⟩ := hfactor_u_allBut s hs
        have hmem : NoiseSource.ctrlMult idx l ∈ allBut s :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
        have hm : Measurable (fun tup : (i : allBut s) → NoiseCodomain n i.1 ↦
            tup ⟨.ctrlMult idx l, hmem⟩ • (dyn.bMult idx l).toEuclideanLin (gu tup)) :=
          (measurable_pi_apply (⟨.ctrlMult idx l, hmem⟩ : allBut s)).smul
            ((dyn.bMult idx l).toEuclideanLin.toContinuousLinearMap.measurable.comp hgu_meas)
        refine ⟨fun tup ↦ tup ⟨.ctrlMult idx l, hmem⟩ •
            (dyn.bMult idx l).toEuclideanLin (gu tup), hm, ?_⟩
        ext ω r; simp [c3, huk_eq, StochasticNoiseModel.eval]
      have hsumc2_meas : ∀ s ∉ pastNoiseSet M N k, (∀ l, s ≠ .stateMult idx l) →
          ∃ gc : ((i : allBut s) → NoiseCodomain n i.1) → EuclideanSpace ℝ (Fin n),
            Measurable gc ∧
              (fun ω ↦ ∑ l : Fin M, c2 l ω) = fun ω ↦ gc (fun i ↦ noise.eval i.1 ω) := by
        intro s hs hne
        choose g hg_m hg_eq using fun l ↦ hmeas_c2 l s hs (hne l)
        refine ⟨fun tup ↦ ∑ l : Fin M, g l tup,
          Finset.measurable_sum _ fun l _ ↦ hg_m l, ?_⟩
        ext ω i; simp [hg_eq]
      have hsumc3_meas : ∀ s ∉ pastNoiseSet M N k, (∀ l, s ≠ .ctrlMult idx l) →
          ∃ gc : ((i : allBut s) → NoiseCodomain n i.1) → EuclideanSpace ℝ (Fin n),
            Measurable gc ∧
              (fun ω ↦ ∑ l : Fin M, c3 l ω) = fun ω ↦ gc (fun i ↦ noise.eval i.1 ω) := by
        intro s hs hne
        choose g hg_m hg_eq using fun l ↦ hmeas_c3 l s hs (hne l)
        refine ⟨fun tup ↦ ∑ l : Fin M, g l tup,
          Finset.measurable_sum _ fun l _ ↦ hg_m l, ?_⟩
        ext ω i; simp [hg_eq]
      -- Assemble entrywise covariance expansion
      have hc_tot_mem : MemLp (fun ω ↦ c0 ω + c1 ω + (∑ l : Fin M, c2 l ω) +
          (∑ l : Fin M, c3 l ω)) 2 P :=
        ((hc0_mem.add hc1_mem).add hsumc2_mem).add hsumc3_mem
      rw [hsplit, covMatrix_map_add_const μnext hc_tot_mem]
      ext i j
      rw [TauCeti.covMatrix_apply,
        covariance_map_fun (continuous_euc_coord i).aestronglyMeasurable
          (continuous_euc_coord j).aestronglyMeasurable
          hc_tot_mem.aestronglyMeasurable.aemeasurable]
      have hsum_coord : ∀ r : Fin n,
          (fun ω ↦ (c0 ω + c1 ω + (∑ l : Fin M, c2 l ω) + (∑ l : Fin M, c3 l ω)) r) =
            (fun ω ↦ c0 ω r + c1 ω r + (∑ l : Fin M, c2 l ω r) +
              (∑ l : Fin M, c3 l ω r)) := by
        intro r; ext ω; simp
      change cov[fun ω ↦ (c0 ω + c1 ω + (∑ l : Fin M, c2 l ω) +
          (∑ l : Fin M, c3 l ω)) i,
        fun ω ↦ (c0 ω + c1 ω + (∑ l : Fin M, c2 l ω) + (∑ l : Fin M, c3 l ω)) j; P] = _
      rw [hsum_coord i, hsum_coord j]
      have hc0i := memLp_coord hc0_mem i
      have hc0j := memLp_coord hc0_mem j
      have hc1i := memLp_coord hc1_mem i
      have hc1j := memLp_coord hc1_mem j
      have hsc2i : MemLp (fun ω ↦ ∑ l : Fin M, c2 l ω i) 2 P := by
        simpa using memLp_coord hsumc2_mem i
      have hsc2j : MemLp (fun ω ↦ ∑ l : Fin M, c2 l ω j) 2 P := by
        simpa using memLp_coord hsumc2_mem j
      have hsc3i : MemLp (fun ω ↦ ∑ l : Fin M, c3 l ω i) 2 P := by
        simpa using memLp_coord hsumc3_mem i
      have hsc3j : MemLp (fun ω ↦ ∑ l : Fin M, c3 l ω j) 2 P := by
        simpa using memLp_coord hsumc3_mem j
      have hc01i : MemLp (fun ω ↦ c0 ω i + c1 ω i) 2 P := hc0i.add hc1i
      have hc012i : MemLp (fun ω ↦ c0 ω i + c1 ω i + ∑ l : Fin M, c2 l ω i) 2 P :=
        hc01i.add hsc2i
      have hc01j : MemLp (fun ω ↦ c0 ω j + c1 ω j) 2 P := hc0j.add hc1j
      have hc012j : MemLp (fun ω ↦ c0 ω j + c1 ω j + ∑ l : Fin M, c2 l ω j) 2 P :=
        hc01j.add hsc2j
      have hc0123j : MemLp (fun ω ↦
          c0 ω j + c1 ω j + (∑ l : Fin M, c2 l ω j) + ∑ l : Fin M, c3 l ω j) 2 P :=
        hc012j.add hsc3j
      rw [cov_fun_add_left hc012i hsc3i hc0123j,
        cov_fun_add_left hc01i hsc2i hc0123j,
        cov_fun_add_left hc0i hc1i hc0123j]
      rw [cov_fun_add_right hc0i hc012j hsc3j, cov_fun_add_right hc1i hc012j hsc3j,
        cov_fun_add_right hsc2i hc012j hsc3j, cov_fun_add_right hsc3i hc012j hsc3j,
        cov_fun_add_right hc0i hc01j hsc2j, cov_fun_add_right hc1i hc01j hsc2j,
        cov_fun_add_right hsc2i hc01j hsc2j, cov_fun_add_right hsc3i hc01j hsc2j,
        cov_fun_add_right hc0i hc0j hc1j, cov_fun_add_right hc1i hc0j hc1j,
        cov_fun_add_right hsc2i hc0j hc1j, cov_fun_add_right hsc3i hc0j hc1j]
      -- Vanishing cross terms with c1 = w_idx
      have hcross_c1 : ∀ (v : Ω → EuclideanSpace ℝ (Fin n)), MemLp v 2 P →
          (∃ gv : ((i : allBut (.add idx)) → NoiseCodomain n i.1) → EuclideanSpace ℝ (Fin n),
            Measurable gv ∧ v = fun ω ↦ gv (fun i ↦ noise.eval i.1 ω)) →
          ∀ (r s : Fin n), cov[fun ω ↦ c1 ω r, fun ω ↦ v ω s; P] = 0 ∧
            cov[fun ω ↦ v ω r, fun ω ↦ c1 ω s; P] = 0 := by
        intro v hv ⟨gv, hgv_meas, hv_eq⟩ r s
        have hc1_ind_v : c1 ⟂ᵢ[P] v := by
          rw [hv_eq]
          exact indepFun_comp_fun hind_w hgv_meas
        have hc1r_ind_vs : (fun ω ↦ c1 ω r) ⟂ᵢ[P] (fun ω ↦ v ω s) :=
          hc1_ind_v.comp (continuous_euc_coord r).measurable (continuous_euc_coord s).measurable
        have hvr_ind_c1s : (fun ω ↦ v ω r) ⟂ᵢ[P] (fun ω ↦ c1 ω s) :=
          (hc1_ind_v.symm).comp (continuous_euc_coord r).measurable
            (continuous_euc_coord s).measurable
        exact ⟨hc1r_ind_vs.covariance_eq_zero (memLp_coord hc1_mem r) (memLp_coord hv s),
          hvr_ind_c1s.covariance_eq_zero (memLp_coord hv r) (memLp_coord hc1_mem s)⟩
      have hc1_c0 : cov[fun ω ↦ c1 ω i, fun ω ↦ c0 ω j; P] = 0 ∧
          cov[fun ω ↦ c0 ω i, fun ω ↦ c1 ω j; P] = 0 :=
        hcross_c1 c0 hc0_mem (hmeas_c0 (.add idx) (add_notMem_pastNoiseSet idx)) i j
      have hc1_sc2 : cov[fun ω ↦ c1 ω i, fun ω ↦ ∑ l : Fin M, c2 l ω j; P] = 0 ∧
          cov[fun ω ↦ ∑ l : Fin M, c2 l ω i, fun ω ↦ c1 ω j; P] = 0 := by
        simpa using hcross_c1 (fun ω ↦ ∑ l : Fin M, c2 l ω) hsumc2_mem
          (hsumc2_meas (.add idx) (add_notMem_pastNoiseSet idx) (fun _ h ↦ by cases h)) i j
      have hc1_sc3 : cov[fun ω ↦ c1 ω i, fun ω ↦ ∑ l : Fin M, c3 l ω j; P] = 0 ∧
          cov[fun ω ↦ ∑ l : Fin M, c3 l ω i, fun ω ↦ c1 ω j; P] = 0 := by
        simpa using hcross_c1 (fun ω ↦ ∑ l : Fin M, c3 l ω) hsumc3_mem
          (hsumc3_meas (.add idx) (add_notMem_pastNoiseSet idx) (fun _ h ↦ by cases h)) i j
      -- Vanishing cross terms involving δ_{idx, l} (c2 l)
      have hc2_cross : ∀ (l : Fin M) (v : Ω → EuclideanSpace ℝ (Fin n)), MemLp v 2 P →
          (∃ gv : ((i : allBut (.stateMult idx l)) → NoiseCodomain n i.1) →
            EuclideanSpace ℝ (Fin n),
            Measurable gv ∧ v = fun ω ↦ gv (fun i ↦ noise.eval i.1 ω)) →
          ∀ (r s : Fin n),
            cov[fun ω ↦ c2 l ω r, fun ω ↦ v ω s; P] = 0 ∧
            cov[fun ω ↦ v ω r, fun ω ↦ c2 l ω s; P] = 0 := by
        intro l v hv ⟨gv, hgv_meas, hv_eq⟩ r s
        obtain ⟨gp, hgp_meas, hxk_eq⟩ :=
          hfactor_allBut (.stateMult idx l) (stateMult_notMem_pastNoiseSet idx l)
        let Y : Ω → ℝ := fun ω ↦ (dyn.aMult idx l).toEuclideanLin (xk ω) r
        let Y' : Ω → ℝ := fun ω ↦ (dyn.aMult idx l).toEuclideanLin (xk ω) s
        have hY_mem : MemLp Y 2 P :=
          memLp_coord (hxk_mem.continuousLinearMap_comp
            (dyn.aMult idx l).toEuclideanLin.toContinuousLinearMap) r
        have hY'_mem : MemLp Y' 2 P :=
          memLp_coord (hxk_mem.continuousLinearMap_comp
            (dyn.aMult idx l).toEuclideanLin.toContinuousLinearMap) s
        have hY_eq : ∃ gY : ((i : allBut (.stateMult idx l)) → NoiseCodomain n i.1) → ℝ,
            Measurable gY ∧ Y = fun ω ↦ gY (fun i ↦ noise.eval i.1 ω) :=
          ⟨fun tup ↦ (dyn.aMult idx l).toEuclideanLin (gp tup) r,
            (continuous_euc_coord r).measurable.comp
              ((dyn.aMult idx l).toEuclideanLin.toContinuousLinearMap.measurable.comp hgp_meas),
            by ext ω; simp [Y, hxk_eq]⟩
        have hY'_eq : ∃ gY' : ((i : allBut (.stateMult idx l)) → NoiseCodomain n i.1) → ℝ,
            Measurable gY' ∧ Y' = fun ω ↦ gY' (fun i ↦ noise.eval i.1 ω) :=
          ⟨fun tup ↦ (dyn.aMult idx l).toEuclideanLin (gp tup) s,
            (continuous_euc_coord s).measurable.comp
              ((dyn.aMult idx l).toEuclideanLin.toContinuousLinearMap.measurable.comp hgp_meas),
            by ext ω; simp [Y', hxk_eq]⟩
        obtain ⟨gY, hgY_m, hgY_e⟩ := hY_eq
        obtain ⟨gY', hgY'_m, hgY'_e⟩ := hY'_eq
        have hind_Y : noise.δ idx l ⟂ᵢ[P] Y := by
          rw [hgY_e]; exact indepFun_comp_fun (hind_δ l) hgY_m
        have hind_Y' : noise.δ idx l ⟂ᵢ[P] Y' := by
          rw [hgY'_e]; exact indepFun_comp_fun (hind_δ l) hgY'_m
        have hind_Yvs : noise.δ idx l ⟂ᵢ[P] (fun ω ↦ Y ω * v ω s) := by
          have hm : Measurable (fun tup ↦ gY tup * gv tup s) :=
            hgY_m.mul ((continuous_euc_coord s).measurable.comp hgv_meas)
          have heq : (fun ω ↦ Y ω * v ω s) = fun ω ↦ gY (fun i ↦ noise.eval i.1 ω) *
              gv (fun i ↦ noise.eval i.1 ω) s := by
            ext ω; simp [hgY_e, hv_eq]
          rw [heq]; exact indepFun_comp_fun (hind_δ l) hm
        have hind_Y'vr : noise.δ idx l ⟂ᵢ[P] (fun ω ↦ Y' ω * v ω r) := by
          have hm : Measurable (fun tup ↦ gY' tup * gv tup r) :=
            hgY'_m.mul ((continuous_euc_coord r).measurable.comp hgv_meas)
          have heq : (fun ω ↦ Y' ω * v ω r) = fun ω ↦ gY' (fun i ↦ noise.eval i.1 ω) *
              gv (fun i ↦ noise.eval i.1 ω) r := by
            ext ω; simp [hgY'_e, hv_eq]
          rw [heq]; exact indepFun_comp_fun (hind_δ l) hm
        have h1 : cov[fun ω ↦ c2 l ω r, fun ω ↦ v ω s; P] = 0 := by
          simpa [c2, Y] using cov_mul_left_eq_zero_of_indep (noise.hδ_mem idx l) hY_mem
            (memLp_coord hv s) hind_Y hind_Yvs (noise.hδ_mean idx l)
        have h2 : cov[fun ω ↦ v ω r, fun ω ↦ c2 l ω s; P] = 0 := by
          rw [covariance_comm]
          simpa [c2, Y'] using cov_mul_left_eq_zero_of_indep (noise.hδ_mem idx l) hY'_mem
            (memLp_coord hv r) hind_Y' hind_Y'vr (noise.hδ_mean idx l)
        exact ⟨h1, h2⟩
      -- Vanishing cross terms involving γ_{idx, l} (c3 l)
      have hc3_cross : ∀ (l : Fin M) (v : Ω → EuclideanSpace ℝ (Fin n)), MemLp v 2 P →
          (∃ gv : ((i : allBut (.ctrlMult idx l)) → NoiseCodomain n i.1) →
            EuclideanSpace ℝ (Fin n),
            Measurable gv ∧ v = fun ω ↦ gv (fun i ↦ noise.eval i.1 ω)) →
          ∀ (r s : Fin n),
            cov[fun ω ↦ c3 l ω r, fun ω ↦ v ω s; P] = 0 ∧
            cov[fun ω ↦ v ω r, fun ω ↦ c3 l ω s; P] = 0 := by
        intro l v hv ⟨gv, hgv_meas, hv_eq⟩ r s
        obtain ⟨gu, hgu_meas, huk_eq⟩ :=
          hfactor_u_allBut (.ctrlMult idx l) (ctrlMult_notMem_pastNoiseSet idx l)
        let Y : Ω → ℝ := fun ω ↦ (dyn.bMult idx l).toEuclideanLin (uk ω) r
        let Y' : Ω → ℝ := fun ω ↦ (dyn.bMult idx l).toEuclideanLin (uk ω) s
        have hY_mem : MemLp Y 2 P :=
          memLp_coord (huk_mem.continuousLinearMap_comp
            (dyn.bMult idx l).toEuclideanLin.toContinuousLinearMap) r
        have hY'_mem : MemLp Y' 2 P :=
          memLp_coord (huk_mem.continuousLinearMap_comp
            (dyn.bMult idx l).toEuclideanLin.toContinuousLinearMap) s
        obtain ⟨gY, hgY_m, hgY_e⟩ :
            ∃ gY : ((i : allBut (.ctrlMult idx l)) → NoiseCodomain n i.1) → ℝ,
              Measurable gY ∧ Y = fun ω ↦ gY (fun i ↦ noise.eval i.1 ω) :=
          ⟨fun tup ↦ (dyn.bMult idx l).toEuclideanLin (gu tup) r,
            (continuous_euc_coord r).measurable.comp
              ((dyn.bMult idx l).toEuclideanLin.toContinuousLinearMap.measurable.comp hgu_meas),
            by ext ω; simp [Y, huk_eq]⟩
        obtain ⟨gY', hgY'_m, hgY'_e⟩ :
            ∃ gY' : ((i : allBut (.ctrlMult idx l)) → NoiseCodomain n i.1) → ℝ,
              Measurable gY' ∧ Y' = fun ω ↦ gY' (fun i ↦ noise.eval i.1 ω) :=
          ⟨fun tup ↦ (dyn.bMult idx l).toEuclideanLin (gu tup) s,
            (continuous_euc_coord s).measurable.comp
              ((dyn.bMult idx l).toEuclideanLin.toContinuousLinearMap.measurable.comp hgu_meas),
            by ext ω; simp [Y', huk_eq]⟩
        have hind_Y : noise.γ idx l ⟂ᵢ[P] Y := by
          rw [hgY_e]; exact indepFun_comp_fun (hind_γ l) hgY_m
        have hind_Y' : noise.γ idx l ⟂ᵢ[P] Y' := by
          rw [hgY'_e]; exact indepFun_comp_fun (hind_γ l) hgY'_m
        have hind_Yvs : noise.γ idx l ⟂ᵢ[P] (fun ω ↦ Y ω * v ω s) := by
          have hm : Measurable (fun tup ↦ gY tup * gv tup s) :=
            hgY_m.mul ((continuous_euc_coord s).measurable.comp hgv_meas)
          have heq : (fun ω ↦ Y ω * v ω s) = fun ω ↦ gY (fun i ↦ noise.eval i.1 ω) *
              gv (fun i ↦ noise.eval i.1 ω) s := by
            ext ω; simp [hgY_e, hv_eq]
          rw [heq]; exact indepFun_comp_fun (hind_γ l) hm
        have hind_Y'vr : noise.γ idx l ⟂ᵢ[P] (fun ω ↦ Y' ω * v ω r) := by
          have hm : Measurable (fun tup ↦ gY' tup * gv tup r) :=
            hgY'_m.mul ((continuous_euc_coord r).measurable.comp hgv_meas)
          have heq : (fun ω ↦ Y' ω * v ω r) = fun ω ↦ gY' (fun i ↦ noise.eval i.1 ω) *
              gv (fun i ↦ noise.eval i.1 ω) r := by
            ext ω; simp [hgY'_e, hv_eq]
          rw [heq]; exact indepFun_comp_fun (hind_γ l) hm
        have h1 : cov[fun ω ↦ c3 l ω r, fun ω ↦ v ω s; P] = 0 := by
          simpa [c3, Y] using cov_mul_left_eq_zero_of_indep (noise.hγ_mem idx l) hY_mem
            (memLp_coord hv s) hind_Y hind_Yvs (noise.hγ_mean idx l)
        have h2 : cov[fun ω ↦ v ω r, fun ω ↦ c3 l ω s; P] = 0 := by
          rw [covariance_comm]
          simpa [c3, Y'] using cov_mul_left_eq_zero_of_indep (noise.hγ_mem idx l) hY'_mem
            (memLp_coord hv r) hind_Y' hind_Y'vr (noise.hγ_mean idx l)
        exact ⟨h1, h2⟩
      have hc0_sc2 : cov[fun ω ↦ c0 ω i, fun ω ↦ ∑ l : Fin M, c2 l ω j; P] = 0 ∧
          cov[fun ω ↦ ∑ l : Fin M, c2 l ω i, fun ω ↦ c0 ω j; P] = 0 := by
        rw [covariance_fun_sum_right (fun l ↦ memLp_coord (hc2_mem l) j) hc0i,
          covariance_fun_sum_left (fun l ↦ memLp_coord (hc2_mem l) i) hc0j]
        refine ⟨Finset.sum_eq_zero fun l _ ↦ ?_, Finset.sum_eq_zero fun l _ ↦ ?_⟩
        · exact (hc2_cross l c0 hc0_mem
            (hmeas_c0 (.stateMult idx l) (stateMult_notMem_pastNoiseSet idx l)) i j).2
        · exact (hc2_cross l c0 hc0_mem
            (hmeas_c0 (.stateMult idx l) (stateMult_notMem_pastNoiseSet idx l)) i j).1
      have hc0_sc3 : cov[fun ω ↦ c0 ω i, fun ω ↦ ∑ l : Fin M, c3 l ω j; P] = 0 ∧
          cov[fun ω ↦ ∑ l : Fin M, c3 l ω i, fun ω ↦ c0 ω j; P] = 0 := by
        rw [covariance_fun_sum_right (fun l ↦ memLp_coord (hc3_mem l) j) hc0i,
          covariance_fun_sum_left (fun l ↦ memLp_coord (hc3_mem l) i) hc0j]
        refine ⟨Finset.sum_eq_zero fun l _ ↦ ?_, Finset.sum_eq_zero fun l _ ↦ ?_⟩
        · exact (hc3_cross l c0 hc0_mem
            (hmeas_c0 (.ctrlMult idx l) (ctrlMult_notMem_pastNoiseSet idx l)) i j).2
        · exact (hc3_cross l c0 hc0_mem
            (hmeas_c0 (.ctrlMult idx l) (ctrlMult_notMem_pastNoiseSet idx l)) i j).1
      have hsc2_sc3 : cov[fun ω ↦ ∑ l : Fin M, c2 l ω i, fun ω ↦ ∑ l : Fin M, c3 l ω j; P] = 0 ∧
          cov[fun ω ↦ ∑ l : Fin M, c3 l ω i, fun ω ↦ ∑ l : Fin M, c2 l ω j; P] = 0 := by
        have hsum3j : (fun ω ↦ ∑ l : Fin M, c3 l ω j) = fun ω ↦ (∑ l' : Fin M, c3 l' ω) j := by
          ext ω; simp
        have hsum2j : (fun ω ↦ ∑ l : Fin M, c2 l ω j) = fun ω ↦ (∑ l' : Fin M, c2 l' ω) j := by
          ext ω; simp
        rw [covariance_fun_sum_left (fun l ↦ memLp_coord (hc2_mem l) i) hsc3j,
          covariance_fun_sum_left (fun l ↦ memLp_coord (hc3_mem l) i) hsc2j]
        refine ⟨Finset.sum_eq_zero fun l _ ↦ ?_, Finset.sum_eq_zero fun l _ ↦ ?_⟩
        · rw [hsum3j]
          exact (hc2_cross l (fun ω ↦ ∑ l' : Fin M, c3 l' ω) hsumc3_mem
            (hsumc3_meas (.stateMult idx l) (stateMult_notMem_pastNoiseSet idx l)
              (fun _ h ↦ by cases h)) i j).1
        · rw [hsum2j]
          exact (hc3_cross l (fun ω ↦ ∑ l' : Fin M, c2 l' ω) hsumc2_mem
            (hsumc2_meas (.ctrlMult idx l) (ctrlMult_notMem_pastNoiseSet idx l)
              (fun _ h ↦ by cases h)) i j).1
      -- Diagonal covariance blocks
      have hc0_diag : cov[fun ω ↦ c0 ω i, fun ω ↦ c0 ω j; P] =
          ((dyn.A idx + dyn.B idx * pol.K idx) * covk *
            (dyn.A idx + dyn.B idx * pol.K idx)ᵀ) i j := by
        have hc0_cov : TauCeti.covMatrix (P.map c0) =
            (dyn.A idx + dyn.B idx * pol.K idx) * covk *
              (dyn.A idx + dyn.B idx * pol.K idx)ᵀ := by
          have hsub_mem : MemLp (fun ω ↦ xk ω - μk) 2 P := hxk_mem.sub (memLp_const μk)
          have hsub_cov : TauCeti.covMatrix (P.map (fun ω ↦ xk ω - μk)) = covk := by
            rw [covMatrix_map_sub_const hxk_mem μk, hxk_cov]
          have hmap := covMatrix_map_toEuclideanLin (dyn.A idx + dyn.B idx * pol.K idx) hsub_mem
          change TauCeti.covMatrix (P.map c0) = _ at hmap
          rw [hmap, hsub_cov]
        rw [← hc0_cov, TauCeti.covMatrix_apply,
          covariance_map_fun (continuous_euc_coord i).aestronglyMeasurable
            (continuous_euc_coord j).aestronglyMeasurable
            hc0_mem.aestronglyMeasurable.aemeasurable]
      have hc1_diag : cov[fun ω ↦ c1 ω i, fun ω ↦ c1 ω j; P] = dyn.W idx i j := by
        rw [← noise.hw_cov idx, TauCeti.covMatrix_apply,
          covariance_map_fun (continuous_euc_coord i).aestronglyMeasurable
            (continuous_euc_coord j).aestronglyMeasurable
            hc1_mem.aestronglyMeasurable.aemeasurable]
      have hsc2_diag : cov[fun ω ↦ ∑ l : Fin M, c2 l ω i, fun ω ↦ ∑ l : Fin M, c2 l ω j; P] =
          (∑ l : Fin M, dyn.aMult idx l * (covk + vecOuter μk) * (dyn.aMult idx l)ᵀ) i j := by
        have h := cov_sum_smul_toEuclideanLin_eq (P := P) (ξ := noise.δ idx)
          (C := dyn.aMult idx) (z := xk)
          (β := fun l ↦ (s : allBut (.stateMult idx l)) → NoiseCodomain n s.1)
          (tup := fun l ω s ↦ noise.eval s.1 ω)
          (noise.hδ_mem idx) (noise.hδ_mean idx) (noise.hδ_var idx) hxk_mem
          (fun l ↦ hind_δ l)
          (fun l ↦ hfactor_allBut (.stateMult idx l) (stateMult_notMem_pastNoiseSet idx l))
          (fun l l' hne ↦
            let s : allBut (.stateMult idx l') :=
              ⟨.stateMult idx l, Finset.mem_erase.mpr
                ⟨fun heq ↦ hne (NoiseSource.stateMult.inj heq).2, Finset.mem_univ _⟩⟩
            ⟨fun t ↦ t s, measurable_pi_apply s, rfl⟩)
          i j
        rw [hxk_cov, hxk_mean] at h
        exact h
      have hsc3_diag : cov[fun ω ↦ ∑ l : Fin M, c3 l ω i, fun ω ↦ ∑ l : Fin M, c3 l ω j; P] =
          (∑ l : Fin M, dyn.bMult idx l *
            (pol.K idx * covk * (pol.K idx)ᵀ + vecOuter (pol.uBar idx)) *
            (dyn.bMult idx l)ᵀ) i j := by
        have huk_cov : TauCeti.covMatrix (P.map uk) = pol.K idx * covk * (pol.K idx)ᵀ := by
          have hsub_mem : MemLp (fun ω ↦ xk ω - μk) 2 P := hxk_mem.sub (memLp_const μk)
          have hK_mem : MemLp (fun ω ↦ (pol.K idx).toEuclideanLin (xk ω - μk)) 2 P :=
            hsub_mem.continuousLinearMap_comp
              (pol.K idx).toEuclideanLin.toContinuousLinearMap
          rw [show uk = fun ω ↦ pol.uBar idx + (pol.K idx).toEuclideanLin (xk ω - μk) from rfl,
            covMatrix_map_add_const (pol.uBar idx) hK_mem,
            covMatrix_map_toEuclideanLin (pol.K idx) hsub_mem,
            covMatrix_map_sub_const hxk_mem μk, hxk_cov]
        have h := cov_sum_smul_toEuclideanLin_eq (P := P) (ξ := noise.γ idx)
          (C := dyn.bMult idx) (z := uk)
          (β := fun l ↦ (s : allBut (.ctrlMult idx l)) → NoiseCodomain n s.1)
          (tup := fun l ω s ↦ noise.eval s.1 ω)
          (noise.hγ_mem idx) (noise.hγ_mean idx) (noise.hγ_var idx) huk_mem
          (fun l ↦ hind_γ l)
          (fun l ↦ hfactor_u_allBut (.ctrlMult idx l) (ctrlMult_notMem_pastNoiseSet idx l))
          (fun l l' hne ↦
            let s : allBut (.ctrlMult idx l') :=
              ⟨.ctrlMult idx l, Finset.mem_erase.mpr
                ⟨fun heq ↦ hne (NoiseSource.ctrlMult.inj heq).2, Finset.mem_univ _⟩⟩
            ⟨fun t ↦ t s, measurable_pi_apply s, rfl⟩)
          i j
        rw [huk_cov, hint_uk] at h
        exact h
      have hid : (⟨k + 1, hk⟩ : Fin (N + 1)) = idx.succ := rfl
      have hμk_def : meanTraj dyn bdry.μ₀ pol.uBar idx.castSucc = μk := rfl
      have hcovk_def : covTraj dyn bdry pol idx.castSucc = covk := rfl
      rw [hc1_c0.1, hc1_c0.2, hc1_sc2.1, hc1_sc2.2, hc1_sc3.1, hc1_sc3.2,
        hc0_sc2.1, hc0_sc2.2, hc0_sc3.1, hc0_sc3.2, hsc2_sc3.1, hsc2_sc3.2,
        hc0_diag, hc1_diag, hsc2_diag, hsc3_diag,
        hid, covTraj_succ, hμk_def, hcovk_def, covStep_def]
      simp only [Matrix.add_apply]
      ring

/-- **Eq. (6)**: under independent noise `StochasticNoiseModel`, the expectation of
`stochStateTraj` equals `meanTraj`. -/
theorem mean_stochStateTraj_eq_meanTraj [IsProbabilityMeasure P]
    (dyn : LinearStochasticDynamics n m M N) (bdry : CovarianceBoundary n)
    (noise : StochasticNoiseModel n m M N dyn bdry P) (pol : AffineFeedbackPolicy n m N)
    (t : Fin (N + 1)) :
    (∫ ω, stochStateTraj dyn bdry.μ₀ pol noise.x₀ noise.δ noise.γ noise.w t ω ∂P) =
      meanTraj dyn bdry.μ₀ pol.uBar t :=
  (stochStateTraj_moments dyn bdry noise pol t).2.1

/-- **Eq. (7)**: under independent noise `StochasticNoiseModel`, the covariance matrix of
`stochStateTraj` equals `covTraj`. -/
theorem covMatrix_stochStateTraj_eq_covTraj [IsProbabilityMeasure P]
    (dyn : LinearStochasticDynamics n m M N) (bdry : CovarianceBoundary n)
    (noise : StochasticNoiseModel n m M N dyn bdry P) (pol : AffineFeedbackPolicy n m N)
    (t : Fin (N + 1)) :
    TauCeti.covMatrix
      (P.map (stochStateTraj dyn bdry.μ₀ pol noise.x₀ noise.δ noise.γ noise.w t)) =
      covTraj dyn bdry pol t :=
  (stochStateTraj_moments dyn bdry noise pol t).2.2

/-- Square-integrability, mean, and covariance matrix of the closed-loop affine control input
`stochInputTraj` derived from `StochasticNoiseModel`. -/
theorem stochInputTraj_moments [IsProbabilityMeasure P]
    (dyn : LinearStochasticDynamics n m M N) (bdry : CovarianceBoundary n)
    (noise : StochasticNoiseModel n m M N dyn bdry P) (pol : AffineFeedbackPolicy n m N)
    (k : Fin N) :
    MemLp (stochInputTraj dyn bdry.μ₀ pol noise.x₀ noise.δ noise.γ noise.w k) 2 P ∧
      (∫ ω, stochInputTraj dyn bdry.μ₀ pol noise.x₀ noise.δ noise.γ noise.w k ω ∂P) =
        pol.uBar k ∧
      TauCeti.covMatrix
        (P.map (stochInputTraj dyn bdry.μ₀ pol noise.x₀ noise.δ noise.γ noise.w k)) =
        pol.K k * covTraj dyn bdry pol k.castSucc * (pol.K k)ᵀ := by
  obtain ⟨hxk_mem, hxk_mean, hxk_cov⟩ := stochStateTraj_moments dyn bdry noise pol k.castSucc
  have huk_eq : stochInputTraj dyn bdry.μ₀ pol noise.x₀ noise.δ noise.γ noise.w k =
      fun ω ↦ pol.uBar k + (pol.K k).toEuclideanLin
        (stochStateTraj dyn bdry.μ₀ pol noise.x₀ noise.δ noise.γ noise.w k.castSucc ω -
          meanTraj dyn bdry.μ₀ pol.uBar k.castSucc) := rfl
  have huk_mem : MemLp (stochInputTraj dyn bdry.μ₀ pol noise.x₀ noise.δ noise.γ noise.w k) 2 P :=
    (memLp_const _).add
      ((hxk_mem.sub (memLp_const _)).continuousLinearMap_comp
        (pol.K k).toEuclideanLin.toContinuousLinearMap)
  refine ⟨huk_mem, ?_, ?_⟩
  · have hdiff_mem : MemLp (fun ω ↦
        stochStateTraj dyn bdry.μ₀ pol noise.x₀ noise.δ noise.γ noise.w k.castSucc ω -
          meanTraj dyn bdry.μ₀ pol.uBar k.castSucc) 2 P :=
      hxk_mem.sub (memLp_const _)
    have hsub : (∫ ω, stochStateTraj dyn bdry.μ₀ pol noise.x₀ noise.δ noise.γ noise.w k.castSucc ω -
        meanTraj dyn bdry.μ₀ pol.uBar k.castSucc ∂P) = 0 := by
      rw [integral_sub (hxk_mem.integrable one_le_two) (integrable_const _), hxk_mean,
        integral_const, probReal_univ, one_smul, sub_self]
    have hlin : (∫ ω, (pol.K k).toEuclideanLin
        (stochStateTraj dyn bdry.μ₀ pol noise.x₀ noise.δ noise.γ noise.w k.castSucc ω -
          meanTraj dyn bdry.μ₀ pol.uBar k.castSucc) ∂P) = 0 := by
      have hc := ContinuousLinearMap.integral_comp_comm
        (pol.K k).toEuclideanLin.toContinuousLinearMap (hdiff_mem.integrable one_le_two)
      change (∫ ω, (pol.K k).toEuclideanLin.toContinuousLinearMap _ ∂P) = 0
      rw [hc, hsub, map_zero]
    have hlin_mem : MemLp (fun ω ↦ (pol.K k).toEuclideanLin
        (stochStateTraj dyn bdry.μ₀ pol noise.x₀ noise.δ noise.γ noise.w k.castSucc ω -
          meanTraj dyn bdry.μ₀ pol.uBar k.castSucc)) 2 P :=
      hdiff_mem.continuousLinearMap_comp (pol.K k).toEuclideanLin.toContinuousLinearMap
    rw [huk_eq, integral_add (integrable_const _) (hlin_mem.integrable one_le_two),
      hlin, add_zero, integral_const, probReal_univ, one_smul]
  · have hdiff_mem : MemLp (fun ω ↦
        stochStateTraj dyn bdry.μ₀ pol noise.x₀ noise.δ noise.γ noise.w k.castSucc ω -
          meanTraj dyn bdry.μ₀ pol.uBar k.castSucc) 2 P :=
      hxk_mem.sub (memLp_const _)
    have hlin_mem : MemLp (fun ω ↦ (pol.K k).toEuclideanLin
        (stochStateTraj dyn bdry.μ₀ pol noise.x₀ noise.δ noise.γ noise.w k.castSucc ω -
          meanTraj dyn bdry.μ₀ pol.uBar k.castSucc)) 2 P :=
      hdiff_mem.continuousLinearMap_comp (pol.K k).toEuclideanLin.toContinuousLinearMap
    rw [huk_eq, covMatrix_map_add_const (pol.uBar k) hlin_mem,
      covMatrix_map_toEuclideanLin (pol.K k) hdiff_mem,
      covMatrix_map_sub_const hxk_mem _, hxk_cov]

/-- **Eqs. (8)–(9)**: under independent noise `StochasticNoiseModel`, the expected quadratic
running cost of an affine policy equals `affineExpectedCost` without assuming the moment
formulas as hypotheses. -/
theorem integral_quadraticRunningCost_stochStateTraj_eq_affineExpectedCost [IsProbabilityMeasure P]
    (dyn : LinearStochasticDynamics n m M N) (weights : QuadraticCostWeights n m N)
    (bdry : CovarianceBoundary n) (noise : StochasticNoiseModel n m M N dyn bdry P)
    (pol : AffineFeedbackPolicy n m N) :
    (∫ ω, quadraticRunningCost weights
      (fun k ↦ stochInputTraj dyn bdry.μ₀ pol noise.x₀ noise.δ noise.γ noise.w k ω)
      (fun t ↦ stochStateTraj dyn bdry.μ₀ pol noise.x₀ noise.δ noise.γ noise.w t ω) ∂P) =
      affineExpectedCost dyn weights bdry pol :=
  integral_quadraticRunningCost_eq_affineExpectedCost dyn weights bdry pol
    (fun k ω ↦ stochInputTraj dyn bdry.μ₀ pol noise.x₀ noise.δ noise.γ noise.w k ω)
    (fun t ω ↦ stochStateTraj dyn bdry.μ₀ pol noise.x₀ noise.δ noise.γ noise.w t ω)
    (fun k ↦ (stochInputTraj_moments dyn bdry noise pol k).1)
    (fun k ↦ (stochStateTraj_moments dyn bdry noise pol k.castSucc).1)
    (fun k ↦ (stochInputTraj_moments dyn bdry noise pol k).2.1)
    (fun k ↦ (stochInputTraj_moments dyn bdry noise pol k).2.2)
    (fun k ↦ (stochStateTraj_moments dyn bdry noise pol k.castSucc).2.1)
    (fun k ↦ (stochStateTraj_moments dyn bdry noise pol k.castSucc).2.2)

/-- Every `AffineFeedbackPolicy` induces an admissible `FeedbackPolicy` under any
`StochasticNoiseModel`. -/
theorem isAdmissiblePolicy_toFeedbackPolicy [IsProbabilityMeasure P]
    (dyn : LinearStochasticDynamics n m M N) (bdry : CovarianceBoundary n)
    (noise : StochasticNoiseModel n m M N dyn bdry P) (pol : AffineFeedbackPolicy n m N) :
    IsAdmissiblePolicy dyn bdry noise (pol.toFeedbackPolicy dyn bdry.μ₀) := by
  refine ⟨fun t ↦ ?_, fun k ↦ ?_⟩
  · rw [closedLoopStateTraj_toFeedbackPolicy_eq_stochStateTraj]
    exact (stochStateTraj_moments dyn bdry noise pol t).1
  · rw [closedLoopInputTraj_toFeedbackPolicy_eq_stochInputTraj]
    exact (stochInputTraj_moments dyn bdry noise pol k).1

/-- Closed-loop expected cost of `pol.toFeedbackPolicy` equals `affineExpectedCost`. -/
theorem closedLoopExpectedCost_toFeedbackPolicy_eq [IsProbabilityMeasure P]
    (dyn : LinearStochasticDynamics n m M N) (weights : QuadraticCostWeights n m N)
    (bdry : CovarianceBoundary n) (noise : StochasticNoiseModel n m M N dyn bdry P)
    (pol : AffineFeedbackPolicy n m N) :
    closedLoopExpectedCost dyn weights bdry noise (pol.toFeedbackPolicy dyn bdry.μ₀) =
      affineExpectedCost dyn weights bdry pol := by
  unfold closedLoopExpectedCost
  simp_rw [closedLoopInputTraj_toFeedbackPolicy_eq_stochInputTraj,
    closedLoopStateTraj_toFeedbackPolicy_eq_stochStateTraj]
  exact integral_quadraticRunningCost_stochStateTraj_eq_affineExpectedCost
    dyn weights bdry noise pol

/-- Equivalence between Problem 1 feasibility (`IsExactCSFeasible`) of `pol.toFeedbackPolicy` and
deterministic moment feasibility (`IsAffineExactFeasible`). -/
theorem isExactCSFeasible_toFeedbackPolicy_iff [IsProbabilityMeasure P]
    (dyn : LinearStochasticDynamics n m M N) (bdry : CovarianceBoundary n)
    (noise : StochasticNoiseModel n m M N dyn bdry P) (pol : AffineFeedbackPolicy n m N) :
    IsExactCSFeasible dyn bdry noise (pol.toFeedbackPolicy dyn bdry.μ₀) ↔
      IsAffineExactFeasible dyn bdry pol := by
  unfold IsExactCSFeasible IsAffineExactFeasible
  simp_rw [closedLoopStateTraj_toFeedbackPolicy_eq_stochStateTraj]
  rw [mean_stochStateTraj_eq_meanTraj dyn bdry noise pol,
    covMatrix_stochStateTraj_eq_covTraj dyn bdry noise pol]
  exact and_iff_right (isAdmissiblePolicy_toFeedbackPolicy dyn bdry noise pol)

/-- Equivalence between Problem 2 feasibility (`IsRelaxedCSFeasible`) of `pol.toFeedbackPolicy`
and deterministic moment feasibility (`IsAffineRelaxedFeasible`). -/
theorem isRelaxedCSFeasible_toFeedbackPolicy_iff [IsProbabilityMeasure P]
    (dyn : LinearStochasticDynamics n m M N) (bdry : CovarianceBoundary n)
    (noise : StochasticNoiseModel n m M N dyn bdry P) (pol : AffineFeedbackPolicy n m N) :
    IsRelaxedCSFeasible dyn bdry noise (pol.toFeedbackPolicy dyn bdry.μ₀) ↔
      IsAffineRelaxedFeasible dyn bdry pol := by
  unfold IsRelaxedCSFeasible IsAffineRelaxedFeasible
  simp_rw [closedLoopStateTraj_toFeedbackPolicy_eq_stochStateTraj]
  rw [mean_stochStateTraj_eq_meanTraj dyn bdry noise pol,
    covMatrix_stochStateTraj_eq_covTraj dyn bdry noise pol]
  exact and_iff_right (isAdmissiblePolicy_toFeedbackPolicy dyn bdry noise pol)

end MomentDerivation

section NonVacuity

private def radBoolMeasure : Measure Bool :=
  (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false

private lemma isProbabilityMeasure_radBoolMeasure : IsProbabilityMeasure radBoolMeasure :=
  ⟨by simp [radBoolMeasure, ENNReal.inv_two_add_inv_two]⟩

private def radSign : Bool → ℝ := fun b ↦ if b then 1 else -1

private def radVec1 : Bool → EuclideanSpace ℝ (Fin 1) :=
  fun b ↦ WithLp.toLp 2 fun _ ↦ radSign b

private def radEvalF : (s : NoiseSource 1 1) → Bool → NoiseCodomain 1 s
  | .init => radVec1
  | .add _ => radVec1
  | .stateMult _ _ => radSign
  | .ctrlMult _ _ => radSign

private lemma radBoolMeasure_integral (g : Bool → ℝ) :
    (∫ b, g b ∂radBoolMeasure) = (g true + g false) / 2 := by
  have : IsProbabilityMeasure radBoolMeasure := isProbabilityMeasure_radBoolMeasure
  rw [integral_fintype (f := g) .of_finite, Fintype.sum_bool]
  simp only [radBoolMeasure, measureReal_def, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (MeasurableSet.singleton _)]
  norm_num [Set.indicator_apply]
  ring

private lemma radSign_integral : (∫ b, radSign b ∂radBoolMeasure) = 0 := by
  rw [radBoolMeasure_integral]; simp [radSign]

private lemma radSign_sq_integral : (∫ b, radSign b ^ 2 ∂radBoolMeasure) = 1 := by
  rw [radBoolMeasure_integral]; simp [radSign]

private lemma radVec1_integral : (∫ b, radVec1 b ∂radBoolMeasure) = 0 := by
  have : IsProbabilityMeasure radBoolMeasure := isProbabilityMeasure_radBoolMeasure
  ext i
  have hcoord : (∫ b, radVec1 b i ∂radBoolMeasure) = (∫ b, radVec1 b ∂radBoolMeasure) i := by
    have hproj : (fun b ↦ radVec1 b i) =
        (fun b ↦ (EuclideanSpace.proj i : _ →L[ℝ] ℝ) (radVec1 b)) := rfl
    rw [hproj, ContinuousLinearMap.integral_comp_comm _ (.of_finite)]
    rfl
  rw [← hcoord]
  simpa [radVec1] using radSign_integral

private lemma radVec1_covMatrix : TauCeti.covMatrix (radBoolMeasure.map radVec1) = 1 := by
  have : IsProbabilityMeasure radBoolMeasure := isProbabilityMeasure_radBoolMeasure
  ext i j
  fin_cases i; fin_cases j
  simp only [TauCeti.covMatrix_apply, Matrix.one_apply_eq]
  change cov[fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0,
    fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0; radBoolMeasure.map radVec1] = 1
  rw [covariance_map_fun (continuous_euc_coord 0).aestronglyMeasurable
      (continuous_euc_coord 0).aestronglyMeasurable
      (measurable_from_top (f := radVec1)).aemeasurable,
    covariance_eq_sub (MemLp.of_discrete) (MemLp.of_discrete)]
  simp [radVec1, radSign_integral, ← sq, radSign_sq_integral]

private lemma radSign_norm_le (b : Bool) : ‖radSign b‖ ≤ 1 := by
  cases b <;> simp [radSign]

private lemma radVec1_norm_le (b : Bool) : ‖radVec1 b‖ ≤ 1 := by
  rw [EuclideanSpace.norm_eq]
  cases b <;> simp [radVec1, radSign]

private abbrev RadPiOmega := NoiseSource 1 1 → Bool

private def radPiMeasure : Measure RadPiOmega :=
  Measure.pi (fun _ ↦ radBoolMeasure)

private lemma isProbabilityMeasure_radPiMeasure : IsProbabilityMeasure radPiMeasure := by
  have : IsProbabilityMeasure radBoolMeasure := isProbabilityMeasure_radBoolMeasure
  dsimp [radPiMeasure]
  infer_instance

private lemma memLp_radVec1_pi (s : NoiseSource 1 1) :
    MemLp (fun ω : RadPiOmega ↦ radVec1 (ω s)) 2 radPiMeasure := by
  have : IsProbabilityMeasure radPiMeasure := isProbabilityMeasure_radPiMeasure
  have hm : Measurable (fun ω : RadPiOmega ↦ radVec1 (ω s)) :=
    (measurable_from_top (f := radVec1)).comp (measurable_pi_apply s)
  exact (memLp_top_of_bound hm.aestronglyMeasurable 1
    (.of_forall fun ω ↦ radVec1_norm_le (ω s))).mono_exponent le_top

private lemma memLp_radSign_pi (s : NoiseSource 1 1) :
    MemLp (fun ω : RadPiOmega ↦ radSign (ω s)) 2 radPiMeasure := by
  have : IsProbabilityMeasure radPiMeasure := isProbabilityMeasure_radPiMeasure
  have hm : Measurable (fun ω : RadPiOmega ↦ radSign (ω s)) :=
    (measurable_from_top (f := radSign)).comp (measurable_pi_apply s)
  exact (memLp_top_of_bound hm.aestronglyMeasurable 1
    (.of_forall fun ω ↦ radSign_norm_le (ω s))).mono_exponent le_top

/-- Unconditional non-vacuity witness for `StochasticNoiseModel` using independent Rademacher
random variables on `NoiseSource 1 1 → Bool`. -/
theorem stochasticNoiseModel_nonvacuous :
    ∃ (dyn : LinearStochasticDynamics 1 1 1 1) (bdry : CovarianceBoundary 1)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
      IsProbabilityMeasure P ∧ Nonempty (StochasticNoiseModel 1 1 1 1 dyn bdry P) := by
  have : IsProbabilityMeasure radBoolMeasure := isProbabilityMeasure_radBoolMeasure
  have hP_prob : IsProbabilityMeasure radPiMeasure := isProbabilityMeasure_radPiMeasure
  let dyn : LinearStochasticDynamics 1 1 1 1 :=
    { A := fun _ ↦ 1
      B := fun _ ↦ 1
      d := fun _ ↦ 0
      W := fun _ ↦ 1
      aMult := fun _ _ ↦ 1
      bMult := fun _ _ ↦ 1
      hW := fun _ ↦ Matrix.PosDef.one.posSemidef }
  let bdry : CovarianceBoundary 1 :=
    { μ₀ := 0, μd := 0, cov₀ := 1, covd := 1
      hCov₀ := Matrix.PosDef.one, hCovd := Matrix.PosDef.one }
  have hmp : ∀ s : NoiseSource 1 1,
      MeasurePreserving (fun ω : RadPiOmega ↦ ω s) radPiMeasure radBoolMeasure :=
    fun s ↦ measurePreserving_eval (fun _ ↦ radBoolMeasure) s
  have hint_eval : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [MeasurableSpace E] [SecondCountableTopology E] [OpensMeasurableSpace E]
      (s : NoiseSource 1 1) (f : Bool → E),
      (∫ ω : RadPiOmega, f (ω s) ∂radPiMeasure) = ∫ b, f b ∂radBoolMeasure := by
    intro E _ _ _ _ _ _ s f
    have himg : (∫ b, f b ∂radBoolMeasure) = ∫ ω : RadPiOmega, f (ω s) ∂radPiMeasure := by
      rw [← (hmp s).map_eq,
        integral_map (measurable_pi_apply s).aemeasurable
          (measurable_from_top (f := f)).aestronglyMeasurable]
    exact himg.symm
  have hmap_eval : ∀ s : NoiseSource 1 1,
      radPiMeasure.map (fun ω : RadPiOmega ↦ radVec1 (ω s)) = radBoolMeasure.map radVec1 :=
    fun s ↦ by
      change Measure.map (radVec1 ∘ fun ω : RadPiOmega ↦ ω s) radPiMeasure =
        radBoolMeasure.map radVec1
      rw [← Measure.map_map (measurable_from_top (f := radVec1)) (measurable_pi_apply s),
        (hmp s).map_eq]
  have hvar_eval : ∀ s : NoiseSource 1 1,
      Var[fun ω : RadPiOmega ↦ radSign (ω s); radPiMeasure] = 1 := fun s ↦ by
    have hm : AEMeasurable (fun ω : RadPiOmega ↦ radSign (ω s)) radPiMeasure :=
      ((measurable_from_top (f := radSign)).comp (measurable_pi_apply s)).aemeasurable
    have h0 : (∫ ω : RadPiOmega, radSign (ω s) ∂radPiMeasure) = 0 := by
      rw [hint_eval s radSign, radSign_integral]
    rw [variance_of_integral_eq_zero hm h0]
    have hsq : (fun ω : RadPiOmega ↦ radSign (ω s) ^ 2) =
        fun ω ↦ (fun b ↦ radSign b ^ 2) (ω s) := rfl
    rw [hsq, hint_eval s (fun b ↦ radSign b ^ 2), radSign_sq_integral]
  let noise : StochasticNoiseModel 1 1 1 1 dyn bdry radPiMeasure :=
    { x₀ := fun ω ↦ radVec1 (ω .init)
      δ := fun k l ω ↦ radSign (ω (.stateMult k l))
      γ := fun k l ω ↦ radSign (ω (.ctrlMult k l))
      w := fun k ω ↦ radVec1 (ω (.add k))
      hx₀_meas := (measurable_from_top (f := radVec1)).comp
        (measurable_pi_apply (NoiseSource.init : NoiseSource 1 1))
      hδ_meas := fun k l ↦ (measurable_from_top (f := radSign)).comp
        (measurable_pi_apply (NoiseSource.stateMult k l))
      hγ_meas := fun k l ↦ (measurable_from_top (f := radSign)).comp
        (measurable_pi_apply (NoiseSource.ctrlMult k l))
      hw_meas := fun k ↦ (measurable_from_top (f := radVec1)).comp
        (measurable_pi_apply (NoiseSource.add k))
      hx₀_mem := memLp_radVec1_pi .init
      hδ_mem := fun k l ↦ memLp_radSign_pi (.stateMult k l)
      hγ_mem := fun k l ↦ memLp_radSign_pi (.ctrlMult k l)
      hw_mem := fun k ↦ memLp_radVec1_pi (.add k)
      hindep := by
        have hind : iIndepFun (fun s (ω : RadPiOmega) ↦ radEvalF s (ω s)) radPiMeasure :=
          iIndepFun_pi (μ := fun _ : NoiseSource 1 1 ↦ radBoolMeasure) (X := radEvalF)
            (fun s ↦ (measurable_from_top (f := radEvalF s)).aemeasurable)
        refine (iIndepFun_congr (fun s ↦ Filter.EventuallyEq.of_eq ?_)).mp hind
        cases s <;> rfl
      hx₀_mean := by rw [hint_eval .init radVec1, radVec1_integral]
      hx₀_cov := by rw [hmap_eval .init, radVec1_covMatrix]
      hδ_mean := fun k l ↦ by rw [hint_eval (.stateMult k l) radSign, radSign_integral]
      hδ_var := fun k l ↦ hvar_eval (.stateMult k l)
      hγ_mean := fun k l ↦ by rw [hint_eval (.ctrlMult k l) radSign, radSign_integral]
      hγ_var := fun k l ↦ hvar_eval (.ctrlMult k l)
      hw_mean := fun k ↦ by rw [hint_eval (.add k) radVec1, radVec1_integral]
      hw_cov := fun k ↦ by rw [hmap_eval (.add k), radVec1_covMatrix] }
  exact ⟨dyn, bdry, RadPiOmega, inferInstance, radPiMeasure, hP_prob, ⟨noise⟩⟩

end NonVacuity

end Papers.arxiv_2210_01743
