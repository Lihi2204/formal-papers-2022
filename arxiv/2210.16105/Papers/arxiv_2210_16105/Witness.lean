module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Dun, Mirian Hipolito, Chris Jermaine,
   Dimitrios Dimitriadis, Anastasios Kyrillidis, "Efficient and Light-Weight Federated Learning
   via Asynchronous Distributed Dropout", arXiv:2210.16105 (v1),
   https://arxiv.org/abs/2210.16105. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16105.JointConvergence

import PaperLib.Analysis.Matrix.RayleighBound
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Intended-Domain Non-Vacuity Witnesses (`AsyncDrop`)

This module constructs concrete non-degenerate intended-domain witnesses satisfying every standing
assumption of arXiv:2210.16105 (v1) and instantiating both the conditional finite-width theorem
(`asyncDrop_convergence_of_goodInitCond`, `prob_trajBallEvent_eq_one_of_horizon`) and the full
joint initialization-and-trajectory width theorem (`prob_joint_init_and_traj_convergence_of_width`).

## Main declarations

* `Papers.arxiv_2210_16105.witnessXRaw`, `Papers.arxiv_2210_16105.witnessX`,
  `Papers.arxiv_2210_16105.witnessY`, `Papers.arxiv_2210_16105.witnessW0`, and
  `Papers.arxiv_2210_16105.witnessDelay`: non-degenerate witness dataset ($n = 2, \hat{d} = 2,
  p = 2, q = 1, d = 2$) with orthogonal patched inputs and $E = 1$ asynchronous delay schedule.
* `Papers.arxiv_2210_16105.goodInitCond_witness`: non-degenerate finite-width witness at
  $m = 16$ satisfying every condition of `GoodInitCond`.
* `Papers.arxiv_2210_16105.witness_goodInitCond_convergence`: instantiation of
  `prob_trajBallEvent_eq_one_of_horizon` and `asyncDrop_convergence_of_goodInitCond` ($T = 2$).
* `Papers.arxiv_2210_16105.witness_joint_width_convergence`: full joint width-threshold witness
  at $m = 10^{20}, T = 2, \delta_{\mathrm{prob}} = 1/2$ satisfying
  `prob_joint_init_and_traj_convergence_of_width`.
* `Papers.arxiv_2210_16105.witness_fullKeep_sync_and_markov`: non-trivial witness instantiations
  of `prob_trajBallEvent_eq_one_of_fullKeep_sync` and `prob_trajBallEvent_ge_of_markov`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set WithLp Finset TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace BigOperators unitInterval

namespace Papers.arxiv_2210_16105

noncomputable section

private lemma filterInitMeasure_one (d : ℕ) :
    filterInitMeasure d 1 = stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  rw [filterInitMeasure_def]
  simp

/-- Exact half-space Gaussian expectation $\mathbb{E}_{\mathbf{w} \sim \mathcal{N}(0, I)}
[\mathbb{I}\{\langle \mathbf{x}, \mathbf{w} \rangle \ge 0\}] = 1/2$ for any unit vector
$\|\mathbf{x}\|_2 = 1$. -/
lemma integral_actInd_stdGaussian_of_norm_eq_one {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = 1) :
    ∫ w : EuclideanSpace ℝ (Fin d), actInd x w
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = 1 / 2 := by
  have hlaw : HasLaw (fun w : EuclideanSpace ℝ (Fin d) ↦ ⟪x, w⟫) (gaussianReal 0 1)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    have h1 := hasLaw_inner_filterInitMeasure 1 x
    rw [filterInitMeasure_one] at h1
    have hvar : (⟨(1 : ℝ) ^ 2 * ‖x‖ ^ 2,
        mul_nonneg (sq_nonneg (1 : ℝ)) (sq_nonneg ‖x‖)⟩ : ℝ≥0) = 1 :=
      Subtype.ext (by simp [hx])
    rw [hvar] at h1
    exact h1
  let ind : ℝ → ℝ := fun t ↦ if 0 ≤ t then 1 else 0
  have hind_meas : Measurable ind :=
    Measurable.ite (measurableSet_Ici : MeasurableSet (Set.Ici (0 : ℝ)))
      measurable_const measurable_const
  have hind_eq :
      (fun w : EuclideanSpace ℝ (Fin d) ↦ actInd x w) = ind ∘ fun w ↦ ⟪x, w⟫ := by
    funext w; rfl
  rw [hind_eq, hlaw.integral_comp hind_meas.aestronglyMeasurable]
  set ν : Measure ℝ := gaussianReal 0 1
  have : NullSingletonClass ν := nullSingletonClass_gaussianReal one_ne_zero
  have hint1 : Integrable ind ν := by
    refine Integrable.of_bound hind_meas.aestronglyMeasurable 1 (ae_of_all _ fun t ↦ ?_)
    dsimp only [ind]
    split_ifs <;> norm_num
  have hneg : ν.map (fun t : ℝ ↦ -t) = ν := by
    simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
  have hint_neg : Integrable (fun t : ℝ ↦ ind (-t)) ν :=
    (integrable_map_measure hind_meas.aestronglyMeasurable measurable_neg.aemeasurable).mp
      (by rwa [hneg])
  have hsym : ∫ t, ind (-t) ∂ν = ∫ t, ind t ∂ν := by
    calc
      ∫ t, ind (-t) ∂ν = ∫ t, ind t ∂(ν.map fun t : ℝ ↦ -t) :=
          (integral_map measurable_neg.aemeasurable hind_meas.aestronglyMeasurable).symm
      _ = ∫ t, ind t ∂ν := by rw [hneg]
  have hnull0 : ∀ᵐ t ∂ν, t ≠ 0 := by
    rw [ae_iff]
    convert measure_singleton (0 : ℝ) (μ := ν) using 2
    ext t; simp
  have hae_sum : (fun t : ℝ ↦ ind t + ind (-t)) =ᵐ[ν] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hnull0] with t ht
    dsimp only [ind]
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · have h1 : ¬ (0 : ℝ) ≤ t := not_le.mpr hlt
      have h2 : (0 : ℝ) ≤ -t := by linarith
      simp [h1, h2]
    · exact absurd rfl ht
    · have h1 : (0 : ℝ) ≤ t := hgt.le
      have h2 : ¬ (0 : ℝ) ≤ -t := by linarith
      simp [h1, h2]
  have htwo : 2 * ∫ t, ind t ∂ν = 1 := by
    calc
      2 * ∫ t, ind t ∂ν = (∫ t, ind t ∂ν) + ∫ t, ind (-t) ∂ν := by rw [hsym]; ring
      _ = ∫ t, (ind t + ind (-t)) ∂ν := (integral_add hint1 hint_neg).symm
      _ = ∫ _t : ℝ, (1 : ℝ) ∂ν := integral_congr_ae hae_sum
      _ = 1 := by simp [ν]
  linarith only [htwo]

/-- Congruence of `Matrix.IsHermitian.eigenvalues₀` under matrix equality. -/
lemma eigenvalues₀_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B)
    (k : Fin (Fintype.card ι)) : hA.eigenvalues₀ k = hB.eigenvalues₀ k := by
  subst h; rfl

/-- Raw 2-sample, 2-channel, 2-pixel orthogonal dataset witnessing intended-domain
non-vacuity. -/
def witnessXRaw : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![!![1, 0; 0, 0], !![0, 0; 1, 0]]

/-- Canonical $1 \times 1$-patched inputs of `witnessXRaw`. -/
def witnessX : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ (PatchingOperator.unitFilter 2 2).patch (witnessXRaw i)

/-- Label vector $\mathbf{y} = (1, -1)$ for the intended-domain witness. -/
def witnessY : EuclideanSpace ℝ (Fin 2) := toLp 2 ![1, -1]

/-- Deterministic non-degenerate initial weights $\mathbf{w}_{0,r} = (\frac{1}{4}, \frac{1}{4})$
for the intended-domain witness. -/
def witnessW0 (m : ℕ) : Fin m → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ toLp 2 ![1 / 4, 1 / 4]

/-- Concrete bounded-delay schedule $\delta_0 = 0, \delta_{t+1} = 1$ with $E = 1$. -/
def witnessDelay (t : ℕ) : ℕ := if t = 0 then 0 else 1

/-- `witnessDelay` is a valid bounded delay schedule with maximum delay $E = 1$. -/
theorem witnessDelay_bounded : IsBoundedDelaySchedule 1 witnessDelay := by
  intro t
  cases t with
  | zero => simp [witnessDelay]
  | succ k => simp [witnessDelay]

lemma witnessX_00 : witnessX 0 0 = toLp 2 ![1, 0] := by
  ext c; fin_cases c <;> simp [witnessX, witnessXRaw]

lemma witnessX_01 : witnessX 0 1 = 0 := by
  ext c; fin_cases c <;> simp [witnessX, witnessXRaw]

lemma witnessX_10 : witnessX 1 0 = toLp 2 ![0, 1] := by
  ext c; fin_cases c <;> simp [witnessX, witnessXRaw]

lemma witnessX_11 : witnessX 1 1 = 0 := by
  ext c; fin_cases c <;> simp [witnessX, witnessXRaw]

private lemma norm_witnessX_00 : ‖witnessX 0 0‖ = 1 := by
  rw [witnessX_00, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two]

private lemma norm_witnessX_10 : ‖witnessX 1 0‖ = 1 := by
  rw [witnessX_10, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two]

/-- `witnessXRaw` and `witnessY` satisfy all standing raw training-data assumptions with
$C = 1$. -/
theorem witnessRawAssump : RawTrainingDataAssump 1 1 witnessXRaw witnessY := by
  refine ⟨one_pos, zero_le_one, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [sampleFrobNormSq_def, witnessXRaw]
  · intro i
    fin_cases i <;> simp [witnessY]
  · intro i₁ i₂ h
    fin_cases i₁ <;> fin_cases i₂
    · rfl
    · exact absurd (congr_fun (congr_fun h 0) 0) (by norm_num [witnessXRaw])
    · exact absurd (congr_fun (congr_fun h 0) 0) (by norm_num [witnessXRaw])
    · rfl

/-- `witnessX` and `witnessY` satisfy all patched training-data assumptions with $C = 1$. -/
theorem witnessPatchedAssump : PatchedTrainingDataAssump 1 witnessX witnessY :=
  witnessRawAssump.toPatchedTrainingDataAssump (PatchingOperator.unitFilter 2 2)

/-- Exact infinite-width NTK matrix $\mathbf{H}^\infty = \frac{1}{8} I_2$ on `witnessX`. -/
theorem infNtkMatrix_witnessX :
    infNtkMatrix witnessX = Matrix.diagonal (fun _ : Fin 2 ↦ (1 / 8 : ℝ)) := by
  ext i i'
  rw [infNtkMatrix_apply, Matrix.diagonal_apply]
  have h1 : ∀ j : Fin 2, ⟪witnessX i j, witnessX i' j⟫ *
      ∫ w : EuclideanSpace ℝ (Fin 2), actInd (witnessX i j) w * actInd (witnessX i' j) w
        ∂(stdGaussian (EuclideanSpace ℝ (Fin 2))) =
      if j = 0 ∧ i = i' then 1 / 2 else 0 := by
    intro j
    fin_cases i <;> fin_cases i' <;> fin_cases j
    · split_ifs with h
      · change ⟪witnessX 0 0, witnessX 0 0⟫ *
            ∫ w : EuclideanSpace ℝ (Fin 2), actInd (witnessX 0 0) w * actInd (witnessX 0 0) w
              ∂(stdGaussian (EuclideanSpace ℝ (Fin 2))) = 1 / 2
        have hnn : ⟪witnessX 0 0, witnessX 0 0⟫ = 1 := by
          rw [real_inner_self_eq_norm_sq, norm_witnessX_00, one_pow]
        have hae : (fun w ↦ actInd (witnessX 0 0) w * actInd (witnessX 0 0) w) =
            fun w ↦ actInd (witnessX 0 0) w := by
          funext w
          rcases actInd_eq_zero_or_one (witnessX 0 0) w with h' | h' <;> simp [h']
        rw [hnn, one_mul, hae, integral_actInd_stdGaussian_of_norm_eq_one norm_witnessX_00]
      · exact absurd ⟨rfl, rfl⟩ h
    · change ⟪witnessX 0 1, witnessX 0 1⟫ * _ = 0
      simp [witnessX_01]
    · change ⟪witnessX 0 0, witnessX 1 0⟫ * _ = 0
      have h0 : ⟪witnessX 0 0, witnessX 1 0⟫ = 0 := by
        rw [witnessX_00, witnessX_10, PiLp.inner_apply, Fin.sum_univ_two]
        norm_num
      simp [h0]
    · change ⟪witnessX 0 1, witnessX 1 1⟫ * _ = 0
      simp [witnessX_01]
    · change ⟪witnessX 1 0, witnessX 0 0⟫ * _ = 0
      have h0 : ⟪witnessX 1 0, witnessX 0 0⟫ = 0 := by
        rw [witnessX_10, witnessX_00, PiLp.inner_apply, Fin.sum_univ_two]
        norm_num
      simp [h0]
    · change ⟪witnessX 1 1, witnessX 0 1⟫ * _ = 0
      simp [witnessX_11]
    · split_ifs with h
      · change ⟪witnessX 1 0, witnessX 1 0⟫ *
            ∫ w : EuclideanSpace ℝ (Fin 2), actInd (witnessX 1 0) w * actInd (witnessX 1 0) w
              ∂(stdGaussian (EuclideanSpace ℝ (Fin 2))) = 1 / 2
        have hnn : ⟪witnessX 1 0, witnessX 1 0⟫ = 1 := by
          rw [real_inner_self_eq_norm_sq, norm_witnessX_10, one_pow]
        have hae : (fun w ↦ actInd (witnessX 1 0) w * actInd (witnessX 1 0) w) =
            fun w ↦ actInd (witnessX 1 0) w := by
          funext w
          rcases actInd_eq_zero_or_one (witnessX 1 0) w with h' | h' <;> simp [h']
        rw [hnn, one_mul, hae, integral_actInd_stdGaussian_of_norm_eq_one norm_witnessX_10]
      · exact absurd ⟨rfl, rfl⟩ h
    · change ⟪witnessX 1 1, witnessX 1 1⟫ * _ = 0
      simp [witnessX_11]
  simp_rw [h1]
  fin_cases i <;> fin_cases i' <;> norm_num [Fin.sum_univ_two]

/-- Strict positivity $\lambda_{\min}(\mathbf{H}^\infty) \ge \frac{1}{8}$ on `witnessX`. -/
theorem infNtk_eigenvalues₀_witnessX :
    (1 / 8 : ℝ) ≤ (infNtkMatrix_isHermitian witnessX).eigenvalues₀ ⟨1, by decide⟩ := by
  have hdiag := Matrix.le_eigenvalues₀_last_diagonal (d := fun _ : Fin 2 ↦ (1 / 8 : ℝ))
    (c := 1 / 8) (fun _ ↦ le_rfl)
  simp only [Fintype.card_fin] at hdiag
  rwa [eigenvalues₀_congr (infNtkMatrix_isHermitian witnessX)
    (Matrix.isHermitian_diagonal _) infNtkMatrix_witnessX]

private lemma witnessX_inner_W0 (m : ℕ) (r : Fin m) :
    ⟪witnessX 0 0, witnessW0 m r⟫ = 1 / 4 ∧ ⟪witnessX 1 0, witnessW0 m r⟫ = 1 / 4 ∧
      ⟪witnessX 0 1, witnessW0 m r⟫ = 0 ∧ ⟪witnessX 1 1, witnessW0 m r⟫ = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [witnessX_00, witnessW0, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  · rw [witnessX_10, witnessW0, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  · rw [witnessX_01, inner_zero_left]
  · rw [witnessX_11, inner_zero_left]

/-- Non-degenerate finite-width initialization witness satisfying `GoodInitCond` at
$m = 16, n = 2, p = 2, d = 2, \kappa = 1, R = 1/4096, \lambda_0 = 1/8$. -/
theorem goodInitCond_witness :
    GoodInitCond (by decide : 0 < 2) (⟨1 / 2, by constructor <;> norm_num⟩ : I)
      witnessX witnessY 1 (1 / 4096) 1 (1 / 8) 3 (witnessW0 16)
      (canonicalSecondLayerWeight 16 2) := by
  have ha := isSecondLayerWeight_canonicalSecondLayerWeight 16 2
  have hflip : ∀ (i : Fin 2) (j : Fin 2),
      ((actFlipSet (witnessX i j) (1 / 4096) (witnessW0 16)).card : ℝ) ≤
        3 * (16 : ℝ) * (1 : ℝ)⁻¹ * (1 / 4096) := by
    intro i j
    have hempty : actFlipSet (witnessX i j) (1 / 4096) (witnessW0 16) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro r hr
      rw [mem_actFlipSet, actChangeEvent_iff] at hr
      rcases hr with ⟨_, hxne, ⟨_, hlt⟩ | ⟨hlt, _⟩⟩
      · fin_cases i <;> fin_cases j
        · change ⟪witnessX 0 0, witnessW0 16 r⟫ < 1 / 4096 * ‖witnessX 0 0‖ at hlt
          rw [(witnessX_inner_W0 16 r).1, norm_witnessX_00, mul_one] at hlt; linarith
        · exact hxne (by simpa using witnessX_01)
        · change ⟪witnessX 1 0, witnessW0 16 r⟫ < 1 / 4096 * ‖witnessX 1 0‖ at hlt
          rw [(witnessX_inner_W0 16 r).2.1, norm_witnessX_10, mul_one] at hlt; linarith
        · exact hxne (by simpa using witnessX_11)
      · fin_cases i <;> fin_cases j
        · change ⟪witnessX 0 0, witnessW0 16 r⟫ < 0 at hlt
          rw [(witnessX_inner_W0 16 r).1] at hlt; linarith
        · exact hxne (by simpa using witnessX_01)
        · change ⟪witnessX 1 0, witnessW0 16 r⟫ < 0 at hlt
          rw [(witnessX_inner_W0 16 r).2.1] at hlt; linarith
        · exact hxne (by simpa using witnessX_11)
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    norm_num
  have hntk : ∀ W : Fin 16 → EuclideanSpace ℝ (Fin 2),
      (∀ r : Fin 16, ‖W r - witnessW0 16 r‖ ≤ 1 / 4096) →
      (1 / 8 : ℝ) / 2 ≤
        (ntkMatrix_isHermitian (canonicalSecondLayerWeight 16 2) witnessX W).eigenvalues₀
          ⟨2 - 1, by decide⟩ := by
    intro W hW
    have hact_pos : ∀ (i : Fin 2) (r : Fin 16), actInd (witnessX i 0) (W r) = 1 := by
      intro i r
      refine actInd_of_nonneg ?_
      have hsub : |⟪witnessX i 0, W r - witnessW0 16 r⟫| ≤ 1 / 4096 := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        have hn1 : ‖witnessX i 0‖ = 1 := by
          fin_cases i
          · simpa using norm_witnessX_00
          · simpa using norm_witnessX_10
        rw [hn1, one_mul]
        exact hW r
      have hin0 : ⟪witnessX i 0, witnessW0 16 r⟫ = 1 / 4 := by
        fin_cases i
        · simpa using (witnessX_inner_W0 16 r).1
        · simpa using (witnessX_inner_W0 16 r).2.1
      have hdiff : ⟪witnessX i 0, W r⟫ = ⟪witnessX i 0, witnessW0 16 r⟫ +
          ⟪witnessX i 0, W r - witnessW0 16 r⟫ := by
        rw [inner_sub_right]; ring
      linarith [(abs_le.mp hsub).1]
    have hmat_eq : ntkMatrix (canonicalSecondLayerWeight 16 2) witnessX W =
        Matrix.diagonal (fun _ : Fin 2 ↦ (1 / 4 : ℝ)) := by
      ext i i'
      rw [ntkMatrix_apply, Matrix.diagonal_apply]
      have ha_val : ∀ r : Fin 16, ∀ j : Fin 2,
          canonicalSecondLayerWeight 16 2 r j = 1 / 8 := fun r j ↦ by
        simp only [canonicalSecondLayerWeight_apply, Nat.cast_ofNat]
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        norm_num
      have hterm : ∀ r : Fin 16, ∑ j : Fin 2, ∑ j' : Fin 2,
          canonicalSecondLayerWeight 16 2 r j * canonicalSecondLayerWeight 16 2 r j' *
            ⟪witnessX i j, witnessX i' j'⟫ *
            actInd (witnessX i j) (W r) * actInd (witnessX i' j') (W r) =
          if i = i' then 1 / 64 else 0 := fun r ↦ by
        simp_rw [ha_val]
        fin_cases i <;> fin_cases i'
        · split_ifs with h
          · simp_rw [Fin.sum_univ_two]
            change ((1 / 8 : ℝ) * (1 / 8) * ⟪witnessX 0 0, witnessX 0 0⟫ *
                  actInd (witnessX 0 0) (W r) * actInd (witnessX 0 0) (W r) +
                (1 / 8) * (1 / 8) * ⟪witnessX 0 0, witnessX 0 1⟫ *
                  actInd (witnessX 0 0) (W r) * actInd (witnessX 0 1) (W r)) +
              ((1 / 8) * (1 / 8) * ⟪witnessX 0 1, witnessX 0 0⟫ *
                  actInd (witnessX 0 1) (W r) * actInd (witnessX 0 0) (W r) +
                (1 / 8) * (1 / 8) * ⟪witnessX 0 1, witnessX 0 1⟫ *
                  actInd (witnessX 0 1) (W r) * actInd (witnessX 0 1) (W r)) = 1 / 64
            have hnn : ⟪witnessX 0 0, witnessX 0 0⟫ = 1 := by
              rw [real_inner_self_eq_norm_sq, norm_witnessX_00, one_pow]
            rw [witnessX_01, inner_zero_left, inner_zero_right, hnn, hact_pos 0 r]
            norm_num
          · exact absurd rfl h
        · have horth : ⟪witnessX 0 0, witnessX 1 0⟫ = 0 := by
            rw [witnessX_00, witnessX_10, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
          change _ = 0
          simp [Fin.sum_univ_two, witnessX_01, witnessX_11, horth]
        · have horth : ⟪witnessX 1 0, witnessX 0 0⟫ = 0 := by
            rw [witnessX_10, witnessX_00, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
          change _ = 0
          simp [Fin.sum_univ_two, witnessX_01, witnessX_11, horth]
        · split_ifs with h
          · simp_rw [Fin.sum_univ_two]
            change ((1 / 8 : ℝ) * (1 / 8) * ⟪witnessX 1 0, witnessX 1 0⟫ *
                  actInd (witnessX 1 0) (W r) * actInd (witnessX 1 0) (W r) +
                (1 / 8) * (1 / 8) * ⟪witnessX 1 0, witnessX 1 1⟫ *
                  actInd (witnessX 1 0) (W r) * actInd (witnessX 1 1) (W r)) +
              ((1 / 8) * (1 / 8) * ⟪witnessX 1 1, witnessX 1 0⟫ *
                  actInd (witnessX 1 1) (W r) * actInd (witnessX 1 0) (W r) +
                (1 / 8) * (1 / 8) * ⟪witnessX 1 1, witnessX 1 1⟫ *
                  actInd (witnessX 1 1) (W r) * actInd (witnessX 1 1) (W r)) = 1 / 64
            have hnn : ⟪witnessX 1 0, witnessX 1 0⟫ = 1 := by
              rw [real_inner_self_eq_norm_sq, norm_witnessX_10, one_pow]
            rw [witnessX_11, inner_zero_left, inner_zero_right, hnn, hact_pos 1 r]
            norm_num
          · exact absurd rfl h
      simp_rw [hterm]
      fin_cases i <;> fin_cases i' <;> norm_num
    have hdiag := Matrix.le_eigenvalues₀_last_diagonal (d := fun _ : Fin 2 ↦ (1 / 4 : ℝ))
      (c := 1 / 4) (fun _ ↦ le_rfl)
    simp only [Fintype.card_fin] at hdiag
    have hev := eigenvalues₀_congr
      (ntkMatrix_isHermitian (canonicalSecondLayerWeight 16 2) witnessX W)
      (Matrix.isHermitian_diagonal _) hmat_eq ⟨2 - 1, by decide⟩
    linarith [hdiag, hev]
  have hfrob : weightsFrobNorm (witnessW0 16) ≤
      1 * Real.sqrt (2 * 16 * 2) - Real.sqrt 16 * (1 / 4096) := by
    have hw_sq : ∀ r : Fin 16, ‖witnessW0 16 r‖ ^ 2 = 1 / 8 := fun r ↦ by
      rw [EuclideanSpace.norm_sq_eq]
      simp [witnessW0, Fin.sum_univ_two]
      norm_num
    have hf_eq : weightsFrobNorm (witnessW0 16) = Real.sqrt 2 := by
      rw [weightsFrobNorm_def]
      simp_rw [hw_sq]
      norm_num
    have h8 : Real.sqrt (2 * 16 * 2) = 8 := by
      rw [show (2 * 16 * 2 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h4 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hs2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    rw [hf_eq, h8, h4]
    linarith [hs2]
  have hinner : ∑ r : Fin 16, ∑ i : Fin 2, ∑ j : Fin 2, ⟪witnessX i j, witnessW0 16 r⟫ ^ 2 ≤
      2 * 16 * 2 * 2 * 1 ^ 2 - 16 * 2 * 2 * (1 / 4096) ^ 2 := by
    have hterm : ∀ r : Fin 16,
        ∑ i : Fin 2, ∑ j : Fin 2, ⟪witnessX i j, witnessW0 16 r⟫ ^ 2 = 1 / 8 := fun r ↦ by
      simp [Fin.sum_univ_two, (witnessX_inner_W0 16 r).1, (witnessX_inner_W0 16 r).2.1,
        (witnessX_inner_W0 16 r).2.2.1, (witnessX_inner_W0 16 r).2.2.2]
      norm_num
    simp_rw [hterm]
    norm_num
  have hrow : ∀ r : Fin 16, ‖witnessW0 16 r‖ ^ 2 ≤ 1 := fun r ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    simp [witnessW0, Fin.sum_univ_two]
    norm_num
  have hmse : mseLoss ((⟨1 / 2, by constructor <;> norm_num⟩ : I) : ℝ)
      (canonicalSecondLayerWeight 16 2) witnessX witnessY (witnessW0 16) ≤ 3 := by
    rw [mseLoss_eq_sum_sq]
    have hp_val : ∀ i : Fin 2, scaledCnnOutput (1 / 2 : ℝ) (canonicalSecondLayerWeight 16 2)
        (witnessW0 16) (witnessX i) = 1 / 4 := fun i ↦ by
      rw [scaledCnnOutput_def, cnnOutput_def]
      have ha_val : ∀ r : Fin 16, ∀ j : Fin 2,
          canonicalSecondLayerWeight 16 2 r j = 1 / 8 := fun r j ↦ by
        simp only [canonicalSecondLayerWeight_apply, Nat.cast_ofNat]
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        norm_num
      simp_rw [ha_val]
      fin_cases i
      · simp_rw [Fin.sum_univ_two]
        have h00 : ∀ r, ⟪witnessX ⟨0, by decide⟩ 0, witnessW0 16 r⟫ = 1 / 4 := fun r ↦
          (witnessX_inner_W0 16 r).1
        have h01 : ∀ r, ⟪witnessX ⟨0, by decide⟩ 1, witnessW0 16 r⟫ = 0 := fun r ↦
          (witnessX_inner_W0 16 r).2.2.1
        simp_rw [h00, h01, relu_def]
        norm_num
      · simp_rw [Fin.sum_univ_two]
        have h10 : ∀ r, ⟪witnessX ⟨1, by decide⟩ 0, witnessW0 16 r⟫ = 1 / 4 := fun r ↦
          (witnessX_inner_W0 16 r).2.1
        have h11 : ∀ r, ⟪witnessX ⟨1, by decide⟩ 1, witnessW0 16 r⟫ = 0 := fun r ↦
          (witnessX_inner_W0 16 r).2.2.2
        simp_rw [h10, h11, relu_def]
        norm_num
    simp only [Fin.sum_univ_two, predVec_apply, hp_val, witnessY]
    norm_num
  exact ⟨ha, hflip, hntk, hfrob, hinner, hrow, hmse⟩

/-- Intended-domain witness instantiating both `asyncDrop_convergence_of_goodInitCond` and
`prob_trajBallEvent_eq_one_of_horizon` on `goodInitCond_witness` with $T = 2$ (exercising both
$\delta_0 = 0$ and $\delta_1 = 1$). -/
theorem witness_goodInitCond_convergence :
    let ξ : I := ⟨1 / 2, by constructor <;> norm_num⟩
    (maskSeqMeasure 2 2 16 ξ).real (trajBallEvent 2 2 (1 / 100000)
        (canonicalSecondLayerWeight 16 2) witnessX witnessY (witnessW0 16) witnessDelay
        (1 / 4096) 2) = 1 ∧
      ∫ Ms, (trajBallEvent 2 2 (1 / 100000) (canonicalSecondLayerWeight 16 2)
          witnessX witnessY (witnessW0 16) witnessDelay (1 / 4096) 2).indicator
          (fun Ms ↦ mseLoss (ξ : ℝ) (canonicalSecondLayerWeight 16 2) witnessX witnessY
            (asyncDropFreshTrajectory (1 / 100000) (canonicalSecondLayerWeight 16 2)
              witnessX witnessY (witnessW0 16) (extendMasks Ms) witnessDelay 2)) Ms
          ∂(maskSeqMeasure 2 2 16 ξ) ≤
        (1 - (ξ : ℝ) * activeProb (ξ : ℝ) 2 * (1 / 100000) * (1 / 8) / 4) ^ 2 * 3 +
          asyncDropNeighborhood 16 2 2 2 1 (ξ : ℝ) (1 / 100000) 1 (1 / 4096) 1 (1 / 8) := by
  dsimp only
  set ξ : I := ⟨1 / 2, by constructor <;> norm_num⟩
  have hG := goodInitCond_witness
  have hs2 : Real.sqrt 2 ≤ 1.5 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hR_ub : (1 / 4096 : ℝ) ≤ 1 * (1 / 8) / (144 * (2 : ℝ) * Real.sqrt 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hs2]
  have hstep_eta : 72 * (((1 : ℕ) : ℝ) + 1) * ((2 : ℕ) : ℝ) ^ 2 * (1 / 100000) ≤ 1 / 8 := by
    norm_num
  have hs16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hball_eta :
      (1 / 100000 : ℝ) * (2 * ((2 : ℕ) : ℝ) * 1 + ((2 : ℕ) : ℝ) / Real.sqrt 16 * 1) ≤
        (1 / 4096) / 2 := by
    rw [hs16]; norm_num
  have hinner : ∑ r : Fin 16, ∑ i : Fin 2, ∑ j : Fin 2, ⟪witnessX i j, witnessW0 16 r⟫ ^ 2 ≤
      2 * 16 * 2 * 2 * 1 ^ 2 - 16 * 2 * 2 * (1 / 4096) ^ 2 := hG.2.2.2.2.1
  have hhor : ((2 : ℕ) : ℝ) * (1 / 100000) *
      (2 * ((2 : ℕ) : ℝ) * 1 + ((2 : ℕ) : ℝ) / Real.sqrt 16 * 1) ≤ (1 / 4096) / 2 := by
    rw [hs16]; norm_num
  refine ⟨?_, ?_⟩
  · exact prob_trajBallEvent_eq_one_of_horizon ξ
      (isSecondLayerWeight_canonicalSecondLayerWeight 16 2)
      witnessPatchedAssump.patch_norm_le_one witnessPatchedAssump.C_nonneg
      witnessPatchedAssump.label_bound (witnessW0 16) witnessDelay zero_le_one (by norm_num)
      (by norm_num) hinner hhor le_rfl
  · exact asyncDrop_convergence_of_goodInitCond (S := 2) (T := 2) ξ (by decide) (by decide)
      witnessPatchedAssump witnessDelay zero_lt_one (by norm_num) zero_le_one (by norm_num)
      (by norm_num) infNtk_eigenvalues₀_witnessX witnessDelay_bounded
      (by simpa using hR_ub) hstep_eta hball_eta hG le_rfl

private lemma log_le_self_of_pos {x : ℝ} (hx : 0 < x) : Real.log x ≤ x :=
  (Real.log_le_sub_one_of_pos hx).trans (by linarith)

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h := log_le_self_of_pos (Real.sqrt_pos.mpr hx)
  conv_lhs => rw [← Real.sq_sqrt hx.le]
  rw [Real.log_pow, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left h zero_le_two

private lemma witness_joint_width_both
    (m : ℕ) (hm : m = 10 ^ 20) (ξ : I) (hξ : ξ = ⟨1 / 2, by constructor <;> norm_num⟩)
    (η κ R lam0 δ_prob : ℝ) (hη : η = 1 / 100000) (hκ : κ = 1) (hR : R = 1 / 4096)
    (hlam0 : lam0 = 1 / 8) (hδ : δ_prob = 1 / 2) :
    let t_lm := Real.log (12 * (m : ℝ) / δ_prob)
    let Brow := 2 * κ ^ 2 * (2 + 2 * t_lm)
    let M₀_ub := ((ξ : ℝ) ^ 2 * κ ^ 2 / (2 * 2) + 1 ^ 2) * 2 / (δ_prob / 12)
    (1 - δ_prob ≤
      (((weightInitMeasure m 2 κ).prod (secondLayerInitMeasure m 2)).prod
        (maskSeqMeasure 2 2 m ξ)).real
        {q | GoodInitCond (by decide : 0 < 2) ξ witnessX witnessY κ R Brow lam0 M₀_ub
            q.1.1 q.1.2 ∧
          q.2 ∈ trajBallEvent 2 2 η q.1.2 witnessX witnessY q.1.1 witnessDelay R 2}) ∧
    (1 - δ_prob / 2 ≤
      ((weightInitMeasure m 2 κ).prod (secondLayerInitMeasure m 2)).real
        {ω | GoodInitCond (by decide : 0 < 2) ξ witnessX witnessY κ R Brow lam0 M₀_ub
            ω.1 ω.2 ∧
          1 - δ_prob / 2 ≤ (maskSeqMeasure 2 2 m ξ).real
            (trajBallEvent 2 2 η ω.2 witnessX witnessY ω.1 witnessDelay R 2) ∧
          ∀ t ≤ 2,
            ∫ Ms, (trajBallEvent 2 2 η ω.2 witnessX witnessY ω.1 witnessDelay R t).indicator
              (fun Ms ↦ mseLoss (ξ : ℝ) ω.2 witnessX witnessY
                (asyncDropFreshTrajectory η ω.2 witnessX witnessY ω.1 (extendMasks Ms)
                  witnessDelay t)) Ms ∂(maskSeqMeasure 2 2 m ξ) ≤
            (1 - (ξ : ℝ) * activeProb (ξ : ℝ) 2 * η * lam0 / 4) ^ t * M₀_ub +
              asyncDropNeighborhood m 2 2 2 1 (ξ : ℝ) η κ R Brow lam0}) := by
  subst hm hξ hη hκ hR hlam0 hδ
  dsimp only
  set m : ℕ := 10 ^ 20
  set ξ : I := ⟨1 / 2, by constructor <;> norm_num⟩
  set η : ℝ := 1 / 100000
  set κ : ℝ := 1
  set R : ℝ := 1 / 4096
  set lam0 : ℝ := 1 / 8
  set δ_prob : ℝ := 1 / 2
  have hm_cast : (m : ℝ) = 10 ^ 20 := by norm_num [m]
  have hsm : Real.sqrt m = 10 ^ 10 := by
    rw [hm_cast, show (10 ^ 20 : ℝ) = (10 ^ 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs2 : Real.sqrt 2 ≤ 1.5 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hR_ub : R ≤ κ * lam0 / (144 * ((2 : ℕ) : ℝ) * Real.sqrt 2) := by
    dsimp only [κ, R, lam0]; rw [le_div_iff₀ (by positivity)]; norm_num; nlinarith [hs2]
  have hstep_eta : 72 * (((1 : ℕ) : ℝ) + 1) * ((2 : ℕ) : ℝ) ^ 2 * η ≤ lam0 := by
    dsimp only [η, lam0]; norm_num
  have hball_eta : η * (2 * ((2 : ℕ) : ℝ) * κ + ((2 : ℕ) : ℝ) / Real.sqrt m * 1) ≤ R / 2 := by
    dsimp only [η, κ, R]; rw [hsm]; norm_num
  have hm_frob : 32 / ((2 : ℕ) : ℝ) * Real.log (12 / δ_prob) ≤ m := by
    have hl : Real.log (12 / δ_prob) ≤ 12 / δ_prob :=
      log_le_self_of_pos (by dsimp only [δ_prob]; norm_num)
    dsimp only [δ_prob] at hl ⊢; rw [hm_cast]; norm_num at hl ⊢; linarith
  have hm_inner : 32 * Real.log (12 * ((2 : ℝ) * (2 : ℝ)) / δ_prob) ≤ m := by
    have hl : Real.log (12 * ((2 : ℝ) * (2 : ℝ)) / δ_prob) ≤
        12 * ((2 : ℝ) * (2 : ℝ)) / δ_prob :=
      log_le_self_of_pos (by dsimp only [δ_prob]; norm_num)
    dsimp only [δ_prob] at hl ⊢; rw [hm_cast]; norm_num at hl ⊢; linarith
  have hm_flip : κ * R⁻¹ * Real.log (12 * ((2 : ℝ) * (2 : ℝ)) / δ_prob) ≤ m := by
    have hl : Real.log (12 * ((2 : ℝ) * (2 : ℝ)) / δ_prob) ≤
        12 * ((2 : ℝ) * (2 : ℝ)) / δ_prob :=
      log_le_self_of_pos (by dsimp only [δ_prob]; norm_num)
    dsimp only [κ, R, δ_prob] at hl ⊢; rw [hm_cast]; norm_num at hl ⊢; linarith
  have hm_ntk : 32 * ((2 : ℕ) : ℝ) ^ 2 * lam0⁻¹ ^ 2 *
      Real.log (24 * ((2 : ℕ) : ℝ) ^ 2 / δ_prob) ≤ m := by
    have hl : Real.log (24 * ((2 : ℕ) : ℝ) ^ 2 / δ_prob) ≤
        24 * ((2 : ℕ) : ℝ) ^ 2 / δ_prob :=
      log_le_self_of_pos (by dsimp only [δ_prob]; norm_num)
    dsimp only [lam0, δ_prob] at hl ⊢; rw [hm_cast]; norm_num at hl ⊢; linarith
  have hlog24_sqrt : Real.log (12 * (m : ℝ) / δ_prob) ≤
      2 * Real.sqrt (12 * (m : ℝ) / δ_prob) :=
    log_le_two_mul_sqrt (by dsimp only [δ_prob]; rw [hm_cast]; positivity)
  have hsqrt24 : Real.sqrt (12 * (m : ℝ) / δ_prob) ≤ 5 * 10 ^ 10 := by
    rw [Real.sqrt_le_left (by positivity), hm_cast]; dsimp only [δ_prob]; norm_num
  have hlog24_ub : Real.log (12 * (m : ℝ) / δ_prob) ≤ 10 ^ 11 := by
    linarith [hlog24_sqrt, hsqrt24]
  have hBrow_ub :
      2 * κ ^ 2 * (((2 : ℕ) : ℝ) + 2 * Real.log (12 * (m : ℝ) / δ_prob)) ≤ 5 * 10 ^ 11 := by
    dsimp only [κ]; norm_num at hlog24_ub ⊢; linarith [hlog24_ub]
  have hm_bias : 8 * (1 - (ξ : ℝ)) * ((2 : ℕ) : ℝ) * η * ((2 : ℕ) : ℝ) *
      (Real.sqrt (2 * κ ^ 2 * (((2 : ℕ) : ℝ) + 2 * Real.log (12 * (m : ℝ) / δ_prob))) + R) ≤
      R * m := by
    have hsq_b :
        Real.sqrt (2 * κ ^ 2 * (((2 : ℕ) : ℝ) + 2 * Real.log (12 * (m : ℝ) / δ_prob))) ≤
          10 ^ 6 := by
      rw [Real.sqrt_le_left (by positivity)]; linarith [hBrow_ub]
    dsimp only [ξ, η, R] at hsq_b ⊢
    rw [hm_cast]; norm_num at hsq_b ⊢
    nlinarith [hsq_b]
  have hm_hoeff : 512 * ((2 : ℕ) : ℝ) ^ 2 * η ^ 2 * ((2 : ℕ) : ℝ) ^ 3 * κ ^ 2 * R⁻¹ ^ 2 *
      Real.log (8 * ((2 : ℝ) * (m : ℝ) * (2 : ℝ)) / δ_prob) ≤ m := by
    have hl : Real.log (8 * ((2 : ℝ) * (m : ℝ) * (2 : ℝ)) / δ_prob) ≤
        2 * Real.sqrt (8 * ((2 : ℝ) * (m : ℝ) * (2 : ℝ)) / δ_prob) :=
      log_le_two_mul_sqrt (by dsimp only [δ_prob]; rw [hm_cast]; positivity)
    have hsq_h :
        Real.sqrt (8 * ((2 : ℝ) * (m : ℝ) * (2 : ℝ)) / δ_prob) ≤ 8 * 10 ^ 10 := by
      rw [Real.sqrt_le_left (by positivity)]
      rw [hm_cast]; dsimp only [δ_prob]; norm_num
    have hcoef : 512 * ((2 : ℕ) : ℝ) ^ 2 * η ^ 2 * ((2 : ℕ) : ℝ) ^ 3 * κ ^ 2 * R⁻¹ ^ 2 ≤ 30 := by
      dsimp only [η, κ, R]; norm_num
    have hlog_nn : 0 ≤ Real.log (8 * ((2 : ℝ) * (m : ℝ) * (2 : ℝ)) / δ_prob) :=
      Real.log_nonneg (by rw [hm_cast]; dsimp only [δ_prob]; norm_num)
    have hlog_ub : Real.log (8 * ((2 : ℝ) * (m : ℝ) * (2 : ℝ)) / δ_prob) ≤ 2 * (8 * 10 ^ 10) :=
      hl.trans (mul_le_mul_of_nonneg_left hsq_h zero_le_two)
    calc
      _ ≤ 30 * (2 * (8 * 10 ^ 10)) :=
          mul_le_mul hcoef hlog_ub hlog_nn (by norm_num)
      _ ≤ m := by rw [hm_cast]; norm_num
  have hm_markov : (4 / R) * Real.sqrt (((2 : ℕ) : ℝ) / m) *
      ((8 * Real.sqrt 2 / ((ξ : ℝ) * activeProb (ξ : ℝ) 2 * lam0)) *
          Real.sqrt (12 * (((ξ : ℝ) ^ 2 * κ ^ 2 / (2 * ((2 : ℕ) : ℝ)) + 1 ^ 2) *
            ((2 : ℕ) : ℝ)) / δ_prob) +
        ((2 : ℕ) : ℝ) * η * Real.sqrt (asyncDropNeighborhood m 2 2 2 1 (ξ : ℝ) η κ R
          (2 * κ ^ 2 * (((2 : ℕ) : ℝ) + 2 * Real.log (12 * (m : ℝ) / δ_prob))) lam0)) ≤
      δ_prob / 4 := by
    set Brow := 2 * κ ^ 2 * (((2 : ℕ) : ℝ) + 2 * Real.log (12 * (m : ℝ) / δ_prob))
    have hBrow0 : 0 ≤ Brow := by
      have : 0 ≤ Real.log (12 * (m : ℝ) / δ_prob) := Real.log_nonneg (by
        dsimp only [δ_prob]; rw [hm_cast]; norm_num)
      dsimp only [Brow, κ]; positivity
    have hN_le := asyncDropNeighborhood_le_of_pos (m := m) (n := 2) (d := 2) (S := 2) (E := 1)
      (ξ := (ξ : ℝ)) (η := η) (κ := κ) (R := R) (Brow := Brow) (lam0 := lam0)
      (by decide : 0 < 2) (by dsimp only [ξ]; norm_num) (by dsimp only [ξ]; norm_num)
      hBrow0 (by dsimp only [η]; norm_num) (by dsimp only [lam0]; norm_num)
      (by dsimp only [lam0]; norm_num) (by simpa using hstep_eta)
    have hN_num : asyncDropNeighborhood m 2 2 2 1 (ξ : ℝ) η κ R Brow lam0 ≤ 10000 := by
      have hdiv : Brow / (m : ℝ) ≤ 1 := by
        rw [div_le_one (by rw [hm_cast]; positivity), hm_cast]
        linarith [hBrow_ub]
      have hterm1 :
          512 * (1 - (ξ : ℝ)) ^ 2 * (2 : ℝ) ^ 3 * κ ^ 2 * 2 / ((m : ℝ) * lam0 ^ 2) ≤ 1 := by
        dsimp only [ξ, κ, lam0]; rw [hm_cast]; norm_num
      have hterm2a : (8 / lam0) * (8 * (2 : ℝ) * κ ^ 2 * (1 - (ξ : ℝ)) /
          ((ξ : ℝ) * ((2 : ℝ) + 1))) ≤ 400 := by
        dsimp only [ξ, κ, lam0]; norm_num
      have hterm2b :
          (8 / lam0) * ((1 - (ξ : ℝ)) ^ 2 * ((2 : ℝ) / m) * (2 * Brow + 2 * R ^ 2)) ≤ 100 := by
        have heq : (8 / lam0) * ((1 - (ξ : ℝ)) ^ 2 * ((2 : ℝ) / m) * (2 * Brow + 2 * R ^ 2)) =
            (8 / lam0) * (1 - (ξ : ℝ)) ^ 2 * 2 * (2 * (Brow / m) + 2 * R ^ 2 / m) := by ring
        rw [heq]
        have hR2m : 2 * R ^ 2 / (m : ℝ) ≤ 1 := by
          dsimp only [R]; rw [hm_cast]; norm_num
        have h8 : (8 / lam0) * (1 - (ξ : ℝ)) ^ 2 * 2 = 32 := by
          dsimp only [ξ, lam0]; norm_num
        rw [h8]
        linarith [hdiv, hR2m]
      have hsplit : (8 / lam0) * (8 * (2 : ℝ) * κ ^ 2 * (1 - (ξ : ℝ)) /
            ((ξ : ℝ) * ((2 : ℝ) + 1)) +
            (1 - (ξ : ℝ)) ^ 2 * ((2 : ℝ) / m) * (2 * Brow + 2 * R ^ 2)) =
          (8 / lam0) * (8 * (2 : ℝ) * κ ^ 2 * (1 - (ξ : ℝ)) / ((ξ : ℝ) * ((2 : ℝ) + 1))) +
            (8 / lam0) * ((1 - (ξ : ℝ)) ^ 2 * ((2 : ℝ) / m) * (2 * Brow + 2 * R ^ 2)) := by ring
      simp only [Nat.cast_ofNat] at hN_le
      rw [hsplit] at hN_le
      exact hN_le.trans ((add_le_add hterm1 (add_le_add hterm2a hterm2b)).trans (by norm_num))
    have hsqN : Real.sqrt (asyncDropNeighborhood m 2 2 2 1 (ξ : ℝ) η κ R Brow lam0) ≤ 100 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith [hN_num]
    have hact : activeProb (ξ : ℝ) 2 = 3 / 4 := by
      rw [activeProb_def]; dsimp only [ξ]; norm_num
    have hsq102 : Real.sqrt (12 * (((ξ : ℝ) ^ 2 * κ ^ 2 / (2 * ((2 : ℕ) : ℝ)) + 1 ^ 2) *
        ((2 : ℕ) : ℝ)) / δ_prob) ≤ 11 := by
      rw [Real.sqrt_le_left (by norm_num)]
      dsimp only [ξ, κ, δ_prob]; norm_num
    have hsq2m : Real.sqrt (((2 : ℕ) : ℝ) / m) ≤ 2 / 10 ^ 10 := by
      rw [show ((2 : ℕ) : ℝ) = 2 from by norm_num, Real.sqrt_div zero_le_two, hsm]
      exact div_le_div_of_nonneg_right (by linarith [hs2]) (by positivity)
    have hpref : (4 / R) * Real.sqrt (((2 : ℕ) : ℝ) / m) ≤ 40000 / 10 ^ 10 := by
      dsimp only [R]; nlinarith [hsq2m]
    have hfirst : (8 * Real.sqrt 2 / ((ξ : ℝ) * activeProb (ξ : ℝ) 2 * lam0)) *
        Real.sqrt (12 * (((ξ : ℝ) ^ 2 * κ ^ 2 / (2 * ((2 : ℕ) : ℝ)) + 1 ^ 2) *
          ((2 : ℕ) : ℝ)) / δ_prob) ≤ 4000 := by
      rw [hact]
      have hc : 8 * Real.sqrt 2 / ((ξ : ℝ) * (3 / 4 : ℝ) * lam0) ≤ 256 := by
        rw [show 8 * Real.sqrt 2 / ((ξ : ℝ) * (3 / 4 : ℝ) * lam0) =
          (512 / 3 : ℝ) * Real.sqrt 2 by dsimp only [ξ, lam0]; ring]
        nlinarith [hs2]
      nlinarith [hc, hsq102,
        Real.sqrt_nonneg (12 * (((ξ : ℝ) ^ 2 * κ ^ 2 / (2 * ((2 : ℕ) : ℝ)) + 1 ^ 2) *
          ((2 : ℕ) : ℝ)) / δ_prob)]
    have hsec : ((2 : ℕ) : ℝ) * η *
        Real.sqrt (asyncDropNeighborhood m 2 2 2 1 (ξ : ℝ) η κ R Brow lam0) ≤ 1 := by
      rw [show ((2 : ℕ) : ℝ) * η = 2 / 100000 by dsimp only [η]; norm_num]
      exact (mul_le_mul_of_nonneg_left hsqN (by norm_num)).trans (by norm_num)
    have hsec' : ((2 : ℕ) : ℝ) * η *
        Real.sqrt (asyncDropNeighborhood m 2 2 2 1 (ξ : ℝ) η κ R
          (2 * κ ^ 2 * (((2 : ℕ) : ℝ) + 2 * Real.log (12 * (m : ℝ) / δ_prob))) lam0) ≤ 1 := hsec
    have hsum_nn : 0 ≤ (8 * Real.sqrt 2 / ((ξ : ℝ) * activeProb (ξ : ℝ) 2 * lam0)) *
        Real.sqrt (12 * (((ξ : ℝ) ^ 2 * κ ^ 2 / (2 * ((2 : ℕ) : ℝ)) + 1 ^ 2) *
          ((2 : ℕ) : ℝ)) / δ_prob) +
        ((2 : ℕ) : ℝ) * η *
          Real.sqrt (asyncDropNeighborhood m 2 2 2 1 (ξ : ℝ) η κ R
            (2 * κ ^ 2 * (((2 : ℕ) : ℝ) + 2 * Real.log (12 * (m : ℝ) / δ_prob))) lam0) := by
      rw [hact]; positivity
    calc
      (4 / R) * Real.sqrt (((2 : ℕ) : ℝ) / m) * _
        ≤ (40000 / 10 ^ 10) * (4000 + 1) :=
            mul_le_mul hpref (by linarith [hfirst, hsec']) hsum_nn (by norm_num)
      _ ≤ δ_prob / 4 := by dsimp only [δ_prob]; norm_num
  refine ⟨?_, ?_⟩
  · exact prob_joint_init_and_traj_convergence_of_width (T := 2) (E := 1) ξ (by decide)
      (by positivity) (by decide) (by decide) (by decide) (by decide) (by dsimp only [ξ]; norm_num)
      (by dsimp only [η]; norm_num) witnessX witnessY witnessPatchedAssump witnessDelay
      witnessDelay_bounded (by dsimp only [κ]; norm_num) (by dsimp only [R]; norm_num)
      (by dsimp only [lam0]; norm_num) (by dsimp only [δ_prob]; norm_num)
      (by dsimp only [δ_prob]; norm_num) infNtk_eigenvalues₀_witnessX hR_ub hstep_eta hball_eta
      hm_frob (by simpa using hm_inner) (by simpa using hm_flip) hm_ntk hm_bias
      (by simpa using hm_hoeff) hm_markov
  · exact prob_init_convergence_and_traj_of_width (T := 2) (E := 1) ξ (by decide)
      (by positivity) (by decide) (by decide) (by decide) (by decide) (by dsimp only [ξ]; norm_num)
      (by dsimp only [η]; norm_num) witnessX witnessY witnessPatchedAssump witnessDelay
      witnessDelay_bounded (by dsimp only [κ]; norm_num) (by dsimp only [R]; norm_num)
      (by dsimp only [lam0]; norm_num) (by dsimp only [δ_prob]; norm_num)
      (by dsimp only [δ_prob]; norm_num) infNtk_eigenvalues₀_witnessX hR_ub hstep_eta hball_eta
      hm_frob (by simpa using hm_inner) (by simpa using hm_flip) hm_ntk hm_bias
      (by simpa using hm_hoeff) hm_markov

/-- Concrete non-vacuity witness for `prob_joint_init_and_traj_convergence_of_width` at
$m = 10^{20}, T = 2$ (with $\delta_0 = 0, \delta_1 = 1$) and $\delta_{\mathrm{prob}} = 1/2$. -/
theorem witness_joint_width_convergence :
    let m : ℕ := 10 ^ 20
    let ξ : I := ⟨1 / 2, by constructor <;> norm_num⟩
    let η : ℝ := 1 / 100000
    let κ : ℝ := 1
    let R : ℝ := 1 / 4096
    let lam0 : ℝ := 1 / 8
    let δ_prob : ℝ := 1 / 2
    let t_lm := Real.log (12 * (m : ℝ) / δ_prob)
    let Brow := 2 * κ ^ 2 * (2 + 2 * t_lm)
    let M₀_ub := ((ξ : ℝ) ^ 2 * κ ^ 2 / (2 * 2) + 1 ^ 2) * 2 / (δ_prob / 12)
    1 - δ_prob ≤
      (((weightInitMeasure m 2 κ).prod (secondLayerInitMeasure m 2)).prod
        (maskSeqMeasure 2 2 m ξ)).real
        {q | GoodInitCond (by decide : 0 < 2) ξ witnessX witnessY κ R Brow lam0 M₀_ub
            q.1.1 q.1.2 ∧
          q.2 ∈ trajBallEvent 2 2 η q.1.2 witnessX witnessY q.1.1 witnessDelay R 2} :=
  (witness_joint_width_both (10 ^ 20) rfl ⟨1 / 2, by constructor <;> norm_num⟩ rfl
    (1 / 100000) 1 (1 / 4096) (1 / 8) (1 / 2) rfl rfl rfl rfl rfl).1

/-- Concrete non-vacuity witness for `prob_init_convergence_and_traj_of_width` at
$m = 10^{20}, T = 2$ (with $\delta_0 = 0, \delta_1 = 1$) and $\delta_{\mathrm{prob}} = 1/2$,
simultaneously exhibiting `GoodInitCond`, trajectory-ball confinement with mask probability at least
$3/4$, and the geometric MSE convergence bound for all $t \le 2$. -/
theorem witness_init_convergence_and_traj :
    let m : ℕ := 10 ^ 20
    let ξ : I := ⟨1 / 2, by constructor <;> norm_num⟩
    let η : ℝ := 1 / 100000
    let κ : ℝ := 1
    let R : ℝ := 1 / 4096
    let lam0 : ℝ := 1 / 8
    let δ_prob : ℝ := 1 / 2
    let t_lm := Real.log (12 * (m : ℝ) / δ_prob)
    let Brow := 2 * κ ^ 2 * (2 + 2 * t_lm)
    let M₀_ub := ((ξ : ℝ) ^ 2 * κ ^ 2 / (2 * 2) + 1 ^ 2) * 2 / (δ_prob / 12)
    1 - δ_prob / 2 ≤
      ((weightInitMeasure m 2 κ).prod (secondLayerInitMeasure m 2)).real
        {ω | GoodInitCond (by decide : 0 < 2) ξ witnessX witnessY κ R Brow lam0 M₀_ub
            ω.1 ω.2 ∧
          1 - δ_prob / 2 ≤ (maskSeqMeasure 2 2 m ξ).real
            (trajBallEvent 2 2 η ω.2 witnessX witnessY ω.1 witnessDelay R 2) ∧
          ∀ t ≤ 2,
            ∫ Ms, (trajBallEvent 2 2 η ω.2 witnessX witnessY ω.1 witnessDelay R t).indicator
              (fun Ms ↦ mseLoss (ξ : ℝ) ω.2 witnessX witnessY
                (asyncDropFreshTrajectory η ω.2 witnessX witnessY ω.1 (extendMasks Ms)
                  witnessDelay t)) Ms ∂(maskSeqMeasure 2 2 m ξ) ≤
            (1 - (ξ : ℝ) * activeProb (ξ : ℝ) 2 * η * lam0 / 4) ^ t * M₀_ub +
              asyncDropNeighborhood m 2 2 2 1 (ξ : ℝ) η κ R Brow lam0} :=
  (witness_joint_width_both (10 ^ 20) rfl ⟨1 / 2, by constructor <;> norm_num⟩ rfl
    (1 / 100000) 1 (1 / 4096) (1 / 8) (1 / 2) rfl rfl rfl rfl rfl).2

/-- Non-trivial witness instantiations of `prob_trajBallEvent_eq_one_of_fullKeep_sync` (exact
probability $1$ on $m = 16 \cdot 10^{12}$ with balanced second-layer weights) and
`prob_trajBallEvent_ge_of_markov` (on `goodInitCond_witness`). -/
theorem witness_fullKeep_sync_and_markov :
    (let m : ℕ := 16 * 10 ^ 12
     let a_bal : Fin m → Fin 2 → ℝ := fun r _ ↦
       if r.val < 8 * 10 ^ 12 then 1 / (2 * Real.sqrt m) else -(1 / (2 * Real.sqrt m))
     (maskSeqMeasure 2 2 m (1 : I)).real
       (trajBallEvent 2 2 (1 / 100000) a_bal witnessX witnessY (witnessW0 m) (fun _ ↦ 0)
         (1 / 4096) 2) = 1) ∧
    (let ξ : I := ⟨1 / 2, by constructor <;> norm_num⟩
     let a := canonicalSecondLayerWeight 16 2
     let W₀ := witnessW0 16
     let R : ℝ := 1 / 4096
     let η : ℝ := 1 / 100000
     let lam0 : ℝ := 1 / 8
     1 - (2 * (16 : ℝ) / R) *
         ((8 * Real.sqrt 2 / ((ξ : ℝ) * lam0)) * Real.sqrt ((2 : ℝ) / 16) *
             Real.sqrt (mseLoss (ξ : ℝ) a witnessX witnessY W₀) +
           (2 : ℝ) * η * Real.sqrt ((2 : ℝ) / 16) *
             (Real.sqrt (activeProb (ξ : ℝ) 2 * surrogatePredVarBound 16 2 2 (ξ : ℝ) 1 R 1) +
               activeProb (ξ : ℝ) 2 *
                 Real.sqrt (asyncDropNeighborhood 16 2 2 2 1 (ξ : ℝ) η 1 R 1 lam0))) ≤
       (maskSeqMeasure 2 2 16 ξ).real (trajBallEvent 2 2 η a witnessX witnessY W₀ witnessDelay
         R 2)) := by
  constructor
  · dsimp only
    set m : ℕ := 16 * 10 ^ 12
    let a_bal : Fin m → Fin 2 → ℝ := fun r _ ↦
      if r.val < 8 * 10 ^ 12 then 1 / (2 * Real.sqrt m) else -(1 / (2 * Real.sqrt m))
    have hm_pos : 0 < m := by positivity
    have hsm : Real.sqrt m = 4 * 10 ^ 6 := by
      have hm_eq : (m : ℝ) = (4 * 10 ^ 6) ^ 2 := by dsimp only [m]; norm_num
      rw [hm_eq, Real.sqrt_sq (by positivity)]
    have ha_bal : IsSecondLayerWeight a_bal := fun r _ ↦ by
      dsimp only [a_bal]; split_ifs <;> [left; right] <;> norm_num
    have hflip : ∀ (i : Fin 2) (j : Fin 2),
        ((actFlipSet (witnessX i j) (1 / 4096) (witnessW0 m)).card : ℝ) ≤
          3 * (m : ℝ) * (1 : ℝ)⁻¹ * (1 / 4096) := fun i j ↦ by
      have hempty : actFlipSet (witnessX i j) (1 / 4096) (witnessW0 m) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro r hr
        rw [mem_actFlipSet, actChangeEvent_iff] at hr
        rcases hr with ⟨_, hxne, ⟨_, hlt⟩ | ⟨hlt, _⟩⟩ <;> fin_cases i <;> fin_cases j
        · change ⟪witnessX 0 0, witnessW0 m r⟫ < 1 / 4096 * ‖witnessX 0 0‖ at hlt
          rw [(witnessX_inner_W0 m r).1, norm_witnessX_00, mul_one] at hlt; linarith
        · exact hxne (by simpa using witnessX_01)
        · change ⟪witnessX 1 0, witnessW0 m r⟫ < 1 / 4096 * ‖witnessX 1 0‖ at hlt
          rw [(witnessX_inner_W0 m r).2.1, norm_witnessX_10, mul_one] at hlt; linarith
        · exact hxne (by simpa using witnessX_11)
        · change ⟪witnessX 0 0, witnessW0 m r⟫ < 0 at hlt
          rw [(witnessX_inner_W0 m r).1] at hlt; linarith
        · exact hxne (by simpa using witnessX_01)
        · change ⟪witnessX 1 0, witnessW0 m r⟫ < 0 at hlt
          rw [(witnessX_inner_W0 m r).2.1] at hlt; linarith
        · exact hxne (by simpa using witnessX_11)
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
    have hntk : ∀ W : Fin m → EuclideanSpace ℝ (Fin 2),
        (∀ r : Fin m, ‖W r - witnessW0 m r‖ ≤ 1 / 4096) →
        (1 / 8 : ℝ) / 2 ≤
          (ntkMatrix_isHermitian a_bal witnessX W).eigenvalues₀ ⟨2 - 1, by decide⟩ :=
      fun W hW ↦ by
      have hact_pos : ∀ (i : Fin 2) (r : Fin m), actInd (witnessX i 0) (W r) = 1 := fun i r ↦ by
        refine actInd_of_nonneg ?_
        have hsub : |⟪witnessX i 0, W r - witnessW0 m r⟫| ≤ 1 / 4096 := by
          refine (abs_real_inner_le_norm _ _).trans ?_
          have hn1 : ‖witnessX i 0‖ = 1 := by
            fin_cases i
            · simpa using norm_witnessX_00
            · simpa using norm_witnessX_10
          rw [hn1, one_mul]
          exact hW r
        have hin0 : ⟪witnessX i 0, witnessW0 m r⟫ = 1 / 4 := by
          fin_cases i
          · simpa using (witnessX_inner_W0 m r).1
          · simpa using (witnessX_inner_W0 m r).2.1
        have hdiff : ⟪witnessX i 0, W r⟫ = ⟪witnessX i 0, witnessW0 m r⟫ +
            ⟪witnessX i 0, W r - witnessW0 m r⟫ := by rw [inner_sub_right]; ring
        linarith [(abs_le.mp hsub).1]
      have ha_sq : ∀ r : Fin m, ∀ j j' : Fin 2, a_bal r j * a_bal r j' = 1 / (4 * (m : ℝ)) :=
        fun r j j' ↦ by
        have hsq : (1 / (2 * Real.sqrt m)) ^ 2 = 1 / (4 * (m : ℝ)) := by
          rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]; norm_num
        dsimp only [a_bal]
        split_ifs <;> nlinarith [hsq]
      have hmat_eq :
          ntkMatrix a_bal witnessX W = Matrix.diagonal (fun _ : Fin 2 ↦ (1 / 4 : ℝ)) := by
        ext i i'
        rw [ntkMatrix_apply, Matrix.diagonal_apply]
        have hterm : ∀ r : Fin m, ∑ j : Fin 2, ∑ j' : Fin 2,
            a_bal r j * a_bal r j' * ⟪witnessX i j, witnessX i' j'⟫ *
              actInd (witnessX i j) (W r) * actInd (witnessX i' j') (W r) =
            if i = i' then 1 / (4 * (m : ℝ)) else 0 := fun r ↦ by
          fin_cases i <;> fin_cases i'
          · split_ifs with h
            · simp_rw [Fin.sum_univ_two, ha_sq]
              have hnn : ⟪witnessX 0 0, witnessX 0 0⟫ = 1 := by
                rw [real_inner_self_eq_norm_sq, norm_witnessX_00, one_pow]
              simp only [Fin.zero_eta, witnessX_01, inner_zero_left, inner_zero_right, mul_zero,
                zero_mul, add_zero, hnn, hact_pos 0 r, mul_one]
            · exact absurd rfl h
          · have horth : ⟪witnessX 0 0, witnessX 1 0⟫ = 0 := by
              rw [witnessX_00, witnessX_10, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
            change _ = 0
            simp [Fin.sum_univ_two, witnessX_01, witnessX_11, horth]
          · have horth : ⟪witnessX 1 0, witnessX 0 0⟫ = 0 := by
              rw [witnessX_10, witnessX_00, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
            change _ = 0
            simp [Fin.sum_univ_two, witnessX_01, witnessX_11, horth]
          · split_ifs with h
            · simp_rw [Fin.sum_univ_two, ha_sq]
              have hnn : ⟪witnessX 1 0, witnessX 1 0⟫ = 1 := by
                rw [real_inner_self_eq_norm_sq, norm_witnessX_10, one_pow]
              simp only [Fin.mk_one, witnessX_11, inner_zero_left, inner_zero_right, mul_zero,
                zero_mul, add_zero, hnn, hact_pos 1 r, mul_one]
            · exact absurd rfl h
        simp_rw [hterm]
        split_ifs
        · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
          field_simp [hm_ne]
        · simp
      have hdiag := Matrix.le_eigenvalues₀_last_diagonal (d := fun _ : Fin 2 ↦ (1 / 4 : ℝ))
        (c := 1 / 4) (fun _ ↦ le_rfl)
      simp only [Fintype.card_fin] at hdiag
      have hev := eigenvalues₀_congr (ntkMatrix_isHermitian a_bal witnessX W)
        (Matrix.isHermitian_diagonal _) hmat_eq ⟨2 - 1, by decide⟩
      linarith [hdiag, hev]
    have hfrob0 : weightsFrobNorm (witnessW0 m) ≤
        1 * Real.sqrt (2 * m * 2) - Real.sqrt m * (1 / 4096) := by
      have hw_sq : ∀ r : Fin m, ‖witnessW0 m r‖ ^ 2 = 1 / 8 := fun r ↦ by
        rw [EuclideanSpace.norm_sq_eq]; simp [witnessW0, Fin.sum_univ_two]; norm_num
      rw [weightsFrobNorm_def]
      simp_rw [hw_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsq : Real.sqrt ((m : ℝ) * (1 / 8)) ≤ Real.sqrt m := by
        refine Real.sqrt_le_sqrt ?_
        linarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
      have h2md : Real.sqrt (2 * (m : ℝ) * 2) = 2 * Real.sqrt m := by
        rw [show 2 * (m : ℝ) * 2 = 2 ^ 2 * (m : ℝ) by ring, Real.sqrt_mul (by positivity),
          Real.sqrt_sq zero_le_two]
      have hsm0 : 0 ≤ Real.sqrt m := Real.sqrt_nonneg m
      rw [one_mul, h2md]
      have hmul_le : Real.sqrt m * (1 / 4096) ≤ Real.sqrt m :=
        mul_le_of_le_one_right hsm0 (by norm_num)
      linarith [hsq, hmul_le]
    have hinner : ∑ r : Fin m, ∑ i : Fin 2, ∑ j : Fin 2, ⟪witnessX i j, witnessW0 m r⟫ ^ 2 ≤
        2 * m * 2 * 2 * 1 ^ 2 - m * 2 * 2 * (1 / 4096) ^ 2 := by
      have hterm : ∀ r : Fin m,
          ∑ i : Fin 2, ∑ j : Fin 2, ⟪witnessX i j, witnessW0 m r⟫ ^ 2 = 1 / 8 := fun r ↦ by
        simp [Fin.sum_univ_two, (witnessX_inner_W0 m r).1, (witnessX_inner_W0 m r).2.1,
          (witnessX_inner_W0 m r).2.2.1, (witnessX_inner_W0 m r).2.2.2]
        norm_num
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
    have hrow : ∀ r : Fin m, ‖witnessW0 m r‖ ^ 2 ≤ 1 := fun r ↦ by
      rw [EuclideanSpace.norm_sq_eq]; simp [witnessW0, Fin.sum_univ_two]; norm_num
    have hpred0 : ∀ i : Fin 2, predVec 1 a_bal witnessX (witnessW0 m) i = 0 := fun i ↦ by
      rw [predVec_apply, scaledCnnOutput_def, cnnOutput_def, one_mul]
      have hrow_sum : ∀ r : Fin m, ∑ j : Fin 2, a_bal r j * relu ⟪witnessX i j, witnessW0 m r⟫ =
          if r.val < 8 * 10 ^ 12 then 1 / (8 * Real.sqrt m) else -(1 / (8 * Real.sqrt m)) := by
        intro r
        have hi0 : ⟪witnessX i 0, witnessW0 m r⟫ = 1 / 4 := by
          fin_cases i
          · exact (witnessX_inner_W0 m r).1
          · exact (witnessX_inner_W0 m r).2.1
        have hi1 : ⟪witnessX i 1, witnessW0 m r⟫ = 0 := by
          fin_cases i
          · exact (witnessX_inner_W0 m r).2.2.1
          · exact (witnessX_inner_W0 m r).2.2.2
        rw [Fin.sum_univ_two, hi0, hi1, relu_of_nonneg (by norm_num), relu_of_nonneg le_rfl,
          mul_zero, add_zero]
        dsimp only [a_bal]
        split_ifs <;> ring
      simp_rw [hrow_sum]
      have hcard_lt : ((Finset.univ : Finset (Fin m)).filter (fun r ↦ r.val < 8 * 10 ^ 12)).card =
          8 * 10 ^ 12 := by
        have himg : ((Finset.univ : Finset (Fin m)).filter
            (fun r ↦ r.val < 8 * 10 ^ 12)).image Fin.val = Finset.range (8 * 10 ^ 12) := by
          ext k
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          refine ⟨by rintro ⟨r, hr, rfl⟩; exact hr, fun hk ↦ ?_⟩
          have hm_eq : m = 16 * 10 ^ 12 := rfl
          have hkm : k < m := lt_trans hk (by rw [hm_eq]; norm_num)
          exact ⟨⟨k, hkm⟩, hk, Fin.val_mk _⟩
        calc
          ((Finset.univ : Finset (Fin m)).filter (fun r ↦ r.val < 8 * 10 ^ 12)).card
            = (((Finset.univ : Finset (Fin m)).filter
                (fun r ↦ r.val < 8 * 10 ^ 12)).image Fin.val).card :=
                (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ = (Finset.range (8 * 10 ^ 12)).card := by rw [himg]
          _ = 8 * 10 ^ 12 := Finset.card_range _
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcard_lt]
      have hcard_ge : ((Finset.univ : Finset (Fin m)).filter
          (fun r ↦ ¬ r.val < 8 * 10 ^ 12)).card = 8 * 10 ^ 12 := by
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
          (p := fun r ↦ r.val < 8 * 10 ^ 12)
        rw [hcard_lt, Finset.card_univ, Fintype.card_fin] at htot
        have hm_eq : m = 16 * 10 ^ 12 := rfl
        omega
      rw [hcard_ge]
      simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
      ring
    have hnorm_diff : ‖predVec 1 a_bal witnessX (witnessW0 m) - witnessY‖ = Real.sqrt 2 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      change Real.sqrt (‖predVec 1 a_bal witnessX (witnessW0 m) 0 - witnessY 0‖ ^ 2 +
        ‖predVec 1 a_bal witnessX (witnessW0 m) 1 - witnessY 1‖ ^ 2) = Real.sqrt 2
      rw [hpred0 0, hpred0 1]
      simp [witnessY]
      norm_num
    have hs2 : Real.sqrt 2 ≤ 1.5 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hfull_ball : (6 * Real.sqrt ((2 : ℝ) / m) / (1 / 8)) *
        ‖predVec 1 a_bal witnessX (witnessW0 m) - witnessY‖ ≤ (1 / 4096) / 2 := by
      rw [hnorm_diff, Real.sqrt_div zero_le_two, hsm]
      ring_nf
      rw [Real.sq_sqrt zero_le_two]
      norm_num
    have hflip_bd : 6 * ((2 : ℕ) : ℝ) * Real.sqrt 2 * ((3 * (m : ℝ) * (1 : ℝ)⁻¹ * (1 / 4096)) / m) ≤
        (1 / 8 : ℝ) / 8 := by
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      rw [show 6 * ((2 : ℕ) : ℝ) * Real.sqrt 2 * ((3 * (m : ℝ) * (1 : ℝ)⁻¹ * (1 / 4096)) / m) =
        (9 / 1024 : ℝ) * Real.sqrt 2 by field_simp [hm_ne]; ring]
      nlinarith [hs2]
    have hball_eta : (1 / 100000 : ℝ) * (2 * ((2 : ℕ) : ℝ) * 1 +
        ((2 : ℕ) : ℝ) / Real.sqrt m * 1) ≤ (1 / 4096) / 2 := by
      rw [hsm]; norm_num
    exact prob_trajBallEvent_eq_one_of_fullKeep_sync (S := 2) (T := 2) (by decide) hm_pos
      (by decide) ha_bal witnessPatchedAssump.patch_norm_le_one witnessPatchedAssump.C_nonneg
      witnessPatchedAssump.label_bound zero_le_one (by norm_num) zero_le_one
      (by positivity) (by norm_num) (by norm_num) infNtk_eigenvalues₀_witnessX
      hflip_bd (by norm_num) hball_eta hfrob0 (by simpa using hinner) hrow hflip hntk
      hfull_ball le_rfl
  · dsimp only
    set ξ : I := ⟨1 / 2, by constructor <;> norm_num⟩
    have hG := goodInitCond_witness
    have hs2 : Real.sqrt 2 ≤ 1.5 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hflip_bd : 6 * ((2 : ℕ) : ℝ) * Real.sqrt 2 *
        ((3 * (16 : ℝ) * (1 : ℝ)⁻¹ * (1 / 4096)) / 16) ≤ (1 / 8 : ℝ) / 8 := by
      nlinarith [hs2]
    have hs16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hball_eta :
        (1 / 100000 : ℝ) * (2 * ((2 : ℕ) : ℝ) * 1 + ((2 : ℕ) : ℝ) / Real.sqrt 16 * 1) ≤
          (1 / 4096) / 2 := by
      rw [hs16]; norm_num
    simpa only [Nat.cast_ofNat] using prob_trajBallEvent_ge_of_markov (T := 2) (E := 1) ξ
      (by decide) (by decide) (by decide) (by dsimp only [ξ]; norm_num) (by norm_num)
      hG.1 witnessPatchedAssump.patch_norm_le_one witnessPatchedAssump.C_nonneg
      witnessPatchedAssump.label_bound witnessDelay zero_le_one (by norm_num) zero_le_one
      (by positivity) (by norm_num) infNtk_eigenvalues₀_witnessX witnessDelay_bounded hflip_bd
      (by norm_num) hball_eta hG.2.2.2.1 (by simpa using hG.2.2.2.2.1) hG.2.2.2.2.2.1 hG.2.1
      hG.2.2.1

end

end Papers.arxiv_2210_16105
