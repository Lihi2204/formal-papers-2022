module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Mishchenko, Francis Bach,
   Mathieu Even, Blake Woodworth, "Asynchronous SGD Beats Minibatch SGD Under Arbitrary Delays",
   arXiv:2206.07638, https://arxiv.org/abs/2206.07638. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07638.SmoothConvex
public import Papers.arxiv_2206_07638.SmoothStronglyConvex
public import Papers.arxiv_2206_07638.QuadraticWitness

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Initial Distance Variance Exponent Counterexample (`B` vs `B^2`)

Provides concrete non-degenerate counterexamples over `EuclideanSpace ℝ (Fin 2)` showing that
replacing the quadratic initial-distance condition `𝔼 ‖x_0 - x^*‖^2 ≤ B^2` (used throughout §1.5
and Appendix D.1/D.2) by the linear condition `𝔼 ‖x_0 - x^*‖^2 ≤ B` printed in Theorem 3
(`submission.tex`, line 422) falsifies both Theorem 3.1 and
Theorem 3.2 for arbitrarily small `B ∈ (0, 1)`.

## Main declarations

- `Papers.arxiv_2206_07638.not_smooth_convex_suboptimality_of_linear_B`: counterexample to the
  literal linear-`B` reading of Theorem 3.1.
- `Papers.arxiv_2206_07638.not_smooth_strongly_convex_suboptimality_of_linear_B`: counterexample
  to the literal linear-`B` reading of Theorem 3.2.

## Source correspondence

Read against `submission.tex` (`arXiv:2206.07638`):
- Section 4, Theorem 3 (, line 422 vs. lines 209, 757, 864, 952, 1057):
  `not_smooth_convex_suboptimality_of_linear_B`,
  `not_smooth_strongly_convex_suboptimality_of_linear_B`.
-/

public section

open MeasureTheory ProbabilityTheory Finset BigOperators
open scoped RealInnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2206_07638

private abbrev InitSampleSpace : Type := Option (ℕ × Fin 2) → Bool

private noncomputable def initHalfCoin : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private instance instIsProbabilityMeasureInitHalfCoin :
    IsProbabilityMeasure initHalfCoin := by
  constructor
  change ((1 / 2 : ℝ≥0∞) • Measure.dirac true +
    (1 / 2 : ℝ≥0∞) • Measure.dirac false) Set.univ = 1
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

private lemma integral_initHalfCoin {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (f : Bool → F) :
    ∫ b, f b ∂initHalfCoin = (1 / 2 : ℝ) • f true + (1 / 2 : ℝ) • f false := by
  have ht : Integrable f (Measure.dirac true) := integrable_dirac (by simp)
  have hf : Integrable f (Measure.dirac false) := integrable_dirac (by simp)
  have hhalf_ne : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  unfold initHalfCoin
  rw [integral_add_measure (ht.smul_measure hhalf_ne) (hf.smul_measure hhalf_ne),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  have htoReal : ((1 / 2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by norm_num
  rw [htoReal]

private noncomputable def initProb : Measure InitSampleSpace :=
  Measure.infinitePi (fun _ : Option (ℕ × Fin 2) ↦ initHalfCoin)

private instance instIsProbabilityMeasureInitProb : IsProbabilityMeasure initProb := by
  unfold initProb; infer_instance

private noncomputable local instance instMeasurableSpaceInit :
    MeasurableSpace (EuclideanSpace ℝ (Fin 2)) :=
  borel (EuclideanSpace ℝ (Fin 2))

private local instance instBorelSpaceInit :
    BorelSpace (EuclideanSpace ℝ (Fin 2)) := ⟨rfl⟩

private noncomputable def initE0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
private noncomputable def initE1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)

private lemma norm_initE0 : ‖initE0‖ = 1 := by simp [initE0]
private lemma norm_initE1 : ‖initE1‖ = 1 := by simp [initE1]

private lemma inner_initE0_self : ⟪initE0, initE0⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_initE0, one_pow]

private lemma inner_initE1_initE0 : ⟪initE1, initE0⟫ = 0 := by
  simp only [initE0, initE1, EuclideanSpace.inner_single_left, PiLp.single_apply, Fin.isValue,
    one_ne_zero, ↓reduceIte, mul_zero]

private noncomputable def initRadSign (b : Bool) : ℝ :=
  if b then 1 else -1

private lemma initRadSign_sq (b : Bool) : (initRadSign b) ^ 2 = 1 := by
  cases b <;> norm_num [initRadSign]

private noncomputable def initWorkerSchedule (k : ℕ) : Fin 2 :=
  if k % 2 = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩

private lemma integrable_finset_sum_init {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private noncomputable def mkInitQuadModel (B σ : ℝ) (_hB : 0 < B) (hσ : 0 < σ)
    (stepRule : (ℕ → Fin 2) → ℕ → ℝ) (stepBound : ℝ)
    (hstep_m : ∀ k, Measurable (fun w : ℕ → Fin 2 ↦ stepRule w k))
    (hstep_nn : ∀ w k, 0 ≤ stepRule w k)
    (hstep_le : ∀ w k, stepRule w k ≤ stepBound) :
    AsyncSGDModel InitSampleSpace Bool (EuclideanSpace ℝ (Fin 2)) initProb 2 :=
  let xInit : EuclideanSpace ℝ (Fin 2) := Real.sqrt B • initE0
  let gradSample : EuclideanSpace ℝ (Fin 2) × Bool → EuclideanSpace ℝ (Fin 2) :=
    fun pz ↦ pz.1 + (σ * initRadSign pz.2) • initE1
  have hindep_coord :
      iIndepFun (fun idx : Option (ℕ × Fin 2) ↦ fun ω : InitSampleSpace ↦ ω idx) initProb := by
    simpa [initProb] using
      (ProbabilityTheory.iIndepFun_infinitePi
        (P := fun _ : Option (ℕ × Fin 2) ↦ initHalfCoin)
        (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id))
  have hdelay_indep :
      IsDelayIndependent initProb (fun _ : InitSampleSpace ↦ initWorkerSchedule)
        (fun _ : InitSampleSpace ↦ xInit)
        (fun j m (ω : InitSampleSpace) ↦ ω (some (j, m))) := by
    rw [isDelayIndependent_iff]
    refine iIndep_of_iIndep_of_le hindep_coord fun idx ↦ ?_
    cases idx with
    | none =>
      intro s hs; rcases hs with ⟨t, _, rfl⟩
      by_cases hmem : (xInit, initWorkerSchedule) ∈ t
      · exact ⟨Set.univ, MeasurableSet.univ, by ext ω; simp [hmem]⟩
      · exact ⟨∅, MeasurableSet.empty, by ext ω; simp [hmem]⟩
    | some _ => exact le_rfl
  have hmap_xi : ∀ (j : ℕ) (m : Fin 2),
      initProb.map (fun ω : InitSampleSpace ↦ ω (some (j, m))) = initHalfCoin :=
    fun j m ↦
      Measure.infinitePi_map_eval (fun _ : Option (ℕ × Fin 2) ↦ initHalfCoin) (some (j, m))
  have hrad_cont : Continuous (fun pz : EuclideanSpace ℝ (Fin 2) × Bool ↦ σ * initRadSign pz.2) :=
    continuous_const.mul ((continuous_of_discreteTopology (f := initRadSign)).comp continuous_snd)
  { worker := fun _ ↦ initWorkerSchedule
    stepRule := stepRule
    stepBound := stepBound
    x₀ := fun _ ↦ xInit
    ξ := fun j m ω ↦ ω (some (j, m))
    gradSample := gradSample
    gradF := id
    σ := σ
    lipBound := 2
    worker_measurable := measurable_const
    stepRule_measurable := hstep_m
    stepRule_nonneg := hstep_nn
    stepRule_le := hstep_le
    x₀_stronglyMeasurable := stronglyMeasurable_const
    x₀_memLp := memLp_const xInit
    ξ_measurable := fun j m ↦ measurable_pi_apply (some (j, m))
    delay_indep := hdelay_indep
    gradSample_stronglyMeasurable :=
      (continuous_fst.add (hrad_cont.smul continuous_const)).stronglyMeasurable
    gradF_stronglyMeasurable := continuous_id.stronglyMeasurable
    σ_nonneg := hσ.le
    lipBound_nonneg := by norm_num
    gradF_norm_le := fun x ↦ by change ‖x‖ ≤ 2 * (1 + ‖x‖); linarith [norm_nonneg x]
    gradSample_slice_integrable := fun j m x ↦ by rw [hmap_xi j m]; exact Integrable.of_finite
    gradSample_unbiased := fun j m x ↦ by
      rw [hmap_xi j m, integral_initHalfCoin]
      simp only [gradSample, initRadSign, ↓reduceIte, Bool.false_eq_true, mul_one, mul_neg]
      ext i; simp; ring
    gradSample_variance_le := fun j m x ↦ by
      rw [hmap_xi j m]
      refine ⟨Integrable.of_finite, ?_⟩
      rw [integral_initHalfCoin]
      have hdiff : ∀ b : Bool, ‖gradSample (x, b) - id x‖ ^ 2 = σ ^ 2 := fun b ↦ by
        have hsub : gradSample (x, b) - id x = (σ * initRadSign b) • initE1 := by
          simp [gradSample]
        rw [hsub, norm_smul, norm_initE1, mul_one, Real.norm_eq_abs, sq_abs, mul_pow,
          initRadSign_sq, mul_one]
      rw [hdiff true, hdiff false]; ring_nf; exact le_rfl }

private lemma quadObj_hasLipschitzGrad :
    TauCeti.HasLipschitzGrad (1 : ℝ) quadObj id := by
  have h1 : TauCeti.HasLipschitzGrad (1 : ℝ) (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2)
      id := TauCeti.hasLipschitzGrad_half_norm_sq
  rwa [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2) = quadObj from
    funext fun x ↦ (quadObj_def x).symm] at h1

private lemma quadObj_strongConvexOn :
    StrongConvexOn Set.univ (1 : ℝ) quadObj := by
  rw [StrongConvexOn]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [quadObj_def, smul_eq_mul]
  have hpar : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
    have hx : ‖a • x + b • y‖ ^ 2 =
        a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫ + b ^ 2 * ‖y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, RCLike.conj_to_real]
      ring
    have hxy : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2 := norm_sub_sq_real x y
    have hb_eq : b = 1 - a := by linarith
    rw [hx, hxy, hb_eq]; ring
  linarith [hpar]

private lemma quadObj_isMinOn_zero :
    IsMinOn quadObj Set.univ (0 : EuclideanSpace ℝ (Fin 2)) := fun x _ ↦ by
  change quadObj 0 ≤ quadObj x
  rw [quadObj_def, quadObj_def]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
  positivity

private lemma init_norm_sq_integral {B σ : ℝ} (hB : 0 < B) (hσ : 0 < σ)
    (stepRule : (ℕ → Fin 2) → ℕ → ℝ) (stepBound : ℝ)
    (hstep_m : ∀ k, Measurable (fun w : ℕ → Fin 2 ↦ stepRule w k))
    (hstep_nn : ∀ w k, 0 ≤ stepRule w k)
    (hstep_le : ∀ w k, stepRule w k ≤ stepBound) :
    let S := mkInitQuadModel B σ hB hσ stepRule stepBound hstep_m hstep_nn hstep_le
    ∫ ω, ‖S.x₀ ω - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ∂initProb = B := by
  intro S
  have hpt : ∀ ω, ‖S.x₀ ω - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = B := fun ω ↦ by
    change ‖Real.sqrt B • initE0 - 0‖ ^ 2 = B
    rw [sub_zero, norm_smul, norm_initE0, mul_one, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt hB.le]
  simp_rw [hpt]
  rw [integral_const, probReal_univ, one_smul]

private lemma mkInitQuadModel_iter_inner_ge_bound {B σ b : ℝ} (hB : 0 < B) (hσ : 0 < σ)
    (hb_nn : 0 ≤ b) (hb_le : b ≤ 1 / 8)
    (stepRule : (ℕ → Fin 2) → ℕ → ℝ) (stepBound : ℝ)
    (hstep_m : ∀ k, Measurable (fun w : ℕ → Fin 2 ↦ stepRule w k))
    (hstep_nn : ∀ w k, 0 ≤ stepRule w k)
    (hstep_le : ∀ w k, stepRule w k ≤ stepBound)
    (hstep_b : ∀ k, stepRule initWorkerSchedule k ≤ b) (ω : InitSampleSpace) :
    let S := mkInitQuadModel B σ hB hσ stepRule stepBound hstep_m hstep_nn hstep_le
    ∀ (k : ℕ), k ≤ 6 → (1 - (k : ℝ) * b) * Real.sqrt B ≤ ⟪S.x k ω, initE0⟫ ∧
      ⟪S.x k ω, initE0⟫ ≤ Real.sqrt B := by
  intro S k
  have hsqrt_nn : 0 ≤ Real.sqrt B := Real.sqrt_nonneg B
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    rcases k with _ | k
    · have h0 : ⟪S.x 0 ω, initE0⟫ = Real.sqrt B := by
        rw [S.x_zero]; change ⟪Real.sqrt B • initE0, initE0⟫ = Real.sqrt B
        rw [inner_smul_left, inner_initE0_self, starRingEnd_apply, star_trivial, mul_one]
      rw [h0, Nat.cast_zero, zero_mul, sub_zero, one_mul]
      exact ⟨le_rfl, le_rfl⟩
    · set m := S.worker ω (k + 1)
      set p := prevIter (S.worker ω) (k + 1) m
      have hp_lt : p < k + 1 := prevIter_lt (S.worker ω) (Nat.succ_pos k) m
      have hrec : S.x (k + 1) ω = S.x k ω - S.stepRule (S.worker ω) (k + 1) •
          S.gradSample (S.x p ω, S.ξ p m ω) := by
        rw [S.x_def (k + 1) ω, asyncSGDIter_succ, ← S.x_def k ω, S.toHetero_oracle,
          ← S.x_def p ω]
      have hinner : ⟪S.x (k + 1) ω, initE0⟫ = ⟪S.x k ω, initE0⟫ -
          S.stepRule (S.worker ω) (k + 1) * ⟪S.x p ω, initE0⟫ := by
        rw [hrec, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial]
        have hgrad : ⟪S.gradSample (S.x p ω, S.ξ p m ω), initE0⟫ = ⟪S.x p ω, initE0⟫ := by
          change ⟪S.x p ω + (σ * initRadSign (ω (some (p, m)))) • initE1, initE0⟫ = _
          rw [inner_add_left, inner_smul_left, inner_initE1_initE0, mul_zero, add_zero]
        rw [hgrad]
      have hk_ih := ih k (Nat.lt_succ_self k) (by omega)
      have hp_ih := ih p hp_lt (by omega)
      have hp_cast : (p : ℝ) ≤ 5 := by exact_mod_cast (show p ≤ 5 by omega)
      have hp_nn : 0 ≤ ⟪S.x p ω, initE0⟫ := by
        have hpb : 0 ≤ 1 - (p : ℝ) * b := by nlinarith
        exact (mul_nonneg hpb hsqrt_nn).trans hp_ih.1
      have hstep_val_nn : 0 ≤ S.stepRule (S.worker ω) (k + 1) := S.stepRule_nonneg _ _
      have hstep_val_le : S.stepRule (S.worker ω) (k + 1) ≤ b := hstep_b (k + 1)
      constructor
      · have hmul : S.stepRule (S.worker ω) (k + 1) * ⟪S.x p ω, initE0⟫ ≤ b * Real.sqrt B :=
          mul_le_mul hstep_val_le hp_ih.2 hp_nn hb_nn
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [hinner, hcast]
        linarith [hk_ih.1, hmul]
      · have hprod_nn : 0 ≤ S.stepRule (S.worker ω) (k + 1) * ⟪S.x p ω, initE0⟫ :=
          mul_nonneg hstep_val_nn hp_nn
        rw [hinner]
        linarith [hk_ih.2, hprod_nn]

private lemma quadObj_sub_ge_of_inner_ge {x : EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (hc : 0 ≤ c) (hinner : c ≤ ⟪x, initE0⟫) :
    c ^ 2 / 2 ≤ quadObj x - quadObj (0 : EuclideanSpace ℝ (Fin 2)) := by
  have hq0 : quadObj (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
    rw [quadObj_def]; simp
  have hcs : c ≤ ‖x‖ := by
    have h1 := real_inner_le_norm x initE0
    rw [norm_initE0, mul_one] at h1
    exact hinner.trans h1
  have hsq := pow_le_pow_left₀ hc hcs 2
  rw [hq0, sub_zero, quadObj_def]
  linarith

/-- **Source-errata counterexample (`README.md#formalization-notes`, Item 3 — Theorem 3.1)**:
in `submission.tex` (line 422), Theorem 3 prints
`B ≥ 𝔼 ‖x_0 - x^*‖^2`, whereas §1.5 and Appendix D.1 use `𝔼 ‖x_0 - x^*‖^2 ≤ B^2`.
On `EuclideanSpace ℝ (Fin 2)` with `F(x) = ‖x‖^2 / 2` (`L = 1`, `M = K = 2`, `x^* = 0`,
`x_0 = √B • e_0` so `𝔼 ‖x_0 - x^*‖^2 = B ≤ B`, and orthogonal Rademacher noise `σ = B`),
for any constant `c₁ : ℝ`, choosing `B ∈ (0, 1)` sufficiently small yields
`𝔼[F(x̃_K) - F^*] ≥ (9 / 32) B > c₁ (2 L B^2 / K + σ B / √K)`. -/
theorem not_smooth_convex_suboptimality_of_linear_B :
    ∀ c₁ : ℝ,
      ∃ (Ω Ξ : Type) (mΩ : MeasurableSpace Ω) (_ : MeasurableSpace Ξ)
        (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (mE : MeasurableSpace (EuclideanSpace ℝ (Fin 2)))
        (_ : @BorelSpace (EuclideanSpace ℝ (Fin 2)) _ mE)
        (S : @AsyncSGDModel Ω Ξ (EuclideanSpace ℝ (Fin 2)) mΩ _ _ _ _ mE _ P _ 2 _)
        (xStar : EuclideanSpace ℝ (Fin 2)) (K : ℕ) (L B : ℝ),
        2 ≤ K ∧ 0 < L ∧ 0 < B ∧ 0 < S.σ ∧
        ConvexOn ℝ Set.univ quadObj ∧
        TauCeti.HasLipschitzGrad L quadObj S.gradF ∧
        IsMinOn quadObj Set.univ xStar ∧
        ∫ ω, ‖S.x₀ ω - xStar‖ ^ 2 ∂P ≤ B ∧
        S.stepRule = smoothConvexStepRule K L B S.σ ∧
        c₁ * ((2 : ℝ) * L * B ^ 2 / (K : ℝ) + S.σ * B / Real.sqrt (K : ℝ)) <
          ∫ ω, (quadObj (convexWeightedAvg (S.γHat K ω) (fun k ↦ S.x k ω) K) -
            quadObj xStar) ∂P := by
  intro c₁
  let M_c : ℝ := max c₁ 1
  have hMc_pos : 0 < M_c := lt_of_lt_of_le zero_lt_one (le_max_right c₁ 1)
  let B : ℝ := min (1 / 2) ((9 / 64 : ℝ) / (2 * M_c))
  have hB : 0 < B := lt_min (by norm_num) (by positivity)
  have hB_le_ratio : B ≤ (9 / 64 : ℝ) / (2 * M_c) := min_le_right _ _
  let K : ℕ := 2
  let L : ℝ := 1
  let σ : ℝ := B
  have hL : 0 < L := zero_lt_one
  have hσ : 0 < σ := hB
  let stepRule := smoothConvexStepRule (M := 2) K L B σ
  let stepBound : ℝ := 1 / 8
  have hstep_eight : ∀ (w : ℕ → Fin 2) (k : ℕ), stepRule w k ≤ stepBound := fun w k ↦ by
    have h := (smoothConvexStepRule_le (M := 2) K L B σ w k).2.1
    change smoothConvexStepRule (M := 2) K L B σ w k ≤ 1 / (4 * ((2 : ℕ) : ℝ) * 1) at h
    exact h.trans_eq (by dsimp [stepBound]; norm_num)
  have hstep_m : ∀ k, Measurable (fun w : ℕ → Fin 2 ↦ stepRule w k) :=
    smoothConvexStepRule_measurable (M := 2) K L B σ
  have hstep_nn : ∀ w k, 0 ≤ stepRule w k :=
    fun w k ↦ smoothConvexStepRule_nonneg (M := 2) K hL.le hB.le hσ.le w k
  let S := mkInitQuadModel B σ hB hσ stepRule stepBound hstep_m hstep_nn hstep_eight
  have hconv : ConvexOn ℝ Set.univ quadObj := quadObj_strongConvexOn.convexOn fun _ ↦ by positivity
  have hsmooth : TauCeti.HasLipschitzGrad L quadObj S.gradF := quadObj_hasLipschitzGrad
  have hmin : IsMinOn quadObj Set.univ (0 : EuclideanSpace ℝ (Fin 2)) := quadObj_isMinOn_zero
  have hB_init : ∫ ω, ‖S.x₀ ω - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ∂initProb ≤ B :=
    (init_norm_sq_integral hB hσ stepRule stepBound hstep_m hstep_nn hstep_eight).le
  have hW_pos : ∀ ω, 0 < ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k := fun ω ↦ by
    have hlow := smooth_convex_stepsize_lower_bound (by decide : 2 ≤ K) hL hB hσ (S.worker ω)
    have hmin_pos : 0 < min ((K : ℝ) / (36 * ((2 : ℕ) : ℝ) * L))
        (B * Real.sqrt (K : ℝ) / (3 * σ)) := lt_min (by positivity) (by positivity)
    refine hmin_pos.trans_le (hlow.trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_))
    rw [S.γHat_def, hatStepSize_def]; rfl
  have hpt_avg_ge : ∀ ω,
      (3 / 4 : ℝ) * Real.sqrt B ≤
        ⟪convexWeightedAvg (S.γHat K ω) (fun k ↦ S.x k ω) K, initE0⟫ := fun ω ↦ by
    have hsqrt_nn : 0 ≤ Real.sqrt B := Real.sqrt_nonneg B
    have hiter : ∀ k ∈ Finset.Icc 1 K, (3 / 4 : ℝ) * Real.sqrt B ≤ ⟪S.x k ω, initE0⟫ := by
      intro k hk
      have hk2 : k ≤ 2 := (Finset.mem_Icc.mp hk).2
      have hge := (mkInitQuadModel_iter_inner_ge_bound hB hσ (by norm_num : (0 : ℝ) ≤ 1 / 8)
        le_rfl stepRule stepBound hstep_m hstep_nn hstep_eight
        (fun j ↦ hstep_eight initWorkerSchedule j) ω k (by omega)).1
      have hk_real : (k : ℝ) ≤ 2 := by exact_mod_cast hk2
      have hcoef : (3 / 4 : ℝ) ≤ 1 - (k : ℝ) * (1 / 8 : ℝ) := by linarith
      exact (mul_le_mul_of_nonneg_right hcoef hsqrt_nn).trans hge
    rw [convexWeightedAvg_def, inner_smul_left, starRingEnd_apply, star_trivial, sum_inner]
    set W := ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k
    have hW_p := hW_pos ω
    calc (3 / 4 : ℝ) * Real.sqrt B
        = W⁻¹ * ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * ((3 / 4 : ℝ) * Real.sqrt B) := by
            rw [← Finset.sum_mul, inv_mul_cancel_left₀ hW_p.ne']
      _ ≤ W⁻¹ * ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * ⟪S.x k ω, initE0⟫ := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_)
              (inv_nonneg.mpr hW_p.le)
            exact mul_le_mul_of_nonneg_left (hiter k hk) (S.γHat_nonneg K ω k)
      _ = W⁻¹ * ∑ k ∈ Finset.Icc 1 K, ⟪S.γHat K ω k • S.x k ω, initE0⟫ := by
            simp only [inner_smul_left, RCLike.conj_to_real]
  have hpt_sub_ge : ∀ ω,
      (9 / 32 : ℝ) * B ≤
        quadObj (convexWeightedAvg (S.γHat K ω) (fun k ↦ S.x k ω) K) -
          quadObj (0 : EuclideanSpace ℝ (Fin 2)) := fun ω ↦ by
    have h1 := quadObj_sub_ge_of_inner_ge (by positivity) (hpt_avg_ge ω)
    have hsq : ((3 / 4 : ℝ) * Real.sqrt B) ^ 2 / 2 = (9 / 32 : ℝ) * B := by
      rw [mul_pow, Real.sq_sqrt hB.le]; ring
    linarith [h1, hsq]
  have havg_sm : StronglyMeasurable
      (fun ω ↦ convexWeightedAvg (S.γHat K ω) (fun k ↦ S.x k ω) K) :=
    convexWeightedAvg_stronglyMeasurable K (fun k _ ↦ S.γHat_measurable K k)
      (fun k _ ↦ S.x_stronglyMeasurable k)
  have hsum_F_int : Integrable (fun ω ↦ ∑ k ∈ Finset.Icc 1 K,
      S.γHat K ω k * (quadObj (S.x k ω) - quadObj (0 : EuclideanSpace ℝ (Fin 2)))) initProb := by
    refine integrable_finset_sum_init _ fun k _ ↦ ?_
    have hF_int : Integrable
        (fun ω ↦ quadObj (S.x k ω) - quadObj (0 : EuclideanSpace ℝ (Fin 2))) initProb :=
      integrable_sub_of_hasLipschitzGrad hsmooth hmin (S.x_stronglyMeasurable k) (S.x_memLp k)
    refine (hF_int.norm.const_mul S.stepBound).mono'
      ((S.γHat_measurable K k).aestronglyMeasurable.mul hF_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (S.γHat_nonneg K ω k)]
    exact mul_le_mul_of_nonneg_right (S.γHat_le K ω k) (abs_nonneg _)
  have havg_int : Integrable
      (fun ω ↦ quadObj (convexWeightedAvg (S.γHat K ω) (fun k ↦ S.x k ω) K) -
        quadObj (0 : EuclideanSpace ℝ (Fin 2))) initProb := by
    set D : ℝ := min ((K : ℝ) / (36 * ((2 : ℕ) : ℝ) * L)) (B * Real.sqrt (K : ℝ) / (3 * σ))
    have hD_pos : 0 < D := lt_min (by positivity) (by positivity)
    refine (hsum_F_int.const_mul D⁻¹).mono'
      ((hsmooth.continuous.measurable.comp havg_sm.measurable).sub
        measurable_const).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (hmin (Set.mem_univ _)))]
    have hlow := smooth_convex_stepsize_lower_bound (by decide : 2 ≤ K) hL hB hσ (S.worker ω)
    have hD_le : D ≤ ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k := by
      refine hlow.trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [S.γHat_def, hatStepSize_def]; rfl
    exact sub_le_inv_mul_sum_of_convexOn hconv hmin (fun k _ ↦ S.γHat_nonneg K ω k) hD_pos hD_le
  have hLHS_ge : (9 / 32 : ℝ) * B ≤
      ∫ ω, (quadObj (convexWeightedAvg (S.γHat K ω) (fun k ↦ S.x k ω) K) -
        quadObj (0 : EuclideanSpace ℝ (Fin 2))) ∂initProb := by
    have h1 := integral_mono (integrable_const ((9 / 32 : ℝ) * B)) havg_int hpt_sub_ge
    simpa [integral_const, probReal_univ, smul_eq_mul, one_mul] using h1
  have hRHS_lt : c₁ * ((2 : ℝ) * L * B ^ 2 / (K : ℝ) + S.σ * B / Real.sqrt (K : ℝ)) <
      (9 / 32 : ℝ) * B := by
    have hinner_nn : 0 ≤ (2 : ℝ) * L * B ^ 2 / (K : ℝ) + S.σ * B / Real.sqrt (K : ℝ) := by
      change 0 ≤ (2 : ℝ) * L * B ^ 2 / (K : ℝ) + σ * B / Real.sqrt (K : ℝ); positivity
    have h1 : c₁ * ((2 : ℝ) * L * B ^ 2 / (K : ℝ) + S.σ * B / Real.sqrt (K : ℝ)) ≤
        M_c * ((2 : ℝ) * L * B ^ 2 / (K : ℝ) + S.σ * B / Real.sqrt (K : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_left c₁ 1) hinner_nn
    have hterm1 : (2 : ℝ) * L * B ^ 2 / (K : ℝ) = B ^ 2 := by
      dsimp only [K, L]; norm_num
    have hterm2 : S.σ * B / Real.sqrt (K : ℝ) ≤ B ^ 2 := by
      change B * B / Real.sqrt (2 : ℝ) ≤ B ^ 2
      have hsqrt2 : (1 : ℝ) ≤ Real.sqrt (2 : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      calc B * B / Real.sqrt (2 : ℝ)
          ≤ B * B / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hsqrt2
        _ = B ^ 2 := by ring
    have hquad : M_c * ((2 : ℝ) * L * B ^ 2 / (K : ℝ) + S.σ * B / Real.sqrt (K : ℝ)) ≤
        2 * M_c * B ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left (add_le_add hterm1.le hterm2) hMc_pos.le
      linarith
    have hB_sq : 2 * M_c * B ^ 2 ≤ (9 / 64 : ℝ) * B := by
      have hm := mul_le_mul_of_nonneg_left hB_le_ratio (by positivity : 0 ≤ 2 * M_c * B)
      have hr : 2 * M_c * B * ((9 / 64 : ℝ) / (2 * M_c)) = (9 / 64 : ℝ) * B := by
        field_simp [hMc_pos.ne']
      linarith [hm, hr]
    linarith [h1, hquad, hB_sq, hB]
  exact ⟨InitSampleSpace, Bool, inferInstance, inferInstance, initProb, inferInstance,
    instMeasurableSpaceInit, instBorelSpaceInit, S, 0, K, L, B, le_rfl, hL, hB, hσ,
    hconv, hsmooth, hmin, hB_init, rfl, hRHS_lt.trans_le hLHS_ge⟩

/-- **Source-errata counterexample (`README.md#formalization-notes`, Item 3 — Theorem 3.2)**:
in `submission.tex` (line 422), Theorem 3 prints
`B ≥ 𝔼 ‖x_0 - x^*‖^2` instead of `B^2 ≥ 𝔼 ‖x_0 - x^*‖^2`. On `EuclideanSpace ℝ (Fin 2)` with
`F(x) = ‖x‖^2 / 2` (`L = μ = 1`, `M = 2`, `K = 6`, `x^* = 0`, `x_0 = √B • e_0` so
`𝔼 ‖x_0 - x^*‖^2 = B ≤ B`, and orthogonal Rademacher noise `σ = B^2`), for any fixed constants
`c₂ : ℝ` and `0 < c₃`, choosing `B ∈ (0, 1)` sufficiently small yields
`𝔼[F(x̃_K) - F^*] ≥ (25 / 128) B > c₂ (2 L B^2 exp(-c₃ K) + σ^2 / K log(e + K^2 B^2 / σ^2))`. -/
theorem not_smooth_strongly_convex_suboptimality_of_linear_B :
    ∀ (c₂ : ℝ) {c₃ : ℝ}, 0 < c₃ →
      ∃ (Ω Ξ : Type) (mΩ : MeasurableSpace Ω) (_ : MeasurableSpace Ξ)
        (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (mE : MeasurableSpace (EuclideanSpace ℝ (Fin 2)))
        (_ : @BorelSpace (EuclideanSpace ℝ (Fin 2)) _ mE)
        (S : @AsyncSGDModel Ω Ξ (EuclideanSpace ℝ (Fin 2)) mΩ _ _ _ _ mE _ P _ 2 _)
        (xStar : EuclideanSpace ℝ (Fin 2)) (K : ℕ) (L μ B : ℝ),
        3 * 2 ≤ K ∧ 0 < L ∧ 0 < μ ∧ μ ≤ L ∧ 0 < B ∧ 0 < S.σ ∧
        StrongConvexOn Set.univ μ quadObj ∧
        TauCeti.HasLipschitzGrad L quadObj S.gradF ∧
        IsMinOn quadObj Set.univ xStar ∧
        ∫ ω, ‖S.x₀ ω - xStar‖ ^ 2 ∂P ≤ B ∧
        S.stepRule = stronglyConvexStepRule K L μ B S.σ ∧
        c₂ * ((2 : ℝ) * L * B ^ 2 * Real.exp (-c₃ * (K : ℝ) * μ / ((2 : ℝ) * L)) +
            S.σ ^ 2 / (μ * (K : ℝ)) *
              Real.log (Real.exp 1 + μ ^ 2 * (K : ℝ) ^ 2 * B ^ 2 / S.σ ^ 2)) <
          ∫ ω, (quadObj (stronglyConvexWeightedAvg (μ / 2) (S.γHat K ω) (fun k ↦ S.x k ω) K) -
            quadObj xStar) ∂P := by
  intro c₂ c₃ _hc₃
  let M_c : ℝ := max c₂ 1
  have hMc_pos : 0 < M_c := lt_of_lt_of_le zero_lt_one (le_max_right c₂ 1)
  let logC : ℝ := Real.log (Real.exp 1 + 36)
  have hlogC_pos : 0 < logC :=
    Real.log_pos ((Real.one_lt_exp_iff.mpr zero_lt_one).trans (by linarith))
  let denom : ℝ := M_c * (2 + (logC + 1) / 6)
  have hdenom_pos : 0 < denom := by positivity
  let B : ℝ := min (1 / 2) ((25 / 256 : ℝ) / denom)
  have hB : 0 < B := lt_min (by norm_num) (by positivity)
  have hB_le_half : B ≤ 1 / 2 := min_le_left _ _
  have hB_le_ratio : B ≤ (25 / 256 : ℝ) / denom := min_le_right _ _
  let K : ℕ := 6
  let L : ℝ := 1
  let μ : ℝ := 1
  let σ : ℝ := B ^ 2
  have hL : 0 < L := zero_lt_one
  have hμ : 0 < μ := zero_lt_one
  have hσ : 0 < σ := sq_pos_of_pos hB
  let stepRule := stronglyConvexStepRule (M := 2) K L μ B σ
  let stepBound : ℝ := 1 / 16
  have hstep_sixteen : ∀ (w : ℕ → Fin 2) (k : ℕ), stepRule w k ≤ stepBound := fun w k ↦ by
    have h1 := (stronglyConvexStepRule_le (M := 2) K L μ B σ w k).2.1
    have h2 : stronglyConvexStepMax 2 K L μ B σ ≤ 1 / (8 * ((2 : ℕ) : ℝ) * L) := by
      rw [stronglyConvexStepMax_def]; exact min_le_left _ _
    exact (h1.trans h2).trans_eq (by dsimp [L, stepBound]; norm_num)
  have hstep_m : ∀ k, Measurable (fun w : ℕ → Fin 2 ↦ stepRule w k) :=
    stronglyConvexStepRule_measurable (M := 2) K L μ B σ
  have hstep_nn : ∀ w k, 0 ≤ stepRule w k :=
    fun w k ↦ stronglyConvexStepRule_nonneg (M := 2) K hL.le hμ.le hB.le hσ.le w k
  let S := mkInitQuadModel B σ hB hσ stepRule stepBound hstep_m hstep_nn hstep_sixteen
  have hstrong : StrongConvexOn Set.univ μ quadObj := quadObj_strongConvexOn
  have hconv : ConvexOn ℝ Set.univ quadObj := hstrong.convexOn fun _ ↦ by positivity
  have hsmooth : TauCeti.HasLipschitzGrad L quadObj S.gradF := quadObj_hasLipschitzGrad
  have hmin : IsMinOn quadObj Set.univ (0 : EuclideanSpace ℝ (Fin 2)) := quadObj_isMinOn_zero
  have hB_init : ∫ ω, ‖S.x₀ ω - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ∂initProb ≤ B :=
    (init_norm_sq_integral hB hσ stepRule stepBound hstep_m hstep_nn hstep_sixteen).le
  set γm := stronglyConvexStepMax 2 K L μ B σ
  have hγm_pos : 0 < γm := stronglyConvexStepMax_pos (by decide) (by decide) hL hμ hB hσ
  set D : ℝ := max ((K : ℝ) * γm / 42) ((γm / 7) * Real.exp ((K : ℝ) * μ * γm / 504))
  have hD_pos : 0 < D := lt_max_of_lt_left (by positivity)
  have hW_ge : ∀ ω, D ≤ ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * hatWeight (μ / 2) (S.γHat K ω) k :=
    fun ω ↦ by
      have hlow := strongly_convex_gammaP_lower_bound (S.worker ω) (by decide : 3 * 2 ≤ K)
        hL hμ le_rfl hB hσ (r := μ / 2) le_rfl
      refine hlow.trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
      have hk1 : hatStepSize (S.worker ω) K (stronglyConvexStepRule K L μ B σ (S.worker ω)) k =
          S.γHat K ω k := by rw [S.γHat_def, hatStepSize_def]; rfl
      have hfn : (fun j ↦
          hatStepSize (S.worker ω) K (stronglyConvexStepRule K L μ B σ (S.worker ω)) j) =
          S.γHat K ω := funext fun j ↦ by rw [S.γHat_def, hatStepSize_def]; rfl
      exact congrArg₂ (fun a g ↦ a * hatWeight (μ / 2) g k) hk1 hfn
  have hpt_avg_ge : ∀ ω,
      (5 / 8 : ℝ) * Real.sqrt B ≤
        ⟪stronglyConvexWeightedAvg (μ / 2) (S.γHat K ω) (fun k ↦ S.x k ω) K, initE0⟫ :=
    fun ω ↦ by
      have hsqrt_nn : 0 ≤ Real.sqrt B := Real.sqrt_nonneg B
      have hiter : ∀ k ∈ Finset.Icc 1 K, (5 / 8 : ℝ) * Real.sqrt B ≤ ⟪S.x k ω, initE0⟫ := by
        intro k hk
        have hk6 : k ≤ 6 := (Finset.mem_Icc.mp hk).2
        have hge := (mkInitQuadModel_iter_inner_ge_bound hB hσ (by norm_num : (0 : ℝ) ≤ 1 / 16)
          (by norm_num) stepRule stepBound hstep_m hstep_nn hstep_sixteen
          (fun j ↦ hstep_sixteen initWorkerSchedule j) ω k hk6).1
        have hk_real : (k : ℝ) ≤ 6 := by exact_mod_cast hk6
        have hcoef : (5 / 8 : ℝ) ≤ 1 - (k : ℝ) * (1 / 16 : ℝ) := by linarith
        exact (mul_le_mul_of_nonneg_right hcoef hsqrt_nn).trans hge
      rw [stronglyConvexWeightedAvg_def, inner_smul_left, starRingEnd_apply, star_trivial,
        sum_inner]
      set W := ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * hatWeight (μ / 2) (S.γHat K ω) k
      have hW_p : 0 < W := lt_of_lt_of_le hD_pos (hW_ge ω)
      calc (5 / 8 : ℝ) * Real.sqrt B
          = W⁻¹ * ∑ k ∈ Finset.Icc 1 K,
              (S.γHat K ω k * hatWeight (μ / 2) (S.γHat K ω) k) * ((5 / 8 : ℝ) * Real.sqrt B) := by
              rw [← Finset.sum_mul, inv_mul_cancel_left₀ hW_p.ne']
        _ ≤ W⁻¹ * ∑ k ∈ Finset.Icc 1 K,
              (S.γHat K ω k * hatWeight (μ / 2) (S.γHat K ω) k) * ⟪S.x k ω, initE0⟫ := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_)
                (inv_nonneg.mpr hW_p.le)
              exact mul_le_mul_of_nonneg_left (hiter k hk)
                (mul_nonneg (S.γHat_nonneg K ω k) (hatWeight_pos _ _ _).le)
        _ = W⁻¹ * ∑ k ∈ Finset.Icc 1 K,
              ⟪(S.γHat K ω k * hatWeight (μ / 2) (S.γHat K ω) k) • S.x k ω, initE0⟫ := by
              simp only [inner_smul_left, RCLike.conj_to_real]
  have hpt_sub_ge : ∀ ω,
      (25 / 128 : ℝ) * B ≤
        quadObj (stronglyConvexWeightedAvg (μ / 2) (S.γHat K ω) (fun k ↦ S.x k ω) K) -
          quadObj (0 : EuclideanSpace ℝ (Fin 2)) := fun ω ↦ by
    have h1 := quadObj_sub_ge_of_inner_ge (by positivity) (hpt_avg_ge ω)
    have hsq : ((5 / 8 : ℝ) * Real.sqrt B) ^ 2 / 2 = (25 / 128 : ℝ) * B := by
      rw [mul_pow, Real.sq_sqrt hB.le]; ring
    linarith [h1, hsq]
  have havg_sm : StronglyMeasurable
      (fun ω ↦ stronglyConvexWeightedAvg (μ / 2) (S.γHat K ω) (fun k ↦ S.x k ω) K) := by
    classical
    have hw_m : ∀ k ∈ Finset.Icc 1 K,
        Measurable (fun ω ↦ S.γHat K ω k * hatWeight (μ / 2) (S.γHat K ω) k) := fun k hk ↦ by
      refine (S.γHat_measurable K k).mul ?_
      simp_rw [hatWeight_def]
      exact Real.continuous_exp.measurable.comp (measurable_const.mul
        (Finset.measurable_sum _ fun j _ ↦ S.γHat_measurable K j))
    have hsum_sm : ∀ s : Finset ℕ, s ⊆ Finset.Icc 1 K →
        StronglyMeasurable (fun ω ↦
          ∑ k ∈ s, (S.γHat K ω k * hatWeight (μ / 2) (S.γHat K ω) k) • S.x k ω) := fun s hs ↦ by
      induction s using Finset.induction_on with
      | empty => simp [stronglyMeasurable_const]
      | insert k s hk ih =>
        simp_rw [Finset.sum_insert hk]
        exact ((hw_m k (hs (Finset.mem_insert_self k s))).stronglyMeasurable.smul
          (S.x_stronglyMeasurable k)).add
          (ih fun j hj ↦ hs (Finset.mem_insert_of_mem hj))
    have hfn : (fun ω ↦ stronglyConvexWeightedAvg (μ / 2) (S.γHat K ω) (fun k ↦ S.x k ω) K) =
        fun ω ↦ (∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * hatWeight (μ / 2) (S.γHat K ω) k)⁻¹ •
          ∑ k ∈ Finset.Icc 1 K, (S.γHat K ω k * hatWeight (μ / 2) (S.γHat K ω) k) • S.x k ω := by
      ext ω; rw [stronglyConvexWeightedAvg_def]
    rw [hfn]
    exact (Finset.measurable_sum (Finset.Icc 1 K) hw_m).inv.stronglyMeasurable.smul
      (hsum_sm (Finset.Icc 1 K) le_rfl)
  have hsum_F_int : Integrable (fun ω ↦ ∑ k ∈ Finset.Icc 1 K,
      S.γHat K ω k * hatWeight (μ / 2) (S.γHat K ω) k *
        (quadObj (S.x k ω) - quadObj (0 : EuclideanSpace ℝ (Fin 2)))) initProb := by
    refine integrable_finset_sum_init _ fun k hk ↦ ?_
    have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
    have hW_m : Measurable (fun ω ↦ S.γHat K ω k * hatWeight (μ / 2) (S.γHat K ω) k) := by
      refine (S.γHat_measurable K k).mul ?_
      simp_rw [hatWeight_def]
      exact Real.continuous_exp.measurable.comp (measurable_const.mul
        (Finset.measurable_sum _ fun j _ ↦ S.γHat_measurable K j))
    have hW_bd : ∀ ω, S.γHat K ω k * hatWeight (μ / 2) (S.γHat K ω) k ≤
        S.stepBound * Real.exp ((μ / 2) * (K : ℝ) * S.stepBound) := fun ω ↦ by
      refine mul_le_mul (S.γHat_le K ω k) ?_ (hatWeight_pos _ _ _).le S.stepBound_nonneg
      rw [hatWeight_def, Real.exp_le_exp]
      have hsum : ∑ j ∈ Finset.Icc 1 k, S.γHat K ω j ≤ (K : ℝ) * S.stepBound := by
        have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.Icc 1 k) ↦ S.γHat_le K ω j
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show k + 1 - 1 ≤ K by omega))
          S.stepBound_nonneg)
      linarith [mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ μ / 2)]
    have hF_int : Integrable
        (fun ω ↦ quadObj (S.x k ω) - quadObj (0 : EuclideanSpace ℝ (Fin 2))) initProb :=
      integrable_sub_of_hasLipschitzGrad hsmooth hmin (S.x_stronglyMeasurable k) (S.x_memLp k)
    refine (hF_int.norm.const_mul (S.stepBound * Real.exp ((μ / 2) * (K : ℝ) * S.stepBound))).mono'
      (hW_m.aestronglyMeasurable.mul hF_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (mul_nonneg (S.γHat_nonneg K ω k) (hatWeight_pos _ _ _).le)]
    exact mul_le_mul_of_nonneg_right (hW_bd ω) (abs_nonneg _)
  have havg_int : Integrable
      (fun ω ↦ quadObj (stronglyConvexWeightedAvg (μ / 2) (S.γHat K ω) (fun k ↦ S.x k ω) K) -
        quadObj (0 : EuclideanSpace ℝ (Fin 2))) initProb := by
    refine (hsum_F_int.const_mul D⁻¹).mono'
      ((hsmooth.continuous.measurable.comp havg_sm.measurable).sub
        measurable_const).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (hmin (Set.mem_univ _)))]
    set W := ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * hatWeight (μ / 2) (S.γHat K ω) k
    have hW_p : 0 < W := lt_of_lt_of_le hD_pos (hW_ge ω)
    have hw_nn : ∀ k ∈ Finset.Icc 1 K,
        0 ≤ W⁻¹ * (S.γHat K ω k * hatWeight (μ / 2) (S.γHat K ω) k) := fun k _ ↦
      mul_nonneg (inv_nonneg.mpr hW_p.le)
        (mul_nonneg (S.γHat_nonneg K ω k) (hatWeight_pos _ _ _).le)
    have hw_sum : ∑ k ∈ Finset.Icc 1 K,
        W⁻¹ * (S.γHat K ω k * hatWeight (μ / 2) (S.γHat K ω) k) = 1 := by
      rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hW_p.ne'
    have hjensen := hconv.map_sum_le (t := Finset.Icc 1 K)
      (w := fun k ↦ W⁻¹ * (S.γHat K ω k * hatWeight (μ / 2) (S.γHat K ω) k))
      (p := fun k ↦ S.x k ω) hw_nn hw_sum (fun _ _ ↦ Set.mem_univ _)
    have havg_eq : stronglyConvexWeightedAvg (μ / 2) (S.γHat K ω) (fun k ↦ S.x k ω) K =
        ∑ k ∈ Finset.Icc 1 K,
          (W⁻¹ * (S.γHat K ω k * hatWeight (μ / 2) (S.γHat K ω) k)) • S.x k ω := by
      rw [stronglyConvexWeightedAvg_def, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]
    rw [← havg_eq] at hjensen
    have hF_sub : quadObj (stronglyConvexWeightedAvg (μ / 2) (S.γHat K ω) (fun k ↦ S.x k ω) K) -
        quadObj 0 ≤ W⁻¹ * ∑ k ∈ Finset.Icc 1 K,
          S.γHat K ω k * hatWeight (μ / 2) (S.γHat K ω) k * (quadObj (S.x k ω) - quadObj 0) := by
      have hrhs : ∑ k ∈ Finset.Icc 1 K,
            W⁻¹ * (S.γHat K ω k * hatWeight (μ / 2) (S.γHat K ω) k) * quadObj (S.x k ω) -
            quadObj 0 =
          W⁻¹ * ∑ k ∈ Finset.Icc 1 K,
            S.γHat K ω k * hatWeight (μ / 2) (S.γHat K ω) k * (quadObj (S.x k ω) - quadObj 0) := by
        have h1 : quadObj (0 : EuclideanSpace ℝ (Fin 2)) =
            ∑ k ∈ Finset.Icc 1 K,
              W⁻¹ * (S.γHat K ω k * hatWeight (μ / 2) (S.γHat K ω) k) * quadObj 0 := by
          rw [← Finset.sum_mul, hw_sum, one_mul]
        conv_lhs => rw [h1, ← Finset.sum_sub_distrib]
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      simp only [smul_eq_mul] at hjensen; linarith
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 K,
        S.γHat K ω k * hatWeight (μ / 2) (S.γHat K ω) k * (quadObj (S.x k ω) - quadObj 0) :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg
        (mul_nonneg (S.γHat_nonneg K ω k) (hatWeight_pos _ _ _).le)
        (sub_nonneg.mpr (hmin (Set.mem_univ _)))
    exact hF_sub.trans (mul_le_mul_of_nonneg_right (inv_anti₀ hD_pos (hW_ge ω)) hsum_nn)
  have hLHS_ge : (25 / 128 : ℝ) * B ≤
      ∫ ω, (quadObj (stronglyConvexWeightedAvg (μ / 2) (S.γHat K ω) (fun k ↦ S.x k ω) K) -
        quadObj (0 : EuclideanSpace ℝ (Fin 2))) ∂initProb := by
    have h1 := integral_mono (integrable_const ((25 / 128 : ℝ) * B)) havg_int hpt_sub_ge
    simpa [integral_const, probReal_univ, smul_eq_mul, one_mul] using h1
  have hRHS_lt : c₂ * ((2 : ℝ) * L * B ^ 2 * Real.exp (-c₃ * (K : ℝ) * μ / ((2 : ℝ) * L)) +
      S.σ ^ 2 / (μ * (K : ℝ)) *
        Real.log (Real.exp 1 + μ ^ 2 * (K : ℝ) ^ 2 * B ^ 2 / S.σ ^ 2)) < (25 / 128 : ℝ) * B := by
    have hinner_nn : 0 ≤ (2 : ℝ) * L * B ^ 2 * Real.exp (-c₃ * (K : ℝ) * μ / ((2 : ℝ) * L)) +
        S.σ ^ 2 / (μ * (K : ℝ)) *
          Real.log (Real.exp 1 + μ ^ 2 * (K : ℝ) ^ 2 * B ^ 2 / S.σ ^ 2) := by
      have hlog_nn : 0 ≤ Real.log (Real.exp 1 + μ ^ 2 * (K : ℝ) ^ 2 * B ^ 2 / S.σ ^ 2) :=
        Real.log_nonneg ((Real.one_le_exp zero_le_one).trans
          (le_add_of_nonneg_right (by positivity)))
      have h1_nn : 0 ≤ (2 : ℝ) * L * B ^ 2 * Real.exp (-c₃ * (K : ℝ) * μ / ((2 : ℝ) * L)) := by
        positivity
      have h2_nn : 0 ≤ S.σ ^ 2 / (μ * (K : ℝ)) *
          Real.log (Real.exp 1 + μ ^ 2 * (K : ℝ) ^ 2 * B ^ 2 / S.σ ^ 2) :=
        mul_nonneg (by change 0 ≤ σ ^ 2 / (μ * (K : ℝ)); positivity) hlog_nn
      exact add_nonneg h1_nn h2_nn
    have h1 : c₂ * ((2 : ℝ) * L * B ^ 2 * Real.exp (-c₃ * (K : ℝ) * μ / ((2 : ℝ) * L)) +
        S.σ ^ 2 / (μ * (K : ℝ)) *
          Real.log (Real.exp 1 + μ ^ 2 * (K : ℝ) ^ 2 * B ^ 2 / S.σ ^ 2)) ≤
        M_c * ((2 : ℝ) * L * B ^ 2 * Real.exp (-c₃ * (K : ℝ) * μ / ((2 : ℝ) * L)) +
          S.σ ^ 2 / (μ * (K : ℝ)) *
            Real.log (Real.exp 1 + μ ^ 2 * (K : ℝ) ^ 2 * B ^ 2 / S.σ ^ 2)) :=
      mul_le_mul_of_nonneg_right (le_max_left c₂ 1) hinner_nn
    have hexp_le_one : Real.exp (-c₃ * (K : ℝ) * μ / ((2 : ℝ) * L)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hpos_arg : 0 ≤ c₃ * (K : ℝ) * μ / ((2 : ℝ) * L) := by positivity
      linarith
    have hterm1 : (2 : ℝ) * L * B ^ 2 * Real.exp (-c₃ * (K : ℝ) * μ / ((2 : ℝ) * L)) ≤
        2 * B ^ 2 := by
      have heq : (2 : ℝ) * L * B ^ 2 = 2 * B ^ 2 := by dsimp [L]; ring
      rw [heq]; nlinarith [sq_nonneg B]
    have hterm2 : S.σ ^ 2 / (μ * (K : ℝ)) *
        Real.log (Real.exp 1 + μ ^ 2 * (K : ℝ) ^ 2 * B ^ 2 / S.σ ^ 2) ≤
        ((logC + 1) / 6) * B ^ 2 := by
      change (B ^ 2) ^ 2 / (1 * (6 : ℝ)) *
        Real.log (Real.exp 1 + 1 ^ 2 * (6 : ℝ) ^ 2 * B ^ 2 / (B ^ 2) ^ 2) ≤
        ((logC + 1) / 6) * B ^ 2
      have harg_eq : Real.exp 1 + 1 ^ 2 * (6 : ℝ) ^ 2 * B ^ 2 / (B ^ 2) ^ 2 =
          Real.exp 1 + 36 / B ^ 2 := by field_simp [hB.ne']; ring
      have hB2_le_one : B ^ 2 ≤ 1 := by nlinarith
      have hlog_le : Real.log (Real.exp 1 + 36 / B ^ 2) ≤ Real.log ((Real.exp 1 + 36) / B ^ 2) := by
        refine Real.log_le_log (by positivity) ?_
        rw [add_div]
        have hdiv : Real.exp 1 ≤ Real.exp 1 / B ^ 2 :=
          (le_div_iff₀ (sq_pos_of_pos hB)).mpr (by nlinarith [(Real.exp_pos 1).le])
        exact add_le_add hdiv le_rfl
      have hlog_split : Real.log ((Real.exp 1 + 36) / B ^ 2) = logC + Real.log (B ^ 2)⁻¹ := by
        rw [div_eq_mul_inv, Real.log_mul (by positivity) (inv_pos.mpr (sq_pos_of_pos hB)).ne']
      have hinv_le : Real.log (B ^ 2)⁻¹ ≤ (B ^ 2)⁻¹ := by
        linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr (sq_pos_of_pos hB))]
      have hprod_le : (B ^ 2) ^ 2 * (logC + (B ^ 2)⁻¹) ≤ B ^ 2 * logC + B ^ 2 := by
        have h1 : (B ^ 2) ^ 2 * (logC + (B ^ 2)⁻¹) = (B ^ 2) ^ 2 * logC + B ^ 2 := by
          field_simp [hB.ne']
        have hB4 : (B ^ 2) ^ 2 ≤ B ^ 2 := by nlinarith [sq_nonneg B]
        linarith [mul_le_mul_of_nonneg_right hB4 hlogC_pos.le]
      calc (B ^ 2) ^ 2 / (1 * (6 : ℝ)) *
            Real.log (Real.exp 1 + 1 ^ 2 * (6 : ℝ) ^ 2 * B ^ 2 / (B ^ 2) ^ 2)
          = ((B ^ 2) ^ 2 * Real.log (Real.exp 1 + 36 / B ^ 2)) / 6 := by rw [harg_eq]; ring
        _ ≤ ((B ^ 2) ^ 2 * (logC + (B ^ 2)⁻¹)) / 6 := by
            refine div_le_div_of_nonneg_right ?_ (by norm_num)
            exact mul_le_mul_of_nonneg_left (hlog_le.trans (hlog_split ▸ by linarith)) (sq_nonneg _)
        _ ≤ (B ^ 2 * logC + B ^ 2) / 6 := div_le_div_of_nonneg_right hprod_le (by norm_num)
        _ = ((logC + 1) / 6) * B ^ 2 := by ring
    have hquad : M_c * ((2 : ℝ) * L * B ^ 2 * Real.exp (-c₃ * (K : ℝ) * μ / ((2 : ℝ) * L)) +
        S.σ ^ 2 / (μ * (K : ℝ)) *
          Real.log (Real.exp 1 + μ ^ 2 * (K : ℝ) ^ 2 * B ^ 2 / S.σ ^ 2)) ≤ denom * B ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hMc_pos.le
      exact hm.trans_eq (by dsimp only [denom]; ring)
    have hB_sq : denom * B ^ 2 ≤ (25 / 256 : ℝ) * B := by
      have hm := mul_le_mul_of_nonneg_left hB_le_ratio (by positivity : 0 ≤ denom * B)
      have hr : denom * B * ((25 / 256 : ℝ) / denom) = (25 / 256 : ℝ) * B := by
        field_simp [hdenom_pos.ne']
      linarith [hm, hr]
    linarith [h1, hquad, hB_sq, hB]
  exact ⟨InitSampleSpace, Bool, inferInstance, inferInstance, initProb, inferInstance,
    instMeasurableSpaceInit, instBorelSpaceInit, S, 0, K, L, μ, B, by decide, hL, hμ, le_rfl,
    hB, hσ, hstrong, hsmooth, hmin, hB_init, rfl, hRHS_lt.trans_le hLHS_ge⟩

end Papers.arxiv_2206_07638
