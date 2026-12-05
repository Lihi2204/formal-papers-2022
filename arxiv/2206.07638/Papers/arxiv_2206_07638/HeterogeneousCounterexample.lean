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

public import Papers.arxiv_2206_07638.Heterogeneous
public import Papers.arxiv_2206_07638.QuadraticWitness

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Heterogeneous Lemma 11 Deterministic Counterexample

Provides the concrete non-degenerate counterexample `not_hetero_term_bound_deterministic` over
`EuclideanSpace ℝ (Fin 2)` demonstrating that omitting the expectation `𝔼[...]` on the left-hand
side of Lemma 11 (, `submission.tex` line 1245) causes the
inequality to fail on a positive-probability sample path.

## Main declarations

- `Papers.arxiv_2206_07638.not_hetero_term_bound_deterministic`: witness violating the
  un-averaged left-hand side of Lemma 11.

## Source correspondence

Read against `submission.tex` (`arXiv:2206.07638`):
- Appendix E, Lemma 11 (, lines 1242–1247):
  `not_hetero_term_bound_deterministic`.
-/

public section

open MeasureTheory ProbabilityTheory Finset BigOperators
open scoped RealInnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2206_07638

/-- Skewed two-point noise measure (`P{true} = 1 / 10001`, `P{false} = 10000 / 10001`):
paired with `skewVec true = 100`, `skewVec false = -1 / 100`, this gives `𝔼[Z] = 0` and
`𝔼[‖Z‖^2] = 1` while making the single `true` sample induce a large delay residual. -/
private noncomputable def skewCoin : Measure Bool :=
  (1 / 10001 : ℝ≥0∞) • Measure.dirac true + (10000 / 10001 : ℝ≥0∞) • Measure.dirac false

private instance instIsProbabilityMeasureSkewCoin : IsProbabilityMeasure skewCoin := by
  constructor
  change ((1 / 10001 : ℝ≥0∞) • Measure.dirac true +
    (10000 / 10001 : ℝ≥0∞) • Measure.dirac false) Set.univ = 1
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.toReal_eq_one_iff]
  have h1 : (1 / 10001 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have h2 : (10000 / 10001 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  rw [ENNReal.toReal_add h1 h2]
  norm_num [ENNReal.toReal_div]

private lemma integral_skewCoin {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (f : Bool → F) :
    ∫ b, f b ∂skewCoin = (1 / 10001 : ℝ) • f true + (10000 / 10001 : ℝ) • f false := by
  have ht : Integrable f (Measure.dirac true) := integrable_dirac (by simp)
  have hf : Integrable f (Measure.dirac false) := integrable_dirac (by simp)
  have h1 : (1 / 10001 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have h2 : (10000 / 10001 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  unfold skewCoin
  rw [integral_add_measure (ht.smul_measure h1) (hf.smul_measure h2),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  have hr1 : ((1 / 10001 : ℝ≥0∞).toReal) = (1 / 10001 : ℝ) := by norm_num [ENNReal.toReal_div]
  have hr2 : ((10000 / 10001 : ℝ≥0∞).toReal) = (10000 / 10001 : ℝ) := by
    norm_num [ENNReal.toReal_div]
  rw [hr1, hr2]

private noncomputable def skewVec (b : Bool) : ℝ :=
  if b then 100 else -(1 / 100 : ℝ)

private noncomputable def skewE0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
private noncomputable def skewE1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)

private lemma norm_skewE0 : ‖skewE0‖ = 1 := by simp [skewE0]
private lemma norm_skewE1 : ‖skewE1‖ = 1 := by simp [skewE1]

private noncomputable def skewShift (m : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  if m.val = 0 then -skewE0 else skewE0

private lemma norm_skewShift (m : Fin 2) : ‖skewShift m‖ = 1 := by
  unfold skewShift
  split_ifs
  · rw [norm_neg, norm_skewE0]
  · exact norm_skewE0

private noncomputable def skewWorker (k : ℕ) : Fin 2 :=
  if k % 2 = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩

/-- **Source-errata counterexample (`README.md#formalization-notes`)**: in `submission.tex` (line
1245), Lemma 11
omits `𝔼[...]` on the left-hand side (`8 L^2 ∑ γ̂_k ‖x_k - x̂_k‖^2 ≤ 𝔼[...]`). On a concrete
non-degenerate `HeteroAsyncSGDModel` over `EuclideanSpace ℝ (Fin 2)` (`K = 2`, `M = 2`, `L = 1`,
`σ = 1`, `ζ = 1`, `Δ = 1 / 2`) with zero-mean, variance-`1` skewed discrete noise, the sample path
with `ξ 0 1 ω₀ = true` violates the un-averaged inequality on line 1245 strictly. -/
theorem not_hetero_term_bound_deterministic :
    ∃ (Ω Ξ : Type) (mΩ : MeasurableSpace Ω) (_ : MeasurableSpace Ξ)
      (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (mE : MeasurableSpace (EuclideanSpace ℝ (Fin 2)))
      (_ : @BorelSpace (EuclideanSpace ℝ (Fin 2)) _ mE)
      (S : @HeteroAsyncSGDModel Ω Ξ (EuclideanSpace ℝ (Fin 2)) mΩ _ _ _ _ mE _ P _ 2 _)
      (gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (xStar : EuclideanSpace ℝ (Fin 2)) (K : ℕ) (L Δ ζ : ℝ),
      1 ≤ K ∧ 0 < L ∧ 0 < Δ ∧ 0 < S.σ ∧
      TauCeti.HasLipschitzGrad L quadObj gradF ∧
      HasBoundedHeterogeneity S.gradFm gradF ζ ∧
      IsMinOn quadObj Set.univ xStar ∧
      ∫ ω, (quadObj (S.x₀ ω) - quadObj xStar) ∂P ≤ Δ ∧
      S.stepRule = heteroStepRule K L Δ S.σ ∧
      ∃ ω,
        (8 * L ^ 2) * ∑ k ∈ Finset.Icc 1 K, S.γHat K ω k * ‖S.x k ω - S.xHat K k ω‖ ^ 2 >
          Δ / 2 + 2 * L * (heteroStepMax 2 K L Δ S.σ) * S.σ ^ 2 *
            ((2 : ℝ) * heteroStepMax 2 K L Δ S.σ + ∫ ω', ∑ k ∈ Finset.Icc 1 K, S.γHat K ω' k ∂P) +
            ζ ^ 2 * ((2 : ℝ) * heteroStepMax 2 K L Δ S.σ +
              ∫ ω', ∑ k ∈ Finset.Icc 1 K, S.γHat K ω' k ∂P) +
            ∫ ω', ∑ k ∈ Finset.Icc 1 K, S.γHat K ω' k * ‖gradF (S.x k ω')‖ ^ 2 ∂P := by
  classical
  let K : ℕ := 2
  let L : ℝ := 1
  let Δ : ℝ := 1 / 2
  let ζ : ℝ := 1
  let σ : ℝ := 1
  have hL : 0 < L := zero_lt_one
  let γm := heteroStepMax 2 K L Δ σ
  let P : Measure (Option (ℕ × Fin 2) → Bool) :=
    Measure.infinitePi (fun _ : Option (ℕ × Fin 2) ↦ skewCoin)
  have hP : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  let mE : MeasurableSpace (EuclideanSpace ℝ (Fin 2)) := borel (EuclideanSpace ℝ (Fin 2))
  let _ : BorelSpace (EuclideanSpace ℝ (Fin 2)) := ⟨rfl⟩
  let gradFm : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun m x ↦ x + skewShift m
  let gradSample : Fin 2 → EuclideanSpace ℝ (Fin 2) × Bool → EuclideanSpace ℝ (Fin 2) :=
    fun m pz ↦ pz.1 + skewShift m + skewVec pz.2 • skewE1
  have hindep_coord :
      iIndepFun (fun idx : Option (ℕ × Fin 2) ↦ fun ω : Option (ℕ × Fin 2) → Bool ↦ ω idx) P := by
    simpa [P] using (ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : Option (ℕ × Fin 2) ↦ skewCoin)
      (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id))
  have hdelay_indep :
      IsDelayIndependent P (fun _ : Option (ℕ × Fin 2) → Bool ↦ skewWorker)
        (fun _ : Option (ℕ × Fin 2) → Bool ↦ skewE0)
        (fun j m ω ↦ ω (some (j, m))) := by
    rw [isDelayIndependent_iff]
    refine iIndep_of_iIndep_of_le hindep_coord fun idx ↦ ?_
    cases idx with
    | none =>
      intro s hs; rcases hs with ⟨t, _, rfl⟩
      by_cases hmem : (skewE0, skewWorker) ∈ t
      · exact ⟨Set.univ, MeasurableSet.univ, by ext ω; simp [hmem]⟩
      · exact ⟨∅, MeasurableSet.empty, by ext ω; simp [hmem]⟩
    | some _ => exact le_rfl
  have hmap_xi : ∀ j m,
      P.map (fun ω : Option (ℕ × Fin 2) → Bool ↦ ω (some (j, m))) = skewCoin :=
    fun j m ↦ Measure.infinitePi_map_eval (fun _ : Option (ℕ × Fin 2) ↦ skewCoin) (some (j, m))
  have hskew_cont : Continuous (fun pz : EuclideanSpace ℝ (Fin 2) × Bool ↦ skewVec pz.2) :=
    (continuous_of_discreteTopology (f := skewVec)).comp continuous_snd
  have hstep_le : ∀ (w : ℕ → Fin 2) (k : ℕ), heteroStepRule K L Δ σ w k ≤ γm := fun w k ↦ by
    rw [heteroStepRule_def]; exact min_le_right _ _
  let S : HeteroAsyncSGDModel (Option (ℕ × Fin 2) → Bool) Bool (EuclideanSpace ℝ (Fin 2)) P 2 :=
    { worker := fun _ ↦ skewWorker
      stepRule := heteroStepRule K L Δ σ
      stepBound := γm
      x₀ := fun _ ↦ skewE0
      ξ := fun j m ω ↦ ω (some (j, m))
      gradSample := gradSample
      gradFm := gradFm
      σ := σ
      lipBound := 2
      worker_measurable := measurable_const
      stepRule_measurable := heteroStepRule_measurable (M := 2) K L Δ σ
      stepRule_nonneg := heteroStepRule_nonneg (M := 2) K (Δ := Δ) (σ := σ) hL
      stepRule_le := hstep_le
      x₀_stronglyMeasurable := stronglyMeasurable_const
      x₀_memLp := memLp_const skewE0
      ξ_measurable := fun j m ↦ measurable_pi_apply (some (j, m))
      delay_indep := hdelay_indep
      gradSample_stronglyMeasurable := fun m ↦
        ((continuous_fst.add continuous_const).add
          (hskew_cont.smul continuous_const)).stronglyMeasurable
      gradFm_stronglyMeasurable := fun _ ↦ (continuous_id.add continuous_const).stronglyMeasurable
      σ_nonneg := zero_le_one
      lipBound_nonneg := by norm_num
      gradFm_norm_le := fun m x ↦ by
        calc ‖gradFm m x‖ = ‖x + skewShift m‖ := rfl
          _ ≤ ‖x‖ + ‖skewShift m‖ := norm_add_le _ _
          _ = ‖x‖ + 1 := by rw [norm_skewShift]
          _ ≤ 2 * (1 + ‖x‖) := by linarith [norm_nonneg x]
      gradSample_slice_integrable := fun j m x ↦ by rw [hmap_xi j m]; exact Integrable.of_finite
      gradSample_unbiased := fun j m x ↦ by
        rw [hmap_xi j m, integral_skewCoin]
        simp only [gradSample, skewVec, ↓reduceIte, Bool.false_eq_true]
        ext i; simp [gradFm]; ring
      gradSample_variance_le := fun j m x ↦ by
        rw [hmap_xi j m]
        refine ⟨Integrable.of_finite, ?_⟩
        rw [integral_skewCoin]
        have hdiff : ∀ b : Bool, ‖gradSample m (x, b) - gradFm m x‖ ^ 2 = (skewVec b) ^ 2 :=
          fun b ↦ by
            have hsub : gradSample m (x, b) - gradFm m x = skewVec b • skewE1 := by
              simp [gradSample, gradFm]
            rw [hsub, norm_smul, norm_skewE1, mul_one, Real.norm_eq_abs, sq_abs]
        rw [hdiff true, hdiff false]
        norm_num [skewVec, σ] }
  have hsmooth : TauCeti.HasLipschitzGrad L quadObj (id : EuclideanSpace ℝ (Fin 2) → _) := by
    have h1 : TauCeti.HasLipschitzGrad (1 : ℝ) (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2)
        id := TauCeti.hasLipschitzGrad_half_norm_sq
    rwa [show (1 : ℝ) = L from rfl,
      show (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2) = quadObj from
        funext fun x ↦ (quadObj_def x).symm] at h1
  have hmin : IsMinOn quadObj Set.univ (0 : EuclideanSpace ℝ (Fin 2)) := fun x _ ↦ by
    change quadObj 0 ≤ quadObj x
    rw [quadObj_def, quadObj_def]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    positivity
  have hhet : HasBoundedHeterogeneity S.gradFm id ζ := by
    rw [hasBoundedHeterogeneity_iff]
    refine ⟨zero_le_one, fun x ↦ ?_, fun m x ↦ ?_⟩
    · rw [Fin.sum_univ_two]
      ext i
      simp only [S, gradFm, skewShift, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero,
        id_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
      ring
    · have hsub : S.gradFm m x - id x = skewShift m := by simp [S, gradFm]
      rw [hsub, norm_skewShift]
  have hinit : ∫ ω, (quadObj (S.x₀ ω) - quadObj (0 : EuclideanSpace ℝ (Fin 2))) ∂P ≤ Δ := by
    have hval : ∀ ω, quadObj (S.x₀ ω) - quadObj (0 : EuclideanSpace ℝ (Fin 2)) = Δ := fun ω ↦ by
      change quadObj skewE0 - quadObj 0 = 1 / 2
      rw [quadObj_def, quadObj_def, norm_skewE0]; norm_num
    simp_rw [hval, integral_const, probReal_univ, smul_eq_mul, one_mul]; exact le_rfl
  have hγm_eq : γm = 1 / 8 := by
    dsimp [γm]; rw [heteroStepMax_def]
    have hsqrt : Real.sqrt (Δ / ((K : ℝ) * L * σ ^ 2)) = 1 / 2 := by
      rw [show Δ / ((K : ℝ) * L * σ ^ 2) = (1 / 2 : ℝ) ^ 2 by norm_num [Δ, K, L, σ],
        Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    norm_num [K, L]
  have hlem11 := hetero_term_bound S (K := K) (L := L) (Δ := Δ) (ζ := ζ) (xStar := 0)
    (by decide) hL hsmooth hhet hmin hinit rfl
  let ω0 : Option (ℕ × Fin 2) → Bool := fun _ ↦ true
  have hnext20 : nextIter skewWorker K 2 (skewWorker 1) = 3 := by
    have hw1 : skewWorker 1 = ⟨0, by decide⟩ := by decide
    have hfind : Nat.find (exists_ge_extWorker_eq skewWorker K 2 ⟨0, by decide⟩) = 3 := by
      refine (Nat.find_eq_iff (exists_ge_extWorker_eq skewWorker K 2 ⟨0, by decide⟩)).mpr
        ⟨⟨by decide, ?_⟩, fun m hm ⟨h2m, heq⟩ ↦ ?_⟩
      · rw [extWorker_def, ite_eq_right (by dsimp [K]; decide)]; decide
      · have hm2 : m = 2 := by omega
        subst hm2
        have : extWorker skewWorker K 2 = ⟨1, by decide⟩ := by
          rw [extWorker_of_le _ (by dsimp [K]; decide)]; decide
        exact absurd (this.symm.trans heq) (by decide)
    rw [hw1, nextIter_def]; exact hfind
  have htrunc3 : truncDelay skewWorker K 3 = 1 := by
    have he3 : extWorker skewWorker K 3 = ⟨0, by decide⟩ := by
      rw [extWorker_def, ite_eq_right (by dsimp [K]; decide)]; decide
    have hp3 : prevIter (extWorker skewWorker K) 3 ⟨0, by decide⟩ = 1 := by
      rw [prevIter_extWorker_eq _ (by dsimp [K]; decide)]
      have hsucc := prevIter_succ skewWorker (by decide : 1 ≤ 2) ⟨0, by decide⟩
      rw [ite_eq_right (by decide : skewWorker 2 ≠ ⟨0, by decide⟩)] at hsucc
      rw [prevIter_succ skewWorker (by decide : 1 ≤ 1) ⟨0, by decide⟩,
        ite_eq_left (by decide : skewWorker 1 = ⟨0, by decide⟩)] at hsucc
      exact hsucc
    rw [truncDelay_def, he3, hp3]
    dsimp [K]; decide
  have hγ3_eq : heteroStepRule K L Δ σ skewWorker 3 = 1 / 8 := by
    rw [heteroStepRule_def, htrunc3, ← show γm = heteroStepMax 2 K L Δ σ from rfl, hγm_eq]
    norm_num [L]
  have hγHat1_eq : S.γHat K ω0 1 = 1 / 8 := by
    rw [S.γHat_def, S.γ_def]
    change heteroStepRule K L Δ σ skewWorker (nextIter skewWorker K 2 (skewWorker 1)) = 1 / 8
    rw [hnext20, hγ3_eq]
  have hnext11 : nextIter skewWorker K 1 ⟨1, by decide⟩ = 2 := by
    have hfind : Nat.find (exists_ge_extWorker_eq skewWorker K 1 ⟨1, by decide⟩) = 2 := by
      refine (Nat.find_eq_iff (exists_ge_extWorker_eq skewWorker K 1 ⟨1, by decide⟩)).mpr
        ⟨⟨by decide, ?_⟩, fun m hm ⟨h1m, heq⟩ ↦ ?_⟩
      · rw [extWorker_of_le _ (by dsimp [K]; decide)]; decide
      · have hm1 : m = 1 := by omega
        subst hm1
        have : extWorker skewWorker K 1 = ⟨0, by decide⟩ := by
          rw [extWorker_of_le _ (by dsimp [K]; decide)]; decide
        exact absurd (this.symm.trans heq) (by decide)
    rw [nextIter_def]; exact hfind
  have htrunc2 : truncDelay skewWorker K 2 = 2 := by
    have he2 : extWorker skewWorker K 2 = ⟨1, by decide⟩ := by
      rw [extWorker_of_le _ (by dsimp [K]; decide)]; decide
    have hp2 : prevIter (extWorker skewWorker K) 2 ⟨1, by decide⟩ = 0 := by
      rw [prevIter_extWorker_eq _ (by dsimp [K]; decide),
        prevIter_succ skewWorker (by decide : 1 ≤ 1) ⟨1, by decide⟩,
        ite_eq_right (by decide : skewWorker 1 ≠ ⟨1, by decide⟩), prevIter_one]
    rw [truncDelay_def, he2, hp2]
    dsimp [K]; decide
  have hγ2_eq : heteroStepRule K L Δ σ skewWorker 2 = 1 / 16 := by
    rw [heteroStepRule_def, htrunc2, ← show γm = heteroStepMax 2 K L Δ σ from rfl, hγm_eq]
    norm_num [L]
  have hx_diff1 : S.x 1 ω0 - S.xHat K 1 ω0 =
      ((1 / 16 : ℝ) • ((2 : ℝ) • skewE0 + (100 : ℝ) • skewE1)) := by
    have hdiff := asyncSGDIter_sub_virtualIter (K := K) (S.worker ω0) (S.γ ω0) (S.oracle ω0)
      (S.x₀ ω0) (by decide : 1 ≤ 1) (by dsimp [K]; decide)
    rw [S.x_def, S.xHat_def, hdiff]
    have hw1 : S.worker ω0 1 = ⟨0, by decide⟩ := by
      change skewWorker 1 = ⟨0, by decide⟩; decide
    have herase : Finset.univ.erase (⟨0, by decide⟩ : Fin 2) = {⟨1, by decide⟩} := by decide
    rw [hw1, herase, Finset.sum_singleton]
    have hprev_val : prevIter (S.worker ω0) 1 ⟨1, by decide⟩ = 0 := prevIter_one _ _
    rw [S.γ_def, S.oracle_def, hprev_val, asyncSGDIter_zero]
    have hw0_eq : S.worker ω0 = skewWorker := rfl
    have hγ2_s : S.stepRule skewWorker 2 = 1 / 16 := hγ2_eq
    rw [hw0_eq, hnext11, hγ2_s]
    congr 1
    change gradSample ⟨1, by decide⟩ (skewE0, true) = _
    simp [gradSample, skewShift, skewVec, two_smul]
  have hnorm_diff1 : ‖S.x 1 ω0 - S.xHat K 1 ω0‖ ^ 2 = (10004 : ℝ) / 256 := by
    rw [hx_diff1, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    have hvec : ‖(2 : ℝ) • skewE0 + (100 : ℝ) • skewE1‖ ^ 2 = (10004 : ℝ) := by
      have horth : ⟪skewE0, skewE1⟫ = 0 := by
        simp only [skewE0, skewE1, EuclideanSpace.inner_single_left,
          PiLp.single_apply, Fin.isValue, zero_ne_one, ↓reduceIte, mul_zero]
      rw [norm_add_sq_real, inner_smul_left, inner_smul_right, horth, norm_smul, norm_smul,
        norm_skewE0, norm_skewE1]
      norm_num
    rw [hvec]; norm_num
  have hLHS_ge : 15 ≤ (8 * L ^ 2) *
      ∑ k ∈ Finset.Icc 1 K, S.γHat K ω0 k * ‖S.x k ω0 - S.xHat K k ω0‖ ^ 2 := by
    have hmem : (1 : ℕ) ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨by decide, by dsimp [K]; decide⟩
    have hsingle : S.γHat K ω0 1 * ‖S.x 1 ω0 - S.xHat K 1 ω0‖ ^ 2 ≤
        ∑ k ∈ Finset.Icc 1 K, S.γHat K ω0 k * ‖S.x k ω0 - S.xHat K k ω0‖ ^ 2 :=
      Finset.single_le_sum (f := fun k ↦ S.γHat K ω0 k * ‖S.x k ω0 - S.xHat K k ω0‖ ^ 2)
        (fun k _ ↦ mul_nonneg (S.γHat_nonneg K ω0 k) (sq_nonneg _)) hmem
    rw [hγHat1_eq, hnorm_diff1] at hsingle
    have h1 : (8 * L ^ 2) * ((1 / 8 : ℝ) * ((10004 : ℝ) / 256)) ≤
        (8 * L ^ 2) * ∑ k ∈ Finset.Icc 1 K, S.γHat K ω0 k * ‖S.x k ω0 - S.xHat K k ω0‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hsingle (by positivity)
    linarith [show (15 : ℝ) ≤ (8 * L ^ 2) * ((1 / 8 : ℝ) * ((10004 : ℝ) / 256)) by
      norm_num [L]]
  have hsum_γ_ub : ∫ ω', ∑ k ∈ Finset.Icc 1 K, S.γHat K ω' k ∂P ≤ (2 : ℝ) * γm := by
    have hpt : ∀ ω', ∑ k ∈ Finset.Icc 1 K, S.γHat K ω' k ≤ (2 : ℝ) * γm := fun ω' ↦ by
      calc ∑ k ∈ Finset.Icc 1 K, S.γHat K ω' k
          ≤ ∑ _k ∈ Finset.Icc 1 K, γm := Finset.sum_le_sum fun k _ ↦ S.γHat_le K ω' k
        _ = (2 : ℝ) * γm := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            dsimp [K]
    have h := integral_mono hlem11.2.1 (integrable_const ((2 : ℝ) * γm)) hpt
    rwa [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
  have hx1_sq_int : ∀ ω', ‖S.x 1 ω'‖ ^ 2 =
      1 + (1 / 64 : ℝ) * (skewVec (ω' (some (0, (⟨0, by decide⟩ : Fin 2))))) ^ 2 := fun ω' ↦ by
    have hx1_eq : S.x 1 ω' = S.x₀ ω' - S.stepRule (S.worker ω') 1 •
        S.gradSample (S.worker ω' 1) (S.x₀ ω', S.ξ 0 (S.worker ω' 1) ω') := by
      rw [S.x_def, asyncSGDIter_succ, asyncSGDIter_zero, prevIter_one, S.γ_def, S.oracle_def,
        asyncSGDIter_zero, Nat.zero_add]
    have hw1' : S.worker ω' 1 = ⟨0, by decide⟩ := by
      change skewWorker 1 = ⟨0, by decide⟩; decide
    have htrunc1 : truncDelay skewWorker K 1 = 1 := by
      have he1 : extWorker skewWorker K 1 = ⟨0, by decide⟩ := by
        rw [extWorker_of_le _ (by dsimp [K]; decide)]; decide
      have hp1 : prevIter (extWorker skewWorker K) 1 ⟨0, by decide⟩ = 0 := prevIter_one _ _
      rw [truncDelay_def, he1, hp1]
      dsimp [K]; decide
    have hγ1 : S.stepRule (S.worker ω') 1 = 1 / 8 := by
      change heteroStepRule K L Δ σ skewWorker 1 = 1 / 8
      rw [heteroStepRule_def, htrunc1, ← show γm = heteroStepMax 2 K L Δ σ from rfl, hγm_eq]
      norm_num [L]
    have hx1_val : S.x 1 ω' =
        skewE0 - ((1 / 8 : ℝ) * skewVec (ω' (some (0, (⟨0, by decide⟩ : Fin 2))))) • skewE1 := by
      rw [hx1_eq, hw1', hγ1]
      change skewE0 - (1 / 8 : ℝ) •
        gradSample ⟨0, by decide⟩ (skewE0, ω' (some (0, (⟨0, by decide⟩ : Fin 2)))) = _
      simp only [gradSample, skewShift, ↓reduceIte, add_neg_cancel, zero_add, smul_smul]
    rw [hx1_val]
    have horth : ⟪skewE0, skewE1⟫ = 0 := by
      simp only [skewE0, skewE1, EuclideanSpace.inner_single_left,
        PiLp.single_apply, Fin.isValue, zero_ne_one, ↓reduceIte, mul_zero]
    rw [norm_sub_sq_real, inner_smul_right, horth, norm_smul, Real.norm_eq_abs, norm_skewE0,
      norm_skewE1, mul_one, mul_zero, mul_zero, sub_zero, one_pow, sq_abs]
    ring
  have hEx1_sq : ∫ ω', ‖S.x 1 ω'‖ ^ 2 ∂P = 65 / 64 := by
    have heq : (fun ω' ↦ ‖S.x 1 ω'‖ ^ 2) = fun ω' ↦
        1 + (1 / 64 : ℝ) * (skewVec (ω' (some (0, (⟨0, by decide⟩ : Fin 2))))) ^ 2 :=
      funext hx1_sq_int
    rw [heq]
    have hvar_int : Integrable
        (fun ω' ↦ (skewVec (ω' (some (0, (⟨0, by decide⟩ : Fin 2))))) ^ 2) P := by
      have hm : Measurable (fun ω' : Option (ℕ × Fin 2) → Bool ↦
          (skewVec (ω' (some (0, (⟨0, by decide⟩ : Fin 2))))) ^ 2) :=
        ((measurable_of_countable (fun b : Bool ↦ skewVec b)).comp
          (measurable_pi_apply (some (0, (⟨0, by decide⟩ : Fin 2))))).pow_const 2
      refine (integrable_const (10000 : ℝ)).mono' hm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω' ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      cases ω' (some (0, (⟨0, by decide⟩ : Fin 2))) <;> norm_num [skewVec]
    have hvar_eq : ∫ ω', (skewVec (ω' (some (0, (⟨0, by decide⟩ : Fin 2))))) ^ 2 ∂P = 1 := by
      have hmap := hmap_xi 0 ⟨0, by decide⟩
      have hmeas : AEMeasurable (fun ω' : Option (ℕ × Fin 2) → Bool ↦
          ω' (some (0, (⟨0, by decide⟩ : Fin 2)))) P := (measurable_pi_apply _).aemeasurable
      have hsub : ∫ ω', (skewVec (ω' (some (0, (⟨0, by decide⟩ : Fin 2))))) ^ 2 ∂P =
          ∫ b : Bool, (skewVec b) ^ 2 ∂(P.map fun ω' ↦ ω' (some (0, (⟨0, by decide⟩ : Fin 2)))) :=
        (integral_map hmeas
          (measurable_of_countable (fun b : Bool ↦ (skewVec b) ^ 2)).aestronglyMeasurable).symm
      rw [hsub, hmap, integral_skewCoin]
      norm_num [skewVec]
    rw [integral_add (f := fun _ ↦ (1 : ℝ)) (integrable_const _) (hvar_int.const_mul _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, hvar_eq]
    ring
  have hx2_le : ∀ ω', ‖S.x 2 ω'‖ ^ 2 ≤ 2 * ‖S.x 1 ω'‖ ^ 2 +
      (1 / 16 : ℝ) ^ 2 * 2 *
        (4 + (skewVec (ω' (some (0, (⟨1, by decide⟩ : Fin 2))))) ^ 2) := fun ω' ↦ by
    have hw2 : S.worker ω' 2 = ⟨1, by decide⟩ := by
      change skewWorker 2 = ⟨1, by decide⟩; decide
    have hp : prevIter (S.worker ω') 2 ⟨1, by decide⟩ = 0 := by
      change prevIter skewWorker 2 ⟨1, by decide⟩ = 0
      rw [prevIter_succ skewWorker (by decide : 1 ≤ 1) ⟨1, by decide⟩,
        ite_eq_right (by decide : skewWorker 1 ≠ ⟨1, by decide⟩), prevIter_one]
    have hx2_eq : S.x 2 ω' = S.x 1 ω' - S.stepRule (S.worker ω') 2 •
        S.gradSample (S.worker ω' 2) (S.x₀ ω', S.ξ 0 (S.worker ω' 2) ω') := by
      rw [S.x_def 2 ω', asyncSGDIter_succ, ← S.x_def 1 ω', S.γ_def, S.oracle_def, hw2, hp,
        asyncSGDIter_zero]
    have hγ2' : S.stepRule (S.worker ω') 2 = 1 / 16 := hγ2_eq
    have hsub := norm_add_sq_le_two (S.x 1 ω') (-(S.stepRule (S.worker ω') 2 •
      S.gradSample (S.worker ω' 2) (S.x₀ ω', S.ξ 0 (S.worker ω' 2) ω')))
    rw [← sub_eq_add_neg, ← hx2_eq, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity),
      mul_pow, hγ2', hw2] at hsub
    have hgs : ‖S.gradSample ⟨1, by decide⟩ (skewE0, S.ξ 0 ⟨1, by decide⟩ ω')‖ ^ 2 =
        4 + (skewVec (ω' (some (0, (⟨1, by decide⟩ : Fin 2))))) ^ 2 := by
      change ‖gradSample ⟨1, by decide⟩ (skewE0, ω' (some (0, (⟨1, by decide⟩ : Fin 2))))‖ ^ 2 = _
      have heq : gradSample ⟨1, by decide⟩ (skewE0, ω' (some (0, (⟨1, by decide⟩ : Fin 2)))) =
          (2 : ℝ) • skewE0 + skewVec (ω' (some (0, (⟨1, by decide⟩ : Fin 2)))) • skewE1 := by
        simp [gradSample, skewShift, two_smul, add_assoc]
      have horth : ⟪skewE0, skewE1⟫ = 0 := by
        simp only [skewE0, skewE1, EuclideanSpace.inner_single_left,
          PiLp.single_apply, Fin.isValue, zero_ne_one, ↓reduceIte, mul_zero]
      rw [heq, norm_add_sq_real, inner_smul_left, inner_smul_right, horth, norm_smul, norm_smul,
        norm_skewE0, norm_skewE1, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one,
        mul_zero, mul_zero, sq_abs, sq_abs]
      ring
    change ‖S.x 2 ω'‖ ^ 2 ≤ 2 * ‖S.x 1 ω'‖ ^ 2 +
        2 * ((1 / 16) ^ 2 * ‖S.gradSample ⟨1, by decide⟩ (skewE0, S.ξ 0 ⟨1, by decide⟩ ω')‖ ^ 2)
      at hsub
    rw [hgs] at hsub
    linarith
  have hEx2_sq : ∫ ω', ‖S.x 2 ω'‖ ^ 2 ∂P ≤ 3 := by
    have hx2_sq_int : Integrable (fun ω' ↦ ‖S.x 2 ω'‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm (S.x_stronglyMeasurable 2).aestronglyMeasurable).mp
        (S.x_memLp 2)
    have hx1_sq_int' : Integrable (fun ω' ↦ ‖S.x 1 ω'‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm (S.x_stronglyMeasurable 1).aestronglyMeasurable).mp
        (S.x_memLp 1)
    have hvar1_int : Integrable
        (fun ω' ↦ (skewVec (ω' (some (0, (⟨1, by decide⟩ : Fin 2))))) ^ 2) P := by
      have hm : Measurable (fun ω' : Option (ℕ × Fin 2) → Bool ↦
          (skewVec (ω' (some (0, (⟨1, by decide⟩ : Fin 2))))) ^ 2) :=
        ((measurable_of_countable (fun b : Bool ↦ skewVec b)).comp
          (measurable_pi_apply (some (0, (⟨1, by decide⟩ : Fin 2))))).pow_const 2
      refine (integrable_const (10000 : ℝ)).mono' hm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω' ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      cases ω' (some (0, (⟨1, by decide⟩ : Fin 2))) <;> norm_num [skewVec]
    have hvar1_eq : ∫ ω', (skewVec (ω' (some (0, (⟨1, by decide⟩ : Fin 2))))) ^ 2 ∂P = 1 := by
      have hmap := hmap_xi 0 ⟨1, by decide⟩
      have hmeas : AEMeasurable (fun ω' : Option (ℕ × Fin 2) → Bool ↦
          ω' (some (0, (⟨1, by decide⟩ : Fin 2)))) P := (measurable_pi_apply _).aemeasurable
      have hsub : ∫ ω', (skewVec (ω' (some (0, (⟨1, by decide⟩ : Fin 2))))) ^ 2 ∂P =
          ∫ b : Bool, (skewVec b) ^ 2 ∂(P.map fun ω' ↦ ω' (some (0, (⟨1, by decide⟩ : Fin 2)))) :=
        (integral_map hmeas
          (measurable_of_countable (fun b : Bool ↦ (skewVec b) ^ 2)).aestronglyMeasurable).symm
      rw [hsub, hmap, integral_skewCoin]
      norm_num [skewVec]
    have hrhs_int : Integrable (fun ω' ↦ 2 * ‖S.x 1 ω'‖ ^ 2 +
        (1 / 16 : ℝ) ^ 2 * 2 * (4 + (skewVec (ω' (some (0, (⟨1, by decide⟩ : Fin 2))))) ^ 2)) P :=
      (hx1_sq_int'.const_mul 2).add (((integrable_const 4).add hvar1_int).const_mul _)
    have hmono := integral_mono hx2_sq_int hrhs_int hx2_le
    have hrhs_eq : ∫ ω', (2 * ‖S.x 1 ω'‖ ^ 2 +
          (1 / 16 : ℝ) ^ 2 * 2 * (4 + (skewVec (ω' (some (0, (⟨1, by decide⟩ : Fin 2))))) ^ 2)) ∂P =
        2 * ∫ ω', ‖S.x 1 ω'‖ ^ 2 ∂P +
          (1 / 16 : ℝ) ^ 2 * 2 *
            (4 + ∫ ω', (skewVec (ω' (some (0, (⟨1, by decide⟩ : Fin 2))))) ^ 2 ∂P) := by
      have hlin1 : ∫ ω', (2 * ‖S.x 1 ω'‖ ^ 2 +
            (1 / 16 : ℝ) ^ 2 * 2 *
              (4 + (skewVec (ω' (some (0, (⟨1, by decide⟩ : Fin 2))))) ^ 2)) ∂P =
          ∫ ω', 2 * ‖S.x 1 ω'‖ ^ 2 ∂P +
            ∫ ω', (1 / 16 : ℝ) ^ 2 * 2 *
              (4 + (skewVec (ω' (some (0, (⟨1, by decide⟩ : Fin 2))))) ^ 2) ∂P :=
        integral_add (hx1_sq_int'.const_mul 2) (((integrable_const 4).add hvar1_int).const_mul _)
      have hlin2 : ∫ ω', ((4 : ℝ) + (skewVec (ω' (some (0, (⟨1, by decide⟩ : Fin 2))))) ^ 2) ∂P =
          ∫ _ : Option (ℕ × Fin 2) → Bool, (4 : ℝ) ∂P +
            ∫ ω', (skewVec (ω' (some (0, (⟨1, by decide⟩ : Fin 2))))) ^ 2 ∂P :=
        integral_add (integrable_const 4) hvar1_int
      rw [hlin1, integral_const_mul, integral_const_mul, hlin2,
        integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [hrhs_eq, hEx1_sq, hvar1_eq] at hmono
    linarith
  have hEx_grad_le : ∫ ω', ∑ k ∈ Finset.Icc 1 K, S.γHat K ω' k * ‖id (S.x k ω')‖ ^ 2 ∂P ≤ 1 := by
    have hpt : ∀ ω', ∑ k ∈ Finset.Icc 1 K, S.γHat K ω' k * ‖id (S.x k ω')‖ ^ 2 ≤
        γm * (‖S.x 1 ω'‖ ^ 2 + ‖S.x 2 ω'‖ ^ 2) := fun ω' ↦ by
      rw [Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
      have h1 : S.γHat K ω' 1 * ‖S.x 1 ω'‖ ^ 2 ≤ γm * ‖S.x 1 ω'‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by rw [S.γHat_def, S.γ_def]; exact hstep_le _ _) (sq_nonneg _)
      have h2 : S.γHat K ω' 2 * ‖S.x 2 ω'‖ ^ 2 ≤ γm * ‖S.x 2 ω'‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by rw [S.γHat_def, S.γ_def]; exact hstep_le _ _) (sq_nonneg _)
      simp only [id_eq]; linarith
    have hx1_sq_int' : Integrable (fun ω' ↦ ‖S.x 1 ω'‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm (S.x_stronglyMeasurable 1).aestronglyMeasurable).mp
        (S.x_memLp 1)
    have hx2_sq_int : Integrable (fun ω' ↦ ‖S.x 2 ω'‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm (S.x_stronglyMeasurable 2).aestronglyMeasurable).mp
        (S.x_memLp 2)
    have hmono : ∫ ω', ∑ k ∈ Finset.Icc 1 K, S.γHat K ω' k * ‖id (S.x k ω')‖ ^ 2 ∂P ≤
        ∫ ω', γm * (‖S.x 1 ω'‖ ^ 2 + ‖S.x 2 ω'‖ ^ 2) ∂P :=
      integral_mono hlem11.2.2.1 ((hx1_sq_int'.add hx2_sq_int).const_mul γm) hpt
    have hrhs_eq : ∫ ω', γm * (‖S.x 1 ω'‖ ^ 2 + ‖S.x 2 ω'‖ ^ 2) ∂P =
        γm * (∫ ω', ‖S.x 1 ω'‖ ^ 2 ∂P + ∫ ω', ‖S.x 2 ω'‖ ^ 2 ∂P) := by
      have hadd := integral_add hx1_sq_int' hx2_sq_int
      change ∫ ω', (‖S.x 1 ω'‖ ^ 2 + ‖S.x 2 ω'‖ ^ 2) ∂P =
        ∫ ω', ‖S.x 1 ω'‖ ^ 2 ∂P + ∫ ω', ‖S.x 2 ω'‖ ^ 2 ∂P at hadd
      rw [integral_const_mul, hadd]
    rw [hrhs_eq, hEx1_sq, hγm_eq] at hmono
    linarith
  have hRHS_le : Δ / 2 + 2 * L * γm * S.σ ^ 2 *
        ((2 : ℝ) * γm + ∫ ω', ∑ k ∈ Finset.Icc 1 K, S.γHat K ω' k ∂P) +
        ζ ^ 2 * ((2 : ℝ) * γm + ∫ ω', ∑ k ∈ Finset.Icc 1 K, S.γHat K ω' k ∂P) +
        ∫ ω', ∑ k ∈ Finset.Icc 1 K, S.γHat K ω' k * ‖id (S.x k ω')‖ ^ 2 ∂P < 15 := by
    have hS_ub : (2 : ℝ) * γm + ∫ ω', ∑ k ∈ Finset.Icc 1 K, S.γHat K ω' k ∂P ≤ 1 / 2 := by
      linarith [hγm_eq, hsum_γ_ub]
    have h1 : 2 * L * γm * S.σ ^ 2 *
        ((2 : ℝ) * γm + ∫ ω', ∑ k ∈ Finset.Icc 1 K, S.γHat K ω' k ∂P) ≤ 1 / 8 := by
      have : 2 * L * γm * S.σ ^ 2 = 1 / 4 := by dsimp [L, σ]; rw [hγm_eq]; norm_num
      rw [this]; linarith
    have h2 : ζ ^ 2 * ((2 : ℝ) * γm + ∫ ω', ∑ k ∈ Finset.Icc 1 K, S.γHat K ω' k ∂P) ≤ 1 / 2 := by
      dsimp [ζ]; linarith
    have hEx_grad_le' :
        ∫ ω', ∑ k ∈ Finset.Icc 1 K, S.γHat K ω' k * ‖id (S.x k ω')‖ ^ 2 ∂P ≤ 1 := hEx_grad_le
    dsimp [Δ] at h1 h2 ⊢
    change 1 / 2 / 2 + 2 * L * γm * S.σ ^ 2 *
          (2 * γm + ∫ ω', ∑ k ∈ Finset.Icc 1 K, S.γHat K ω' k ∂P) +
        ζ ^ 2 * (2 * γm + ∫ ω', ∑ k ∈ Finset.Icc 1 K, S.γHat K ω' k ∂P) +
        ∫ ω', ∑ k ∈ Finset.Icc 1 K, S.γHat K ω' k * ‖id (S.x k ω')‖ ^ 2 ∂P < 15
    linarith [h1, h2, hEx_grad_le']
  exact ⟨Option (ℕ × Fin 2) → Bool, Bool, inferInstance, inferInstance, P, hP, mE, inferInstance,
    S, id, 0, K, L, Δ, ζ, by decide, hL, by norm_num [Δ], by norm_num [S, σ],
    hsmooth, hhet, hmin, hinit, rfl, ω0, hRHS_le.trans_le hLHS_ge⟩

end Papers.arxiv_2206_07638
