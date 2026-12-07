module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Cao, Benjamin Lu Davis, Wanchaloem
   Wunkaew, Xinyu Chang, "Elevator Optimization: Application of Spatial Process and Gibbs Random
   Field Approaches for Dumbwaiter Modeling and Multi-Dumbwaiter Systems", arXiv:2209.12401,
   https://arxiv.org/abs/2209.12401v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.UniformDifference
public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2209_12401.Defs
public import TauCeti.Probability.Distributions.Uniform.Basic

import all Papers.arxiv_2209_12401.Defs

import PaperLib.Probability.Distributions.UniformSpacingDependence
import Mathlib.Data.List.OfFn
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous-Space Spatial Process Analysis of the Dumbwaiter Model

Formalizes Section 5 (`Spatial Process Approach`, `main.tex:134-273`) of Cao, Davis, Wunkaew, and
Chang (`arXiv:2209.12401`) on top of the canonical uniform distribution
`TauCeti.Probability.uniformMeasure 0 1`, the symmetric tent and right-triangular spacing laws
(`ProbabilityTheory.tentDiffMeasure`, `ProbabilityTheory.triangularSpacingMeasure`), and the
uniform spacing dependence API (`ProbabilityTheory.pearsonCorr`), proved under standard Lean axioms:

- Canonical finite product space `canonicalUniformTupleMeasure M` on `(Fin M → ℝ, ⨂ᵢ U(0, 1))`;
- Signed displacement law `hasLaw_signedLeg_tentDiff` (`Z_k = Y - X ~ tentDiffMeasure`),
  self-convolution representation `signedLeg_pdf_eq_convolution` (`f_Z = 1_{[0, 1]} * 1_{[-1, 0]}`),
  and absolute leg length law `hasLaw_abs_sub_uniform_triangleLeg`
  (`R_k = |Y - X| ~ triangularSpacingMeasure`);
- **Theorem 5.1** (`theorem5_1_of_hasLaw_triangleLeg`, `theorem5_1_abs_sub_uniform`,
  `theorem5_1_canonicalTuple`): `E[R_k] = 1 / 3` and `Var(R_k) = 1 / 18` (`main.tex:191-198`);
- **Theorem 5.2** (`conditional_abs_sub_integral`, `conditional_abs_sub_sq_poly`,
  `integral_conditional_sq_poly`, `expectation_consecutive_legs_prod_eq`): conditional expected
  distance `(x_k^2 + (1 - x_k)^2) / 2`, squared polynomial
  `x_k^4 - 2 x_k^3 + 2 x_k^2 - x_k + 1 / 4`, and joint second cross-moment
  `E[R_k R_{k-1}] = 7 / 60` (`main.tex:209-244`);
- **Corollary 5.1** (`corollary5_1_cov_and_corr`): `Cov(R_k, R_{k-1}) = 1 / 180` and
  `Corr(R_k, R_{k-1}) = 1 / 10` (`main.tex:248-264`);
- Section 5.4 relabeling bridge (`sequentialPathLength_ofFn_eq_sum`,
  `expectation_interleavedCalls_sequentialPathLength`,
  `expectation_interleavedPair_sequentialPathLength`), 2-dependence (`indepFun_legs_of_two_le_dist`,
  `indepFun_nonadjacent_legs`), expected total distance `M / 3` (`expectation_totalJourneyLength`),
  empirical sample mean `1 / 3` (`expectation_sampleMean_legs`), exact total-distance and sample
  mean variances (`variance_totalJourneyLength`, `variance_sampleMean_legs`), quantitative Chebyshev
  Weak Law of Large Numbers (`weakLLN_sampleMean_legs`), 10-story real-world benchmark
  (`tenStoryBenchmark_distance_and_time`, noting the `14 / 45 min = 56 / 3 s` vs. `18 s` rounding
  in `README.md`), and the 4-coordinate non-vacuity witness `spatialProcess_canonicalTuple_witness`.
-/

public section

namespace Papers.arxiv_2209_12401

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal ProbabilityTheory Interval

/-! ### Canonical Uniform Tuple Space and Leg Laws -/

section Distributions

/-- Canonical finite product probability space `(Fin M → ℝ, ⨂ᵢ U(0, 1))` realizing `M`
independent `U(0, 1)` call locations `X₀, …, X_{M-1}`. -/
@[expose] noncomputable def canonicalUniformTupleMeasure (M : ℕ) : Measure (Fin M → ℝ) :=
  Measure.pi fun _ : Fin M ↦ TauCeti.Probability.uniformMeasure 0 1

/-- Definitional unfolding of `canonicalUniformTupleMeasure`. -/
theorem canonicalUniformTupleMeasure_def (M : ℕ) :
    canonicalUniformTupleMeasure M =
      Measure.pi fun _ : Fin M ↦ TauCeti.Probability.uniformMeasure 0 1 := rfl

noncomputable instance isProbabilityMeasure_canonicalUniformTupleMeasure (M : ℕ) :
    IsProbabilityMeasure (canonicalUniformTupleMeasure M) := by
  rw [canonicalUniformTupleMeasure_def]
  infer_instance

/-- Coordinate projections on `canonicalUniformTupleMeasure M` are mutually independent and
uniformly distributed on `[0, 1]`. -/
theorem canonicalUniformTuple_iIndep_and_uniform (M : ℕ) :
    iIndepFun (fun (i : Fin M) (ω : Fin M → ℝ) ↦ ω i) (canonicalUniformTupleMeasure M) ∧
      ∀ i : Fin M, pdf.IsUniform (fun ω : Fin M → ℝ ↦ ω i) (Set.Icc (0 : ℝ) 1)
        (canonicalUniformTupleMeasure M) := by
  rw [canonicalUniformTupleMeasure_def]
  refine ⟨iIndepFun_pi fun _ ↦ aemeasurable_id, fun i ↦ ?_⟩
  rw [ProbabilityTheory.isUniform_Icc_zero_one_iff_hasLaw_uniformMeasure]
  exact (measurePreserving_eval
    (fun _ : Fin M ↦ TauCeti.Probability.uniformMeasure 0 1) i).hasLaw

/-- Signed floor displacement `Z = Y - X` of two independent `U(0, 1)` calls has the symmetric
tent law `ProbabilityTheory.tentDiffMeasure` (`main.tex:180-185`). -/
theorem hasLaw_signedLeg_tentDiff {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : pdf.IsUniform X (Set.Icc (0 : ℝ) 1) P)
    (hY : pdf.IsUniform Y (Set.Icc (0 : ℝ) 1) P)
    (hXY : X ⟂ᵢ[P] Y) :
    HasLaw (fun ω ↦ Y ω - X ω) ProbabilityTheory.tentDiffMeasure P :=
  ProbabilityTheory.hasLaw_sub_uniform_tentDiff hX hY hXY

/-- Self-convolution formula for the signed leg displacement density `f_Z = 1_{[0,1]} * 1_{[-1,0]}`
(`main.tex:182`). -/
theorem signedLeg_pdf_eq_convolution (z : ℝ) :
    (∫ x : ℝ, (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x *
      (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) (x - z)) =
      ProbabilityTheory.tentDiffPdf z :=
  ProbabilityTheory.tentDiffPdf_eq_convolution z

/-- Absolute leg length `R = |Y - X|` of two independent `U(0, 1)` calls has the right-triangular
law `ProbabilityTheory.triangularSpacingMeasure` (`main.tex:186-190`). -/
theorem hasLaw_abs_sub_uniform_triangleLeg {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : pdf.IsUniform X (Set.Icc (0 : ℝ) 1) P)
    (hY : pdf.IsUniform Y (Set.Icc (0 : ℝ) 1) P)
    (hXY : X ⟂ᵢ[P] Y) :
    HasLaw (fun ω ↦ |Y ω - X ω|) ProbabilityTheory.triangularSpacingMeasure P :=
  ProbabilityTheory.hasLaw_abs_sub_uniform_triangularSpacing hX hY hXY

end Distributions

/-! ### Theorem 5.1: Mean `1 / 3` and Variance `1 / 18` of Leg Lengths -/

section Theorem5_1

/-- **Theorem 5.1 (Density Form, `main.tex:191-198`)**: any random variable `R` with law
`ProbabilityTheory.triangularSpacingMeasure` has expectation `1 / 3` and variance `1 / 18`. -/
theorem theorem5_1_of_hasLaw_triangleLeg {Ω : Type*} [MeasurableSpace Ω]
    {R : Ω → ℝ} {P : Measure Ω} (hR : HasLaw R ProbabilityTheory.triangularSpacingMeasure P) :
    P[R] = 1 / 3 ∧ Var[R; P] = 1 / 18 :=
  ⟨hR.integral_eq.trans ProbabilityTheory.integral_id_triangularSpacingMeasure,
    hR.variance_eq.trans ProbabilityTheory.variance_id_triangularSpacingMeasure⟩

/-- **Theorem 5.1 (I.I.D. Uniform Call Form, `main.tex:191-198`)**: for independent `U(0, 1)` calls
`X` and `Y`, `E[|Y - X|] = 1 / 3` and `Var(|Y - X|) = 1 / 18`. -/
theorem theorem5_1_abs_sub_uniform {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : pdf.IsUniform X (Set.Icc (0 : ℝ) 1) P)
    (hY : pdf.IsUniform Y (Set.Icc (0 : ℝ) 1) P)
    (hXY : X ⟂ᵢ[P] Y) :
    P[fun ω ↦ |Y ω - X ω|] = 1 / 3 ∧ Var[fun ω ↦ |Y ω - X ω|; P] = 1 / 18 :=
  ⟨ProbabilityTheory.expectation_abs_sub_uniform hX hY hXY,
    ProbabilityTheory.variance_abs_sub_uniform hX hY hXY⟩

/-- **Theorem 5.1 (Canonical Product Realization)**: on `canonicalUniformTupleMeasure M`, for any
leg index `k` with `k + 1 < M`, the leg length `|ω (k + 1) - ω k|` has expectation `1 / 3` and
variance `1 / 18`. -/
theorem theorem5_1_canonicalTuple {M k : ℕ} (hk : k + 1 < M) :
    (canonicalUniformTupleMeasure M)[fun ω : Fin M → ℝ ↦
      |ω ⟨k + 1, hk⟩ - ω ⟨k, Nat.lt_of_succ_lt hk⟩|] = 1 / 3 ∧
      Var[fun ω : Fin M → ℝ ↦ |ω ⟨k + 1, hk⟩ - ω ⟨k, Nat.lt_of_succ_lt hk⟩|;
        canonicalUniformTupleMeasure M] = 1 / 18 := by
  obtain ⟨hindep, hunif⟩ := canonicalUniformTuple_iIndep_and_uniform M
  have hne : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin M) ≠ ⟨k + 1, hk⟩ := by
    simp [Fin.ext_iff]
  exact theorem5_1_abs_sub_uniform
    (hunif ⟨k, Nat.lt_of_succ_lt hk⟩) (hunif ⟨k + 1, hk⟩) (hindep.indepFun hne)

end Theorem5_1

/-! ### Theorem 5.2 and Corollary 5.1: Consecutive Leg Cross-Moment, Covariance & Correlation -/

section Theorem5_2_And_Corollary5_1

/-- Conditional expected distance `E[|x - U|]` given `X_k = x ∈ [0, 1]` for `U ~ U(0, 1)`:
`∫ y in 0..1, |x - y| = (x^2 + (1 - x)^2) / 2` (`main.tex:233-234`). -/
theorem conditional_abs_sub_integral {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (∫ y in (0 : ℝ)..1, |x - y|) = (1 / 2 : ℝ) * (x ^ 2 + (1 - x) ^ 2) :=
  ProbabilityTheory.conditional_abs_sub_unitInterval hx0 hx1

/-- Polynomial identity for the squared conditional expectation (`main.tex:235`):
`((1 / 2) * (x^2 + (1 - x)^2))^2 = x^4 - 2 x^3 + 2 x^2 - x + 1 / 4`. -/
theorem conditional_abs_sub_sq_poly (x : ℝ) :
    ((1 / 2 : ℝ) * (x ^ 2 + (1 - x) ^ 2)) ^ 2 = x ^ 4 - 2 * x ^ 3 + 2 * x ^ 2 - x + 1 / 4 :=
  ProbabilityTheory.conditional_abs_sub_sq_poly x

/-- Outer unit-interval integral (`main.tex:240-241`):
`∫ x in 0..1, (x^4 - 2 x^3 + 2 x^2 - x + 1/4) = 7 / 60`. -/
theorem integral_conditional_sq_poly :
    (∫ x in (0 : ℝ)..1, (x ^ 4 - 2 * x ^ 3 + 2 * x ^ 2 - x + 1 / 4)) = 7 / 60 :=
  ProbabilityTheory.integral_conditional_abs_sub_sq_poly

/-- **Theorem 5.2 (`main.tex:209-244`)**: for i.i.d. `U(0, 1)` floor positions `X`, consecutive leg
lengths `R_{k-1} = |X_k - X_{k-1}|` and `R_k = |X_{k+1} - X_k|` (`1 ≤ k`) satisfy
`E[R_k * R_{k-1}] = 7 / 60`. -/
theorem expectation_consecutive_legs_prod_eq {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hindep : iIndepFun X P)
    (hunif : ∀ i : ℕ, pdf.IsUniform (X i) (Set.Icc (0 : ℝ) 1) P)
    {k : ℕ} (hk : 1 ≤ k) :
    P[fun ω ↦ |X (k + 1) ω - X k ω| * |X k ω - X (k - 1) ω|] = 7 / 60 :=
  ProbabilityTheory.expectation_consecutive_uniform_spacings_mul hindep hunif hk

/-- **Corollary 5.1 (`main.tex:248-264`)**: for i.i.d. `U(0, 1)` floor calls `X`, consecutive leg
lengths `R_{k-1} = |X_k - X_{k-1}|` and `R_k = |X_{k+1} - X_k|` (`1 ≤ k`) have covariance `1 / 180`
and Pearson correlation `1 / 10`. -/
theorem corollary5_1_cov_and_corr {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hindep : iIndepFun X P)
    (hunif : ∀ i : ℕ, pdf.IsUniform (X i) (Set.Icc (0 : ℝ) 1) P)
    {k : ℕ} (hk : 1 ≤ k) :
    cov[fun ω ↦ |X (k + 1) ω - X k ω|, fun ω ↦ |X k ω - X (k - 1) ω|; P] = 1 / 180 ∧
      ProbabilityTheory.pearsonCorr (fun ω ↦ |X (k + 1) ω - X k ω|)
        (fun ω ↦ |X k ω - X (k - 1) ω|) P = 1 / 10 :=
  ⟨ProbabilityTheory.covariance_consecutive_uniform_spacings hindep hunif hk,
    ProbabilityTheory.pearsonCorr_consecutive_uniform_spacings hindep hunif hk⟩

end Theorem5_2_And_Corollary5_1

/-! ### 2-Dependence, Total Journey Distance, Benchmark, and Canonical Witness -/

section AsymptoticAndRealWorld

/-- **General 2-Dependence (`main.tex:266`)**: for `j + 2 ≤ k`, the leg lengths
`R_j = |X_{j+1} - X_j|` and `R_k = |X_{k+1} - X_k|` depend on disjoint coordinate pairs
`{j, j + 1}` and `{k, k + 1}` and are therefore independent. -/
theorem indepFun_legs_of_two_le_dist {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hindep : iIndepFun X P)
    (hunif : ∀ i : ℕ, pdf.IsUniform (X i) (Set.Icc (0 : ℝ) 1) P)
    {j k : ℕ} (hjk : j + 2 ≤ k) :
    (fun ω ↦ |X (j + 1) ω - X j ω|) ⟂ᵢ[P] (fun ω ↦ |X (k + 1) ω - X k ω|) :=
  ProbabilityTheory.indepFun_nonadjacent_uniform_spacings hindep hunif hjk

/-- **2-Dependence (`main.tex:266`)**: for `1 ≤ k`, non-adjacent leg lengths
`R_{k-1} = |X_k - X_{k-1}|` and `R_{k+1} = |X_{k+2} - X_{k+1}|` are independent. -/
theorem indepFun_nonadjacent_legs {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hindep : iIndepFun X P)
    (hunif : ∀ i : ℕ, pdf.IsUniform (X i) (Set.Icc (0 : ℝ) 1) P)
    {k : ℕ} (hk : 1 ≤ k) :
    (fun ω ↦ |X k ω - X (k - 1) ω|) ⟂ᵢ[P] (fun ω ↦ |X (k + 2) ω - X (k + 1) ω|) := by
  have h := indepFun_legs_of_two_le_dist hindep hunif (j := k - 1) (k := k + 1) (by omega)
  rwa [Nat.sub_add_cancel hk] at h

/-- Expected total traversed distance over `M` successive legs `∑_{k < M} |X_{k+1} - X_k|`
equals `M / 3` (`main.tex:178, 266`). -/
theorem expectation_totalJourneyLength {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hindep : iIndepFun X P)
    (hunif : ∀ i : ℕ, pdf.IsUniform (X i) (Set.Icc (0 : ℝ) 1) P)
    (M : ℕ) :
    P[fun ω ↦ ∑ k ∈ Finset.range M, |X (k + 1) ω - X k ω|] = (M : ℝ) / 3 :=
  ProbabilityTheory.expectation_sum_uniform_spacings hindep hunif M

/-- Expected empirical sample mean `(1 / M) ∑_{k < M} |X_{k+1} - X_k|` of `M > 0` leg lengths
equals `1 / 3` (`main.tex:266`). -/
theorem expectation_sampleMean_legs {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hindep : iIndepFun X P)
    (hunif : ∀ i : ℕ, pdf.IsUniform (X i) (Set.Icc (0 : ℝ) 1) P)
    {M : ℕ} (hM : 0 < M) :
    P[fun ω ↦ (∑ k ∈ Finset.range M, |X (k + 1) ω - X k ω|) / M] = 1 / 3 := by
  rw [integral_div, expectation_totalJourneyLength hindep hunif M]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)
  field_simp

private theorem sequentialPathLength_ofFn_nat_succ (m : ℕ) (g : ℕ → ℝ) :
    sequentialPathLength (List.ofFn fun i : Fin (m + 1) ↦ g i.1) =
      ∑ k ∈ Finset.range m, |g (k + 1) - g k| := by
  induction m generalizing g with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    rw [List.ofFn_succ, List.ofFn_zero]
    rfl
  | succ k ih =>
    rw [List.ofFn_succ, Fin.val_zero]
    have htail : (List.ofFn fun i : Fin (k + 1) ↦ g (i.succ : ℕ)) =
        g 1 :: List.ofFn fun i : Fin k ↦ g (i.succ.succ : ℕ) := by
      rw [List.ofFn_succ]
      rfl
    have hstep : sequentialPathLength (g 0 :: List.ofFn fun i : Fin (k + 1) ↦ g (i.succ : ℕ)) =
        |g 1 - g 0| +
          sequentialPathLength (List.ofFn fun i : Fin (k + 1) ↦ g (i.succ : ℕ)) := by
      rw [htail]
      rfl
    rw [hstep, show (fun i : Fin (k + 1) ↦ g (i.succ : ℕ)) =
        (fun i : Fin (k + 1) ↦ g (i.1 + 1)) from rfl,
      ih (fun j ↦ g (j + 1)), Finset.sum_range_succ']
    simp [add_comm]

/-- For `1 ≤ M` and any real trajectory `g : ℕ → ℝ`, `sequentialPathLength` along the prefix
`[g 0, …, g (M - 1)]` equals `∑ k < M - 1, |g (k + 1) - g k|` (`main.tex:175-178`). -/
theorem sequentialPathLength_ofFn_eq_sum {M : ℕ} (hM : 1 ≤ M) (g : ℕ → ℝ) :
    sequentialPathLength (List.ofFn fun i : Fin M ↦ g i.1) =
      ∑ k ∈ Finset.range (M - 1), |g (k + 1) - g k| := by
  have hcast : M = (M - 1) + 1 := by omega
  rw [List.ofFn_congr hcast]
  simpa using sequentialPathLength_ofFn_nat_succ (M - 1) g

/-- **Section 5.4 Relabeling Bridge (`main.tex:172-177`)**: for `1 ≤ n` and an i.i.d. `U(0, 1)`
call-and-destination sequence `Z₀, Z₁, …, Z_{2n-1}` representing the interleaved trajectory
`X₀ → Y₀ → X₁ → Y₁ → ⋯ → X_{n-1} → Y_{n-1}`, the expected sequential path length equals
`(2 * n - 1) / 3`. -/
theorem expectation_interleavedCalls_sequentialPathLength {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hindep : iIndepFun Z P)
    (hunif : ∀ i : ℕ, pdf.IsUniform (Z i) (Set.Icc (0 : ℝ) 1) P)
    {n : ℕ} (hn : 1 ≤ n) :
    P[fun ω ↦ sequentialPathLength (List.ofFn fun i : Fin (2 * n) ↦ Z i.1 ω)] =
      ((2 * n - 1 : ℕ) : ℝ) / 3 := by
  have hn2 : 1 ≤ 2 * n := by omega
  have hlen : ∀ ω : Ω,
      sequentialPathLength (List.ofFn fun i : Fin (2 * n) ↦ Z i.1 ω) =
        ∑ k ∈ Finset.range (2 * n - 1), |Z (k + 1) ω - Z k ω| :=
    fun ω ↦ sequentialPathLength_ofFn_eq_sum hn2 (fun k ↦ Z k ω)
  simp_rw [hlen]
  exact expectation_totalJourneyLength hindep hunif (2 * n - 1)

private theorem interleaveIdx_injective :
    Function.Injective (fun k : ℕ ↦ if k % 2 = 0 then Sum.inl (k / 2) else Sum.inr (k / 2)) := by
  intro a b hab
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0 <;>
    simp only [ha, hb, ↓reduceIte, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hab <;>
    omega

private theorem list_ofFn_interleaved {n : ℕ} (x y : ℕ → ℝ) :
    (List.ofFn fun i : Fin (2 * n) ↦ if i.1 % 2 = 0 then x (i.1 / 2) else y (i.1 / 2)) =
      (List.ofFn fun j : Fin n ↦ [x j.1, y j.1]).flatten := by
  rw [List.ofFn_mul']
  congr 1
  refine List.ofFn_inj.mpr (funext fun j ↦ ?_)
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  have hmod0 : ∀ a : ℕ, (2 * a) % 2 = 0 := fun a ↦ by omega
  have hmod1 : ∀ a : ℕ, (2 * a + 1) % 2 ≠ 0 := fun a ↦ by omega
  have hdiv0 : ∀ a : ℕ, (2 * a) / 2 = a := fun a ↦ by omega
  have hdiv1 : ∀ a : ℕ, (2 * a + 1) / 2 = a := fun a ↦ by omega
  simp only [Fin.val_zero, Fin.val_succ, zero_add, add_zero, hmod0, hmod1, ↓reduceIte,
    hdiv0, hdiv1]

/-- **Section 5.4 Interleaved Origin–Destination Trajectory (`main.tex:170-177`)**: for `1 ≤ n`
and jointly independent `U(0, 1)` origins `X` and destinations `Y`, relabeling the interleaved
trajectory `[X 0, Y 0, …, X (n - 1), Y (n - 1)]` into a single `2 * n`-step i.i.d. sequence
yields expected sequential path length `(2 * n - 1) / 3`. -/
theorem expectation_interleavedPair_sequentialPathLength {Ω : Type*} [MeasurableSpace Ω]
    {X Y : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hindep : iIndepFun (Sum.elim X Y) P)
    (hunifX : ∀ i : ℕ, pdf.IsUniform (X i) (Set.Icc (0 : ℝ) 1) P)
    (hunifY : ∀ i : ℕ, pdf.IsUniform (Y i) (Set.Icc (0 : ℝ) 1) P)
    {n : ℕ} (hn : 1 ≤ n) :
    P[fun ω ↦ sequentialPathLength
      (List.ofFn fun j : Fin n ↦ [X j.1 ω, Y j.1 ω]).flatten] =
      ((2 * n - 1 : ℕ) : ℝ) / 3 := by
  let idx : ℕ → ℕ ⊕ ℕ := fun k ↦ if k % 2 = 0 then Sum.inl (k / 2) else Sum.inr (k / 2)
  let Z : ℕ → Ω → ℝ := fun k ω ↦ Sum.elim X Y (idx k) ω
  have hindepZ : iIndepFun Z P := hindep.precomp interleaveIdx_injective
  have hunifZ : ∀ i : ℕ, pdf.IsUniform (Z i) (Set.Icc (0 : ℝ) 1) P := by
    intro i
    by_cases hi : i % 2 = 0
    · simpa only [Z, idx, hi, ↓reduceIte, Sum.elim_inl] using hunifX (i / 2)
    · simpa only [Z, idx, hi, ↓reduceIte, Sum.elim_inr] using hunifY (i / 2)
  have hZ : ∀ ω : Ω,
      (List.ofFn fun j : Fin n ↦ [X j.1 ω, Y j.1 ω]).flatten =
        List.ofFn fun i : Fin (2 * n) ↦ Z i.1 ω := by
    intro ω
    rw [← list_ofFn_interleaved (fun k ↦ X k ω) (fun k ↦ Y k ω)]
    congr 1
    refine funext fun i ↦ ?_
    by_cases hi : i.1 % 2 = 0 <;> simp [Z, idx, hi]
  simp_rw [hZ]
  exact expectation_interleavedCalls_sequentialPathLength hindepZ hunifZ hn

private theorem memLp_two_uniform_leg {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hindep : iIndepFun X P)
    (hunif : ∀ i : ℕ, pdf.IsUniform (X i) (Set.Icc (0 : ℝ) 1) P)
    (k : ℕ) :
    MemLp (fun ω ↦ |X (k + 1) ω - X k ω|) 2 P :=
  (hasLaw_abs_sub_uniform_triangleLeg (hunif k) (hunif (k + 1))
    (hindep.indepFun (by omega : k ≠ k + 1))).memLp
    ProbabilityTheory.memLp_two_id_triangularSpacingMeasure

private theorem cov_sum_uniform_legs {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hindep : iIndepFun X P)
    (hunif : ∀ i : ℕ, pdf.IsUniform (X i) (Set.Icc (0 : ℝ) 1) P)
    (m : ℕ) :
    cov[fun ω ↦ ∑ k ∈ Finset.range m, |X (k + 1) ω - X k ω|,
        fun ω ↦ |X (m + 1) ω - X m ω|; P] =
      if m = 0 then 0 else 1 / 180 := by
  let R : ℕ → Ω → ℝ := fun k ω ↦ |X (k + 1) ω - X k ω|
  have hmem : ∀ k : ℕ, MemLp (R k) 2 P := memLp_two_uniform_leg hindep hunif
  change cov[fun ω ↦ ∑ k ∈ Finset.range m, R k ω, R m; P] = if m = 0 then 0 else 1 / 180
  rw [ProbabilityTheory.covariance_fun_sum_left' (fun k _ ↦ hmem k) (hmem m)]
  cases m with
  | zero => simp
  | succ j =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rw [Finset.sum_range_succ]
    have hprev : ∑ k ∈ Finset.range j, cov[R k, R (j + 1); P] = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hind : R k ⟂ᵢ[P] R (j + 1) :=
        indepFun_legs_of_two_le_dist hindep hunif (by omega)
      exact hind.covariance_eq_zero (hmem k) (hmem (j + 1))
    have hlast : cov[R j, R (j + 1); P] = 1 / 180 := by
      rw [ProbabilityTheory.covariance_comm]
      exact (corollary5_1_cov_and_corr hindep hunif (k := j + 1) (by omega)).1
    rw [hprev, zero_add, hlast]

/-- **Section 5.4 Exact Total Distance Variance (`main.tex:266`)**: for i.i.d. `U(0, 1)` floor
calls `X`, the variance of the `M`-leg total journey distance `∑ k < M, |X (k + 1) - X k|`
equals `0` when `M = 0` and `M / 15 - 1 / 90` when `1 ≤ M`. -/
theorem variance_totalJourneyLength {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hindep : iIndepFun X P)
    (hunif : ∀ i : ℕ, pdf.IsUniform (X i) (Set.Icc (0 : ℝ) 1) P)
    (M : ℕ) :
    Var[fun ω ↦ ∑ k ∈ Finset.range M, |X (k + 1) ω - X k ω|; P] =
      if M = 0 then 0 else (M : ℝ) / 15 - 1 / 90 := by
  let R : ℕ → Ω → ℝ := fun k ω ↦ |X (k + 1) ω - X k ω|
  have hmem : ∀ k : ℕ, MemLp (R k) 2 P := memLp_two_uniform_leg hindep hunif
  induction M with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, ↓reduceIte]
    exact ProbabilityTheory.variance_zero P
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    have hsum_mem : MemLp (fun ω ↦ ∑ k ∈ Finset.range m, R k ω) 2 P :=
      memLp_finsetSum (Finset.range m) fun k _ ↦ hmem k
    rw [ProbabilityTheory.variance_fun_add hsum_mem (hmem m), ih,
      cov_sum_uniform_legs hindep hunif m,
      (theorem5_1_abs_sub_uniform (hunif m) (hunif (m + 1))
        (hindep.indepFun (by omega : m ≠ m + 1))).2]
    cases m with
    | zero =>
      simp only [↓reduceIte, zero_add, Nat.cast_one]
      norm_num
    | succ j =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      push_cast
      ring

/-- Exact variance of the empirical sample mean `(1 / M) ∑_{k < M} |X_{k+1} - X_k|` for `0 < M`
(`main.tex:266`). -/
theorem variance_sampleMean_legs {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hindep : iIndepFun X P)
    (hunif : ∀ i : ℕ, pdf.IsUniform (X i) (Set.Icc (0 : ℝ) 1) P)
    {M : ℕ} (hM : 0 < M) :
    Var[fun ω ↦ (∑ k ∈ Finset.range M, |X (k + 1) ω - X k ω|) / M; P] =
      ((M : ℝ) / 15 - 1 / 90) / (M : ℝ) ^ 2 := by
  have hM0 : M ≠ 0 := Nat.pos_iff_ne_zero.mp hM
  simp_rw [div_eq_mul_inv]
  rw [ProbabilityTheory.variance_mul_const, variance_totalJourneyLength hindep hunif M,
    ite_eq_right_iff.mpr fun h ↦ absurd h hM0]
  ring

/-- **Section 5.4 Quantitative Weak Law of Large Numbers (`main.tex:266`)**: for `0 < M` and
`0 < ε`, Chebyshev's inequality applied to the exact variance `(M / 15 - 1 / 90) / M^2` of the
empirical sample mean of `M` successive leg lengths yields the `O(1 / (M * ε^2))` concentration
bound `P(|S_M - 1 / 3| ≥ ε) ≤ 1 / (15 * M * ε^2)`. -/
theorem weakLLN_sampleMean_legs {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hindep : iIndepFun X P)
    (hunif : ∀ i : ℕ, pdf.IsUniform (X i) (Set.Icc (0 : ℝ) 1) P)
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hε : 0 < ε) :
    P {ω | ε ≤ |(∑ k ∈ Finset.range M, |X (k + 1) ω - X k ω|) / M - 1 / 3|} ≤
      ENNReal.ofReal (1 / (15 * M * ε ^ 2)) := by
  let S : Ω → ℝ := fun ω ↦ (∑ k ∈ Finset.range M, |X (k + 1) ω - X k ω|) / M
  have hsum_mem : MemLp (fun ω ↦ ∑ k ∈ Finset.range M, |X (k + 1) ω - X k ω|) 2 P :=
    memLp_finsetSum (Finset.range M) fun k _ ↦ memLp_two_uniform_leg hindep hunif k
  have hS_mem : MemLp S 2 P := by
    simpa [S, div_eq_mul_inv, mul_comm] using hsum_mem.const_mul ((M : ℝ)⁻¹)
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hS_mem hε
  have hmean : P[S] = 1 / 3 := expectation_sampleMean_legs hindep hunif hM
  have hvar : Var[S; P] = ((M : ℝ) / 15 - 1 / 90) / (M : ℝ) ^ 2 :=
    variance_sampleMean_legs hindep hunif hM
  rw [hmean] at hcheb
  refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hvar, div_div]
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hMpos) hε2) (by positivity)]
  have hpos : 0 < 15 * (M : ℝ) * ε ^ 2 := by positivity
  have h1 : ((M : ℝ) / 15 - 1 / 90) * (15 * (M : ℝ) * ε ^ 2) ≤
      ((M : ℝ) / 15) * (15 * (M : ℝ) * ε ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) hpos.le
  have h2 : ((M : ℝ) / 15) * (15 * (M : ℝ) * ε ^ 2) = 1 * ((M : ℝ) ^ 2 * ε ^ 2) := by
    ring
  linarith

/-- **Real-World 10-Story Benchmark (`main.tex:270`)**: in a 10-story building with `4.2 m` per
floor (`42 m` total height) and elevator velocity `45 m/min`, the expected distance per call is
`(1 / 3) * 42 = 14 m`, and the exact expected travel time is `(14 / 45) * 60 = 56 / 3` seconds
(within `2 / 3 < 1` second of the paper's `18`-second rounded estimate). -/
theorem tenStoryBenchmark_distance_and_time :
    let floorHeight : ℝ := 42 / 10
    let numFloors : ℝ := 10
    let buildingHeight : ℝ := numFloors * floorHeight
    let velocityMetersPerMin : ℝ := 45
    let avgDistance : ℝ := (1 / 3 : ℝ) * buildingHeight
    let avgTimeSeconds : ℝ := (avgDistance / velocityMetersPerMin) * 60
    buildingHeight = 42 ∧ avgDistance = 14 ∧ avgTimeSeconds = 56 / 3 ∧
      |avgTimeSeconds - 18| < 1 := by
  dsimp only
  norm_num

private theorem measurePreserving_fin4_to_fin3 :
    MeasurePreserving
      (fun (ω : Fin 4 → ℝ) (i : Fin 3) ↦ ω ((3 : Fin 4).succAbove i))
      (canonicalUniformTupleMeasure 4)
      (Measure.pi fun _ : Fin 3 ↦ TauCeti.Probability.uniformMeasure 0 1) := by
  rw [canonicalUniformTupleMeasure_def]
  exact measurePreserving_snd.comp (measurePreserving_piFinSuccAbove
    (fun _ : Fin 4 ↦ TauCeti.Probability.uniformMeasure 0 1) 3)

/-- Non-vacuity witness on `canonicalUniformTupleMeasure 4` realizing four independent `U(0, 1)`
floor calls and simultaneously verifying Theorem 5.1 (`E[R₀] = 1 / 3`, `Var(R₀) = 1 / 18`),
Theorem 5.2 (`E[R₁ R₀] = 7 / 60`), Corollary 5.1 (`Cov(R₁, R₀) = 1 / 180`,
`Corr(R₁, R₀) = 1 / 10`), and 2-dependence (`R₀ ⟂ᵢ R₂`). -/
theorem spatialProcess_canonicalTuple_witness :
    (canonicalUniformTupleMeasure 4)[fun ω : Fin 4 → ℝ ↦ |ω 1 - ω 0|] = 1 / 3 ∧
      Var[fun ω : Fin 4 → ℝ ↦ |ω 1 - ω 0|; canonicalUniformTupleMeasure 4] = 1 / 18 ∧
      (canonicalUniformTupleMeasure 4)[fun ω : Fin 4 → ℝ ↦
        |ω 2 - ω 1| * |ω 1 - ω 0|] = 7 / 60 ∧
      cov[fun ω : Fin 4 → ℝ ↦ |ω 2 - ω 1|, fun ω : Fin 4 → ℝ ↦ |ω 1 - ω 0|;
        canonicalUniformTupleMeasure 4] = 1 / 180 ∧
      ProbabilityTheory.pearsonCorr (fun ω : Fin 4 → ℝ ↦ |ω 2 - ω 1|)
        (fun ω : Fin 4 → ℝ ↦ |ω 1 - ω 0|) (canonicalUniformTupleMeasure 4) = 1 / 10 ∧
      (fun ω : Fin 4 → ℝ ↦ |ω 1 - ω 0|) ⟂ᵢ[canonicalUniformTupleMeasure 4]
        (fun ω : Fin 4 → ℝ ↦ |ω 3 - ω 2|) := by
  let P : Measure (Fin 4 → ℝ) := canonicalUniformTupleMeasure 4
  obtain ⟨hindep, hunif⟩ := canonicalUniformTuple_iIndep_and_uniform 4
  obtain ⟨hmean0, hvar0⟩ := theorem5_1_canonicalTuple (M := 4) (k := 0) (by decide)
  obtain ⟨hmean1, hvar1⟩ := theorem5_1_canonicalTuple (M := 4) (k := 1) (by decide)
  have hmean0' : P[fun ω : Fin 4 → ℝ ↦ |ω 1 - ω 0|] = 1 / 3 := hmean0
  have hvar0' : Var[fun ω : Fin 4 → ℝ ↦ |ω 1 - ω 0|; P] = 1 / 18 := hvar0
  have hmean1' : P[fun ω : Fin 4 → ℝ ↦ |ω 2 - ω 1|] = 1 / 3 := hmean1
  have hvar1' : Var[fun ω : Fin 4 → ℝ ↦ |ω 2 - ω 1|; P] = 1 / 18 := hvar1
  let P₃ : Measure (Fin 3 → ℝ) :=
    Measure.pi fun _ : Fin 3 ↦ TauCeti.Probability.uniformMeasure 0 1
  let π : (Fin 4 → ℝ) → (Fin 3 → ℝ) := fun ω i ↦ ω ((3 : Fin 4).succAbove i)
  have hmp : MeasurePreserving π P P₃ := measurePreserving_fin4_to_fin3
  let f₁ : (Fin 3 → ℝ) → ℝ := fun η ↦ |η 2 - η 1|
  let f₀ : (Fin 3 → ℝ) → ℝ := fun η ↦ |η 1 - η 0|
  have hf₁_meas : Measurable f₁ := by fun_prop
  have hf₀_meas : Measurable f₀ := by fun_prop
  have hindep3 : iIndepFun (fun (i : Fin 3) (η : Fin 3 → ℝ) ↦ η i) P₃ :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hunif3 : ∀ i : Fin 3, pdf.IsUniform (fun η : Fin 3 → ℝ ↦ η i) (Set.Icc (0 : ℝ) 1) P₃ :=
    fun i ↦ ProbabilityTheory.isUniform_Icc_zero_one_iff_hasLaw_uniformMeasure.mpr
      (measurePreserving_eval (fun _ : Fin 3 ↦ TauCeti.Probability.uniformMeasure 0 1) i).hasLaw
  have hmem0 : MemLp (fun ω : Fin 4 → ℝ ↦ |ω 1 - ω 0|) 2 P :=
    (hasLaw_abs_sub_uniform_triangleLeg (hunif 0) (hunif 1) (hindep.indepFun (by decide))).memLp
      ProbabilityTheory.memLp_two_id_triangularSpacingMeasure
  have hmem1 : MemLp (fun ω : Fin 4 → ℝ ↦ |ω 2 - ω 1|) 2 P :=
    (hasLaw_abs_sub_uniform_triangleLeg (hunif 1) (hunif 2) (hindep.indepFun (by decide))).memLp
      ProbabilityTheory.memLp_two_id_triangularSpacingMeasure
  have hmem3_0 : MemLp f₀ 2 P₃ :=
    (hasLaw_abs_sub_uniform_triangleLeg (hunif3 0) (hunif3 1) (hindep3.indepFun (by decide))).memLp
      ProbabilityTheory.memLp_two_id_triangularSpacingMeasure
  have hmem3_1 : MemLp f₁ 2 P₃ :=
    (hasLaw_abs_sub_uniform_triangleLeg (hunif3 1) (hunif3 2) (hindep3.indepFun (by decide))).memLp
      ProbabilityTheory.memLp_two_id_triangularSpacingMeasure
  have hcov : cov[fun ω : Fin 4 → ℝ ↦ |ω 2 - ω 1|, fun ω : Fin 4 → ℝ ↦ |ω 1 - ω 0|; P] =
      1 / 180 := by
    have hmem1_comp : MemLp (f₁ ∘ π) 2 P := hmem1
    have hmem0_comp : MemLp (f₀ ∘ π) 2 P := hmem0
    change cov[f₁ ∘ π, f₀ ∘ π; P] = 1 / 180
    rw [covariance_eq_sub hmem1_comp hmem0_comp]
    change (∫ x, (f₁ * f₀) (π x) ∂P) - (∫ x, f₁ (π x) ∂P) * ∫ x, f₀ (π x) ∂P = 1 / 180
    rw [← integral_map hmp.measurable.aemeasurable (hf₁_meas.mul hf₀_meas).aestronglyMeasurable,
      ← integral_map hmp.measurable.aemeasurable hf₁_meas.aestronglyMeasurable,
      ← integral_map hmp.measurable.aemeasurable hf₀_meas.aestronglyMeasurable, hmp.map_eq]
    have hcov3 : cov[f₁, f₀; P₃] = 1 / 180 :=
      ProbabilityTheory.uniformSpacing_three_coord_witness.1
    rw [covariance_eq_sub hmem3_1 hmem3_0] at hcov3
    exact hcov3
  have hprod : P[fun ω : Fin 4 → ℝ ↦ |ω 2 - ω 1| * |ω 1 - ω 0|] = 7 / 60 := by
    have hcov' := hcov
    rw [covariance_eq_sub hmem1 hmem0] at hcov'
    simp only [Pi.mul_apply] at hcov'
    rw [hmean1', hmean0'] at hcov'
    linarith
  have hcorr : ProbabilityTheory.pearsonCorr (fun ω : Fin 4 → ℝ ↦ |ω 2 - ω 1|)
      (fun ω : Fin 4 → ℝ ↦ |ω 1 - ω 0|) P = 1 / 10 := by
    rw [ProbabilityTheory.pearsonCorr_def, hcov, hvar1', hvar0',
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hmeas_abs_sub : Measurable (fun p : ℝ × ℝ ↦ |p.2 - p.1|) := by fun_prop
  have hind02 : (fun ω : Fin 4 → ℝ ↦ |ω 1 - ω 0|) ⟂ᵢ[P]
      (fun ω : Fin 4 → ℝ ↦ |ω 3 - ω 2|) :=
    (hindep.indepFun_prodMk_prodMk₀ (fun i ↦ (hunif i).aemeasurable)
      0 1 2 3 (by decide) (by decide) (by decide) (by decide)).comp
      hmeas_abs_sub hmeas_abs_sub
  exact ⟨hmean0', hvar0', hprod, hcov, hcorr, hind02⟩

end AsymptoticAndRealWorld

end Papers.arxiv_2209_12401

end
