module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arkadiusz Bochniak, "Towards modified
   bimetric theories within non-product spectral geometry", arXiv:2202.03765,
   https://arxiv.org/abs/2202.03765, DOI: https://doi.org/10.1088/1751-8121/ac9438. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Integral.SphereRescaling
public import PaperLib.MeasureTheory.Integral.SphereWickMoments
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Comment on Generic Metrics: Perturbative $S^3$ Expansion and Pairing Combinatorics
Formalizes Section 4 ("Comment on generic metrics", `main.tex`,
lines 809–870) of Bochniak (2022) under standard Lean axioms, covering the rational $S^3$ integral
$I(\Omega, \epsilon) = \int_{S^3} (\Omega(1 + q_\epsilon(\xi)))^{-1}\,d\sigma$, its convergent
perturbative series, Othmani–Wick–Isserlis moment reduction, loopless canonical pairing counts
$\mathcal{N}_{2m}$, single-trace agreement for $m \le 3$, and disproofs/repairs of Eqs. (4.2),
(4.7), and (4.11).
## Main declarations
- **Eqs. (4.1)–(4.2) & Erratum 3a**: `metricQuadPerturb`, `genericMetricIntegral`,
  `spherePairMoment`, `hasSum_genericMetricIntegral`,
  `hasSum_genericMetricIntegral_of_sum_abs_lt_one`,
  `not_hasSum_genericMetricIntegral_literal_neg_two`.
- **Eqs. (4.3)–(4.5), (4.8)–(4.9)**: `interleavePairTuple`,
  `spherePairMoment_eq_sphereWickConst_mul`, `sphereWickConst_four_one_eq`,
  `sphereWickConst_four_eq_div_pred`, `sphereWickConst_four_eq`.
- **Loopless pairings $\mathcal{N}_{2m}$**: `IsLooplessPairingArray`, `looplessPairingArrays`,
  `looplessPairingCount`, `looplessPairingCount_zero` (`1`), `looplessPairingCount_one` (`0`),
  `looplessPairingCount_two` (`2`), `looplessPairingCount_three` (`8`),
  `looplessPairingCount_four` (`60`).
- **Eqs. (4.6)–(4.7), (4.11) & Erratum 3b**: `indexPairContraction`, `indexPairContraction_zero`–
  `indexPairContraction_four`, `not_indexPairContraction_four_eq_single_trace`,
  `hasSum_genericMetricIntegral_repaired_expansion`.
## Source correspondence
- Lines 812–822, Eqs. (4.1)–(4.2): `genericMetricIntegral`, `hasSum_genericMetricIntegral`,
  `not_hasSum_genericMetricIntegral_literal_neg_two`.
- Lines 824–839, Eqs. (4.3)–(4.5): `interleavePairTuple`, `spherePairMoment_eq_sphereWickConst_mul`.
- Lines 840–854, Eqs. (4.6)–(4.7): `IsLooplessPairingArray`, `looplessPairingCount`,
  `looplessPairingCount_zero`–`looplessPairingCount_four`, `indexPairContraction_zero`–
  `indexPairContraction_four`, `not_indexPairContraction_four_eq_single_trace`.
- Lines 855–868, Eqs. (4.8)–(4.11): `sphereWickConst_four_one_eq`,
  `sphereWickConst_four_eq_div_pred`, `sphereWickConst_four_eq`,
  `hasSum_genericMetricIntegral_repaired_expansion`.
## Formalization Notes
- **Eqs. (4.2) and (4.11) (lines 821, 867, Erratum 3a)**: prints $(-2)^m$ instead of $(-1)^m$,
  yielding $+\frac{2\pi^2}{3}\mathrm{tr}(\epsilon^2)$ instead of
  $+\frac{\pi^2}{6}\mathrm{tr}(\epsilon^2)$; disproved at $\Omega = 1$,
  $\epsilon = \mathrm{diag}(1/4, -1/4, 0, 0)$.
- **Eqs. (4.7) and (4.11) (lines 853, 867, Erratum 3b)**: claims $\mathcal{N}_{2m} c_m
  \mathrm{tr}(\epsilon^m)$ for all $m$, overlooking multi-cycle pairings for $m \ge 4$ (at $m = 4$,
  $48$ single $4$-cycles and $12$ double $2$-cycles yield
  $c_{n,4}(48\,\mathrm{tr}(\epsilon^4) + 12\,(\mathrm{tr}(\epsilon^2))^2)$); disproved at
  $\epsilon = \mathrm{diag}(1, 1, -1, -1)$.
-/
@[expose] public section
noncomputable section
open Filter MeasureTheory Metric Set
open scoped Nat Topology
namespace Papers.arxiv_2202_03765
/-! ### Section 1: Rational $S^3$ Integral and Perturbative Geometric Series (Eqs. (4.1)–(4.2)) -/
section PerturbativeSeries
private abbrev S3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev μS3 : Measure S3 := (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere
/-- Quadratic perturbation $q_\epsilon(\xi) = \sum_{\mu,\nu} \epsilon_{\mu\nu}\xi_\mu\xi_\nu$. -/
def metricQuadPerturb {n : ℕ} (ε : Matrix (Fin n) (Fin n) ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ μ : Fin n, ∑ ν : Fin n, ε μ ν * ξ μ * ξ ν
/-- Definitional unfolding of `metricQuadPerturb`. -/
theorem metricQuadPerturb_def {n : ℕ} (ε : Matrix (Fin n) (Fin n) ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    metricQuadPerturb ε ξ = ∑ μ : Fin n, ∑ ν : Fin n, ε μ ν * ξ μ * ξ ν := rfl
/-- Continuity of `metricQuadPerturb ε` on `EuclideanSpace ℝ (Fin n)`. -/
@[fun_prop] theorem continuous_metricQuadPerturb {n : ℕ} (ε : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (metricQuadPerturb ε) := by
  have hcoord := fun i : Fin n ↦ PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i
  unfold metricQuadPerturb; fun_prop
/-- On $S^{n-1} \subset \mathbb{R}^n$, $|q_\epsilon(\xi)| \le \sum_{\mu,\nu}|\epsilon_{\mu\nu}|$. -/
theorem abs_metricQuadPerturb_le_sum_abs {n : ℕ} (ε : Matrix (Fin n) (Fin n) ℝ)
    (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    |metricQuadPerturb ε ξ| ≤ ∑ μ : Fin n, ∑ ν : Fin n, |ε μ ν| := by
  have hcoord (i : Fin n) : |(ξ : EuclideanSpace ℝ (Fin n)) i| ≤ 1 := by
    simpa [Real.norm_eq_abs, norm_eq_of_mem_sphere ξ] using
      PiLp.norm_apply_le (p := 2) (ξ : EuclideanSpace ℝ (Fin n)) i
  rw [metricQuadPerturb_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν _ ↦ ?_)
  rw [abs_mul, abs_mul]; calc |ε μ ν| * |(ξ : EuclideanSpace ℝ (Fin n)) μ| *
      |(ξ : EuclideanSpace ℝ (Fin n)) ν| ≤ |ε μ ν| * 1 * 1 := by gcongr; exacts [hcoord μ, hcoord ν]
    _ = |ε μ ν| := by ring
/-- On $S^3$, $\sum_{\mu,\nu} \Omega(\delta_{\mu\nu}+\epsilon_{\mu\nu})\xi_\mu\xi_\nu =
\Omega(1 + q_\epsilon(\xi))$. -/
theorem genericMetricQuadForm_eq_mul_one_add_on_sphere (Ω : ℝ) (ε : Matrix (Fin 4) (Fin 4) ℝ)
    (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (∑ μ : Fin 4, ∑ ν : Fin 4, (Ω * ((if μ = ν then (1 : ℝ) else 0) + ε μ ν)) *
        (ξ : EuclideanSpace ℝ (Fin 4)) μ * (ξ : EuclideanSpace ℝ (Fin 4)) ν) =
      Ω * (1 + metricQuadPerturb ε ξ) := by
  have hunit : ∑ μ : Fin 4, (ξ : EuclideanSpace ℝ (Fin 4)) μ ^ 2 = 1 := by
    have h1 := norm_eq_of_mem_sphere ξ
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq] at h1
    simpa only [Real.norm_eq_abs, sq_abs] using h1
  have hsplit (μ : Fin 4) : (∑ ν : Fin 4, (Ω * ((if μ = ν then (1 : ℝ) else 0) + ε μ ν)) *
        (ξ : EuclideanSpace ℝ (Fin 4)) μ * (ξ : EuclideanSpace ℝ (Fin 4)) ν) =
      Ω * (ξ : EuclideanSpace ℝ (Fin 4)) μ ^ 2 + Ω * ∑ ν : Fin 4,
        ε μ ν * (ξ : EuclideanSpace ℝ (Fin 4)) μ * (ξ : EuclideanSpace ℝ (Fin 4)) ν := by
    simp_rw [mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum]; congr 1
    · rw [Finset.sum_eq_single μ (fun ν _ hν ↦ by simp [Ne.symm hν])
        (fun h ↦ absurd (Finset.mem_univ μ) h)]; simp [sq, mul_assoc]
    · exact Finset.sum_congr rfl fun ν _ ↦ by ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hunit, metricQuadPerturb_def]; ring
/-- Rational $S^3$ integral $I(\Omega, \epsilon) = \int_{S^3}(\Omega(1+q_\epsilon))^{-1}$ (4.1). -/
def genericMetricIntegral (Ω : ℝ) (ε : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
    (Ω * (1 + metricQuadPerturb ε ξ))⁻¹ ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere
/-- Definitional unfolding of `genericMetricIntegral`. -/
theorem genericMetricIntegral_def (Ω : ℝ) (ε : Matrix (Fin 4) (Fin 4) ℝ) :
    genericMetricIntegral Ω ε = ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Ω * (1 + metricQuadPerturb ε ξ))⁻¹
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere := rfl
/-- Paired moment $I^{\alpha,\beta}_{n,m}$ on $S^{n-1}$ (4.3). -/
def spherePairMoment (n m : ℕ) (α β : Fin m → Fin n) : ℝ :=
  ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    (∏ r : Fin m, (ξ : EuclideanSpace ℝ (Fin n)) (α r) * (ξ : EuclideanSpace ℝ (Fin n)) (β r))
    ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
/-- Definitional unfolding of `spherePairMoment`. -/
theorem spherePairMoment_def (n m : ℕ) (α β : Fin m → Fin n) :
    spherePairMoment n m α β = ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (∏ r : Fin m, (ξ : EuclideanSpace ℝ (Fin n)) (α r) * (ξ : EuclideanSpace ℝ (Fin n)) (β r))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := rfl
/-- Multilinear expansion of $(q_\epsilon(\xi))^m$ over $\alpha, \beta$. -/
theorem metricQuadPerturb_pow_eq_sum {n : ℕ} (ε : Matrix (Fin n) (Fin n) ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) (m : ℕ) : (metricQuadPerturb ε ξ) ^ m =
      ∑ α : Fin m → Fin n, ∑ β : Fin m → Fin n,
        (∏ r : Fin m, ε (α r) (β r)) * (∏ r : Fin m, ξ (α r) * ξ (β r)) := by
  have hsingle : metricQuadPerturb ε ξ = ∑ p : Fin n × Fin n, ε p.1 p.2 * ξ p.1 * ξ p.2 := by
    rw [metricQuadPerturb_def, Fintype.sum_prod_type]
  have hpow : (∑ p : Fin n × Fin n, ε p.1 p.2 * ξ p.1 * ξ p.2) ^ m =
      ∏ _r : Fin m, ∑ p : Fin n × Fin n, ε p.1 p.2 * ξ p.1 * ξ p.2 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hsingle, hpow, Fintype.prod_sum]
  let e : (Fin m → Fin n) × (Fin m → Fin n) ≃ (Fin m → Fin n × Fin n) :=
    Equiv.mk (fun p r ↦ (p.1 r, p.2 r)) (fun f ↦ (fun r ↦ (f r).1, fun r ↦ (f r).2))
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [← Equiv.sum_comp e]; dsimp [e]
  rw [Fintype.sum_prod_type (f := fun p : (Fin m → Fin n) × (Fin m → Fin n) ↦
    ∏ r : Fin m, ε (p.1 r) (p.2 r) * ξ (p.1 r) * ξ (p.2 r))]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun r _ ↦ by ring
private lemma integrable_S3 {f : S3 → ℝ} (hf : Continuous f) : Integrable f μS3 :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
private lemma integrable_integral_finset_sum_S3 {ι : Type*} (s : Finset ι) (f : ι → S3 → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μS3) : Integrable (fun ξ ↦ ∑ i ∈ s, f i ξ) μS3 ∧
      (∫ ξ : S3, ∑ i ∈ s, f i ξ ∂μS3) = ∑ i ∈ s, ∫ ξ : S3, f i ξ ∂μS3 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨hint, heq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha' := hf a (Finset.mem_insert_self a s); simp only [Finset.sum_insert ha]
    exact ⟨ha'.add hint, (integral_add ha' hint).trans (congrArg _ heq)⟩
/-- Integrating $(q_\epsilon(\xi))^m$ over $S^3$ expands in terms of $I^{\alpha,\beta}_{4,m}$. -/
theorem integral_metricQuadPerturb_pow (ε : Matrix (Fin 4) (Fin 4) ℝ) (m : ℕ) :
    (∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (metricQuadPerturb ε (ξ : EuclideanSpace ℝ (Fin 4))) ^ m
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere) =
      ∑ α : Fin m → Fin 4, ∑ β : Fin m → Fin 4,
        (∏ r : Fin m, ε (α r) (β r)) * spherePairMoment 4 m α β := by
  simp_rw [metricQuadPerturb_pow_eq_sum]
  have hcc (i : Fin 4) : Continuous (fun ξ : S3 ↦ (ξ : EuclideanSpace ℝ (Fin 4)) i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) i).comp continuous_subtype_val
  have hint (α β : Fin m → Fin 4) : Integrable (fun ξ : S3 ↦ (∏ r : Fin m, ε (α r) (β r)) *
      (∏ r : Fin m, (ξ : EuclideanSpace ℝ (Fin 4)) (α r) *
        (ξ : EuclideanSpace ℝ (Fin 4)) (β r))) μS3 := integrable_S3 (by fun_prop)
  rw [(integrable_integral_finset_sum_S3 Finset.univ _ fun α _ ↦
    (integrable_integral_finset_sum_S3 Finset.univ _ fun β _ ↦ hint α β).1).2]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [(integrable_integral_finset_sum_S3 Finset.univ _ fun β _ ↦ hint α β).2]
  exact Finset.sum_congr rfl fun β _ ↦ by rw [integral_const_mul, spherePairMoment_def]
/-- Compactness of $S^3$ upgrades $|q_\epsilon(\xi)| < 1$ on $S^3$ to $|q_\epsilon(\xi)| \le r$. -/
theorem exists_bound_lt_one_of_forall_sphere_lt_one (ε : Matrix (Fin 4) (Fin 4) ℝ)
    (hsmall : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      |metricQuadPerturb ε ξ| < 1) : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, |metricQuadPerturb ε ξ| ≤ r := by
  have : Nonempty S3 := ⟨hopfSphereMap 0 0 0⟩
  have hcont : Continuous (fun ξ : S3 ↦ |metricQuadPerturb ε ξ|) :=
    ((continuous_metricQuadPerturb ε).comp continuous_subtype_val).abs
  obtain ⟨ξ₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
  exact ⟨|metricQuadPerturb ε ξ₀|, abs_nonneg _, hsmall ξ₀, fun ξ ↦ hmax (Set.mem_univ ξ)⟩
private theorem hasSum_integral_geometric_scaled (ε : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ)
    (hc : ∀ ξ : S3, |c * metricQuadPerturb ε ξ| < 1) :
    HasSum (fun m : ℕ ↦ c ^ m * ∑ α : Fin m → Fin 4, ∑ β : Fin m → Fin 4,
      (∏ r : Fin m, ε (α r) (β r)) * spherePairMoment 4 m α β)
      (∫ ξ : S3, (1 - c * metricQuadPerturb ε ξ)⁻¹ ∂μS3) := by
  have : Nonempty S3 := ⟨hopfSphereMap 0 0 0⟩
  have hcont : Continuous (fun ξ : S3 ↦ c * metricQuadPerturb ε ξ) :=
    continuous_const.mul ((continuous_metricQuadPerturb ε).comp continuous_subtype_val)
  obtain ⟨ξ₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.abs.continuousOn
  have hterm (m : ℕ) : c ^ m * ∑ α : Fin m → Fin 4, ∑ β : Fin m → Fin 4,
      (∏ r : Fin m, ε (α r) (β r)) * spherePairMoment 4 m α β =
      ∫ ξ : S3, (c * metricQuadPerturb ε (ξ : EuclideanSpace ℝ (Fin 4))) ^ m ∂μS3 := by
    rw [← integral_metricQuadPerturb_pow, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ξ ↦ by dsimp only; rw [mul_pow])
  simp_rw [hterm]
  refine hasSum_integral_of_dominated_convergence (fun m _ ↦ |c * metricQuadPerturb ε ξ₀| ^ m)
    (fun m ↦ (hcont.pow m).aestronglyMeasurable) (fun m ↦ ae_of_all _ fun ξ ↦ ?_)
    (ae_of_all _ fun _ ↦ summable_geometric_of_lt_one (abs_nonneg _) (hc ξ₀))
    (integrable_const _) (ae_of_all _ fun ξ ↦ hasSum_geometric_of_abs_lt_one (hc ξ))
  rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hmax (Set.mem_univ ξ)) m
/-- **Repaired perturbative geometric series expansion (Eq. (4.2))**: whenever $\Omega \ne 0$ and
$|q_\epsilon(\xi)| < 1$ on $S^3$, $I(\Omega, \epsilon)$ is the sum of the alternating series with
coefficient $(-1)^m$ (correcting the printed $(-2)^m$ factor in the source). -/
theorem hasSum_genericMetricIntegral (Ω : ℝ) (ε : Matrix (Fin 4) (Fin 4) ℝ)
    (hsmall : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      |metricQuadPerturb ε ξ| < 1) :
    HasSum (fun m : ℕ ↦ Ω⁻¹ * ((-1 : ℝ) ^ m * ∑ α : Fin m → Fin 4, ∑ β : Fin m → Fin 4,
      (∏ r : Fin m, ε (α r) (β r)) * spherePairMoment 4 m α β)) (genericMetricIntegral Ω ε) := by
  have hsum := (hasSum_integral_geometric_scaled ε (-1) fun ξ ↦ by
    simpa [abs_mul] using hsmall ξ).mul_left Ω⁻¹
  have hlim : Ω⁻¹ * (∫ ξ : S3, (1 - (-1 : ℝ) * metricQuadPerturb ε ξ)⁻¹ ∂μS3) =
      genericMetricIntegral Ω ε := by
    rw [genericMetricIntegral_def, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ξ ↦ by dsimp only; rw [← mul_inv]; congr 1; ring)
  rwa [hlim] at hsum
/-- Sufficient matrix-entry norm criterion $\sum_{\mu,\nu} |\epsilon_{\mu\nu}| < 1$ for (4.2). -/
theorem hasSum_genericMetricIntegral_of_sum_abs_lt_one (Ω : ℝ) (ε : Matrix (Fin 4) (Fin 4) ℝ)
    (hε : ∑ μ : Fin 4, ∑ ν : Fin 4, |ε μ ν| < 1) :
    HasSum (fun m : ℕ ↦ Ω⁻¹ * ((-1 : ℝ) ^ m * ∑ α : Fin m → Fin 4, ∑ β : Fin m → Fin 4,
          (∏ r : Fin m, ε (α r) (β r)) * spherePairMoment 4 m α β)) (genericMetricIntegral Ω ε) :=
  hasSum_genericMetricIntegral Ω ε fun ξ ↦ (abs_metricQuadPerturb_le_sum_abs ε ξ).trans_lt hε
/-- Matrix $\epsilon = \mathrm{diag}(1/4, -1/4, 0, 0)$ disproving $(-2)^m$ in Eq. (4.2). -/
def erratum3aCounterexampleMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1 / 4, -(1 / 4), 0, 0]
theorem erratum3aCounterexampleMatrix_isSymm : erratum3aCounterexampleMatrix.IsSymm :=
  Matrix.isSymm_diagonal _
theorem erratum3aCounterexampleMatrix_trace : Matrix.trace erratum3aCounterexampleMatrix = 0 := by
  simp [erratum3aCounterexampleMatrix, Matrix.trace_diagonal, Fin.sum_univ_four]
private lemma metricQuadPerturb_erratum3a (ξ : EuclideanSpace ℝ (Fin 4)) :
    metricQuadPerturb erratum3aCounterexampleMatrix ξ = (ξ 0 ^ 2 - ξ 1 ^ 2) / 4 := by
  rw [metricQuadPerturb_def, Fin.sum_univ_four]
  simp only [erratum3aCounterexampleMatrix, Matrix.diagonal_apply, Fin.sum_univ_four]
  norm_num; ring
private lemma abs_metricQuadPerturb_erratum3a_le (ξ : S3) :
    |metricQuadPerturb erratum3aCounterexampleMatrix ξ| ≤ 1 / 4 := by
  have h1 := norm_eq_of_mem_sphere ξ
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_four] at h1
  simp only [Real.norm_eq_abs, sq_abs] at h1
  have hsq : ∀ i : Fin 4, 0 ≤ ((ξ : EuclideanSpace ℝ (Fin 4)) i) ^ 2 := fun _ ↦ sq_nonneg _
  have := hsq 0; have := hsq 1; have := hsq 2; have := hsq 3
  rw [metricQuadPerturb_erratum3a, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 4), abs_le]; constructor <;> linarith
/-- **Erratum 3a disproof (Eq. (4.2), line 821)**: for $\Omega = 1$ and the symmetric traceless
matrix $\epsilon = \mathrm{diag}(1/4, -1/4, 0, 0)$ (which satisfies $|q_\epsilon(\xi)| \le 1/4 < 1$
on $S^3$), the printed $(-2)^m$ series converges to a value strictly larger than $I(1, \epsilon)$
(by at least $\pi^2 / 16 > 0$). -/
theorem not_hasSum_genericMetricIntegral_literal_neg_two :
    let ε := erratum3aCounterexampleMatrix
    ¬ HasSum (fun m : ℕ ↦ (1 : ℝ)⁻¹ * ((-2 : ℝ) ^ m * ∑ α : Fin m → Fin 4, ∑ β : Fin m → Fin 4,
          (∏ r : Fin m, ε (α r) (β r)) * spherePairMoment 4 m α β))
      (genericMetricIntegral 1 ε) := by
  intro ε hfalse
  have hq_cont : Continuous (fun ξ : S3 ↦ metricQuadPerturb ε ξ) :=
    (continuous_metricQuadPerturb ε).comp continuous_subtype_val
  have hq_sq_le (ξ : S3) : metricQuadPerturb ε ξ ^ 2 ≤ 1 / 16 := by
    have := abs_metricQuadPerturb_erratum3a_le ξ; rw [← sq_abs]
    nlinarith [abs_nonneg (metricQuadPerturb ε ξ)]
  have hc2 (ξ : S3) : |(-2 : ℝ) * metricQuadPerturb ε ξ| < 1 := by
    rw [abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0), neg_neg]
    linarith [abs_metricQuadPerturb_erratum3a_le ξ]
  have heq_int := ((hasSum_integral_geometric_scaled ε (-2) hc2).mul_left (1 : ℝ)⁻¹).unique hfalse
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  have hswap_q (ξ : EuclideanSpace ℝ (Fin 4)) :
      metricQuadPerturb ε (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ ξ) =
        -metricQuadPerturb ε ξ := by
    have hc (i : Fin 4) : (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ ξ) i = ξ (σ i) := by
      simp [LinearIsometryEquiv.piLpCongrLeft_apply, σ]
    rw [metricQuadPerturb_erratum3a, metricQuadPerturb_erratum3a, hc 0, hc 1]
    simp only [σ, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
  have hsymm_int (a : ℝ) (ha : ∀ ξ : S3, |a * metricQuadPerturb ε ξ| < 1) :
      (∫ ξ : S3, (1 + a * metricQuadPerturb ε ξ)⁻¹ ∂μS3) =
      ∫ ξ : S3, (1 - (a * metricQuadPerturb ε ξ) ^ 2)⁻¹ ∂μS3 := by
    have hperm := integral_toSphere_ambient_comp_piLpCongrLeft (F := ℝ) σ
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ (1 + a * metricQuadPerturb ε x)⁻¹)
    simp_rw [hswap_q, mul_neg, ← sub_eq_add_neg] at hperm
    have hcp : Continuous (fun ξ : S3 ↦ 1 + a * metricQuadPerturb ε ξ) := by fun_prop
    have hcm : Continuous (fun ξ : S3 ↦ 1 - a * metricQuadPerturb ε ξ) := by fun_prop
    have hcpi : Continuous (fun ξ : S3 ↦ (1 + a * metricQuadPerturb ε ξ)⁻¹) :=
      hcp.inv₀ fun ξ ↦ by linarith [(abs_lt.mp (ha ξ)).1]
    have hcmi : Continuous (fun ξ : S3 ↦ (1 - a * metricQuadPerturb ε ξ)⁻¹) :=
      hcm.inv₀ fun ξ ↦ by linarith [(abs_lt.mp (ha ξ)).2]
    have hadd := integral_add (integrable_S3 hcpi) (integrable_S3 hcmi)
    change (∫ ξ : S3, ((1 + a * metricQuadPerturb ε ξ)⁻¹ +
      (1 - a * metricQuadPerturb ε ξ)⁻¹) ∂μS3) = _ at hadd
    have havg (ξ : S3) : (1 + a * metricQuadPerturb ε ξ)⁻¹ + (1 - a * metricQuadPerturb ε ξ)⁻¹ =
        2 * (1 - (a * metricQuadPerturb ε ξ) ^ 2)⁻¹ := by
      set q := metricQuadPerturb ε ξ
      have hp : 1 + a * q ≠ 0 := by linarith [(abs_lt.mp (ha ξ)).1]
      have hm : 1 - a * q ≠ 0 := by linarith [(abs_lt.mp (ha ξ)).2]
      have hsq : 1 - a ^ 2 * q ^ 2 ≠ 0 := by
        rw [← show (1 + a * q) * (1 - a * q) = 1 - a ^ 2 * q ^ 2 by ring]; exact mul_ne_zero hp hm
      rw [show 1 - (a * q) ^ 2 = 1 - a ^ 2 * q ^ 2 by ring]; field_simp [hp, hm, hsq]; ring
    have hsum_int : (∫ ξ : S3, ((1 + a * metricQuadPerturb ε ξ)⁻¹ +
        (1 - a * metricQuadPerturb ε ξ)⁻¹) ∂μS3) =
        2 * ∫ ξ : S3, (1 - (a * metricQuadPerturb ε ξ) ^ 2)⁻¹ ∂μS3 := by
      rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ havg)
    linarith
  have hI1 : genericMetricIntegral 1 ε = ∫ ξ : S3, (1 - metricQuadPerturb ε ξ ^ 2)⁻¹ ∂μS3 := by
    rw [genericMetricIntegral_def]; simpa only [one_mul] using hsymm_int 1 fun ξ ↦ by
      simpa using (abs_metricQuadPerturb_erratum3a_le ξ).trans_lt (by norm_num)
  have hI2 : (1 : ℝ)⁻¹ * (∫ ξ : S3, (1 - (-2 : ℝ) * metricQuadPerturb ε ξ)⁻¹ ∂μS3) =
      ∫ ξ : S3, (1 - (2 * metricQuadPerturb ε ξ) ^ 2)⁻¹ ∂μS3 := by
    rw [inv_one, one_mul, ← hsymm_int 2 fun ξ ↦ by simpa [abs_mul] using hc2 ξ]
    exact integral_congr_ae (ae_of_all _ fun ξ ↦ by ring_nf)
  have hpt (ξ : S3) : (1 - metricQuadPerturb ε ξ ^ 2)⁻¹ + 3 * metricQuadPerturb ε ξ ^ 2 ≤
      (1 - (2 * metricQuadPerturb ε ξ) ^ 2)⁻¹ := by
    set q := metricQuadPerturb ε ξ; have := hq_sq_le ξ; have := sq_nonneg q
    have hd1 : 0 < 1 - q ^ 2 := by linarith
    have hd2 : 0 < 1 - 4 * q ^ 2 := by linarith
    have hprod : (1 - 4 * q ^ 2) * (1 - q ^ 2) ≤ 1 := by nlinarith
    rw [show 1 - (2 * q) ^ 2 = 1 - 4 * q ^ 2 by ring, ← sub_nonneg,
      show (1 - 4 * q ^ 2)⁻¹ - ((1 - q ^ 2)⁻¹ + 3 * q ^ 2) =
        3 * q ^ 2 * (1 - (1 - 4 * q ^ 2) * (1 - q ^ 2)) / ((1 - 4 * q ^ 2) * (1 - q ^ 2)) by
        have hne1 : 1 - q ^ 2 ≠ 0 := hd1.ne'; have hne2 : 1 - q ^ 2 * 4 ≠ 0 := by linarith
        field_simp [hne1, hne2]; ring]
    exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hprod)) (mul_pos hd2 hd1).le
  have hcont (c : ℝ) (hc : ∀ ξ : S3, c ^ 2 * metricQuadPerturb ε ξ ^ 2 < 1) :
      Continuous (fun ξ : S3 ↦ (1 - (c * metricQuadPerturb ε ξ) ^ 2)⁻¹) := by
    have hb : Continuous (fun ξ : S3 ↦ 1 - (c * metricQuadPerturb ε ξ) ^ 2) := by fun_prop
    exact hb.inv₀ fun ξ ↦ by nlinarith [hc ξ]
  have hc1 : Continuous (fun ξ : S3 ↦ (1 - metricQuadPerturb ε ξ ^ 2)⁻¹) := by
    simpa only [one_mul] using hcont 1 fun ξ ↦ by linarith [hq_sq_le ξ]
  have hc2' := hcont 2 fun ξ ↦ by linarith [hq_sq_le ξ]
  have hq3_cont : Continuous (fun ξ : S3 ↦ 3 * metricQuadPerturb ε ξ ^ 2) := by fun_prop
  have hmono := integral_mono (integrable_S3 (hc1.add hq3_cont)) (integrable_S3 hc2') hpt
  dsimp only [Pi.add_apply] at hmono
  rw [integral_add (integrable_S3 hc1) (integrable_S3 hq3_cont), integral_const_mul,
    ← hI1, ← hI2, heq_int] at hmono
  have hq2_int : (∫ ξ : S3, metricQuadPerturb ε ξ ^ 2 ∂μS3) = Real.pi ^ 2 / 48 := by
    have h1_pow4 : (∫ ξ : S3, ((ξ : EuclideanSpace ℝ (Fin 4)) 1) ^ 4 ∂μS3) = Real.pi ^ 2 / 4 := by
      have hperm := integral_toSphere_ambient_comp_piLpCongrLeft (F := ℝ) σ
        (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0 ^ 4)
      have hc (x : EuclideanSpace ℝ (Fin 4)) :
          (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ x) 0 = x 1 := by
        simp [LinearIsometryEquiv.piLpCongrLeft_apply, σ]
      simp_rw [hc] at hperm; exact hperm.trans integral_toSphere_four_coord_zero_pow_four
    have hcc (i : Fin 4) : Continuous (fun ξ : S3 ↦ (ξ : EuclideanSpace ℝ (Fin 4)) i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) i).comp continuous_subtype_val
    have hq_poly : Continuous (fun ξ : S3 ↦ (1 / 16 : ℝ) *
        (((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 4 - 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 *
          (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2)) + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 4)) := by
      fun_prop
    simp_rw [show ∀ ξ : S3, metricQuadPerturb ε ξ ^ 2 = (1 / 16 : ℝ) *
      (((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 4 - 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 *
        (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2)) + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 4) from
      fun ξ ↦ by rw [metricQuadPerturb_erratum3a]; ring, integral_const_mul]
    rw [integral_add (integrable_S3 (by fun_prop)) (integrable_S3 (by fun_prop)),
      integral_sub (integrable_S3 (by fun_prop)) (integrable_S3 (by fun_prop)),
      integral_const_mul, integral_toSphere_four_coord_zero_pow_four,
      integral_toSphere_four_coord_zero_sq_mul_coord_one_sq, h1_pow4]; ring
  rw [hq2_int] at hmono; linarith [sq_pos_of_pos Real.pi_pos]
end PerturbativeSeries
/-! ### Section 2: Othmani–Wick–Isserlis Tensor & $S^3$ Constants (Eqs. (4.3)–(4.5), (4.8)–(4.9)) -/
section WickMoments
/-- Interleaved $2m$-tuple $\gamma(\alpha, \beta)$ (4.4). -/
def interleavePairTuple {m n : ℕ} (α β : Fin m → Fin n) (j : Fin (2 * m)) : Fin n :=
  if j.val % 2 = 0 then α ⟨j.val / 2, by omega⟩ else β ⟨j.val / 2, by omega⟩
/-- Definitional unfolding of `interleavePairTuple`. -/
theorem interleavePairTuple_def {m n : ℕ} (α β : Fin m → Fin n) (j : Fin (2 * m)) :
    interleavePairTuple α β j =
      if j.val % 2 = 0 then α ⟨j.val / 2, by omega⟩ else β ⟨j.val / 2, by omega⟩ := rfl
@[simp, grind =] theorem interleavePairTuple_two_mul {m n : ℕ} (α β : Fin m → Fin n) (r : Fin m) :
    interleavePairTuple α β ⟨2 * r.val, by omega⟩ = α r := by simp [interleavePairTuple]
@[simp, grind =]
theorem interleavePairTuple_two_mul_add_one {m n : ℕ} (α β : Fin m → Fin n) (r : Fin m) :
    interleavePairTuple α β ⟨2 * r.val + 1, by omega⟩ = β r := by
  dsimp only [interleavePairTuple]; split_ifs with h <;> [omega; (congr 1; ext; dsimp; omega)]
/-- Reindexing $\prod_j x_{\gamma(\alpha,\beta)_j} = \prod_r (x_{\alpha_r} x_{\beta_r})$. -/
theorem prod_coord_interleavePairTuple {m n : ℕ} (α β : Fin m → Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∏ j : Fin (2 * m), x (interleavePairTuple α β j)) = ∏ r : Fin m, (x (α r) * x (β r)) := by
  let e : Fin m × Bool ≃ Fin (2 * m) :=
    { toFun := fun p ↦ if p.2 then ⟨2 * p.1.val + 1, by omega⟩ else ⟨2 * p.1.val, by omega⟩
      invFun := fun j ↦ (⟨j.val / 2, by omega⟩, decide (j.val % 2 = 1))
      left_inv := fun ⟨r, b⟩ ↦ by
        cases b <;>
          exact Prod.ext (Fin.ext (by dsimp; omega)) (by simp [Nat.mul_mod_right, Nat.add_mod])
      right_inv := fun j ↦ by
        by_cases hj : j.val % 2 = 1 <;> simp only [hj, decide_true, decide_false,
          Bool.false_eq_true, ↓reduceIte] <;> exact Fin.ext (by dsimp; omega) }
  rw [← Equiv.prod_comp e, Fintype.prod_prod_type]; refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [Fintype.prod_bool, show e (r, true) = ⟨2 * r.val + 1, by omega⟩ from rfl,
    show e (r, false) = ⟨2 * r.val, by omega⟩ from rfl, interleavePairTuple_two_mul_add_one,
    interleavePairTuple_two_mul, mul_comm]
/-- **Othmani–Wick–Isserlis paired moment formula (Eq. (4.5))**. -/
theorem spherePairMoment_eq_sphereWickConst_mul {n m : ℕ} (hn : 0 < n) (α β : Fin m → Fin n) :
    spherePairMoment n m α β = MeasureTheory.sphereWickConst n m *
        (MeasureTheory.kroneckerPairingSum (interleavePairTuple α β) : ℝ) := by
  rw [spherePairMoment_def]; simp_rw [← prod_coord_interleavePairTuple]
  exact MeasureTheory.integral_toSphere_prod_coord_eq_sphereWickConst_mul hn _
/-- Base $S^3$ Wick constant $c_{4,1} = \pi^2 / 2$ (line 855). -/
theorem sphereWickConst_four_one_eq : MeasureTheory.sphereWickConst 4 1 = Real.pi ^ 2 / 2 :=
  MeasureTheory.sphereWickConst_four_one
/-- Othmani two-step recursion $c_{4,m} = \frac{c_{4,m-1}}{4 + 2(m-1)}$ on $S^3$ (Eq. (4.8)). -/
theorem sphereWickConst_four_eq_div_pred {m : ℕ} (hm : 0 < m) : MeasureTheory.sphereWickConst 4 m =
      MeasureTheory.sphereWickConst 4 (m - 1) / (4 + 2 * ((m - 1 : ℕ) : ℝ)) := by
  simpa using MeasureTheory.sphereWickConst_eq_div_pred (by decide : 0 < 4) hm
/-- Closed form $c_{4,m} = \frac{4\pi^2}{(2m+2)!!}$ on $S^3$ (Eq. (4.9)). -/
theorem sphereWickConst_four_eq (m : ℕ) : MeasureTheory.sphereWickConst 4 m =
    4 * Real.pi ^ 2 / (((2 * m + 2)‼ : ℕ) : ℝ) := MeasureTheory.sphereWickConst_four m
end WickMoments

/-! ### Section 3: Loopless Canonical Pairing Arrays $\mathcal{N}_{2m}$ (Lines 840–850) -/
section LooplessPairings
/-- A canonical pairing array $T$ is *loopless* if $T_j \ne (2l, 2l + 1)$ for all $j, l$. -/
def IsLooplessPairingArray {m : ℕ} (T : Fin m → Fin (2 * m) × Fin (2 * m)) : Prop :=
  MeasureTheory.IsCanonicalPairingArray T ∧
    ∀ j l : Fin m, T j ≠ (⟨2 * l.val, by omega⟩, ⟨2 * l.val + 1, by omega⟩)
/-- Definitional unfolding of `IsLooplessPairingArray`. -/
theorem isLooplessPairingArray_def {m : ℕ} (T : Fin m → Fin (2 * m) × Fin (2 * m)) :
    IsLooplessPairingArray T = (MeasureTheory.IsCanonicalPairingArray T ∧
        ∀ j l : Fin m, T j ≠ (⟨2 * l.val, by omega⟩, ⟨2 * l.val + 1, by omega⟩)) := rfl
@[simp, grind =]
theorem isLooplessPairingArray_iff {m : ℕ} {T : Fin m → Fin (2 * m) × Fin (2 * m)} :
    IsLooplessPairingArray T ↔ MeasureTheory.IsCanonicalPairingArray T ∧
        ∀ j l : Fin m, T j ≠ (⟨2 * l.val, by omega⟩, ⟨2 * l.val + 1, by omega⟩) := Iff.rfl
/-- Computable decidability instance for `IsLooplessPairingArray`. -/
instance instDecidablePredIsLooplessPairingArray {m : ℕ} :
    DecidablePred (IsLooplessPairingArray (m := m)) :=
  fun _ ↦ decidable_of_iff _ isLooplessPairingArray_iff.symm
/-- The finite set of loopless canonical pairing arrays of semi-length $m$. -/
def looplessPairingArrays (m : ℕ) : Finset (Fin m → Fin (2 * m) × Fin (2 * m)) :=
  (MeasureTheory.canonicalPairingArrays m).filter
    (fun T ↦ ∀ j l : Fin m, T j ≠ (⟨2 * l.val, by omega⟩, ⟨2 * l.val + 1, by omega⟩))
/-- Definitional unfolding of `looplessPairingArrays`. -/
theorem looplessPairingArrays_def (m : ℕ) :
    looplessPairingArrays m = (MeasureTheory.canonicalPairingArrays m).filter
        (fun T ↦ ∀ j l : Fin m, T j ≠ (⟨2 * l.val, by omega⟩, ⟨2 * l.val + 1, by omega⟩)) := rfl
@[simp, grind =] theorem mem_looplessPairingArrays {m : ℕ} {T : Fin m → Fin (2 * m) × Fin (2 * m)} :
    T ∈ looplessPairingArrays m ↔ IsLooplessPairingArray T := by
  simp [looplessPairingArrays_def, MeasureTheory.mem_canonicalPairingArrays]
/-- The count $\mathcal{N}_{2m}$ of loopless canonical pairing arrays of semi-length $m$. -/
def looplessPairingCount (m : ℕ) : ℕ := (looplessPairingArrays m).card
/-- Definitional unfolding of `looplessPairingCount`. -/
theorem looplessPairingCount_def (m : ℕ) :
    looplessPairingCount m = (looplessPairingArrays m).card := rfl
private def insPair {m : ℕ} (k : Fin (2 * m + 1)) (i : Fin (2 * m)) : Fin (2 * (m + 1)) :=
  Fin.cast (by omega) (k.succAbove i).succ
private lemma insPair_strictMono {m : ℕ} (k : Fin (2 * m + 1)) : StrictMono (insPair k) :=
  fun _ _ hij ↦ Fin.succ_lt_succ_iff.mpr (Fin.strictMono_succAbove k hij)
private lemma insPair_ne_zero {m : ℕ} (k : Fin (2 * m + 1)) (i : Fin (2 * m)) : insPair k i ≠ 0 :=
  fun h ↦ by have hv := congrArg Fin.val h; simp [insPair] at hv
private lemma exists_insPair_eq {m : ℕ} (k : Fin (2 * m + 1)) {y : Fin (2 * (m + 1))}
    (hy0 : y ≠ 0) (hyk : y ≠ Fin.cast (by omega) k.succ) : ∃ i : Fin (2 * m), insPair k i = y := by
  have hy_lt := y.isLt; have hk_lt := k.isLt; have hy0' : y.val ≠ 0 := fun h ↦ hy0 (Fin.ext h)
  let y' : Fin (2 * m + 2) := ⟨y.val, by omega⟩
  have hy'0 : y' ≠ 0 := fun h ↦ hy0 (Fin.ext (congrArg Fin.val h))
  have hpk : y'.pred hy'0 ≠ k :=
    fun h ↦ hyk (Fin.ext (by have hv := congrArg Fin.val h; simp [y'] at hv ⊢; omega))
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hpk; refine ⟨i, Fin.ext ?_⟩
  have hv := congrArg Fin.val hi; simp [insPair, y'] at hv ⊢; omega
private def consPairing {m : ℕ} (k : Fin (2 * m + 1)) (T' : Fin m → Fin (2 * m) × Fin (2 * m)) :
    Fin (m + 1) → Fin (2 * (m + 1)) × Fin (2 * (m + 1)) :=
  Fin.cons (0, Fin.cast (by omega) k.succ) (fun j ↦ (insPair k (T' j).1, insPair k (T' j).2))
private lemma consPairing_injective {m : ℕ} (k : Fin (2 * m + 1)) :
    Function.Injective (consPairing k) := fun _ _ h ↦ by
  ext j : 1; have hj := congrFun h j.succ
  simp only [consPairing, Fin.cons_succ, Prod.mk.injEq] at hj
  exact Prod.ext ((insPair_strictMono k).injective hj.1) ((insPair_strictMono k).injective hj.2)
private lemma isCanonicalPairingArray_consPairing {m : ℕ} (k : Fin (2 * m + 1))
    {T' : Fin m → Fin (2 * m) × Fin (2 * m)} (hT' : MeasureTheory.IsCanonicalPairingArray T') :
    MeasureTheory.IsCanonicalPairingArray (consPairing k T') := by
  refine ⟨fun y ↦ ?_, Fin.cases (by simp [consPairing, Fin.lt_def])
    (fun j' ↦ by simpa [consPairing] using insPair_strictMono k (hT'.fst_lt_snd j')), ?_⟩
  · by_cases hy0 : y = 0
    · exact ⟨(0, false), by simp [consPairing, hy0]⟩
    · by_cases hyk : y = Fin.cast (by omega) k.succ
      · exact ⟨(0, true), by simp [consPairing, hyk]⟩
      · obtain ⟨i, rfl⟩ := exists_insPair_eq k hy0 hyk
        obtain ⟨⟨j, b⟩, hjb⟩ := hT'.surjective_entry i
        exact ⟨(j.succ, b), by cases b <;> simp [consPairing, ← hjb]⟩
  · intro i j hij; revert hij
    refine Fin.cases (Fin.cases (fun h ↦ absurd h (lt_irrefl _))
      (fun _ _ ↦ Fin.pos_iff_ne_zero.mpr (insPair_ne_zero k _)) j)
      (fun i' ↦ Fin.cases (fun h ↦ absurd h (Fin.not_lt_zero _)) (fun j' hij ↦ ?_) j) i
    simp only [consPairing, Fin.cons_succ]
    exact insPair_strictMono k (hT'.strictMono_fst (Fin.succ_lt_succ_iff.mp hij))
private def genCanonicalPairings : (m : ℕ) → List (Fin m → Fin (2 * m) × Fin (2 * m))
  | 0 => [fun j ↦ Fin.elim0 j]
  | m + 1 => (List.finRange (2 * m + 1)).flatMap fun k ↦
      (genCanonicalPairings m).map (consPairing k)
private lemma nodup_genCanonicalPairings (m : ℕ) : (genCanonicalPairings m).Nodup := by
  induction m with
  | zero => exact List.nodup_singleton _
  | succ m ih =>
    rw [genCanonicalPairings, List.nodup_flatMap]
    refine ⟨fun k _ ↦ ih.map (consPairing_injective k),
      (List.nodup_finRange (2 * m + 1)).imp fun {k₁ k₂} hk T hmem₁ hmem₂ ↦ ?_⟩
    rw [List.mem_map] at hmem₁ hmem₂; obtain ⟨_, _, rfl⟩ := hmem₁; obtain ⟨_, _, hT12⟩ := hmem₂
    have h0 := congrArg (fun S ↦ (S 0).2.val) hT12
    simp only [consPairing, Fin.cons_zero, Fin.val_cast, Fin.val_succ] at h0
    exact hk (Fin.ext (by omega))
private lemma mem_genCanonicalPairings_imp {m : ℕ}
    {T : Fin m → Fin (2 * m) × Fin (2 * m)} (hmem : T ∈ genCanonicalPairings m) :
    MeasureTheory.IsCanonicalPairingArray T := by
  induction m with
  | zero => exact MeasureTheory.isCanonicalPairingArray_zero T
  | succ m ih =>
    simp only [genCanonicalPairings, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_map] at hmem
    obtain ⟨k, T', hT', rfl⟩ := hmem; exact isCanonicalPairingArray_consPairing k (ih hT')
private lemma canonicalPairingArrays_eq_toFinset_of_length {m : ℕ}
    (hlen : (MeasureTheory.canonicalPairingArrays m).card ≤ (genCanonicalPairings m).length) :
    MeasureTheory.canonicalPairingArrays m = (genCanonicalPairings m).toFinset := by
  classical
  refine (Finset.eq_of_subset_of_card_le (fun T hT ↦ ?_) ?_).symm
  · exact MeasureTheory.mem_canonicalPairingArrays.mpr
      (mem_genCanonicalPairings_imp (List.mem_toFinset.mp hT))
  · rwa [List.toFinset_card_of_nodup (nodup_genCanonicalPairings m)]
private def isLooplessBool {m : ℕ} (T : Fin m → Fin (2 * m) × Fin (2 * m)) : Bool :=
  decide (∀ j l : Fin m, T j ≠ (⟨2 * l.val, by omega⟩, ⟨2 * l.val + 1, by omega⟩))
private lemma looplessPairingCount_eq_filter_length {m : ℕ}
    (hlen : (MeasureTheory.canonicalPairingArrays m).card ≤ (genCanonicalPairings m).length) :
    looplessPairingCount m = ((genCanonicalPairings m).filter isLooplessBool).length := by
  have heq : looplessPairingArrays m =
      ((genCanonicalPairings m).filter isLooplessBool).toFinset := by
    ext T; simp only [looplessPairingArrays_def, isLooplessBool,
      canonicalPairingArrays_eq_toFinset_of_length hlen, Finset.mem_filter, List.mem_toFinset,
      List.mem_filter, decide_eq_true_eq]
  rw [looplessPairingCount_def, heq,
    List.toFinset_card_of_nodup ((nodup_genCanonicalPairings m).filter _)]
private lemma looplessPairingCount_eq_of {m k : ℕ}
    (hlen : (MeasureTheory.canonicalPairingArrays m).card ≤ (genCanonicalPairings m).length)
    (hk : ((genCanonicalPairings m).filter isLooplessBool).length = k) :
    looplessPairingCount m = k := (looplessPairingCount_eq_filter_length hlen).trans hk
/-- Exact loopless pairing count $\mathcal{N}_0 = 1$ (empty pairing). -/
theorem looplessPairingCount_zero : looplessPairingCount 0 = 1 := looplessPairingCount_eq_of
  (by rw [MeasureTheory.card_canonicalPairingArrays_zero]; decide) (by decide)
/-- Exact loopless pairing count $\mathcal{N}_2 = 0$ (the unique pairing at $m = 1$ is a loop). -/
theorem looplessPairingCount_one : looplessPairingCount 1 = 0 := looplessPairingCount_eq_of
  (by rw [MeasureTheory.card_canonicalPairingArrays_one]; decide) (by decide)
/-- Exact loopless pairing count $\mathcal{N}_4 = 2$ (line 867). -/
theorem looplessPairingCount_two : looplessPairingCount 2 = 2 := looplessPairingCount_eq_of
  (by rw [MeasureTheory.card_canonicalPairingArrays_two]; decide) (by decide)
/-- Exact loopless pairing count $\mathcal{N}_6 = 8$. -/
theorem looplessPairingCount_three : looplessPairingCount 3 = 8 := looplessPairingCount_eq_of
  (by rw [MeasureTheory.card_canonicalPairingArrays_succ 2]; decide) (by decide)
/-- Exact loopless pairing count $\mathcal{N}_8 = 60$. -/
theorem looplessPairingCount_four : looplessPairingCount 4 = 60 := looplessPairingCount_eq_of
  (by rw [MeasureTheory.card_canonicalPairingArrays_succ 3]; decide) (by decide)
end LooplessPairings
/-! ### Section 4: Trace-Cycle Contraction, Erratum 3b Disproof, and Repaired Eq. (4.11) -/
section TraceContraction
/-- $m$-th Wick-contracted tensor (Eq. (4.6)). -/
def indexPairContraction {n : ℕ} (m : ℕ) (ε : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ γ : Fin (2 * m) → Fin n,
    (∏ r : Fin m, ε (γ ⟨2 * r.val, by omega⟩) (γ ⟨2 * r.val + 1, by omega⟩)) *
      (MeasureTheory.sphereWickConst n m * (MeasureTheory.kroneckerPairingSum γ : ℝ))
/-- Definitional unfolding of `indexPairContraction`. -/
theorem indexPairContraction_def {n : ℕ} (m : ℕ) (ε : Matrix (Fin n) (Fin n) ℝ) :
    indexPairContraction m ε = ∑ γ : Fin (2 * m) → Fin n,
      (∏ r : Fin m, ε (γ ⟨2 * r.val, by omega⟩) (γ ⟨2 * r.val + 1, by omega⟩)) *
        (MeasureTheory.sphereWickConst n m * (MeasureTheory.kroneckerPairingSum γ : ℝ)) := rfl
/-- Identification of the $\alpha, \beta$ sum with `indexPairContraction m ε` for $n \ge 1$. -/
theorem sum_pair_prod_mul_spherePairMoment_eq_indexPairContraction {n m : ℕ} (hn : 0 < n)
    (ε : Matrix (Fin n) (Fin n) ℝ) : (∑ α : Fin m → Fin n, ∑ β : Fin m → Fin n,
      (∏ r : Fin m, ε (α r) (β r)) * spherePairMoment n m α β) = indexPairContraction m ε := by
  simp_rw [spherePairMoment_eq_sphereWickConst_mul hn]
  let e : (Fin m → Fin n) × (Fin m → Fin n) ≃ (Fin (2 * m) → Fin n) :=
    { toFun := fun p ↦ interleavePairTuple p.1 p.2
      invFun := fun γ ↦ (fun r ↦ γ ⟨2 * r.val, by omega⟩, fun r ↦ γ ⟨2 * r.val + 1, by omega⟩)
      left_inv := fun p ↦ Prod.ext (funext fun r ↦ interleavePairTuple_two_mul p.1 p.2 r)
        (funext fun r ↦ interleavePairTuple_two_mul_add_one p.1 p.2 r)
      right_inv := fun γ ↦ funext fun j ↦ by
        dsimp only [interleavePairTuple]; split_ifs <;> (congr 1; ext; dsimp; omega) }
  rw [← Fintype.sum_prod_type (f := fun p : (Fin m → Fin n) × (Fin m → Fin n) ↦
      (∏ r : Fin m, ε (p.1 r) (p.2 r)) * (MeasureTheory.sphereWickConst n m *
        (MeasureTheory.kroneckerPairingSum (interleavePairTuple p.1 p.2) : ℝ))),
    indexPairContraction_def]
  refine Fintype.sum_equiv e _ _ fun ⟨α, β⟩ ↦ ?_
  simp_rw [show ∀ r, e (α, β) ⟨2 * r.val, by omega⟩ = α r from interleavePairTuple_two_mul α β,
    show ∀ r, e (α, β) ⟨2 * r.val + 1, by omega⟩ = β r from
      interleavePairTuple_two_mul_add_one α β]; rfl
private def pairingWeight {n m : ℕ} (ε : Matrix (Fin n) (Fin n) ℝ)
    (T : Fin m → Fin (2 * m) × Fin (2 * m)) : ℝ := ∑ γ : Fin (2 * m) → Fin n,
    (∏ r : Fin m, ε (γ ⟨2 * r.val, by omega⟩) (γ ⟨2 * r.val + 1, by omega⟩)) *
      (∏ j : Fin m, if γ (T j).1 = γ (T j).2 then (1 : ℝ) else 0)
private lemma indexPairContraction_eq_sphereWickConst_mul_sum {n : ℕ} (m : ℕ)
    (ε : Matrix (Fin n) (Fin n) ℝ) : indexPairContraction m ε = MeasureTheory.sphereWickConst n m *
      ∑ T ∈ MeasureTheory.canonicalPairingArrays m, pairingWeight ε T := by
  rw [indexPairContraction_def, Finset.mul_sum]; simp_rw [pairingWeight, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [MeasureTheory.kroneckerPairingSum_def, Nat.cast_sum (R := ℝ), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [Nat.cast_prod, show (∏ i : Fin m, ((if γ (T i).1 = γ (T i).2 then 1 else 0 : ℕ) : ℝ)) =
      ∏ j : Fin m, if γ (T j).1 = γ (T j).2 then (1 : ℝ) else 0 from
      Finset.prod_congr rfl fun j _ ↦ by split_ifs <;> simp]; ring
private lemma pairingWeight_eq_zero_of_not_loopless {n m : ℕ} (ε : Matrix (Fin n) (Fin n) ℝ)
    (hε_tr : Matrix.trace ε = 0) {T : Fin m → Fin (2 * m) × Fin (2 * m)}
    (hloop : ¬ IsLooplessPairingArray T) (hT : MeasureTheory.IsCanonicalPairingArray T) :
    pairingWeight ε T = 0 := by
  obtain ⟨j₀, l₀, hTj₀⟩ : ∃ j₀ l₀ : Fin m,
      T j₀ = (⟨2 * l₀.val, by omega⟩, ⟨2 * l₀.val + 1, by omega⟩) := by
    rw [isLooplessPairingArray_iff, not_and_or] at hloop; push Not at hloop
    exact hloop.resolve_left (not_not.mpr hT)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (Fin (2 * m) → Fin 0) :=
      ⟨fun γ ↦ Fin.elim0 (γ ⟨0, by have := j₀.isLt; omega⟩)⟩; simp [pairingWeight]
  have : NeZero n := ⟨hn.ne'⟩; let e₀ : Fin (2 * m) := ⟨2 * l₀.val, by omega⟩
  let e₁ : Fin (2 * m) := ⟨2 * l₀.val + 1, by omega⟩
  have hTj₀1 : (T j₀).1 = e₀ := congrArg Prod.fst hTj₀
  have hTj₀2 : (T j₀).2 = e₁ := congrArg Prod.snd hTj₀
  let shift (k : Fin n) : (Fin (2 * m) → Fin n) ≃ (Fin (2 * m) → Fin n) :=
    { toFun := fun γ x ↦ if x = e₀ ∨ x = e₁ then γ x + k else γ x
      invFun := fun γ x ↦ if x = e₀ ∨ x = e₁ then γ x - k else γ x
      left_inv := fun γ ↦ funext fun x ↦ by dsimp only; split_ifs <;> simp
      right_inv := fun γ ↦ funext fun x ↦ by dsimp only; split_ifs <;> simp }
  have hsum_k (k : Fin n) : pairingWeight ε T = ∑ γ : Fin (2 * m) → Fin n,
      (∏ r : Fin m, ε (shift k γ ⟨2 * r.val, by omega⟩) (shift k γ ⟨2 * r.val + 1, by omega⟩)) *
        (∏ j : Fin m, if γ (T j).1 = γ (T j).2 then (1 : ℝ) else 0) := by
    rw [pairingWeight, ← Equiv.sum_comp (shift k)]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
    congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hj : j = j₀
    · subst hj; simp [shift, hTj₀1, hTj₀2]
    · have h1 : (T j).1 ≠ e₀ := fun h ↦ hj (hT.fst_injective (h.trans hTj₀1.symm))
      have h2 : (T j).1 ≠ e₁ := fun h ↦ hT.fst_ne_snd_of_all j j₀ (h.trans hTj₀2.symm)
      have h3 : (T j).2 ≠ e₀ := fun h ↦ hT.fst_ne_snd_of_all j₀ j (hTj₀1.trans h.symm)
      have h4 : (T j).2 ≠ e₁ := fun h ↦ hj (hT.snd_injective (h.trans hTj₀2.symm))
      simp [shift, h1, h2, h3, h4]
  have htot : (n : ℝ) * pairingWeight ε T = 0 := by
    have hcard : (∑ _k : Fin n, pairingWeight ε T) = (n : ℝ) * pairingWeight ε T := by simp
    conv_lhs at hcard => arg 2; ext k; rw [hsum_k k]
    rw [← hcard, Finset.sum_comm]; refine Finset.sum_eq_zero fun γ _ ↦ ?_
    by_cases heq : γ e₀ = γ e₁
    · have hfac (k : Fin n) : (∏ r : Fin m, ε (shift k γ ⟨2 * r.val, by omega⟩)
          (shift k γ ⟨2 * r.val + 1, by omega⟩)) =
          ε (γ e₀ + k) (γ e₀ + k) * ∏ r ∈ Finset.univ.erase l₀,
            ε (γ ⟨2 * r.val, by omega⟩) (γ ⟨2 * r.val + 1, by omega⟩) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₀)]
        refine congrArg₂ (· * ·) (by change ε (shift k γ e₀) (shift k γ e₁) = _; simp [shift, heq])
          (Finset.prod_congr rfl fun r hr ↦ ?_)
        have hrl : r ≠ l₀ := (Finset.mem_erase.mp hr).1
        have he₀v : e₀.val = 2 * l₀.val := rfl; have he₁v : e₁.val = 2 * l₀.val + 1 := rfl
        have hne (x : Fin (2 * m)) (hx : x.val = 2 * r.val ∨ x.val = 2 * r.val + 1) :
            x ≠ e₀ ∧ x ≠ e₁ :=
          ⟨fun h ↦ hrl (Fin.ext (by have := congrArg Fin.val h; omega)),
           fun h ↦ hrl (Fin.ext (by have := congrArg Fin.val h; omega))⟩
        have hne0 := hne ⟨2 * r.val, by omega⟩ (Or.inl rfl)
        have hne1 := hne ⟨2 * r.val + 1, by omega⟩ (Or.inr rfl)
        simp [shift, hne0.1, hne0.2, hne1.1, hne1.2]
      simp_rw [hfac, ← Finset.sum_mul]
      have htr : ∑ k : Fin n, ε (γ e₀ + k) (γ e₀ + k) = 0 := by
        change ∑ k : Fin n, ε (Equiv.addLeft (γ e₀) k) (Equiv.addLeft (γ e₀) k) = 0
        rw [Equiv.sum_comp (Equiv.addLeft (γ e₀)) (fun i ↦ ε i i)]
        simpa [Matrix.trace, Matrix.diag] using hε_tr
      rw [htr, zero_mul, zero_mul]
    · suffices (∏ j : Fin m, if γ (T j).1 = γ (T j).2 then (1 : ℝ) else 0) = 0 by simp [this]
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [hTj₀1, hTj₀2]; simp [heq])
  exact (mul_eq_zero.mp htot).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
private def partnerOf {m : ℕ} (T : Fin m → Fin (2 * m) × Fin (2 * m)) (x : Fin (2 * m)) :
    Fin (2 * m) := ((List.finRange m).find? fun j ↦ decide ((T j).1 = x ∨ (T j).2 = x)).elim x
  fun j ↦ if (T j).1 = x then (T j).2 else (T j).1
private def edgeFlip {m : ℕ} (x : Fin (2 * m)) : Fin (2 * m) :=
  ⟨if x.val % 2 = 0 then x.val + 1 else x.val - 1, by cases x; dsimp; split_ifs <;> omega⟩
private def cycleStep {m : ℕ} (T : Fin m → Fin (2 * m) × Fin (2 * m)) (x : Fin (2 * m)) :
    Fin (2 * m) := edgeFlip (partnerOf T x)
private def IsCycleBasis {m : ℕ} (T : Fin m → Fin (2 * m) × Fin (2 * m))
    (π : Fin m ≃ Fin m) (x : Fin m → Fin (2 * m)) : Prop :=
  Function.Surjective (fun p : Fin m × Bool ↦ if p.2 then partnerOf T (x p.1) else x p.1) ∧
    (∀ r : Fin m, cycleStep T (x r) = x (π r)) ∧ (∀ j : Fin m, ∃ r : Fin m,
      ((T j).1 = x r ∧ (T j).2 = partnerOf T (x r)) ∨
      ((T j).1 = partnerOf T (x r) ∧ (T j).2 = x r))
private def checkCycleBasis {m : ℕ} (T : Fin m → Fin (2 * m) × Fin (2 * m))
    (π : Fin m → Fin m) (x : Fin m → Fin (2 * m)) : Bool :=
  (List.finRange (2 * m)).all (fun z ↦
    (List.finRange m).any fun r ↦ decide (x r = z ∨ partnerOf T (x r) = z)) &&
  (List.finRange m).all (fun r ↦ decide (cycleStep T (x r) = x (π r))) &&
  (List.finRange m).all (fun j ↦ (List.finRange m).any fun r ↦ decide
    (((T j).1 = x r ∧ (T j).2 = partnerOf T (x r)) ∨
     ((T j).1 = partnerOf T (x r) ∧ (T j).2 = x r)))
private lemma isCycleBasis_of_checkCycleBasis_eq_true {m : ℕ}
    {T : Fin m → Fin (2 * m) × Fin (2 * m)} {π : Fin m ≃ Fin m} {x : Fin m → Fin (2 * m)}
    (h : checkCycleBasis T π x = true) : IsCycleBasis T π x := by
  simp only [checkCycleBasis, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_imp_iff,
    List.any_eq_true, decide_eq_true_eq] at h
  exact ⟨fun z ↦ by obtain ⟨r, _, hr | hr⟩ := h.1.1 z; exacts [⟨(r, false), hr⟩, ⟨(r, true), hr⟩],
    h.1.2, fun j ↦ by obtain ⟨r, _, hr⟩ := h.2 j; exact ⟨r, hr⟩⟩
private lemma pairingWeight_eq_sum_perm {n m : ℕ} (ε : Matrix (Fin n) (Fin n) ℝ)
    (hε_symm : ε.IsSymm) (T : Fin m → Fin (2 * m) × Fin (2 * m))
    (π : Fin m ≃ Fin m) (x : Fin m → Fin (2 * m)) (hbasis : IsCycleBasis T π x) :
    pairingWeight ε T = ∑ f : Fin m → Fin n, ∏ r : Fin m, ε (f r) (f (π r)) := by
  have hbij : Function.Bijective (fun p : Fin m × Bool ↦
      if p.2 then partnerOf T (x p.1) else x p.1) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hbasis.1, by simp [mul_comm]⟩
  let phi : Fin m × Bool ≃ Fin (2 * m) := Equiv.ofBijective _ hbij
  let psi : (Fin m → Fin n) × (Fin m → Fin n) ≃ (Fin (2 * m) → Fin n) :=
    { toFun := fun fg z ↦ if (phi.symm z).2 then fg.2 (phi.symm z).1 else fg.1 (phi.symm z).1
      invFun := fun γ ↦ (fun r ↦ γ (phi (r, false)), fun r ↦ γ (phi (r, true)))
      left_inv := fun _ ↦ Prod.ext (funext fun r ↦ by simp) (funext fun r ↦ by simp)
      right_inv := fun γ ↦ funext fun z ↦ by
        obtain ⟨p, hp⟩ := phi.surjective z; rw [← hp]; cases p with | mk r b => cases b <;> simp }
  rw [pairingWeight, ← Equiv.sum_comp psi, Fintype.sum_prod_type]
  have hdiag (f g : Fin m → Fin n) :
      (∏ j : Fin m, if psi (f, g) (T j).1 = psi (f, g) (T j).2 then (1 : ℝ) else 0) =
        if f = g then 1 else 0 := by
    by_cases hfg : f = g
    · subst hfg; simp only [ite_true]; refine Finset.prod_eq_one fun j _ ↦ ?_
      obtain ⟨r, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hbasis.2.2 j
      · have hphi1 : (T j).1 = phi (r, false) := h1; have hphi2 : (T j).2 = phi (r, true) := h2
        simp [psi, hphi1, hphi2]
      · have hphi1 : (T j).1 = phi (r, true) := h1; have hphi2 : (T j).2 = phi (r, false) := h2
        simp [psi, hphi1, hphi2]
    · simp only [hfg, ite_false]; obtain ⟨r, hr⟩ := Function.ne_iff.mp hfg
      obtain ⟨j, hj⟩ : ∃ j : Fin m, (T j).1 = x r ∨ (T j).2 = x r := by
        by_contra! hall
        have hnone : ((List.finRange m).find? fun j ↦ decide ((T j).1 = x r ∨ (T j).2 = x r)) =
            none := List.find?_eq_none.mpr fun j _ ↦ by simp [hall j]
        have hp_eq : partnerOf T (x r) = x r := by dsimp [partnerOf]; rw [hnone]; rfl
        exact Bool.false_ne_true (congrArg Prod.snd
          (hbij.injective (a₁ := (r, false)) (a₂ := (r, true)) hp_eq.symm))
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      have hrr_of {r' : Fin m} {b1 b2 : Bool} (he1 : (T j).1 = phi (r', b1))
          (he2 : (T j).2 = phi (r', b2)) : r' = r := by
        have hxr : (if (r, false).2 then partnerOf T (x (r, false).1) else x (r, false).1) =
            x r := rfl
        rcases hj with hj1 | hj2
        · exact congrArg Prod.fst (hbij.injective (he1.symm.trans (hj1.trans hxr.symm)))
        · exact congrArg Prod.fst (hbij.injective (he2.symm.trans (hj2.trans hxr.symm)))
      obtain ⟨r', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hbasis.2.2 j
      · have hphi1 : (T j).1 = phi (r', false) := h1; have hphi2 : (T j).2 = phi (r', true) := h2
        have hrr := hrr_of hphi1 hphi2; subst hrr; simp [psi, hphi1, hphi2, hr]
      · have hphi1 : (T j).1 = phi (r', true) := h1; have hphi2 : (T j).2 = phi (r', false) := h2
        have hrr := hrr_of hphi1 hphi2; subst hrr; simp [psi, hphi1, hphi2, hr.symm]
  simp_rw [hdiag]
  have hcollapse (f : Fin m → Fin n) : (∑ g : Fin m → Fin n,
      (∏ r : Fin m, ε (psi (f, g) ⟨2 * r.val, by omega⟩) (psi (f, g) ⟨2 * r.val + 1, by omega⟩)) *
        if f = g then 1 else 0) = ∏ r : Fin m,
      ε (psi (f, f) ⟨2 * r.val, by omega⟩) (psi (f, f) ⟨2 * r.val + 1, by omega⟩) := by simp
  simp_rw [hcollapse]; refine Finset.sum_congr rfl fun f _ ↦ ?_
  have h_edge (y : Fin (2 * m)) : ε (psi (f, f) y) (psi (f, f) (edgeFlip y)) =
      ε (psi (f, f) ⟨2 * (y.val / 2), by omega⟩) (psi (f, f) ⟨2 * (y.val / 2) + 1, by omega⟩) := by
    by_cases hy : y.val % 2 = 0
    · rw [show (⟨2 * (y.val / 2), by omega⟩ : Fin (2 * m)) = y by ext; dsimp; omega,
        show (⟨2 * (y.val / 2) + 1, by omega⟩ : Fin (2 * m)) = edgeFlip y by
          ext; simp [edgeFlip, hy]; omega]
    · rw [show (⟨2 * (y.val / 2), by omega⟩ : Fin (2 * m)) = edgeFlip y by
          ext; simp [edgeFlip, hy]; omega,
        show (⟨2 * (y.val / 2) + 1, by omega⟩ : Fin (2 * m)) = y by ext; dsimp; omega]
      exact (hε_symm.apply _ _).symm
  let g_edge : Fin m → Fin m := fun r ↦ ⟨(partnerOf T (x r)).val / 2, by omega⟩
  have hg_inj : Function.Injective g_edge := fun r₁ r₂ h ↦ by
    have hval := congrArg Fin.val h; dsimp [g_edge] at hval
    have heq_or : partnerOf T (x r₁) = partnerOf T (x r₂) ∨
        partnerOf T (x r₁) = edgeFlip (partnerOf T (x r₂)) := by
      by_cases h1 : (partnerOf T (x r₁)).val % 2 = 0 <;>
        by_cases h2 : (partnerOf T (x r₂)).val % 2 = 0
      · exact Or.inl (Fin.ext (by omega))
      · exact Or.inr (Fin.ext (by simp [edgeFlip, h2]; omega))
      · exact Or.inr (Fin.ext (by simp [edgeFlip, h2]; omega))
      · exact Or.inl (Fin.ext (by omega))
    rcases heq_or with hp12 | hp12
    · exact congrArg Prod.fst (hbij.injective (a₁ := (r₁, true)) (a₂ := (r₂, true)) hp12)
    · have hstep : cycleStep T (x r₂) = partnerOf T (x r₁) := hp12.symm
      rw [hbasis.2.1 r₂] at hstep
      exact absurd (congrArg Prod.snd
        (hbij.injective (a₁ := (π r₂, false)) (a₂ := (r₁, true)) hstep)) Bool.false_ne_true
  rw [← Equiv.prod_comp (Equiv.ofBijective g_edge
    ((Fintype.bijective_iff_injective_and_card g_edge).mpr ⟨hg_inj, rfl⟩))]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  have h1 := h_edge (partnerOf T (x r))
  have hstep : cycleStep T (x r) = phi (π r, false) := hbasis.2.1 r
  change ε (psi (f, f) (phi (r, true))) (psi (f, f) (cycleStep T (x r))) = _ at h1; rw [hstep] at h1
  have hpsi_t : psi (f, f) (phi (r, true)) = f r := by simp [psi]
  have hpsi_f : psi (f, f) (phi (π r, false)) = f (π r) := by simp [psi]
  rw [hpsi_t, hpsi_f] at h1; exact h1.symm
private lemma list_sum_map_ite_const {α : Type*} (l : List α) (p : α → Bool) (c : ℝ) :
    (l.map fun a ↦ if p a then c else 0).sum = ((l.filter p).length : ℝ) * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]; cases p a <;> simp; ring
private lemma trace_perm_two {n : ℕ} (ε : Matrix (Fin n) (Fin n) ℝ) :
    (∑ f : Fin 2 → Fin n, ∏ r : Fin 2, ε (f r) (f (![1, 0] r))) = Matrix.trace (ε ^ 2) := by
  let e : Fin n × Fin n ≃ (Fin 2 → Fin n) := Equiv.mk (fun p ↦ ![p.1, p.2])
    (fun f ↦ (f 0, f 1)) (fun _ ↦ rfl) (fun f ↦ by ext i; fin_cases i <;> rfl)
  have he : ∀ p, e p = ![p.1, p.2] := fun _ ↦ rfl; rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp [he, Fin.prod_univ_two, pow_two, Matrix.trace, Matrix.diag, Matrix.mul_apply]
private lemma trace_perm_three {n : ℕ} (ε : Matrix (Fin n) (Fin n) ℝ) :
    (∑ f : Fin 3 → Fin n, ∏ r : Fin 3, ε (f r) (f (![1, 2, 0] r))) = Matrix.trace (ε ^ 3) := by
  let e : (Fin n × Fin n) × Fin n ≃ (Fin 3 → Fin n) := Equiv.mk (fun p ↦ ![p.1.1, p.1.2, p.2])
    (fun f ↦ ((f 0, f 1), f 2)) (fun _ ↦ rfl) (fun f ↦ by ext i; fin_cases i <;> rfl)
  have he : ∀ p, e p = ![p.1.1, p.1.2, p.2] := fun _ ↦ rfl
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
  simp only [he, Fin.prod_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    pow_succ, pow_zero, Matrix.one_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Finset.sum_mul, mul_assoc]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
private lemma sum_fin4_prod_perm {n : ℕ} (ε : Matrix (Fin n) (Fin n) ℝ) (π : Fin 4 → Fin 4) :
    (∑ f : Fin 4 → Fin n, ∏ r : Fin 4, ε (f r) (f (π r))) = ∑ a : Fin n, ∑ b : Fin n,
      ∑ c : Fin n, ∑ d : Fin n, ε (![a, b, c, d] 0) (![a, b, c, d] (π 0)) *
        ε (![a, b, c, d] 1) (![a, b, c, d] (π 1)) * ε (![a, b, c, d] 2) (![a, b, c, d] (π 2)) *
        ε (![a, b, c, d] 3) (![a, b, c, d] (π 3)) := by
  let e : (Fin n × Fin n) × (Fin n × Fin n) ≃ (Fin 4 → Fin n) :=
    Equiv.mk (fun p ↦ ![p.1.1, p.1.2, p.2.1, p.2.2]) (fun f ↦ ((f 0, f 1), (f 2, f 3)))
      (fun _ ↦ rfl) (fun f ↦ by ext i; fin_cases i <;> rfl)
  have he : ∀ p, e p = ![p.1.1, p.1.2, p.2.1, p.2.2] := fun _ ↦ rfl
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
  simp only [he, Fin.prod_univ_four, mul_assoc]
private lemma trace_perm_four_cycle {n : ℕ} (ε : Matrix (Fin n) (Fin n) ℝ) :
    (∑ f : Fin 4 → Fin n, ∏ r : Fin 4, ε (f r) (f (![1, 2, 3, 0] r))) = Matrix.trace (ε ^ 4) := by
  rw [sum_fin4_prod_perm]; simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_succ, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, show ε ^ 4 = ε ^ 2 * ε ^ 2 by rw [← pow_add],
    Matrix.trace, Matrix.diag, pow_two, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  conv_rhs =>
    rw [Finset.sum_comm]; enter [2, k]; rw [Finset.sum_comm]; enter [2, l]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
private lemma trace_perm_four_double {n : ℕ} (ε : Matrix (Fin n) (Fin n) ℝ) :
    (∑ f : Fin 4 → Fin n, ∏ r : Fin 4, ε (f r) (f (![1, 0, 3, 2] r))) =
      (Matrix.trace (ε ^ 2)) ^ 2 := by
  have h2 : (∑ x : Fin n, ∑ y : Fin n, ε x y * ε y x) = Matrix.trace (ε ^ 2) := by
    simp only [Matrix.trace, Matrix.diag, pow_two, Matrix.mul_apply]
  rw [sum_fin4_prod_perm]; simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_succ, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply]
  simp_rw [mul_assoc, ← Finset.mul_sum, h2, ← mul_assoc, mul_comm _ (ε ^ 2).trace, ← Finset.mul_sum]
  rw [h2]; ring
private lemma indexPairContraction_eq_of_single_cycle {n m : ℕ} (ε : Matrix (Fin n) (Fin n) ℝ)
    (hε_symm : ε.IsSymm) (hε_tr : Matrix.trace ε = 0)
    (hlen : (MeasureTheory.canonicalPairingArrays m).card ≤ (genCanonicalPairings m).length)
    (π : Fin m ≃ Fin m) (x : (Fin m → Fin (2 * m) × Fin (2 * m)) → Fin m → Fin (2 * m))
    (hbasis : (genCanonicalPairings m).all
      (fun T ↦ !isLooplessBool T || checkCycleBasis T π (x T)) = true)
    (htrace : (∑ f : Fin m → Fin n, ∏ r : Fin m, ε (f r) (f (π r))) = Matrix.trace (ε ^ m)) :
    indexPairContraction m ε =
      (looplessPairingCount m : ℝ) * MeasureTheory.sphereWickConst n m * Matrix.trace (ε ^ m) := by
  rw [indexPairContraction_eq_sphereWickConst_mul_sum,
    canonicalPairingArrays_eq_toFinset_of_length hlen,
    List.sum_toFinset _ (nodup_genCanonicalPairings m), looplessPairingCount_eq_filter_length hlen]
  have hlist : (genCanonicalPairings m).map (pairingWeight ε) = (genCanonicalPairings m).map
      (fun T ↦ if isLooplessBool T then Matrix.trace (ε ^ m) else 0) :=
    List.map_congr_left fun T hT ↦ by
      have hTc := mem_genCanonicalPairings_imp hT; have hchk := List.all_eq_true.mp hbasis T hT
      by_cases hl : IsLooplessPairingArray T
      · have hcond : isLooplessBool T = true := decide_eq_true hl.2
        simp only [hcond, Bool.not_true, Bool.false_or] at hchk; simp only [hcond, ← htrace]
        exact pairingWeight_eq_sum_perm ε hε_symm T π (x T)
          (isCycleBasis_of_checkCycleBasis_eq_true hchk)
      · have hcond : isLooplessBool T = false := decide_eq_false fun h ↦ hl ⟨hTc, h⟩
        simp only [hcond, Bool.false_eq_true]
        exact pairingWeight_eq_zero_of_not_loopless ε hε_tr hl hTc
  rw [hlist, list_sum_map_ite_const]; ring
/-- Exact contraction at $m = 0$: $\mathcal{N}_0 c_{n,0} = c_{n,0}$. -/
theorem indexPairContraction_zero {n : ℕ} (ε : Matrix (Fin n) (Fin n) ℝ) :
    indexPairContraction 0 ε =
      (looplessPairingCount 0 : ℝ) * MeasureTheory.sphereWickConst n 0 := by
  rw [looplessPairingCount_zero, indexPairContraction_eq_sphereWickConst_mul_sum,
    canonicalPairingArrays_eq_toFinset_of_length
      (by rw [MeasureTheory.card_canonicalPairingArrays_zero]; decide)]
  simp [genCanonicalPairings, pairingWeight]
/-- Exact single-trace contraction at $m = 1$ (Eq. (4.7)). -/
theorem indexPairContraction_one {n : ℕ} (ε : Matrix (Fin n) (Fin n) ℝ)
    (hε_tr : Matrix.trace ε = 0) : indexPairContraction 1 ε =
      (looplessPairingCount 1 : ℝ) * MeasureTheory.sphereWickConst n 1 * Matrix.trace (ε ^ 1) := by
  rw [looplessPairingCount_one, indexPairContraction_eq_sphereWickConst_mul_sum,
    canonicalPairingArrays_eq_toFinset_of_length
      (by rw [MeasureTheory.card_canonicalPairingArrays_one]; decide), Finset.sum_eq_zero fun T hT ↦
    pairingWeight_eq_zero_of_not_loopless ε hε_tr (by revert T hT; decide)
      (mem_genCanonicalPairings_imp (List.mem_toFinset.mp hT))]; simp
/-- Exact single-trace contraction at $m = 2$ (Eq. (4.7)). -/
theorem indexPairContraction_two {n : ℕ} (ε : Matrix (Fin n) (Fin n) ℝ)
    (hε_symm : ε.IsSymm) (hε_tr : Matrix.trace ε = 0) : indexPairContraction 2 ε =
      (looplessPairingCount 2 : ℝ) * MeasureTheory.sphereWickConst n 2 * Matrix.trace (ε ^ 2) :=
  indexPairContraction_eq_of_single_cycle ε hε_symm hε_tr
    (by rw [MeasureTheory.card_canonicalPairingArrays_two]; decide)
    (Equiv.mk ![1, 0] ![1, 0] (by decide) (by decide)) (fun T ↦ ![0, cycleStep T 0])
    (by decide) (trace_perm_two ε)
/-- Exact single-trace contraction at $m = 3$ (Eq. (4.7)). -/
theorem indexPairContraction_three {n : ℕ} (ε : Matrix (Fin n) (Fin n) ℝ)
    (hε_symm : ε.IsSymm) (hε_tr : Matrix.trace ε = 0) : indexPairContraction 3 ε =
      (looplessPairingCount 3 : ℝ) * MeasureTheory.sphereWickConst n 3 * Matrix.trace (ε ^ 3) :=
  indexPairContraction_eq_of_single_cycle ε hε_symm hε_tr
    (by rw [MeasureTheory.card_canonicalPairingArrays_succ 2]; decide)
    (Equiv.mk ![1, 2, 0] ![2, 0, 1] (by decide) (by decide))
    (fun T ↦ ![0, cycleStep T 0, cycleStep T (cycleStep T 0)]) (by decide) (trace_perm_three ε)
/-- **Multi-trace contraction at $m = 4$ (repaired Eq. (4.7))**: among the $\mathcal{N}_8 = 60$
loopless pairings, $48$ form a single $4$-cycle and $12$ form two disjoint $2$-cycles, yielding
$c_{n,4}(48\,\mathrm{tr}(\epsilon^4) + 12\,(\mathrm{tr}(\epsilon^2))^2)$. -/
theorem indexPairContraction_four {n : ℕ} (ε : Matrix (Fin n) (Fin n) ℝ)
    (hε_symm : ε.IsSymm) (hε_tr : Matrix.trace ε = 0) :
    indexPairContraction 4 ε = MeasureTheory.sphereWickConst n 4 *
      (48 * Matrix.trace (ε ^ 4) + 12 * (Matrix.trace (ε ^ 2)) ^ 2) := by
  let π4_1 : Fin 4 ≃ Fin 4 := Equiv.mk ![1, 2, 3, 0] ![3, 0, 1, 2] (by decide) (by decide)
  let π4_2 : Fin 4 ≃ Fin 4 := Equiv.mk ![1, 0, 3, 2] ![1, 0, 3, 2] (by decide) (by decide)
  let x4_1 (T : Fin 4 → Fin 8 × Fin 8) : Fin 4 → Fin 8 :=
    ![0, cycleStep T 0, cycleStep T (cycleStep T 0), cycleStep T (cycleStep T (cycleStep T 0))]
  let secondStart (T : Fin 4 → Fin 8 × Fin 8) : Fin 8 := ((List.finRange 8).find? fun z ↦
    decide (z ≠ 0 ∧ z ≠ partnerOf T 0 ∧ z ≠ cycleStep T 0 ∧ z ≠ partnerOf T (cycleStep T 0))).getD 0
  let x4_2 (T : Fin 4 → Fin 8 × Fin 8) : Fin 4 → Fin 8 :=
    ![0, cycleStep T 0, secondStart T, cycleStep T (secondStart T)]
  have hcover : (genCanonicalPairings 4).all (fun T ↦ !isLooplessBool T ||
      (checkCycleBasis T π4_1 (x4_1 T) || checkCycleBasis T π4_2 (x4_2 T))) = true := by decide
  have hdisj : (genCanonicalPairings 4).all (fun T ↦
      !(checkCycleBasis T π4_1 (x4_1 T) && checkCycleBasis T π4_2 (x4_2 T))) = true := by decide
  have hlen1 : ((genCanonicalPairings 4).filter fun T ↦
      isLooplessBool T && checkCycleBasis T π4_1 (x4_1 T)).length = 48 := by decide
  have hlen2 : ((genCanonicalPairings 4).filter fun T ↦
      isLooplessBool T && checkCycleBasis T π4_2 (x4_2 T)).length = 12 := by decide
  rw [indexPairContraction_eq_sphereWickConst_mul_sum, canonicalPairingArrays_eq_toFinset_of_length
    (by rw [MeasureTheory.card_canonicalPairingArrays_succ 3]; decide),
    List.sum_toFinset _ (nodup_genCanonicalPairings 4)]
  have hlist : (genCanonicalPairings 4).map (pairingWeight ε) = (genCanonicalPairings 4).map
      (fun T ↦ (if isLooplessBool T && checkCycleBasis T π4_1 (x4_1 T)
          then Matrix.trace (ε ^ 4) else 0) +
        (if isLooplessBool T && checkCycleBasis T π4_2 (x4_2 T)
          then (Matrix.trace (ε ^ 2)) ^ 2 else 0)) :=
    List.map_congr_left fun T hT ↦ by
      have hTc := mem_genCanonicalPairings_imp hT; have hcov := List.all_eq_true.mp hcover T hT
      have hdj := List.all_eq_true.mp hdisj T hT
      have hbranch (π : Fin 4 ≃ Fin 4) (x : Fin 4 → Fin 8) {v : ℝ}
          (htr : (∑ f : Fin 4 → Fin n, ∏ r : Fin 4, ε (f r) (f (π r))) = v)
          (hb : checkCycleBasis T π x = true) : pairingWeight ε T = v := by
        rw [← htr]; exact pairingWeight_eq_sum_perm ε hε_symm T π x
          (isCycleBasis_of_checkCycleBasis_eq_true hb)
      by_cases hl : IsLooplessPairingArray T
      · have hL : isLooplessBool T = true := decide_eq_true hl.2
        simp only [hL, Bool.not_true, Bool.false_or, Bool.true_and, Bool.not_and] at hcov hdj ⊢
        rcases Bool.or_eq_true_iff.mp hcov with hb1 | hb2
        · have hb2 : checkCycleBasis T π4_2 (x4_2 T) = false := by
            cases h : checkCycleBasis T π4_2 (x4_2 T) <;> simp_all
          simp only [hb1, hb2, Bool.false_eq_true, ite_true, ite_false, add_zero]
          exact hbranch π4_1 (x4_1 T) (trace_perm_four_cycle ε) hb1
        · have hb1 : checkCycleBasis T π4_1 (x4_1 T) = false := by
            cases h : checkCycleBasis T π4_1 (x4_1 T) <;> simp_all
          simp only [hb1, hb2, Bool.false_eq_true, ite_true, ite_false, zero_add]
          exact hbranch π4_2 (x4_2 T) (trace_perm_four_double ε) hb2
      · have hL : isLooplessBool T = false := decide_eq_false fun h ↦ hl ⟨hTc, h⟩
        simp only [hL, Bool.false_and, Bool.false_eq_true, ite_false, add_zero]
        exact pairingWeight_eq_zero_of_not_loopless ε hε_tr hl hTc
  rw [hlist, List.sum_map_add, list_sum_map_ite_const, list_sum_map_ite_const, hlen1, hlen2]
  norm_num
/-- Matrix $\epsilon = \mathrm{diag}(1, 1, -1, -1)$ disproving Eq. (4.7) at $m = 4$. -/
def erratum3bCounterexampleMatrix : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, 1, -1, -1]
theorem erratum3bCounterexampleMatrix_isSymm :
    erratum3bCounterexampleMatrix.IsSymm := Matrix.isSymm_diagonal _
theorem erratum3bCounterexampleMatrix_trace : Matrix.trace erratum3bCounterexampleMatrix = 0 := by
  simp [erratum3bCounterexampleMatrix, Matrix.trace_diagonal, Fin.sum_univ_four]
/-- **Erratum 3b disproof (Eqs. (4.7) and (4.11), lines 853, 867)**: for the symmetric traceless
matrix $\epsilon = \mathrm{diag}(1, 1, -1, -1)$, the exact $m = 4$ contraction equals $384\,c_{4,4}
\ne 240\,c_{4,4} = \mathcal{N}_8\,c_{4,4}\,\mathrm{tr}(\epsilon^4)$. -/
theorem not_indexPairContraction_four_eq_single_trace :
    let ε := erratum3bCounterexampleMatrix; indexPairContraction 4 ε ≠
      (looplessPairingCount 4 : ℝ) * MeasureTheory.sphereWickConst 4 4 * Matrix.trace (ε ^ 4) := by
  intro ε; have hsq : ε ^ 2 = 1 := by
    rw [pow_two]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [ε, erratum3bCounterexampleMatrix, Matrix.mul_apply, Fin.sum_univ_four]
  have hfour : ε ^ 4 = 1 := by rw [show ε ^ 4 = (ε ^ 2) ^ 2 by rw [← pow_mul], hsq, one_pow]
  rw [indexPairContraction_four ε erratum3bCounterexampleMatrix_isSymm
    erratum3bCounterexampleMatrix_trace, looplessPairingCount_four, hsq, hfour,
    sphereWickConst_four_eq]
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hdf : (((2 * 4 + 2)‼ : ℕ) : ℝ) = 3840 := by norm_num [Nat.doubleFactorial]
  simp only [Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, hdf]; intro h; linarith
/-- **Repaired perturbative series expansion (Eq. (4.11))**: for symmetric traceless $\epsilon$
with $|q_\epsilon(\xi)| < 1$ on $S^3$, splitting off the exact single-trace terms $m = 0, 1, 2, 3$
yields $2\pi^2 + \frac{\pi^2}{6}\mathrm{tr}(\epsilon^2) - \frac{\pi^2}{12}\mathrm{tr}(\epsilon^3)$
plus the $m \ge 4$ multi-trace contraction tail. -/
theorem hasSum_genericMetricIntegral_repaired_expansion (Ω : ℝ) (ε : Matrix (Fin 4) (Fin 4) ℝ)
    (hε_symm : ε.IsSymm) (hε_tr : Matrix.trace ε = 0)
    (hsmall : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      |metricQuadPerturb ε ξ| < 1) :
    HasSum (fun k : ℕ ↦ Ω⁻¹ * ((-1 : ℝ) ^ (k + 4) * indexPairContraction (k + 4) ε))
      (genericMetricIntegral Ω ε - Ω⁻¹ * (2 * Real.pi ^ 2 +
        Real.pi ^ 2 / 6 * Matrix.trace (ε ^ 2) - Real.pi ^ 2 / 12 * Matrix.trace (ε ^ 3))) := by
  have hsum := hasSum_genericMetricIntegral Ω ε hsmall
  simp_rw [sum_pair_prod_mul_spherePairMoment_eq_indexPairContraction (by omega) ε] at hsum
  have hhead : (∑ i ∈ Finset.range 4, Ω⁻¹ * ((-1 : ℝ) ^ i * indexPairContraction i ε)) =
      Ω⁻¹ * (2 * Real.pi ^ 2 + Real.pi ^ 2 / 6 * Matrix.trace (ε ^ 2) -
        Real.pi ^ 2 / 12 * Matrix.trace (ε ^ 3)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      indexPairContraction_zero, indexPairContraction_one ε hε_tr,
      indexPairContraction_two ε hε_symm hε_tr, indexPairContraction_three ε hε_symm hε_tr,
      looplessPairingCount_zero, looplessPairingCount_one, looplessPairingCount_two,
      looplessPairingCount_three, sphereWickConst_four_eq 0, sphereWickConst_four_eq 1,
      sphereWickConst_four_eq 2, sphereWickConst_four_eq 3]; norm_num [Nat.doubleFactorial]; ring
  rw [hasSum_nat_add_iff (f := fun m : ℕ ↦ Ω⁻¹ * ((-1 : ℝ) ^ m * indexPairContraction m ε)) 4,
    hhead, sub_add_cancel]; exact hsum
end TraceContraction
end Papers.arxiv_2202_03765
end
