module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Permenter, "Log-domain interior-point
   methods for convex quadratic programming", arXiv:2212.02294,
   https://arxiv.org/abs/2212.02294. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Papers.arxiv_2212_02294.NewtonStep
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Existence, Uniqueness, and Continuity of the Log-Domain Central Path

Under the standing regularity assumptions `IsRegularQP W c A b`, this module
proves that for every centering parameter $\mu > 0$, the log-domain central-path system
(`IsLogCentralPathPoint W c A b μ v x`, ) admits a unique solution
$(\hat v(\mu), \hat x(\mu)) \in \mathbb{R}^\kappa \times \mathbb{R}^\iota$, and that the
centered-point trajectory $\mu \mapsto \hat v(\mu)$ is continuous on $(0, \infty)$.

## Main declarations

- `Papers.arxiv_2212_02294.logBarrierPotential`: classical logarithmic barrier objective
  $\frac{1}{2} x^\top W x + c^\top x - \mu \sum_i \log((A x + b)_i)$.
- `Papers.arxiv_2212_02294.exists_logCentralPathPoint`: existence of a solution `(v, x)` to
  `IsLogCentralPathPoint W c A b μ v x` for every `0 < μ` under `IsRegularQP W c A b`.
- `Papers.arxiv_2212_02294.unique_logCentralPathPoint`: uniqueness of `(v, x)` solving
  `IsLogCentralPathPoint W c A b μ v x`.
- `Papers.arxiv_2212_02294.centeredPoint`, `Papers.arxiv_2212_02294.centeredPrimal`,
  `Papers.arxiv_2212_02294.isLogCentralPathPoint_centeredPoint`,
  `Papers.arxiv_2212_02294.eq_centeredPoint_of_isLogCentralPathPoint`,
  `Papers.arxiv_2212_02294.eq_centeredPrimal_of_isLogCentralPathPoint`,
  `Papers.arxiv_2212_02294.newtonDir_centeredPoint`,
  `Papers.arxiv_2212_02294.newtonPoint_centeredPoint`: canonical centered-point and
  centered-primal trajectory ( Definition 2.2).
- `Papers.arxiv_2212_02294.continuousOn_centeredPoint`: continuity of
  `μ ↦ centeredPoint W c A b μ` on `Set.Ioi (0 : ℝ)` via the inverse function theorem
  (used in ).

## Source correspondence

Corresponds to Section 1 (existence and uniqueness of the central path under ),
Section 2 (Definition 2.2, centered points `\hat v(\mu)`), and Section 3.2 (,
continuity of `\mu \mapsto \hat v(\mu)`) of Frank Permenter, *Log-domain interior-point methods for
convex quadratic programming*, `arXiv:2212.02294` (submitted 2022-12-05).

## Formalization Notes

None in these results.
-/

@[expose] public section

namespace Papers.arxiv_2212_02294

open Matrix Set Filter
open scoped BigOperators Topology

section CentralPathExistence

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Classical logarithmic barrier potential
`qpObj W c x - μ * ∑ i, Real.log ((A *ᵥ x + b) i)`. -/
noncomputable def logBarrierPotential (W : Matrix ι ι ℝ) (c : ι → ℝ) (A : Matrix κ ι ℝ)
    (b : κ → ℝ) (μ : ℝ) (x : ι → ℝ) : ℝ :=
  Optimization.qpObj W c x - μ * ∑ i : κ, Real.log ((A *ᵥ x + b) i)

/-- Definitional unfolding of `logBarrierPotential`. -/
theorem logBarrierPotential_def (W : Matrix ι ι ℝ) (c : ι → ℝ) (A : Matrix κ ι ℝ)
    (b : κ → ℝ) (μ : ℝ) (x : ι → ℝ) :
    logBarrierPotential W c A b μ x =
      Optimization.qpObj W c x - μ * ∑ i : κ, Real.log ((A *ᵥ x + b) i) := rfl

omit [Fintype κ] in
private lemma isQPFeasible_neg_of_forall_pos [Finite κ] {A : Matrix κ ι ℝ} {b : κ → ℝ}
    {x : ι → ℝ} (hx : ∀ i : κ, 0 < (A *ᵥ x + b) i) : Optimization.IsQPFeasible (-A) b x := by
  have : Fintype κ := Fintype.ofFinite κ
  rw [Optimization.isQPFeasible_neg_iff]
  intro i
  have hi := hx i
  simp only [Pi.add_apply] at hi
  linarith

private lemma linear_growth_on_feasible {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ}
    {b : κ → ℝ} (hreg : IsRegularQP W c A b) {x₀ : ι → ℝ}
    (hx₀ : Optimization.IsQPFeasible (-A) b x₀) :
    ∃ (R δ : ℝ), 0 < R ∧ 0 < δ ∧
      ∀ x : ι → ℝ, Optimization.IsQPFeasible (-A) b x → R ≤ ‖x - x₀‖ →
        Optimization.qpObj W c x₀ + (δ / R) * ‖x - x₀‖ ≤ Optimization.qpObj W c x := by
  let P : Set (ι → ℝ) := Optimization.qpFeasibleSet (-A) b
  let S₀ : Set (ι → ℝ) := P ∩ {x | Optimization.qpObj W c x ≤ Optimization.qpObj W c x₀}
  have hS₀_bdd : Bornology.IsBounded S₀ := by
    refine (hreg.bounded_sublevel (Optimization.qpObj W c x₀)).subset fun x hx ↦ ?_
    exact ⟨hx.2, hx.1⟩
  obtain ⟨R₀, hR₀⟩ := hS₀_bdd.subset_ball x₀
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  let Sphere : Set (ι → ℝ) := P ∩ Metric.sphere x₀ R
  have hP_closed : IsClosed P := Optimization.isClosed_qpFeasibleSet (-A) b
  have hP_conv : Convex ℝ P := Optimization.convex_qpFeasibleSet (-A) b
  have hq_conv : ConvexOn ℝ Set.univ (Optimization.qpObj W c) :=
    Optimization.convexOn_qpObj_of_posSemidef hreg.posSemidef_W c
  by_cases hSp : Sphere.Nonempty
  · have hSp_compact : IsCompact Sphere :=
      (isCompact_sphere x₀ R).inter_left hP_closed
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
      hSp_compact.exists_isMinOn hSp (Optimization.continuous_qpObj W c).continuousOn
    have hz₀_gt : Optimization.qpObj W c x₀ < Optimization.qpObj W c z₀ := by
      by_contra hle
      push Not at hle
      have hz₀_S₀ : z₀ ∈ S₀ := ⟨hz₀_mem.1, hle⟩
      have hdist_lt : dist z₀ x₀ < R :=
        lt_of_lt_of_le (Metric.mem_ball.mp (hR₀ hz₀_S₀)) (le_max_left R₀ 1)
      have hdist_eq : dist z₀ x₀ = R := Metric.mem_sphere.mp hz₀_mem.2
      linarith
    let δ : ℝ := Optimization.qpObj W c z₀ - Optimization.qpObj W c x₀
    have hδ_pos : 0 < δ := sub_pos.mpr hz₀_gt
    refine ⟨R, δ, hR_pos, hδ_pos, fun x hxP hxR ↦ ?_⟩
    have hnorm_pos : 0 < ‖x - x₀‖ := lt_of_lt_of_le hR_pos hxR
    set t : ℝ := R / ‖x - x₀‖
    have ht_pos : 0 < t := div_pos hR_pos hnorm_pos
    have ht_le : t ≤ 1 := (div_le_one hnorm_pos).mpr hxR
    have h1t_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht_le
    set z : ι → ℝ := (1 - t) • x₀ + t • x
    have hzP : z ∈ P := hP_conv hx₀ hxP h1t_nonneg ht_pos.le (sub_add_cancel 1 t)
    have hz_sub : z - x₀ = t • (x - x₀) := by
      ext j
      simp only [z, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hz_sphere : z ∈ Sphere := by
      refine ⟨hzP, Metric.mem_sphere.mpr ?_⟩
      rw [dist_eq_norm, hz_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
      simp only [t, div_mul_cancel₀ _ hnorm_pos.ne']
    have hqz_ge : Optimization.qpObj W c z₀ ≤ Optimization.qpObj W c z := hz₀_min hz_sphere
    have hqz_le : Optimization.qpObj W c z ≤
        (1 - t) * Optimization.qpObj W c x₀ + t * Optimization.qpObj W c x :=
      hq_conv.2 (Set.mem_univ x₀) (Set.mem_univ x) h1t_nonneg ht_pos.le (sub_add_cancel 1 t)
    have h1 : δ ≤ t * (Optimization.qpObj W c x - Optimization.qpObj W c x₀) := by
      dsimp [δ]
      linarith
    have h2 : (δ / R) * ‖x - x₀‖ ≤ Optimization.qpObj W c x - Optimization.qpObj W c x₀ := by
      have hmul : δ * ‖x - x₀‖ ≤ R * (Optimization.qpObj W c x - Optimization.qpObj W c x₀) := by
        calc
          δ * ‖x - x₀‖ ≤ (t * (Optimization.qpObj W c x - Optimization.qpObj W c x₀)) * ‖x - x₀‖ :=
            mul_le_mul_of_nonneg_right h1 hnorm_pos.le
          _ = (t * ‖x - x₀‖) * (Optimization.qpObj W c x - Optimization.qpObj W c x₀) := by ring
          _ = R * (Optimization.qpObj W c x - Optimization.qpObj W c x₀) := by
            simp only [t, div_mul_cancel₀ _ hnorm_pos.ne']
      rw [div_mul_eq_mul_div, div_le_iff₀ hR_pos]
      linarith
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hSp
    refine ⟨R, 1, hR_pos, zero_lt_one, fun x hxP hxR ↦ ?_⟩
    exfalso
    have hnorm_pos : 0 < ‖x - x₀‖ := lt_of_lt_of_le hR_pos hxR
    set t : ℝ := R / ‖x - x₀‖
    have ht_pos : 0 < t := div_pos hR_pos hnorm_pos
    have ht_le : t ≤ 1 := (div_le_one hnorm_pos).mpr hxR
    set z : ι → ℝ := (1 - t) • x₀ + t • x
    have hzP : z ∈ P := hP_conv hx₀ hxP (sub_nonneg.mpr ht_le) ht_pos.le (sub_add_cancel 1 t)
    have hz_sub : z - x₀ = t • (x - x₀) := by
      ext j
      simp only [z, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hz_sphere : z ∈ Sphere := by
      refine ⟨hzP, Metric.mem_sphere.mpr ?_⟩
      rw [dist_eq_norm, hz_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
      simp only [t, div_mul_cancel₀ _ hnorm_pos.ne']
    rw [hSp] at hz_sphere
    exact Set.notMem_empty z hz_sphere

private noncomputable def dotProdCLM (v : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ j : ι, v j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j

private lemma dotProdCLM_apply (v dx : ι → ℝ) : dotProdCLM v dx = v ⬝ᵥ dx := by
  simp [dotProdCLM, dotProduct]

private lemma hasFDerivAt_logBarrierPotential {W : Matrix ι ι ℝ} (hW : W.IsSymm) (c : ι → ℝ)
    (A : Matrix κ ι ℝ) (b : κ → ℝ) (μ : ℝ) {x : ι → ℝ}
    (hx : ∀ i : κ, 0 < (A *ᵥ x + b) i) :
    HasFDerivAt (logBarrierPotential W c A b μ)
      (dotProdCLM (W *ᵥ x + c - μ • (Aᵀ *ᵥ fun i : κ ↦ ((A *ᵥ x + b) i)⁻¹))) x := by
  have hq_eq : Optimization.qpObj W c = fun z : ι → ℝ ↦
      c ⬝ᵥ z +
        (1 / 2 : ℝ) * ∑ j ∈ Finset.univ, ∑ k ∈ Finset.univ, W j k * z j * z k := by
    ext z
    simp only [Optimization.qpObj_def, dotProduct, Matrix.mulVec, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hq_fderiv : HasFDerivAt (Optimization.qpObj W c) (dotProdCLM (W *ᵥ x + c)) x := by
    rw [hq_eq]
    have h1 : HasFDerivAt (fun z : ι → ℝ ↦ c ⬝ᵥ z) (dotProdCLM c) x := by
      convert (dotProdCLM c).hasFDerivAt using 1
      ext z
      simp [dotProdCLM_apply]
    have h2 : HasFDerivAt
        (fun z : ι → ℝ ↦ (1 / 2 : ℝ) * ∑ j ∈ Finset.univ, ∑ k ∈ Finset.univ, W j k * z j * z k)
        ((1 / 2 : ℝ) • ∑ j ∈ Finset.univ, ∑ k ∈ Finset.univ,
          (((W j k * x j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) k) +
            ((W j k * x k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j))) x := by
      refine HasFDerivAt.const_mul
        (HasFDerivAt.fun_sum fun j _ ↦ HasFDerivAt.fun_sum fun k _ ↦ ?_) _
      have hjk : HasFDerivAt (fun z : ι → ℝ ↦ (W j k * z j) * z k)
          ((W j k * x j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) k +
            x k • ((W j k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j)) x :=
        ((hasFDerivAt_apply j x).const_mul (W j k)).mul (hasFDerivAt_apply k x)
      convert hjk using 2
      ext dx
      simp [smul_smul, mul_comm, mul_left_comm]
    refine (h1.add h2).congr_fderiv ?_
    ext dx
    simp only [dotProdCLM_apply, add_apply, smul_apply,
      sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct,
      Pi.add_apply, Matrix.mulVec]
    have hsym_sum : ∑ j : ι, ∑ k : ι, (W j k * x j * dx k + W j k * x k * dx j) =
        2 * ∑ j : ι, (∑ k : ι, W j k * x k) * dx j := by
      calc
        ∑ j : ι, ∑ k : ι, (W j k * x j * dx k + W j k * x k * dx j) =
            (∑ j : ι, ∑ k : ι, W j k * x j * dx k) +
              (∑ j : ι, ∑ k : ι, W j k * x k * dx j) := by
          simp only [Finset.sum_add_distrib]
        _ = (∑ k : ι, ∑ j : ι, W j k * x j * dx k) +
              (∑ j : ι, ∑ k : ι, W j k * x k * dx j) := by rw [Finset.sum_comm]
        _ = (∑ j : ι, ∑ k : ι, W j k * x k * dx j) +
              (∑ j : ι, ∑ k : ι, W j k * x k * dx j) := by
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hjk : W j k = W k j := congr_fun (congr_fun hW.eq k) j
          rw [hjk]
        _ = 2 * ∑ j : ι, (∑ k : ι, W j k * x k) * dx j := by
          simp only [Finset.sum_mul]
          ring
    rw [hsym_sum]
    have hhalf : (1 / 2 : ℝ) * (2 * ∑ j : ι, (∑ k : ι, W j k * x k) * dx j) =
        ∑ j : ι, (∑ k : ι, W j k * x k) * dx j := by ring
    rw [hhalf, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hlog_fderiv : HasFDerivAt (fun z : ι → ℝ ↦ ∑ i ∈ Finset.univ, Real.log ((A *ᵥ z + b) i))
      (dotProdCLM (Aᵀ *ᵥ fun i : κ ↦ ((A *ᵥ x + b) i)⁻¹)) x := by
    have h_each (i : κ) : HasFDerivAt (fun z : ι → ℝ ↦ Real.log ((A *ᵥ z + b) i))
        (((A *ᵥ x + b) i)⁻¹ •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) i).comp
            (Matrix.mulVecLin A).toContinuousLinearMap)) x := by
      have haff : HasFDerivAt
          (fun z : ι → ℝ ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) i).comp
            (Matrix.mulVecLin A).toContinuousLinearMap) z + b i)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) i).comp
            (Matrix.mulVecLin A).toContinuousLinearMap) x :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) i).comp
          (Matrix.mulVecLin A).toContinuousLinearMap).hasFDerivAt.add_const (b i)
      exact (Real.hasDerivAt_log (hx i).ne').comp_hasFDerivAt x haff
    refine (HasFDerivAt.fun_sum fun i _ ↦ h_each i).congr_fderiv ?_
    ext dx
    simp only [dotProdCLM_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Matrix.mulVec_transpose]
    exact Matrix.dotProduct_mulVec (fun i ↦ ((A *ᵥ x + b) i)⁻¹) A dx
  have hlog_eq : logBarrierPotential W c A b μ = fun z : ι → ℝ ↦
      Optimization.qpObj W c z - μ * ∑ i ∈ Finset.univ, Real.log ((A *ᵥ z + b) i) := rfl
  rw [hlog_eq]
  refine (hq_fderiv.sub (hlog_fderiv.const_mul μ)).congr_fderiv ?_
  ext dx
  simp only [dotProdCLM_apply, sub_apply, smul_apply, smul_eq_mul, sub_dotProduct, smul_dotProduct]

/-- Existence of a solution `(v, x)` to the log-domain central-path equations
(`IsLogCentralPathPoint W c A b μ v x`, ) for every `μ > 0` under
`IsRegularQP W c A b`. -/
theorem exists_logCentralPathPoint {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ}
    {b : κ → ℝ} (hreg : IsRegularQP W c A b) {μ : ℝ} (hμ : 0 < μ) :
    ∃ (v : κ → ℝ) (x : ι → ℝ), IsLogCentralPathPoint W c A b μ v x := by
  classical
  obtain ⟨x₀, s₀, hs₀, hAx₀⟩ := hreg.strict_feasible
  have hx₀_pos : ∀ i : κ, 0 < (A *ᵥ x₀ + b) i := fun i ↦ by
    rw [hAx₀]
    exact hs₀ i
  have hx₀_feas : Optimization.IsQPFeasible (-A) b x₀ := isQPFeasible_neg_of_forall_pos hx₀_pos
  obtain ⟨R, δ, hR_pos, hδ_pos, hlin⟩ := linear_growth_on_feasible hreg hx₀_feas
  let phi : (ι → ℝ) → ℝ := logBarrierPotential W c A b μ
  let M_A : ℝ := ∑ i : κ, ∑ j : ι, |A i j|
  have hM_A_nonneg : 0 ≤ M_A :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  have hAx_bound (x : ι → ℝ) (i : κ) :
      (A *ᵥ x + b) i ≤ s₀ i + M_A * ‖x - x₀‖ := by
    have hdiff : (A *ᵥ x + b) i - s₀ i = (A *ᵥ (x - x₀)) i := by
      rw [← hAx₀, Matrix.mulVec_sub]
      simp [Pi.sub_apply]
    have hmul : (A *ᵥ (x - x₀)) i ≤ M_A * ‖x - x₀‖ := by
      simp only [Matrix.mulVec, dotProduct]
      calc
        ∑ j : ι, A i j * (x - x₀) j ≤ ∑ j : ι, |A i j| * ‖x - x₀‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          calc
            A i j * (x - x₀) j ≤ |A i j * (x - x₀) j| := le_abs_self _
            _ = |A i j| * |(x - x₀) j| := abs_mul _ _
            _ ≤ |A i j| * ‖x - x₀‖ :=
              mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - x₀) j) (abs_nonneg _)
        _ = (∑ j : ι, |A i j|) * ‖x - x₀‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ M_A * ‖x - x₀‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact Finset.single_le_sum (f := fun i' : κ ↦ ∑ j : ι, |A i' j|)
            (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
    linarith
  let m : ℝ := (Fintype.card κ : ℝ)
  let y₀ : ℝ := max 1 (2 * m * μ * M_A * R / δ + 1)
  have hy₀_pos : 0 < y₀ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hy₀_bound : m * (μ * M_A / y₀) ≤ δ / (2 * R) := by
    have hy₀_ge : 2 * m * μ * M_A * R / δ + 1 ≤ y₀ := le_max_right 1 _
    have hy₀_gt : 2 * m * μ * M_A * R / δ < y₀ := by linarith
    have h1 : 2 * m * μ * M_A * R < y₀ * δ := (div_lt_iff₀ hδ_pos).mp hy₀_gt
    rw [show m * (μ * M_A / y₀) = (m * μ * M_A) / y₀ by ring,
      div_le_div_iff₀ hy₀_pos (by positivity)]
    nlinarith
  let C₀ : ℝ := m * μ * Real.log y₀ + (μ / y₀) * ∑ i : κ, s₀ i
  let R_max : ℝ := max R ((2 * R / δ) * (phi x₀ - Optimization.qpObj W c x₀ + C₀ + 1))
  have hR_max_pos : 0 < R_max := lt_of_lt_of_le hR_pos (le_max_left R _)
  let B : ℝ := 1 + (∑ i : κ, s₀ i) + M_A * R_max
  have hB_ge_one : 1 ≤ B := by
    have hs_sum : 0 ≤ ∑ i : κ, s₀ i := Finset.sum_nonneg fun i _ ↦ (hs₀ i).le
    have hM_R : 0 ≤ M_A * R_max := mul_nonneg hM_A_nonneg hR_max_pos.le
    linarith
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge_one
  obtain ⟨z_min, _, hz_min⟩ :=
    (isCompact_closedBall x₀ R_max).exists_isMinOn
      (Metric.nonempty_closedBall.mpr hR_max_pos.le)
      (Optimization.continuous_qpObj W c).continuousOn
  let L_q : ℝ := Optimization.qpObj W c z_min
  have hL_q : ∀ x ∈ Metric.closedBall x₀ R_max, L_q ≤ Optimization.qpObj W c x := fun x hx ↦
    hz_min hx
  let gap : ℝ := (phi x₀ - L_q + m * μ * Real.log B + 1) / μ
  let ε : ℝ := min 1 (Real.exp (-max 0 gap))
  have hε_pos : 0 < ε := lt_min zero_lt_one (Real.exp_pos _)
  let K : Set (ι → ℝ) :=
    Metric.closedBall x₀ R_max ∩ {x : ι → ℝ | ∀ i : κ, ε ≤ (A *ᵥ x + b) i}
  have hx₀_K : x₀ ∈ K := by
    refine ⟨Metric.mem_closedBall_self hR_max_pos.le, fun i ↦ ?_⟩
    rw [hAx₀]
    have h1 : ε ≤ 1 := min_le_left 1 _
    by_cases hs1 : 1 ≤ s₀ i
    · exact le_trans h1 hs1
    · push Not at hs1
      have hlogB_nn : 0 ≤ Real.log B := Real.log_nonneg hB_ge_one
      have hL_x₀ : L_q ≤ Optimization.qpObj W c x₀ :=
        hL_q x₀ (Metric.mem_closedBall_self hR_max_pos.le)
      have hsum_log : ∑ j : κ, Real.log (s₀ j) ≤ Real.log (s₀ i) + (m - 1) * Real.log B := by
        have h1' : ∑ j ∈ Finset.univ.erase i, Real.log (s₀ j) ≤
            ∑ _j ∈ Finset.univ.erase i, Real.log B := by
          refine Finset.sum_le_sum fun j _ ↦ Real.log_le_log (hs₀ j) ?_
          have hj_le : s₀ j ≤ ∑ k : κ, s₀ k :=
            Finset.single_le_sum (fun k _ ↦ (hs₀ k).le) (Finset.mem_univ j)
          have hM_R : 0 ≤ M_A * R_max := mul_nonneg hM_A_nonneg hR_max_pos.le
          dsimp [B]
          linarith
        have hcard : ((Finset.univ.erase i).card : ℝ) = m - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩)]
          simp [m]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have h2 : ∑ _j ∈ Finset.univ.erase i, Real.log B = (m - 1) * Real.log B := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
        linarith
      have hphi_x₀ : phi x₀ = Optimization.qpObj W c x₀ - μ * ∑ j : κ, Real.log (s₀ j) := by
        dsimp [phi]
        rw [logBarrierPotential_def, hAx₀]
      have hneg_log : -Real.log (s₀ i) ≤ gap := by
        rw [le_div_iff₀ hμ]
        have hmul_sum : μ * ∑ j : κ, Real.log (s₀ j) ≤
            μ * Real.log (s₀ i) + μ * ((m - 1) * Real.log B) := by
          simpa [mul_add] using mul_le_mul_of_nonneg_left hsum_log hμ.le
        nlinarith
      have hε_le : ε ≤ Real.exp (-gap) :=
        le_trans (min_le_right 1 _) (Real.exp_le_exp.mpr (neg_le_neg (le_max_right 0 gap)))
      calc
        ε ≤ Real.exp (-gap) := hε_le
        _ ≤ Real.exp (Real.log (s₀ i)) := Real.exp_le_exp.mpr (by linarith)
        _ = s₀ i := Real.exp_log (hs₀ i)
  have hK2_closed : IsClosed {x : ι → ℝ | ∀ i : κ, ε ≤ (A *ᵥ x + b) i} := by
    have heq : {x : ι → ℝ | ∀ i : κ, ε ≤ (A *ᵥ x + b) i} =
        ⋂ i : κ, {x : ι → ℝ | ε ≤ (A *ᵥ x + b) i} := by
      ext x
      simp
    rw [heq]
    refine isClosed_iInter fun i ↦ isClosed_le continuous_const ?_
    exact ((continuous_apply i).comp
      (((continuous_const (y := A)).matrix_mulVec continuous_id).add continuous_const))
  have hK_compact : IsCompact K :=
    (isCompact_closedBall x₀ R_max).inter_right hK2_closed
  have hphi_cont : ContinuousOn phi K := by
    refine (Optimization.continuous_qpObj W c).continuousOn.sub ?_
    refine continuousOn_const.mul ?_
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_finsetSum _ fun i _ ↦ ?_
    have hlin_i : Continuous (fun x : K ↦ (A *ᵥ x.1 + b) i) :=
      ((continuous_apply i).comp
        (((continuous_const (y := A)).matrix_mulVec continuous_id).add continuous_const)).comp
        continuous_subtype_val
    exact hlin_i.log fun x ↦ (lt_of_lt_of_le hε_pos (x.2.2 i)).ne'
  obtain ⟨x_star, hx_star_K, hx_star_min⟩ :=
    hK_compact.exists_isMinOn ⟨x₀, hx₀_K⟩ hphi_cont
  have hx_star_pos : ∀ i : κ, 0 < (A *ᵥ x_star + b) i := fun i ↦
    lt_of_lt_of_le hε_pos (hx_star_K.2 i)
  have hx_star_global : ∀ x : ι → ℝ, (∀ i : κ, 0 < (A *ᵥ x + b) i) → phi x_star ≤ phi x := by
    intro x hx_pos
    by_cases hxK : x ∈ K
    · exact hx_star_min hxK
    · have hle_x₀ : phi x_star ≤ phi x₀ := hx_star_min hx₀_K
      suffices hgt : phi x₀ < phi x from le_of_lt (lt_of_le_of_lt hle_x₀ hgt)
      by_cases hx_ball : x ∈ Metric.closedBall x₀ R_max
      · have hnot_all : ¬ ∀ i : κ, ε ≤ (A *ᵥ x + b) i := fun h ↦ hxK ⟨hx_ball, h⟩
        push Not at hnot_all
        obtain ⟨i₀, hi₀⟩ := hnot_all
        have hnorm_le : ‖x - x₀‖ ≤ R_max := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hx_ball
        have hall_le_B : ∀ j : κ, (A *ᵥ x + b) j ≤ B := fun j ↦ by
          have hj1 := hAx_bound x j
          have hj2 : s₀ j ≤ ∑ k : κ, s₀ k :=
            Finset.single_le_sum (fun k _ ↦ (hs₀ k).le) (Finset.mem_univ j)
          have hj3 : M_A * ‖x - x₀‖ ≤ M_A * R_max :=
            mul_le_mul_of_nonneg_left hnorm_le hM_A_nonneg
          dsimp [B]
          simp only [Pi.add_apply] at hj1 ⊢
          linarith
        have hlogB_nn : 0 ≤ Real.log B := Real.log_nonneg hB_ge_one
        have hsum_log : ∑ j : κ, Real.log ((A *ᵥ x + b) j) ≤
            Real.log ((A *ᵥ x + b) i₀) + m * Real.log B := by
          have h1' : ∑ j ∈ Finset.univ.erase i₀, Real.log ((A *ᵥ x + b) j) ≤
              ∑ _j ∈ Finset.univ.erase i₀, Real.log B :=
            Finset.sum_le_sum fun j _ ↦ Real.log_le_log (hx_pos j) (hall_le_B j)
          have hcard : ((Finset.univ.erase i₀).card : ℝ) ≤ m := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
            exact Nat.cast_le.mpr (Nat.sub_le _ _)
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          have h2 : ∑ _j ∈ Finset.univ.erase i₀, Real.log B ≤ m * Real.log B := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hcard hlogB_nn
          linarith
        have hlog_i₀ : Real.log ((A *ᵥ x + b) i₀) < -gap := by
          have hlt : (A *ᵥ x + b) i₀ < Real.exp (-gap) :=
            lt_of_lt_of_le hi₀ (le_trans (min_le_right 1 _)
              (Real.exp_le_exp.mpr (neg_le_neg (le_max_right 0 gap))))
          exact (Real.log_lt_iff_lt_exp (hx_pos i₀)).mpr hlt
        have hLq_x : L_q ≤ Optimization.qpObj W c x := hL_q x hx_ball
        have hphi_eq : phi x =
            Optimization.qpObj W c x - μ * ∑ j : κ, Real.log ((A *ᵥ x + b) j) :=
          logBarrierPotential_def W c A b μ x
        have hgap_mul : phi x₀ - L_q + m * μ * Real.log B + 1 = μ * gap := by
          dsimp [gap]
          exact (mul_div_cancel₀ _ hμ.ne').symm
        nlinarith
      · have hnorm_gt : R_max < ‖x - x₀‖ := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hx_ball
        have hnorm_ge_R : R ≤ ‖x - x₀‖ := le_trans (le_max_left R _) hnorm_gt.le
        have hq_ge := hlin x (isQPFeasible_neg_of_forall_pos hx_pos) hnorm_ge_R
        have hlog_each (i : κ) :
            Real.log ((A *ᵥ x + b) i) ≤ Real.log y₀ + (A *ᵥ x + b) i / y₀ := by
          have hpos_div : 0 < (A *ᵥ x + b) i / y₀ := div_pos (hx_pos i) hy₀_pos
          have h1 : Real.log ((A *ᵥ x + b) i / y₀) ≤ (A *ᵥ x + b) i / y₀ - 1 :=
            Real.log_le_sub_one_of_pos hpos_div
          rw [Real.log_div (hx_pos i).ne' hy₀_pos.ne'] at h1
          linarith
        have hsum_log : μ * ∑ i : κ, Real.log ((A *ᵥ x + b) i) ≤
            C₀ + (δ / (2 * R)) * ‖x - x₀‖ := by
          calc
            μ * ∑ i : κ, Real.log ((A *ᵥ x + b) i) ≤
                μ * ∑ i : κ, (Real.log y₀ + (A *ᵥ x + b) i / y₀) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hlog_each i) hμ.le
            _ ≤ μ * ∑ i : κ, (Real.log y₀ + (s₀ i + M_A * ‖x - x₀‖) / y₀) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hμ.le
              have := div_le_div_of_nonneg_right (hAx_bound x i) hy₀_pos.le
              linarith
            _ = C₀ + (m * (μ * M_A / y₀)) * ‖x - x₀‖ := by
              dsimp [C₀, m]
              simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                add_div, ← Finset.sum_div]
              ring
            _ ≤ C₀ + (δ / (2 * R)) * ‖x - x₀‖ := by
              have := mul_le_mul_of_nonneg_right hy₀_bound (norm_nonneg (x - x₀))
              linarith
        have hR_bound : (2 * R / δ) * (phi x₀ - Optimization.qpObj W c x₀ + C₀ + 1) < ‖x - x₀‖ :=
          lt_of_le_of_lt (le_max_right R _) hnorm_gt
        have hlin_gt : phi x₀ - Optimization.qpObj W c x₀ + C₀ + 1 < (δ / (2 * R)) * ‖x - x₀‖ := by
          have h1 : (2 * R) * (phi x₀ - Optimization.qpObj W c x₀ + C₀ + 1) < ‖x - x₀‖ * δ := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ hδ_pos] at hR_bound
            exact hR_bound
          rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
          linarith
        have hsplit : δ / R = δ / (2 * R) + δ / (2 * R) := by ring
        have hphi_eq : phi x =
            Optimization.qpObj W c x - μ * ∑ i : κ, Real.log ((A *ᵥ x + b) i) :=
          logBarrierPotential_def W c A b μ x
        nlinarith [norm_nonneg (x - x₀)]
  have hU_open : IsOpen {x : ι → ℝ | ∀ i : κ, 0 < (A *ᵥ x + b) i} := by
    have heq : {x : ι → ℝ | ∀ i : κ, 0 < (A *ᵥ x + b) i} =
        ⋂ i : κ, {x : ι → ℝ | 0 < (A *ᵥ x + b) i} := by
      ext x
      simp
    rw [heq]
    refine isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const ?_
    exact ((continuous_apply i).comp
      (((continuous_const (y := A)).matrix_mulVec continuous_id).add continuous_const))
  have hloc_min : IsLocalMin phi x_star := by
    rw [IsLocalMin, IsMinFilter]
    filter_upwards [hU_open.mem_nhds hx_star_pos] with x hx
    exact hx_star_global x hx
  have hfderiv_zero :=
    hloc_min.hasFDerivAt_eq_zero (hasFDerivAt_logBarrierPotential hreg.isSymm_W c A b μ hx_star_pos)
  have hgrad_zero : W *ᵥ x_star + c = μ • (Aᵀ *ᵥ fun i : κ ↦ ((A *ᵥ x_star + b) i)⁻¹) := by
    ext j
    have hj := congr_arg (fun L ↦ L (Pi.single j 1)) hfderiv_zero
    simp only [dotProdCLM_apply, zero_apply, dotProduct_single, mul_one] at hj
    exact sub_eq_zero.mp hj
  let v_star : κ → ℝ := fun i ↦ Real.log (Real.sqrt μ / (A *ᵥ x_star + b) i)
  have hsq_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  refine ⟨v_star, x_star, ?_, ?_⟩
  · have hvec : Real.sqrt μ • vecExp v_star = μ • fun i : κ ↦ ((A *ᵥ x_star + b) i)⁻¹ := by
      ext i
      simp only [Pi.smul_apply, vecExp_apply, smul_eq_mul, v_star]
      rw [Real.exp_log (div_pos hsq_pos (hx_star_pos i))]
      calc
        Real.sqrt μ * (Real.sqrt μ / (A *ᵥ x_star + b) i) =
            (Real.sqrt μ * Real.sqrt μ) * ((A *ᵥ x_star + b) i)⁻¹ := by ring
        _ = μ * ((A *ᵥ x_star + b) i)⁻¹ := by rw [Real.mul_self_sqrt hμ.le]
    rw [← Matrix.mulVec_smul, hvec, Matrix.mulVec_smul, hgrad_zero]
  · ext i
    simp only [Pi.smul_apply, Pi.neg_apply, vecExp_apply, smul_eq_mul, Real.exp_neg, v_star]
    rw [Real.exp_log (div_pos hsq_pos (hx_star_pos i))]
    field_simp [hsq_pos.ne', (hx_star_pos i).ne']

/-- Uniqueness of `(v, x)` solving `IsLogCentralPathPoint W c A b μ v x`
for `μ > 0` under `IsRegularQP W c A b`. -/
theorem unique_logCentralPathPoint {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ}
    {b : κ → ℝ} (hreg : IsRegularQP W c A b) {μ : ℝ} (hμ : 0 < μ)
    {v₁ v₂ : κ → ℝ} {x₁ x₂ : ι → ℝ}
    (h1 : IsLogCentralPathPoint W c A b μ v₁ x₁)
    (h2 : IsLogCentralPathPoint W c A b μ v₂ x₂) :
    v₁ = v₂ ∧ x₁ = x₂ := by
  have h_identity :
      μ * ∑ i : κ, (Real.exp (v₁ i - v₂ i) + Real.exp (v₂ i - v₁ i) - 2) =
        -((x₁ - x₂) ⬝ᵥ (W *ᵥ (x₁ - x₂))) := by
    have hb1 : A *ᵥ x₁ + b = Real.sqrt μ • vecExp (-v₁) := h1.2.symm
    have hb2 : A *ᵥ x₂ + b = Real.sqrt μ • vecExp (-v₂) := h2.2.symm
    have hA_diff : A *ᵥ (x₂ - x₁) = Real.sqrt μ • (vecExp (-v₂) - vecExp (-v₁)) := by
      rw [Matrix.mulVec_sub, smul_sub]
      ext i
      have hi1 := congr_fun hb1 i
      have hi2 := congr_fun hb2 i
      simp only [Pi.sub_apply, Pi.add_apply] at hi1 hi2 ⊢
      linarith
    have hc1 : W *ᵥ x₁ + c = Real.sqrt μ • (Aᵀ *ᵥ vecExp v₁) := h1.1.symm
    have hc2 : W *ᵥ x₂ + c = Real.sqrt μ • (Aᵀ *ᵥ vecExp v₂) := h2.1.symm
    have hW_diff : W *ᵥ (x₁ - x₂) = Real.sqrt μ • (Aᵀ *ᵥ (vecExp v₁ - vecExp v₂)) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub, smul_sub]
      ext j
      have hj1 := congr_fun hc1 j
      have hj2 := congr_fun hc2 j
      simp only [Pi.sub_apply, Pi.add_apply] at hj1 hj2 ⊢
      linarith
    have hquad : (x₁ - x₂) ⬝ᵥ (W *ᵥ (x₁ - x₂)) =
        -(μ * ((vecExp v₁ - vecExp v₂) ⬝ᵥ (vecExp (-v₂) - vecExp (-v₁)))) := by
      calc
        (x₁ - x₂) ⬝ᵥ (W *ᵥ (x₁ - x₂)) =
            (x₁ - x₂) ⬝ᵥ (Real.sqrt μ • (Aᵀ *ᵥ (vecExp v₁ - vecExp v₂))) := by rw [hW_diff]
        _ = Real.sqrt μ * ((x₁ - x₂) ⬝ᵥ (Aᵀ *ᵥ (vecExp v₁ - vecExp v₂))) := dotProduct_smul _ _ _
        _ = Real.sqrt μ * (((x₁ - x₂) ᵥ* Aᵀ) ⬝ᵥ (vecExp v₁ - vecExp v₂)) := by
          rw [Matrix.dotProduct_mulVec]
        _ = Real.sqrt μ * ((A *ᵥ (x₁ - x₂)) ⬝ᵥ (vecExp v₁ - vecExp v₂)) := by
          rw [Matrix.vecMul_transpose]
        _ = Real.sqrt μ * ((-(A *ᵥ (x₂ - x₁))) ⬝ᵥ (vecExp v₁ - vecExp v₂)) := by
          have : x₁ - x₂ = -(x₂ - x₁) := (neg_sub x₂ x₁).symm
          rw [this, Matrix.mulVec_neg]
        _ = -(Real.sqrt μ * ((Real.sqrt μ • (vecExp (-v₂) - vecExp (-v₁))) ⬝ᵥ
              (vecExp v₁ - vecExp v₂))) := by
          rw [hA_diff, neg_dotProduct]
          ring
        _ = -(μ * ((vecExp v₁ - vecExp v₂) ⬝ᵥ (vecExp (-v₂) - vecExp (-v₁)))) := by
          rw [smul_dotProduct, smul_eq_mul, dotProduct_comm (vecExp (-v₂) - vecExp (-v₁))]
          have : Real.sqrt μ * (Real.sqrt μ *
              ((vecExp v₁ - vecExp v₂) ⬝ᵥ (vecExp (-v₂) - vecExp (-v₁)))) =
              (Real.sqrt μ * Real.sqrt μ) *
                ((vecExp v₁ - vecExp v₂) ⬝ᵥ (vecExp (-v₂) - vecExp (-v₁))) := by ring
          rw [this, Real.mul_self_sqrt hμ.le]
    have hdot : (vecExp v₁ - vecExp v₂) ⬝ᵥ (vecExp (-v₂) - vecExp (-v₁)) =
        ∑ i : κ, (Real.exp (v₁ i - v₂ i) + Real.exp (v₂ i - v₁ i) - 2) := by
      simp only [dotProduct, Pi.sub_apply, Pi.neg_apply, vecExp_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h11 : Real.exp (v₁ i) * Real.exp (-v₁ i) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h22 : Real.exp (v₂ i) * Real.exp (-v₂ i) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h12 : Real.exp (v₁ i) * Real.exp (-v₂ i) = Real.exp (v₁ i - v₂ i) := by
        rw [← Real.exp_add, sub_eq_add_neg]
      have h21 : Real.exp (v₂ i) * Real.exp (-v₁ i) = Real.exp (v₂ i - v₁ i) := by
        rw [← Real.exp_add, sub_eq_add_neg]
      calc
        (Real.exp (v₁ i) - Real.exp (v₂ i)) * (Real.exp (-v₂ i) - Real.exp (-v₁ i)) =
            Real.exp (v₁ i) * Real.exp (-v₂ i) + Real.exp (v₂ i) * Real.exp (-v₁ i) -
              Real.exp (v₁ i) * Real.exp (-v₁ i) - Real.exp (v₂ i) * Real.exp (-v₂ i) := by ring
        _ = Real.exp (v₁ i - v₂ i) + Real.exp (v₂ i - v₁ i) - 2 := by rw [h12, h21, h11, h22]; ring
    rw [hquad, hdot]
    ring
  have hW_nn : 0 ≤ (x₁ - x₂) ⬝ᵥ (W *ᵥ (x₁ - x₂)) := by
    simpa only [star_trivial] using hreg.posSemidef_W.dotProduct_mulVec_nonneg (x₁ - x₂)
  have hterm_nn (i : κ) : 0 ≤ Real.exp (v₁ i - v₂ i) + Real.exp (v₂ i - v₁ i) - 2 := by
    have hprod : Real.exp (v₁ i - v₂ i) * Real.exp (v₂ i - v₁ i) = 1 := by
      rw [← Real.exp_add, show v₁ i - v₂ i + (v₂ i - v₁ i) = 0 by ring, Real.exp_zero]
    have hinv : Real.exp (v₂ i - v₁ i) = (Real.exp (v₁ i - v₂ i))⁻¹ :=
      eq_inv_of_mul_eq_one_right hprod
    rw [hinv]
    have hpos := Real.exp_pos (v₁ i - v₂ i)
    have hmul : 0 ≤ (Real.exp (v₁ i - v₂ i) - 1) ^ 2 / Real.exp (v₁ i - v₂ i) :=
      div_nonneg (sq_nonneg _) hpos.le
    have h_alg : (Real.exp (v₁ i - v₂ i) - 1) ^ 2 / Real.exp (v₁ i - v₂ i) =
        Real.exp (v₁ i - v₂ i) + (Real.exp (v₁ i - v₂ i))⁻¹ - 2 := by
      field_simp [hpos.ne']
      ring
    linarith
  have hsum_le : ∑ i : κ, (Real.exp (v₁ i - v₂ i) + Real.exp (v₂ i - v₁ i) - 2) ≤ 0 := by
    nlinarith
  have hsum_eq : ∑ i : κ, (Real.exp (v₁ i - v₂ i) + Real.exp (v₂ i - v₁ i) - 2) = 0 :=
    le_antisymm hsum_le (Finset.sum_nonneg fun i _ ↦ hterm_nn i)
  have hv_eq : v₁ = v₂ := by
    ext i
    have hi0 : Real.exp (v₁ i - v₂ i) + Real.exp (v₂ i - v₁ i) - 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm_nn j).mp hsum_eq i (Finset.mem_univ i)
    have hprod : Real.exp (v₁ i - v₂ i) * Real.exp (v₂ i - v₁ i) = 1 := by
      rw [← Real.exp_add, show v₁ i - v₂ i + (v₂ i - v₁ i) = 0 by ring, Real.exp_zero]
    have hinv : Real.exp (v₂ i - v₁ i) = (Real.exp (v₁ i - v₂ i))⁻¹ :=
      eq_inv_of_mul_eq_one_right hprod
    rw [hinv] at hi0
    have hpos := Real.exp_pos (v₁ i - v₂ i)
    have h_alg : (Real.exp (v₁ i - v₂ i) - 1) ^ 2 / Real.exp (v₁ i - v₂ i) =
        Real.exp (v₁ i - v₂ i) + (Real.exp (v₁ i - v₂ i))⁻¹ - 2 := by
      field_simp [hpos.ne']
      ring
    have hsq : (Real.exp (v₁ i - v₂ i) - 1) ^ 2 = 0 := by
      have hdiv0 : (Real.exp (v₁ i - v₂ i) - 1) ^ 2 / Real.exp (v₁ i - v₂ i) = 0 := by linarith
      exact (div_eq_zero_iff.mp hdiv0).resolve_right hpos.ne'
    have hexp1 : Real.exp (v₁ i - v₂ i) = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hlog := congr_arg Real.log hexp1
    rw [Real.log_exp, Real.log_one] at hlog
    exact sub_eq_zero.mp hlog
  refine ⟨hv_eq, ?_⟩
  subst hv_eq
  have hAx_eq : A *ᵥ (x₁ - x₂) = 0 := by
    rw [Matrix.mulVec_sub]
    ext i
    have hi1 := congr_fun h1.2 i
    have hi2 := congr_fun h2.2 i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hi1 hi2 ⊢
    linarith
  have hWx_eq : W *ᵥ (x₁ - x₂) = 0 := by
    rw [Matrix.mulVec_sub]
    ext j
    have hj1 := congr_fun h1.1 j
    have hj2 := congr_fun h2.1 j
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hj1 hj2 ⊢
    linarith
  have hGram_eq : (Aᵀ * A + W) *ᵥ (x₁ - x₂) = 0 := by
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hAx_eq, Matrix.mulVec_zero, hWx_eq, add_zero]
  by_contra hne
  have hx_ne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hreg.posDef_gram).2 hx_ne
  rw [hGram_eq, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Centered point `v̂(μ) : κ → ℝ` ( Definition 2.2): the unique `v` solving
`IsLogCentralPathPoint W c A b μ v x` for some `x` when `IsRegularQP W c A b` and `0 < μ`. -/
noncomputable def centeredPoint {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ}
    {b : κ → ℝ} (hreg : IsRegularQP W c A b) (μ : ℝ) : κ → ℝ :=
  if hμ : 0 < μ then (exists_logCentralPathPoint hreg hμ).choose else 0

/-- Associated centered primal point `x̂(μ) : ι → ℝ` solving `IsLogCentralPathPoint` alongside
`centeredPoint hreg μ`. -/
noncomputable def centeredPrimal {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ}
    {b : κ → ℝ} (hreg : IsRegularQP W c A b) (μ : ℝ) : ι → ℝ :=
  if hμ : 0 < μ then (exists_logCentralPathPoint hreg hμ).choose_spec.choose else 0

/-- `(centeredPoint hreg μ, centeredPrimal hreg μ)` solves `IsLogCentralPathPoint` for `0 < μ`. -/
theorem isLogCentralPathPoint_centeredPoint {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ}
    {b : κ → ℝ} (hreg : IsRegularQP W c A b) {μ : ℝ} (hμ : 0 < μ) :
    IsLogCentralPathPoint W c A b μ (centeredPoint hreg μ) (centeredPrimal hreg μ) := by
  dsimp [centeredPoint, centeredPrimal]
  split_ifs
  exact (exists_logCentralPathPoint hreg hμ).choose_spec.choose_spec

/-- Any solution `(v, x)` to `IsLogCentralPathPoint W c A b μ v x` (`0 < μ`) satisfies
`v = centeredPoint hreg μ`. -/
theorem eq_centeredPoint_of_isLogCentralPathPoint {W : Matrix ι ι ℝ} {c : ι → ℝ}
    {A : Matrix κ ι ℝ} {b : κ → ℝ} (hreg : IsRegularQP W c A b) {μ : ℝ} (hμ : 0 < μ)
    {v : κ → ℝ} {x : ι → ℝ} (h : IsLogCentralPathPoint W c A b μ v x) :
    v = centeredPoint hreg μ :=
  (unique_logCentralPathPoint hreg hμ h (isLogCentralPathPoint_centeredPoint hreg hμ)).1

/-- Any solution `(v, x)` to `IsLogCentralPathPoint W c A b μ v x` (`0 < μ`) satisfies
`x = centeredPrimal hreg μ`. -/
theorem eq_centeredPrimal_of_isLogCentralPathPoint {W : Matrix ι ι ℝ} {c : ι → ℝ}
    {A : Matrix κ ι ℝ} {b : κ → ℝ} (hreg : IsRegularQP W c A b) {μ : ℝ} (hμ : 0 < μ)
    {v : κ → ℝ} {x : ι → ℝ} (h : IsLogCentralPathPoint W c A b μ v x) :
    x = centeredPrimal hreg μ :=
  (unique_logCentralPathPoint hreg hμ h (isLogCentralPathPoint_centeredPoint hreg hμ)).2

/-- At the centered point `centeredPoint hreg μ`, `newtonDir` vanishes (`0 < μ`). -/
@[simp, grind =] theorem newtonDir_centeredPoint [DecidableEq ι] [DecidableEq κ]
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) {μ : ℝ} (hμ : 0 < μ) :
    newtonDir W c A b (centeredPoint hreg μ) μ = 0 := by
  have hcp := isLogCentralPathPoint_centeredPoint hreg hμ
  have hnd : IsNewtonDirection W c A b (centeredPoint hreg μ) μ 0 (centeredPrimal hreg μ) := by
    simpa [isNewtonDirection_def, isLogCentralPathPoint_def] using hcp
  exact ((isNewtonDirection_iff_eq hreg _ hμ 0 _).mp hnd).1.symm

/-- At the centered point `centeredPoint hreg μ`, `newtonPoint` equals `centeredPrimal hreg μ`. -/
@[simp, grind =] theorem newtonPoint_centeredPoint [DecidableEq ι] [DecidableEq κ]
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) {μ : ℝ} (hμ : 0 < μ) :
    newtonPoint W c A b (centeredPoint hreg μ) μ = centeredPrimal hreg μ := by
  have hcp := isLogCentralPathPoint_centeredPoint hreg hμ
  have hnd : IsNewtonDirection W c A b (centeredPoint hreg μ) μ 0 (centeredPrimal hreg μ) := by
    simpa [isNewtonDirection_def, isLogCentralPathPoint_def] using hcp
  exact ((isNewtonDirection_iff_eq hreg _ hμ 0 _).mp hnd).2.symm

end CentralPathExistence

section CentralPathContinuity

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Continuity of the centered-point map `μ ↦ centeredPoint hreg μ` on `Set.Ioi (0 : ℝ)`
(used in ), proved via the inverse function theorem on the log-domain
central-path system. -/
theorem continuousOn_centeredPoint
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) :
    ContinuousOn (centeredPoint hreg) (Set.Ioi (0 : ℝ)) := by
  classical
  intro μ₀ hμ₀
  have hμ₀_pos : 0 < μ₀ := hμ₀
  let t₀ : ℝ := Real.sqrt μ₀
  have ht₀_pos : 0 < t₀ := Real.sqrt_pos.mpr hμ₀_pos
  have ht₀_sq : t₀ ^ 2 = μ₀ := Real.sq_sqrt hμ₀_pos.le
  let v₀ : κ → ℝ := centeredPoint hreg μ₀
  let x₀ : ι → ℝ := centeredPrimal hreg μ₀
  let F : ℝ × (κ → ℝ) × (ι → ℝ) → ℝ × (ι → ℝ) × (κ → ℝ) := fun p ↦
    (p.1,
      p.1 • (Aᵀ *ᵥ vecExp p.2.1) - (W *ᵥ p.2.2 + c),
      p.1 • vecExp (-p.2.1) - (A *ᵥ p.2.2 + b))
  let linI (M : Matrix ι ι ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
    (Matrix.mulVecLin M).toContinuousLinearMap
  let linKI (M : Matrix κ ι ℝ) : (ι → ℝ) →L[ℝ] (κ → ℝ) :=
    (Matrix.mulVecLin M).toContinuousLinearMap
  let linIK (M : Matrix ι κ ℝ) : (κ → ℝ) →L[ℝ] (ι → ℝ) :=
    (Matrix.mulVecLin M).toContinuousLinearMap
  let diagL (w : κ → ℝ) : (κ → ℝ) →L[ℝ] (κ → ℝ) :=
    (Matrix.mulVecLin (Matrix.diagonal w)).toContinuousLinearMap
  let dt : ℝ × (κ → ℝ) × (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ((κ → ℝ) × (ι → ℝ))
  let dv : ℝ × (κ → ℝ) × (ι → ℝ) →L[ℝ] (κ → ℝ) :=
    (ContinuousLinearMap.fst ℝ (κ → ℝ) (ι → ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ ((κ → ℝ) × (ι → ℝ)))
  let dx : ℝ × (κ → ℝ) × (ι → ℝ) →L[ℝ] (ι → ℝ) :=
    (ContinuousLinearMap.snd ℝ (κ → ℝ) (ι → ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ ((κ → ℝ) × (ι → ℝ)))
  let dF : ℝ × (κ → ℝ) × (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ) × (κ → ℝ) :=
    dt.prod
      (((dt.smulRight (Aᵀ *ᵥ vecExp v₀)) +
          (t₀ • (linIK Aᵀ)).comp ((diagL (vecExp v₀)).comp dv) -
          (linI W).comp dx).prod
        ((dt.smulRight (vecExp (-v₀))) -
          (t₀ • (diagL (vecExp (-v₀)))).comp dv -
          (linKI A).comp dx))
  have hF_deriv : HasStrictFDerivAt F dF (t₀, v₀, x₀) := by
    have hdt : HasStrictFDerivAt (fun p : ℝ × (κ → ℝ) × (ι → ℝ) ↦ p.1) dt (t₀, v₀, x₀) :=
      hasStrictFDerivAt_fst
    have hdv : HasStrictFDerivAt (fun p : ℝ × (κ → ℝ) × (ι → ℝ) ↦ p.2.1) dv (t₀, v₀, x₀) :=
      hasStrictFDerivAt_fst.comp (t₀, v₀, x₀) hasStrictFDerivAt_snd
    have hdx : HasStrictFDerivAt (fun p : ℝ × (κ → ℝ) × (ι → ℝ) ↦ p.2.2) dx (t₀, v₀, x₀) :=
      hasStrictFDerivAt_snd.comp (t₀, v₀, x₀) hasStrictFDerivAt_snd
    have hexp_v : HasStrictFDerivAt (fun p : ℝ × (κ → ℝ) × (ι → ℝ) ↦ vecExp p.2.1)
        ((diagL (vecExp v₀)).comp dv) (t₀, v₀, x₀) := by
      have hpi : HasStrictFDerivAt (fun (p : ℝ × (κ → ℝ) × (ι → ℝ)) (i : κ) ↦ Real.exp (p.2.1 i))
          (ContinuousLinearMap.pi fun i : κ ↦
            Real.exp (v₀ i) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) i).comp dv))
          (t₀, v₀, x₀) := by
        refine hasStrictFDerivAt_pi.mpr fun i ↦ ?_
        exact (Real.hasStrictDerivAt_exp (v₀ i)).comp_hasStrictFDerivAt (t₀, v₀, x₀)
          ((hasStrictFDerivAt_apply i v₀).comp (t₀, v₀, x₀) hdv)
      change HasStrictFDerivAt (fun (p : ℝ × (κ → ℝ) × (ι → ℝ)) (i : κ) ↦ Real.exp (p.2.1 i))
        ((diagL (vecExp v₀)).comp dv) (t₀, v₀, x₀)
      convert hpi using 1
      refine ContinuousLinearMap.ext fun p ↦ ?_
      ext i
      simp [diagL, Matrix.mulVec_diagonal, vecExp_apply, smul_eq_mul]
    have hexp_neg_v : HasStrictFDerivAt (fun p : ℝ × (κ → ℝ) × (ι → ℝ) ↦ vecExp (-p.2.1))
        (-(diagL (vecExp (-v₀))).comp dv) (t₀, v₀, x₀) := by
      have hpi : HasStrictFDerivAt (fun (p : ℝ × (κ → ℝ) × (ι → ℝ)) (i : κ) ↦ Real.exp (-p.2.1 i))
          (ContinuousLinearMap.pi fun i : κ ↦
            Real.exp (-v₀ i) •
              (-((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) i).comp dv)))
          (t₀, v₀, x₀) := by
        refine hasStrictFDerivAt_pi.mpr fun i ↦ ?_
        exact (Real.hasStrictDerivAt_exp (-v₀ i)).comp_hasStrictFDerivAt (t₀, v₀, x₀)
          (((hasStrictFDerivAt_apply i v₀).comp (t₀, v₀, x₀) hdv).neg)
      change HasStrictFDerivAt (fun (p : ℝ × (κ → ℝ) × (ι → ℝ)) (i : κ) ↦ Real.exp (-p.2.1 i))
        (-(diagL (vecExp (-v₀))).comp dv) (t₀, v₀, x₀)
      convert hpi using 1
      refine ContinuousLinearMap.ext fun p ↦ ?_
      ext i
      simp [diagL, Matrix.mulVec_diagonal, vecExp_apply, smul_eq_mul]
    have hA_exp : HasStrictFDerivAt (fun p : ℝ × (κ → ℝ) × (ι → ℝ) ↦ Aᵀ *ᵥ vecExp p.2.1)
        ((linIK Aᵀ).comp ((diagL (vecExp v₀)).comp dv)) (t₀, v₀, x₀) :=
      (linIK Aᵀ).hasStrictFDerivAt.comp (t₀, v₀, x₀) hexp_v
    have hterm1 : HasStrictFDerivAt
        (fun p : ℝ × (κ → ℝ) × (ι → ℝ) ↦ p.1 • (Aᵀ *ᵥ vecExp p.2.1))
        ((dt.smulRight (Aᵀ *ᵥ vecExp v₀)) +
          (t₀ • (linIK Aᵀ)).comp ((diagL (vecExp v₀)).comp dv)) (t₀, v₀, x₀) := by
      convert hdt.smul hA_exp using 1
      refine ContinuousLinearMap.ext fun ⟨δt, δv, δx⟩ ↦ ?_
      simp [dt, dv, linIK, diagL, ContinuousLinearMap.smulRight_apply, add_comm]
    have hterm2 : HasStrictFDerivAt
        (fun p : ℝ × (κ → ℝ) × (ι → ℝ) ↦ p.1 • vecExp (-p.2.1))
        ((dt.smulRight (vecExp (-v₀))) -
          (t₀ • (diagL (vecExp (-v₀)))).comp dv) (t₀, v₀, x₀) := by
      convert hdt.smul hexp_neg_v using 1
      refine ContinuousLinearMap.ext fun ⟨δt, δv, δx⟩ ↦ ?_
      simp [dt, dv, diagL, ContinuousLinearMap.smulRight_apply, sub_eq_add_neg, add_comm]
    have hWx : HasStrictFDerivAt (fun p : ℝ × (κ → ℝ) × (ι → ℝ) ↦ W *ᵥ p.2.2 + c)
        ((linI W).comp dx) (t₀, v₀, x₀) :=
      ((linI W).hasStrictFDerivAt.comp (t₀, v₀, x₀) hdx).add_const c
    have hAx : HasStrictFDerivAt (fun p : ℝ × (κ → ℝ) × (ι → ℝ) ↦ A *ᵥ p.2.2 + b)
        ((linKI A).comp dx) (t₀, v₀, x₀) :=
      ((linKI A).hasStrictFDerivAt.comp (t₀, v₀, x₀) hdx).add_const b
    exact hdt.prodMk ((hterm1.sub hWx).prodMk (hterm2.sub hAx))
  have hdF_inj : Function.Injective dF := by
    intro p₁ p₂ hp
    suffices p₁ - p₂ = 0 from sub_eq_zero.mp this
    have hmem : dF (p₁ - p₂) = 0 := by rw [map_sub, hp, sub_self]
    generalize p₁ - p₂ = δ at hmem ⊢
    rcases δ with ⟨δt, δv, δx⟩
    have h1 : δt = 0 := congr_arg Prod.fst hmem
    subst h1
    have h2 : t₀ • (Aᵀ *ᵥ (vecExp v₀ * δv)) - W *ᵥ δx = 0 := by
      ext j
      have hj := congr_fun (congr_arg (fun q ↦ q.2.1) hmem) j
      dsimp [dF, dt, dv, dx, linIK, linI, diagL] at hj
      simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_comp,
        ContinuousLinearMap.smulRight_apply, Function.comp_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
        zero_smul, zero_add, Pi.smul_apply, Pi.sub_apply] at hj
      have hdiag : Matrix.diagonal (vecExp v₀) *ᵥ δv = vecExp v₀ * δv := by
        ext i
        exact Matrix.mulVec_diagonal (vecExp v₀) δv i
      rw [hdiag] at hj
      exact hj
    have h3 : -(t₀ • (vecExp (-v₀) * δv)) - A *ᵥ δx = 0 := by
      ext i
      have hi := congr_fun (congr_arg (fun q ↦ q.2.2) hmem) i
      simpa [dF, dt, dv, dx, linKI, diagL, Matrix.mulVec_diagonal, Pi.mul_apply,
        vecExp_apply] using hi
    have hdv_eq : δv = -(1 / t₀) • (vecExp v₀ * (A *ᵥ δx)) := by
      ext i
      have hi := congr_fun h3 i
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.mul_apply, Pi.zero_apply,
        vecExp_apply, smul_eq_mul, one_div] at hi ⊢
      have hexp : Real.exp (-v₀ i) * Real.exp (v₀ i) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h1 : t₀ * (Real.exp (-v₀ i) * δv i) = -(A *ᵥ δx) i := by linarith
      calc
        δv i = (t₀⁻¹ * Real.exp (v₀ i)) * (t₀ * (Real.exp (-v₀ i) * δv i)) := by
          have : (t₀⁻¹ * Real.exp (v₀ i)) * (t₀ * (Real.exp (-v₀ i) * δv i)) =
              (t₀⁻¹ * t₀) * (Real.exp (-v₀ i) * Real.exp (v₀ i)) * δv i := by ring
          rw [this, inv_mul_cancel₀ ht₀_pos.ne', hexp, one_mul, one_mul]
        _ = (t₀⁻¹ * Real.exp (v₀ i)) * (-(A *ᵥ δx) i) := by rw [h1]
        _ = -t₀⁻¹ * (Real.exp (v₀ i) * (A *ᵥ δx) i) := by ring
    have hdx_norm : (Aᵀ * scalingDiag v₀ * A + W) *ᵥ δx = 0 := by
      have hvec : t₀ • (vecExp v₀ * δv) = -(scalingDiag v₀ *ᵥ (A *ᵥ δx)) := by
        rw [hdv_eq]
        ext i
        simp only [Pi.smul_apply, Pi.mul_apply, Pi.neg_apply, vecExp_apply, smul_eq_mul, one_div]
        have hsc : (scalingDiag v₀ *ᵥ (A *ᵥ δx)) i =
            Real.exp (v₀ i) * (Real.exp (v₀ i) * (A *ᵥ δx) i) := by
          simpa [Pi.mul_apply, vecExp_apply] using congr_fun (scalingDiag_mulVec v₀ (A *ᵥ δx)) i
        rw [hsc]
        calc
          t₀ * (Real.exp (v₀ i) * (-t₀⁻¹ * (Real.exp (v₀ i) * (A *ᵥ δx) i))) =
              -((t₀ * t₀⁻¹) * (Real.exp (v₀ i) * (Real.exp (v₀ i) * (A *ᵥ δx) i))) := by ring
          _ = -(Real.exp (v₀ i) * (Real.exp (v₀ i) * (A *ᵥ δx) i)) := by
            rw [mul_inv_cancel₀ ht₀_pos.ne', one_mul]
      rw [← Matrix.mulVec_smul, hvec, Matrix.mulVec_neg, Matrix.mulVec_mulVec] at h2
      ext j
      have hj := congr_fun h2 j
      simp only [Matrix.add_mulVec, Matrix.mulVec_mulVec, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
        Pi.zero_apply] at hj ⊢
      linarith
    have hdx_zero : δx = 0 := by
      by_contra hne
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp
        (posDef_normalSystem hreg.posSemidef_W hreg.posDef_gram v₀)).2 hne
      rw [hdx_norm, dotProduct_zero] at hpos
      exact lt_irrefl 0 hpos
    have hdv_zero : δv = 0 := by simp [hdv_eq, hdx_zero]
    simp [hdx_zero, hdv_zero]
  have hfinrank :
      Module.finrank ℝ (ℝ × (κ → ℝ) × (ι → ℝ)) = Module.finrank ℝ (ℝ × (ι → ℝ) × (κ → ℝ)) := by
    simp [Module.finrank_prod, add_comm]
  have hdF_surj : Function.Surjective dF :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp hdF_inj
  let eF : (ℝ × (κ → ℝ) × (ι → ℝ)) ≃L[ℝ] (ℝ × (ι → ℝ) × (κ → ℝ)) :=
    ContinuousLinearEquiv.ofBijective dF (LinearMap.ker_eq_bot.mpr hdF_inj)
      (LinearMap.range_eq_top.mpr hdF_surj)
  have hF_strict : HasStrictFDerivAt F (eF : _ →L[ℝ] _) (t₀, v₀, x₀) := hF_deriv
  let ph := hF_strict.toOpenPartialHomeomorph F
  have hF_pt : F (t₀, v₀, x₀) = (t₀, 0, 0) := by
    have hcp := isLogCentralPathPoint_centeredPoint hreg hμ₀_pos
    simp only [F, t₀, v₀, x₀, Prod.mk.injEq, true_and]
    exact ⟨sub_eq_zero.mpr hcp.1, sub_eq_zero.mpr hcp.2⟩
  have hmem_target : (t₀, (0 : ι → ℝ), (0 : κ → ℝ)) ∈ ph.target := by
    rw [← hF_pt]
    exact ph.map_source (hF_strict.mem_toOpenPartialHomeomorph_source)
  have hsec_cont : Continuous (fun μ : ℝ ↦ (Real.sqrt μ, (0 : ι → ℝ), (0 : κ → ℝ))) :=
    Real.continuous_sqrt.prodMk (continuous_const.prodMk continuous_const)
  have hsymm_cont : ContinuousAt (fun μ : ℝ ↦ (ph.symm (Real.sqrt μ, 0, 0)).2.1) μ₀ := by
    have h2 : ContinuousAt ph.symm (t₀, (0 : ι → ℝ), (0 : κ → ℝ)) :=
      ph.symm.continuousAt hmem_target
    exact (continuous_fst.comp continuous_snd).continuousAt.comp
      (h2.comp (f := fun μ : ℝ ↦ (Real.sqrt μ, (0 : ι → ℝ), (0 : κ → ℝ))) hsec_cont.continuousAt)
  have hevt_target : ∀ᶠ μ in 𝓝 μ₀, (Real.sqrt μ, (0 : ι → ℝ), (0 : κ → ℝ)) ∈ ph.target :=
    hsec_cont.continuousAt.eventually (ph.open_target.mem_nhds hmem_target)
  have hevt_pos : ∀ᶠ μ in 𝓝 μ₀, 0 < μ := Ioi_mem_nhds hμ₀_pos
  have hevt_eq : centeredPoint hreg =ᶠ[𝓝 μ₀] fun μ : ℝ ↦ (ph.symm (Real.sqrt μ, 0, 0)).2.1 := by
    filter_upwards [hevt_target, hevt_pos] with μ hmem hμ
    have hright : F (ph.symm (Real.sqrt μ, 0, 0)) = (Real.sqrt μ, 0, 0) := ph.right_inv hmem
    have ht_eq : (ph.symm (Real.sqrt μ, 0, 0)).1 = Real.sqrt μ := congr_arg Prod.fst hright
    have h1 : Real.sqrt μ • (Aᵀ *ᵥ vecExp (ph.symm (Real.sqrt μ, 0, 0)).2.1) =
        W *ᵥ (ph.symm (Real.sqrt μ, 0, 0)).2.2 + c := by
      have h := congr_arg (fun q ↦ q.2.1) hright
      dsimp [F] at h
      rw [ht_eq] at h
      exact sub_eq_zero.mp h
    have h2 : Real.sqrt μ • vecExp (-(ph.symm (Real.sqrt μ, 0, 0)).2.1) =
        A *ᵥ (ph.symm (Real.sqrt μ, 0, 0)).2.2 + b := by
      have h := congr_arg (fun q ↦ q.2.2) hright
      dsimp [F] at h
      rw [ht_eq] at h
      exact sub_eq_zero.mp h
    exact (eq_centeredPoint_of_isLogCentralPathPoint hreg hμ ⟨h1, h2⟩).symm
  exact (hsymm_cont.congr hevt_eq.symm).continuousWithinAt

end CentralPathContinuity

end Papers.arxiv_2212_02294
