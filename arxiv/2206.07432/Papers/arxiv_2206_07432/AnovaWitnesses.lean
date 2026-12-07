module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Wnuk, "A Short Note on Compact
   Embeddings of Reproducing Kernel Hilbert Spaces in $L^2$ and Infinite-variate Function
   Approximation", arXiv:2206.07432, https://arxiv.org/abs/2206.07432. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07432.AnovaWitnessHelpers
public import Papers.arxiv_2206_07432.InfiniteVariateEmbedding
public import Papers.arxiv_2206_07432.WeightedSequence
public import Papers.arxiv_2206_07432.ZeroAtomCounter

import Mathlib.Analysis.SpecificLimits.Normed
import Papers.arxiv_2206_07432.CompactEmbedding
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Infinite-Variate ANOVA RKHS Witness and Counterexamples for Section 2

Concrete reproducing kernel Hilbert space constructions on genuine countable product spaces
establishing non-vacuity of the repaired infinite-variate compactness theorem (Theorem 2.1) and
refuting two omitted-hypothesis formulations in Section 2 of
`arXiv:2206.07432v1`:

1. **Infinite-dimensional ANOVA RKHS non-vacuity witness (`theorem2_1_nonvacuity`)**:
   - On $\Omega = \mathbb{N}_+ \times \mathrm{Bool}$ equipped with the probability measure
     $\mu(\{(i, b)\}) = 2^{-(i+1)}$, the antipodal feature map
     $\phi(i, b) = (-1)^{1 - \mathbf{1}_b} e_i \in \ell^2(\mathbb{N}_+)$ induces a positive
     semidefinite kernel `anovaWitnessKernel` whose Kolmogorov RKHS `AnovaWitnessSpace` is
     separable, infinite-dimensional, satisfies
     `IsAnovaKernel AnovaWitnessSpace anovaWitnessMeasure`,
     and embeds compactly and injectively into $L^2(\Omega, \mu)$ with positive operator norm.
   - Combined with singleton weights $\gamma_{\{n\}} = 2^{-n}$, the summability domain
     `infiniteDomain` is all of $\Omega^{\mathbb{N}}$, $H_\gamma$ is infinite-dimensional, and
     Theorem 2.1 (`isCompactOperator_infiniteVariateToDomainL2CLM_iff_limsup_bijOn_eq_zero`)
     holds non-vacuously.
2. **Counterexample to Theorem 2.1 without full $\mu^{\mathbb{N}}$-measure of $\mathcal{X}$
   (`refutation_infDimThm_without_fullMeasure`)**:
   - On $\Omega = \mathbb{N}$ with $\mu(\{0\}) = \frac{1}{2}$ and
     $\mu(\{2m+1\}) = \mu(\{2m+2\}) = 2^{-(m+3)}$, the zero-at-$0$ antipodal RKHS `ZeroAtomSpace`
     satisfies all standing hypotheses (separable infinite-dimensional $H$ and $L^2(\Omega, \mu)$,
     zero constants only, `IsAnovaKernel`, compact injective $S$ with $\lVert S \rVert > 0$).
   - With weights $\gamma_{\{0, j\}} = 1$ and $\gamma_{\{j\}} = 2^{-j}$ ($j \ge 1$, `0` otherwise),
     the domain $\mathcal{X}$ has measure $\mu^{\mathbb{N}}(\mathcal{X}) = \frac{1}{2} \in (0, 1)$,
     both $H_\gamma$ and $L^2(\mathcal{X}, \mu^{\mathbb{N}})$ are separable and
     infinite-dimensional, and $S_\gamma : H_\gamma \to L^2(\mathcal{X}, \mu^{\mathbb{N}})$ is
     continuous, compact, and nonzero with infinite-dimensional range (since $x_0 = 0$ a.e. on
     $\mathcal{X}$), even though $\limsup_{k \to \infty} \gamma_{u_k} \lVert S \rVert^{2|u_k|}
     = \lVert S \rVert^4 > 0$.
3. **Counterexample to $L^2$-orthogonality of $H_u$ and $H_v$ without the ANOVA condition
   (`refutation_l2_orthogonality_without_anova`)**:
   - On $\Omega = \mathbb{N}_+$ with $\mu(\{i\}) = 2^{-i}$ and unweighted $\ell^2(\mathbb{N}_+)$
     ($\nu_i = 1$), all standing hypotheses hold and $\mathcal{X} = \Omega^{\mathbb{N}}$ for
     $\gamma_{\{0\}} = \gamma_{\{1\}} = 1$, yet $H_{\{0\}}$ and $H_{\{1\}}$ are not orthogonal in
     $L^2(\Omega^{\mathbb{N}}, \mu^{\mathbb{N}})$ (inner product `1 / 4 ≠ 0`).

## Main declarations

* `anovaWitnessMeasure`, `anovaWitnessKernel`, `posSemidef_anovaWitnessKernel`,
  `AnovaWitnessSpace`, `anovaWitnessEquivLp`, `anovaWitness_memLp`, `isAnovaKernel_anovaWitness`,
  `isCompactOperator_rkhsToL2CLM_anovaWitness`, `injective_rkhsToL2CLM_anovaWitness`,
  `anovaWitnessGamma`, `theorem2_1_nonvacuity`
* `refutation_infDimThm_without_fullMeasure`
* `geomProbWeight`, `constOneWeight`, `geomProb_memLp`, `twoSingletonGamma`,
  `refutation_l2_orthogonality_without_anova`

## Source correspondence

* `CompactEmbedding3.tex` (`arXiv:2206.07432v1`):
  - Section 2 and Theorem 2.1 (lines 553–636):
    `theorem2_1_nonvacuity`, `refutation_infDimThm_without_fullMeasure`,
    `refutation_l2_orthogonality_without_anova`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_07432

open Bornology ContinuousLinearMap Filter MeasureTheory RKHS Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology lp Papers.arxiv_2206_07432

/-! ### 1. Infinite-Dimensional ANOVA RKHS Non-Vacuity Witness (`theorem2_1_nonvacuity`) -/

section AnovaWitness

/-- Point weights `w(i, b) = 2^{-(i + 1)}` on `ℕ+ × Bool`. -/
def anovaWitnessWeight (p : ℕ+ × Bool) : ℝ :=
  (1 / 2 : ℝ) ^ ((p.1 : ℕ) + 1)

/-- Strict positivity of `anovaWitnessWeight`. -/
theorem anovaWitnessWeight_pos (p : ℕ+ × Bool) : 0 < anovaWitnessWeight p := by
  unfold anovaWitnessWeight
  positivity

private lemma tsum_anovaWitnessWeight :
    ∑' p : ℕ+ × Bool, ENNReal.ofReal (anovaWitnessWeight p) = 1 := by
  rw [tsum_prod (f := fun (i : ℕ+) (b : Bool) ↦ ENNReal.ofReal (anovaWitnessWeight (i, b)))]
  have hinner : ∀ i : ℕ+,
      (∑' b : Bool, ENNReal.ofReal (anovaWitnessWeight (i, b))) =
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (i : ℕ)) := fun i ↦ by
    rw [tsum_bool]
    dsimp only [anovaWitnessWeight]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  simp_rw [hinner]
  rw [← Equiv.pnatEquivNat.symm.tsum_eq]
  have hterm :
      (fun n : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ ((Equiv.pnatEquivNat.symm n : ℕ)))) =
        fun n : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := by
    ext n
    rfl
  rw [hterm]
  have hsum_nat : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) :=
    (summable_geometric_two.mul_left (1 / 2 : ℝ)).congr fun n ↦ by ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum_nat]
  have hval : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = 1 := by
    have hmul : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) =
        fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := funext fun n ↦ by ring
    rw [hmul, tsum_mul_left, tsum_geometric_two]
    norm_num
  rw [hval, ENNReal.ofReal_one]

/-- Probability measure on `ℕ+ × Bool` assigning mass `2^{-(i + 1)}` to each point `(i, b)`. -/
def anovaWitnessMeasure : Measure (ℕ+ × Bool) :=
  Measure.count.withDensity (fun p : ℕ+ × Bool ↦ ENNReal.ofReal (anovaWitnessWeight p))

/-- Explicit unfolding equation for `anovaWitnessMeasure`. -/
theorem anovaWitnessMeasure_def :
    anovaWitnessMeasure =
      Measure.count.withDensity (fun p : ℕ+ × Bool ↦ ENNReal.ofReal (anovaWitnessWeight p)) := by
  rfl

/-- Singleton measure under `anovaWitnessMeasure`. -/
@[simp, grind =]
theorem anovaWitnessMeasure_singleton (p : ℕ+ × Bool) :
    anovaWitnessMeasure {p} = ENNReal.ofReal ((1 / 2 : ℝ) ^ ((p.1 : ℕ) + 1)) := by
  rw [anovaWitnessMeasure_def, withDensity_apply _ (MeasurableSet.singleton p),
    Measure.restrict_singleton, Measure.count_singleton, one_smul,
    lintegral_dirac' _ Measurable.of_discrete]
  rfl

/-- `anovaWitnessMeasure` is a probability measure on `ℕ+ × Bool`. -/
instance instIsProbabilityMeasureAnovaWitness : IsProbabilityMeasure anovaWitnessMeasure where
  measure_univ := by
    rw [anovaWitnessMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_count]
    exact tsum_anovaWitnessWeight

private def anovaWitnessFeature (p : ℕ+ × Bool) : lp (fun _ : ℕ+ ↦ ℝ) 2 :=
  lp.single 2 p.1 (if p.2 then 1 else -1)

/-- Antipodal ANOVA reproducing kernel on `ℕ+ × Bool` given by
`k((i, b₁), (j, b₂)) = δ_{i, j} (-1)^{b₁ ≠ b₂}`. -/
def anovaWitnessKernel (p q : ℕ+ × Bool) : ℝ :=
  ⟪anovaWitnessFeature p, anovaWitnessFeature q⟫_ℝ

/-- Explicit piecewise formula for `anovaWitnessKernel`. -/
theorem anovaWitnessKernel_apply (p q : ℕ+ × Bool) :
    anovaWitnessKernel p q = if p.1 = q.1 then (if p.2 = q.2 then 1 else -1) else 0 := by
  rw [anovaWitnessKernel, anovaWitnessFeature, anovaWitnessFeature, lp.inner_single_left]
  by_cases h1 : p.1 = q.1
  · rw [h1, lp.single_apply_self, RCLike.inner_apply, conj_trivial]
    cases hp : p.2 <;> cases hq : q.2 <;> simp
  · rw [lp.single_apply_ne 2 q.1 _ h1, inner_zero_right]
    simp [h1]

/-- Diagonal evaluation `anovaWitnessKernel p p = 1`. -/
@[simp, grind =]
theorem anovaWitnessKernel_self (p : ℕ+ × Bool) : anovaWitnessKernel p p = 1 := by
  simp [anovaWitnessKernel_apply]

/-- Positive semidefiniteness of `anovaWitnessKernel`. -/
theorem posSemidef_anovaWitnessKernel : Matrix.PosSemidef anovaWitnessKernel := by
  rw [TauCeti.posSemidef_iff_finite_sum.{_, _, 0}]
  refine ⟨fun p q ↦ by rw [star_trivial, anovaWitnessKernel, real_inner_comm, anovaWitnessKernel],
    fun {ι} _ v c ↦ ?_⟩
  have hsum : (∑ i : ι, ∑ j : ι, star (c i) * anovaWitnessKernel (v i) (v j) * c j) =
      ‖∑ i : ι, c i • anovaWitnessFeature (v i)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, anovaWitnessKernel, star_trivial]
    ring
  rw [hsum]
  exact sq_nonneg _

/-- Concrete infinite-dimensional ANOVA reproducing kernel Hilbert space on `ℕ+ × Bool`. -/
abbrev AnovaWitnessSpace := posSemidef_anovaWitnessKernel.KolmogorovSpace

/-- Scalar reproducing kernel of `AnovaWitnessSpace`. -/
theorem scalarKernel_anovaWitnessSpace (p q : ℕ+ × Bool) :
    scalarKernel AnovaWitnessSpace p q = anovaWitnessKernel p q :=
  scalarKernel_kolmogorovSpace posSemidef_anovaWitnessKernel p q

private lemma inner_kerFun_anovaWitnessSpace (p q : ℕ+ × Bool) :
    ⟪RKHS.kerFun AnovaWitnessSpace p 1, RKHS.kerFun AnovaWitnessSpace q 1⟫_ℝ =
      anovaWitnessKernel p q := by
  rw [inner_kerFun_one, kerFun_one_apply, scalarKernel_anovaWitnessSpace,
    anovaWitnessKernel, real_inner_comm, anovaWitnessKernel]

private lemma dense_span_kerFun_anovaWitnessSpace :
    Submodule.topologicalClosure
      (Submodule.span ℝ (range fun p : ℕ+ × Bool ↦ RKHS.kerFun AnovaWitnessSpace p 1)) = ⊤ := by
  have hspan :
      Submodule.span ℝ {y | ∃ (p : ℕ+ × Bool) (z : ℝ), RKHS.kerFun AnovaWitnessSpace p z = y} =
        Submodule.span ℝ (range fun p : ℕ+ × Bool ↦ RKHS.kerFun AnovaWitnessSpace p 1) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨p, z, rfl⟩
      have hz : RKHS.kerFun AnovaWitnessSpace p z = z • RKHS.kerFun AnovaWitnessSpace p 1 := by
        simpa using (RKHS.kerFun AnovaWitnessSpace p).map_smul z (1 : ℝ)
      rw [hz]
      exact Submodule.smul_mem _ z (Submodule.subset_span (mem_range_self p))
    · rintro _ ⟨p, rfl⟩
      exact Submodule.subset_span ⟨p, 1, rfl⟩
  have hdense := RKHS.kerFun_dense (H := AnovaWitnessSpace)
  rwa [hspan] at hdense

private lemma dense_span_anovaWitnessFeature :
    Submodule.topologicalClosure (Submodule.span ℝ (range anovaWitnessFeature)) = ⊤ := by
  rw [eq_top_iff]
  intro u _
  have hsingle_mem : ∀ (i : ℕ+) (c : ℝ),
      lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 i c ∈ Submodule.span ℝ (range anovaWitnessFeature) := by
    intro i c
    have heq : lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 i c = c • anovaWitnessFeature (i, true) := by
      simp [anovaWitnessFeature, ← lp.single_smul]
    rw [heq]
    exact Submodule.smul_mem _ c (Submodule.subset_span (mem_range_self (i, true)))
  exact mem_closure_of_tendsto (lp.hasSum_single (by norm_num) u)
    (Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun i _ ↦ hsingle_mem i (u i))

/-- Canonical linear isometric equivalence `AnovaWitnessSpace ≃ₗᵢ[ℝ] lp (fun _ : ℕ+ ↦ ℝ) 2`. -/
def anovaWitnessEquivLp : AnovaWitnessSpace ≃ₗᵢ[ℝ] lp (fun _ : ℕ+ ↦ ℝ) 2 :=
  ((posSemidef_anovaWitnessKernel).kolmogorovEquiv
      (fun p : ℕ+ × Bool ↦ RKHS.kerFun AnovaWitnessSpace p 1)
      (inner_kerFun_anovaWitnessSpace) (dense_span_kerFun_anovaWitnessSpace)).symm.trans
    ((posSemidef_anovaWitnessKernel).kolmogorovEquiv anovaWitnessFeature
      (fun _ _ ↦ rfl) dense_span_anovaWitnessFeature)

/-- `AnovaWitnessSpace` is separable. -/
theorem separableSpace_anovaWitnessSpace : SeparableSpace AnovaWitnessSpace := by
  have : SeparableSpace (lp (fun _ : ℕ+ ↦ ℝ) 2) := lp.separableSpace (by norm_num)
  let e := anovaWitnessEquivLp.symm.toHomeomorph
  exact e.isQuotientMap.separableSpace

/-- `AnovaWitnessSpace` is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_anovaWitnessSpace : ¬ FiniteDimensional ℝ AnovaWitnessSpace := by
  intro hfin
  have : FiniteDimensional ℝ (lp (fun _ : ℕ+ ↦ ℝ) 2) :=
    LinearEquiv.finiteDimensional anovaWitnessEquivLp.toLinearEquiv
  have : Finite ℕ+ := (lp.linearIndependent_single_one (ι := ℕ+) (𝕜 := ℝ) (p := 2)).finite
  exact not_finite ℕ+

/-- `Lp ℝ 2 anovaWitnessMeasure` is separable. -/
theorem separableSpace_l2_anovaWitnessMeasure : SeparableSpace (Lp ℝ 2 anovaWitnessMeasure) := by
  have : SeparableSpace (lp (fun _ : ℕ+ × Bool ↦ ℝ) 2) := lp.separableSpace (by norm_num)
  let e := (lpToDiscreteWeightedL2Equiv anovaWitnessWeight anovaWitnessWeight_pos).toHomeomorph
  exact e.isQuotientMap.separableSpace

/-- `Lp ℝ 2 anovaWitnessMeasure` is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_l2_anovaWitnessMeasure :
    ¬ FiniteDimensional ℝ (Lp ℝ 2 anovaWitnessMeasure) := by
  intro hfin
  let e : Lp ℝ 2 anovaWitnessMeasure ≃ₗ[ℝ] lp (fun _ : ℕ+ × Bool ↦ ℝ) 2 :=
    (lpToDiscreteWeightedL2Equiv anovaWitnessWeight anovaWitnessWeight_pos).symm.toLinearEquiv
  have : FiniteDimensional ℝ (lp (fun _ : ℕ+ × Bool ↦ ℝ) 2) :=
    LinearEquiv.finiteDimensional e
  have : Finite (ℕ+ × Bool) :=
    (lp.linearIndependent_single_one (ι := ℕ+ × Bool) (𝕜 := ℝ) (p := 2)).finite
  exact not_finite (ℕ+ × Bool)

/-- Every function in `AnovaWitnessSpace` belongs to `MemLp · 2 anovaWitnessMeasure`. -/
theorem anovaWitness_memLp (f : AnovaWitnessSpace) : MemLp (⇑f) 2 anovaWitnessMeasure := by
  refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, ← inner_kerFun_one f p]
  calc
    |⟪f, RKHS.kerFun AnovaWitnessSpace p 1⟫_ℝ|
      ≤ ‖f‖ * ‖RKHS.kerFun AnovaWitnessSpace p 1‖ := abs_real_inner_le_norm _ _
    _ = ‖f‖ * 1 := by
        have h1 : ‖RKHS.kerFun AnovaWitnessSpace p 1‖ = 1 := by
          refine sq_eq_sq₀ (norm_nonneg _) zero_le_one |>.mp ?_
          rw [norm_kerFun_one_sq, scalarKernel_anovaWitnessSpace, anovaWitnessKernel_self, one_pow]
        rw [h1]
    _ = ‖f‖ := mul_one _

/-- Injectivity of the canonical $L^2$ embedding `rkhsToL2CLM anovaWitness_memLp`. -/
theorem injective_rkhsToL2CLM_anovaWitness :
    Function.Injective (rkhsToL2CLM anovaWitness_memLp) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  refine RKHS.ext fun p ↦ ?_
  rw [RKHS.coe_zero, Pi.zero_apply]
  by_contra hp
  have hae := coeFn_rkhsToL2CLM anovaWitness_memLp f
  rw [hf] at hae
  have hzero :
      (fun q : ℕ+ × Bool ↦ (0 : Lp ℝ 2 anovaWitnessMeasure) q) =ᵐ[anovaWitnessMeasure] 0 :=
    Lp.coeFn_zero ℝ 2 anovaWitnessMeasure
  have hae0 : (⇑f : (ℕ+ × Bool) → ℝ) =ᵐ[anovaWitnessMeasure] 0 := hae.symm.trans hzero
  have hnull : anovaWitnessMeasure {q | f q ≠ 0} = 0 := ae_iff.mp hae0
  have hle : anovaWitnessMeasure {p} ≤ anovaWitnessMeasure {q | f q ≠ 0} :=
    measure_mono (singleton_subset_iff.mpr hp)
  rw [hnull, anovaWitnessMeasure_singleton, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
  exact (anovaWitnessWeight_pos p).not_ge hle

/-- Strict positivity of the operator norm `‖rkhsToL2CLM anovaWitness_memLp‖`. -/
theorem pos_opNorm_rkhsToL2CLM_anovaWitness : 0 < ‖rkhsToL2CLM anovaWitness_memLp‖ := by
  let f₀ : AnovaWitnessSpace := RKHS.kerFun AnovaWitnessSpace (1, true) 1
  have hf₀ : f₀ ≠ 0 := by
    intro h0
    have hval : f₀ (1, true) = 1 := by
      dsimp only [f₀]
      rw [kerFun_one_apply, scalarKernel_anovaWitnessSpace, anovaWitnessKernel_self]
    rw [h0, RKHS.coe_zero, Pi.zero_apply] at hval
    norm_num at hval
  have hSf₀ : rkhsToL2CLM anovaWitness_memLp f₀ ≠ 0 := fun h0 ↦
    hf₀ (injective_rkhsToL2CLM_anovaWitness (h0.trans (map_zero _).symm))
  have hpos : 0 < ‖rkhsToL2CLM anovaWitness_memLp f₀‖ := norm_pos_iff.mpr hSf₀
  have hle := (rkhsToL2CLM anovaWitness_memLp).le_opNorm f₀
  by_contra hno
  have h0 : ‖rkhsToL2CLM anovaWitness_memLp‖ = 0 := le_antisymm (not_lt.mp hno) (norm_nonneg _)
  rw [h0, zero_mul] at hle
  linarith

/-- `AnovaWitnessSpace` satisfies the ANOVA zero-mean condition with respect to
`anovaWitnessMeasure`. -/
theorem isAnovaKernel_anovaWitness : IsAnovaKernel AnovaWitnessSpace anovaWitnessMeasure := by
  rw [isAnovaKernel_iff_forall_scalarKernel_integral_eq_zero anovaWitness_memLp]
  intro p
  let S : Set (ℕ+ × Bool) := {(p.1, false), (p.1, true)}
  have hind : (fun q : ℕ+ × Bool ↦ scalarKernel AnovaWitnessSpace p q) =
      S.indicator (fun q ↦ scalarKernel AnovaWitnessSpace p q) := by
    ext q
    by_cases h1 : p.1 = q.1
    · have hqS : q ∈ S := by
        cases hq2 : q.2
        · left; exact Prod.ext h1.symm hq2
        · right; exact Prod.ext h1.symm hq2
      rw [Set.indicator_of_mem hqS]
    · have hqS : q ∉ S := by
        rintro (rfl | rfl) <;> exact h1 rfl
      rw [Set.indicator_of_notMem hqS, scalarKernel_anovaWitnessSpace, anovaWitnessKernel_apply]
      simp [h1]
  rw [hind, integral_indicator (MeasurableSet.of_discrete)]
  have hsplit : S = {(p.1, false)} ∪ {(p.1, true)} := by
    ext q; simp [S, or_comm]
  rw [hsplit, setIntegral_union (disjoint_singleton.mpr (by simp)) (MeasurableSet.singleton _)
    (Integrable.integrableOn ((anovaWitness_memLp (RKHS.kerFun AnovaWitnessSpace p 1)).integrable
      one_le_two |>.congr (Eventually.of_forall fun q ↦ by
        rw [kerFun_one_apply, scalarKernel_symm])))
    (Integrable.integrableOn ((anovaWitness_memLp (RKHS.kerFun AnovaWitnessSpace p 1)).integrable
      one_le_two |>.congr (Eventually.of_forall fun q ↦ by
        rw [kerFun_one_apply, scalarKernel_symm]))),
    integral_singleton, integral_singleton]
  simp only [measureReal_def, anovaWitnessMeasure_singleton,
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ ((p.1 : ℕ) + 1)),
    scalarKernel_anovaWitnessSpace, anovaWitnessKernel_apply, smul_eq_mul]
  cases hp : p.2 <;> simp

/-- `rkhsToL2CLM anovaWitness_memLp` is a compact operator. -/
theorem isCompactOperator_rkhsToL2CLM_anovaWitness :
    IsCompactOperator ⇑(rkhsToL2CLM anovaWitness_memLp) := by
  have : SeparableSpace AnovaWitnessSpace := separableSpace_anovaWitnessSpace
  refine isCompactOperator_rkhsToL2CLM_of_integrable_scalarKernel_diag anovaWitness_memLp ?_
  have heq : (fun p : ℕ+ × Bool ↦ scalarKernel AnovaWitnessSpace p p) = fun _ ↦ (1 : ℝ) :=
    funext fun p ↦ by rw [scalarKernel_anovaWitnessSpace, anovaWitnessKernel_self]
  rw [heq]
  exact integrable_const (1 : ℝ)

/-- Singleton coordinate weights `γ_{\{n\}} = 2^{-n}` and `γ_u = 0` for `|u| ≠ 1`. -/
def anovaWitnessGamma (u : Finset ℕ) : ℝ :=
  if h : u.card = 1 then (1 / 2 : ℝ) ^ (u.min' (Finset.card_pos.mp (by omega))) else 0

/-- Evaluation of `anovaWitnessGamma` on singleton sets `{n}`. -/
@[simp, grind =]
theorem anovaWitnessGamma_singleton (n : ℕ) : anovaWitnessGamma {n} = (1 / 2 : ℝ) ^ n := by
  simp [anovaWitnessGamma]

private lemma bijOn_singleton_anovaWitnessGamma :
    BijOn (fun n : ℕ ↦ ({n} : Finset ℕ)) univ (activeSubsets anovaWitnessGamma) := by
  refine ⟨fun n _ ↦ ?_, fun m _ n _ h ↦ Finset.singleton_injective h, fun u hu ↦ ?_⟩
  · rw [mem_activeSubsets_iff, anovaWitnessGamma_singleton]
    positivity
  · rw [mem_activeSubsets_iff, anovaWitnessGamma] at hu
    split_ifs at hu with hcard
    · obtain ⟨n, rfl⟩ := Finset.card_eq_one.mp hcard
      exact ⟨n, mem_univ n, rfl⟩
    · linarith

private lemma infiniteDomain_anovaWitness_eq_univ :
    infiniteDomain (scalarKernel AnovaWitnessSpace) anovaWitnessGamma = univ := by
  ext x
  simp only [mem_infiniteDomain_iff, mem_univ, iff_true]
  let e : ℕ ≃ activeSubsets anovaWitnessGamma :=
    singletonEquivActive anovaWitnessGamma bijOn_singleton_anovaWitnessGamma
  rw [← e.summable_iff]
  refine summable_geometric_two.congr fun n ↦ ?_
  dsimp only [Function.comp_apply, e]
  rw [singletonEquivActive_apply, anovaWitnessGamma_singleton, subsetKernel_def,
    Finset.prod_singleton, scalarKernel_anovaWitnessSpace, anovaWitnessKernel_self, mul_one]

private lemma bddAbove_anovaWitnessGamma :
    BddAbove (range fun u : activeSubsets anovaWitnessGamma ↦
      anovaWitnessGamma u.1 * ‖rkhsToL2CLM anovaWitness_memLp‖ ^ (2 * u.1.card)) := by
  refine ⟨‖rkhsToL2CLM anovaWitness_memLp‖ ^ 2, ?_⟩
  rintro _ ⟨u, rfl⟩
  obtain ⟨n, -, hn⟩ := bijOn_singleton_anovaWitnessGamma.surjOn u.2
  dsimp only
  rw [← hn, anovaWitnessGamma_singleton, Finset.card_singleton, mul_one]
  have hle : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc
    (1 / 2 : ℝ) ^ n * ‖rkhsToL2CLM anovaWitness_memLp‖ ^ 2
      ≤ 1 * ‖rkhsToL2CLM anovaWitness_memLp‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    _ = ‖rkhsToL2CLM anovaWitness_memLp‖ ^ 2 := one_mul _

private lemma not_finiteDimensional_infiniteVariate_anovaWitness :
    ¬ FiniteDimensional ℝ
      (InfiniteVariateSpace (posSemidef_scalarKernel (H := AnovaWitnessSpace))
        anovaWitnessGamma) := by
  intro hfin
  have hX_ae : ∀ᵐ z ∂(infiniteProductMeasure anovaWitnessMeasure),
      z ∈ infiniteDomain (scalarKernel AnovaWitnessSpace) anovaWitnessGamma :=
    Eventually.of_forall fun z ↦ by rw [infiniteDomain_anovaWitness_eq_univ]; trivial
  let e :
      InfiniteVariateSpace (posSemidef_scalarKernel (H := AnovaWitnessSpace))
        anovaWitnessGamma ≃ₗ[ℝ] HDirectSum anovaWitnessGamma AnovaWitnessSpace :=
    LinearIsometryEquiv.toLinearEquiv
      (infiniteVariateEquivLpDirectSum anovaWitness_memLp isAnovaKernel_anovaWitness
        injective_rkhsToL2CLM_anovaWitness anovaWitnessGamma bddAbove_anovaWitnessGamma hX_ae)
  have hfin_sum : FiniteDimensional ℝ (HDirectSum anovaWitnessGamma AnovaWitnessSpace) :=
    LinearEquiv.finiteDimensional e
  let u : ℕ → activeSubsets anovaWitnessGamma := fun n ↦
    ⟨{n}, bijOn_singleton_anovaWitnessGamma.mapsTo (mem_univ n)⟩
  have hu_inj : Function.Injective u := fun m n h ↦
    Finset.singleton_injective (congrArg Subtype.val h)
  let x₀ : ℕ → ℕ+ × Bool := fun _ ↦ (1, true)
  let v : ℕ → HDirectSum anovaWitnessGamma AnovaWitnessSpace := fun n ↦
    lp.single 2 (u n)
      (RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := AnovaWitnessSpace)) (u n).1) x₀ 1)
  have hv_ortho : Orthonormal ℝ v := by
    refine ⟨fun n ↦ ?_, fun {m n} hmn ↦ ?_⟩
    · dsimp only [v]
      rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
      refine sq_eq_sq₀ (norm_nonneg _) zero_le_one |>.mp ?_
      rw [norm_kerFun_one_sq, scalarKernel_subsetSpace, subsetKernel_def]
      simp [u, anovaWitnessKernel_self]
    · dsimp only [v]
      rw [lp.inner_single_left, lp.single_apply, Pi.single_eq_of_ne (hu_inj.ne hmn),
        inner_zero_right]
  have hfin_nat : Finite ℕ := hv_ortho.linearIndependent.finite
  exact not_finite ℕ

private lemma separableSpace_infiniteVariate_anovaWitness :
    SeparableSpace
      (InfiniteVariateSpace (posSemidef_scalarKernel (H := AnovaWitnessSpace))
        anovaWitnessGamma) := by
  have hX_ae : ∀ᵐ z ∂(infiniteProductMeasure anovaWitnessMeasure),
      z ∈ infiniteDomain (scalarKernel AnovaWitnessSpace) anovaWitnessGamma :=
    Eventually.of_forall fun z ↦ by rw [infiniteDomain_anovaWitness_eq_univ]; trivial
  have hsep_fiber :
      ∀ u : activeSubsets anovaWitnessGamma,
        SeparableSpace (SubsetSpace (posSemidef_scalarKernel (H := AnovaWitnessSpace)) u.1) := by
    intro u
    obtain ⟨n, -, hn⟩ := bijOn_singleton_anovaWitnessGamma.surjOn u.2
    let S : Set (SubsetSpace (posSemidef_scalarKernel (H := AnovaWitnessSpace)) u.1) :=
      range fun p : ℕ+ × Bool ↦
        RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := AnovaWitnessSpace)) u.1)
          (fun _ ↦ p) 1
    have hS_count : S.Countable := countable_range _
    have hker_mem : ∀ x : ℕ → ℕ+ × Bool,
        RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := AnovaWitnessSpace)) u.1) x 1 ∈
          S := by
      intro x
      refine ⟨x n, RKHS.ext fun z ↦ ?_⟩
      simp only [kerFun_one_apply, scalarKernel_subsetSpace, subsetKernel_def, ← hn,
        Finset.prod_singleton]
    have hspan_top : (Submodule.span ℝ S).topologicalClosure = ⊤ := by
      have hsub : Submodule.span ℝ {y | ∃ (x : ℕ → ℕ+ × Bool) (c : ℝ),
          RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := AnovaWitnessSpace)) u.1) x c =
            y} ≤ Submodule.span ℝ S := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨x, c, rfl⟩
        have hc :
            RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := AnovaWitnessSpace)) u.1) x c =
              c • RKHS.kerFun
                (SubsetSpace (posSemidef_scalarKernel (H := AnovaWitnessSpace)) u.1) x 1 := by
          simpa using (RKHS.kerFun
            (SubsetSpace (posSemidef_scalarKernel (H := AnovaWitnessSpace)) u.1) x).map_smul
            c (1 : ℝ)
        rw [hc]
        exact Submodule.smul_mem _ c (Submodule.subset_span (hker_mem x))
      rw [eq_top_iff, ← RKHS.kerFun_dense
        (H := SubsetSpace (posSemidef_scalarKernel (H := AnovaWitnessSpace)) u.1)]
      exact Submodule.topologicalClosure_mono hsub
    have hsep_span :
        IsSeparable
          (Submodule.span ℝ S :
            Set (SubsetSpace (posSemidef_scalarKernel (H := AnovaWitnessSpace)) u.1)) :=
      hS_count.isSeparable.span
    have hdense_span :
        Dense
          (Submodule.span ℝ S :
            Set (SubsetSpace (posSemidef_scalarKernel (H := AnovaWitnessSpace)) u.1)) :=
      Submodule.dense_iff_topologicalClosure_eq_top.mpr hspan_top
    exact hdense_span.isSeparable_iff.mp hsep_span
  have hsep_sum : SeparableSpace (HDirectSum anovaWitnessGamma AnovaWitnessSpace) :=
    lp.separableSpace (by norm_num)
  let e :=
    (infiniteVariateEquivLpDirectSum anovaWitness_memLp isAnovaKernel_anovaWitness
      injective_rkhsToL2CLM_anovaWitness anovaWitnessGamma bddAbove_anovaWitnessGamma
      hX_ae).symm.toHomeomorph
  exact e.isQuotientMap.separableSpace

private lemma separableSpace_l2_domain_anovaWitness :
    SeparableSpace
      (Lp ℝ 2
        (infiniteDomainMeasure (scalarKernel AnovaWitnessSpace) anovaWitnessGamma
          anovaWitnessMeasure)) := by
  have :
      IsFiniteMeasure
        (infiniteDomainMeasure (scalarKernel AnovaWitnessSpace) anovaWitnessGamma
          anovaWitnessMeasure) :=
    isFiniteMeasure_infiniteDomainMeasure_discrete (scalarKernel AnovaWitnessSpace)
      posSemidef_scalarKernel anovaWitnessGamma
  exact separableSpace_lp_two_subtype_pi
    (infiniteDomain (scalarKernel AnovaWitnessSpace) anovaWitnessGamma) _

private lemma not_finiteDimensional_l2_domain_anovaWitness :
    ¬ FiniteDimensional ℝ
      (Lp ℝ 2
        (infiniteDomainMeasure (scalarKernel AnovaWitnessSpace) anovaWitnessGamma
          anovaWitnessMeasure)) := by
  let μX :=
    infiniteDomainMeasure (scalarKernel AnovaWitnessSpace) anovaWitnessGamma anovaWitnessMeasure
  let S : ℕ → Set (infiniteDomain (scalarKernel AnovaWitnessSpace) anovaWitnessGamma) :=
    fun n ↦ {x | x.1 0 = (Nat.succPNat n, true)}
  have hS_meas : ∀ n : ℕ, MeasurableSet (S n) := fun n ↦
    ((measurable_pi_apply 0).comp measurable_subtype_coe) (MeasurableSet.singleton _)
  have hS_disj : ∀ {m n : ℕ}, m ≠ n → Disjoint (S m) (S n) := by
    intro m n hmn
    rw [Set.disjoint_left]
    intro x hxm hxn
    dsimp only [S] at hxm hxn
    have heq := hxm.symm.trans hxn
    have h1 := congrArg (fun p : ℕ+ × Bool ↦ (p.1 : ℕ)) heq
    simp only [Nat.succPNat_coe] at h1
    omega
  have hS_pos : ∀ n : ℕ, 0 < μX (S n) := by
    intro n
    let p : ℕ+ × Bool := (Nat.succPNat n, true)
    have hX_meas :
        MeasurableSet (infiniteDomain (scalarKernel AnovaWitnessSpace) anovaWitnessGamma) :=
      measurableSet_infiniteDomain (posSemidef_scalarKernel (H := AnovaWitnessSpace))
        Measurable.of_discrete anovaWitnessGamma
    dsimp only [μX]
    rw [infiniteDomainMeasure_def, Measure.comap_apply Subtype.val Subtype.val_injective
      (fun t ht ↦ hX_meas.subtype_image ht) _ (hS_meas n)]
    have himg : Subtype.val '' S n =
        (({0} : Finset ℕ) : Set ℕ).pi (fun _ ↦ ({p} : Set (ℕ+ × Bool))) := by
      ext z
      refine ⟨?_, fun hz ↦ ?_⟩
      · rintro ⟨x, hx, rfl⟩ k hk
        rw [Finset.coe_singleton, mem_singleton_iff] at hk
        subst hk
        exact hx
      · have hzX : z ∈ infiniteDomain (scalarKernel AnovaWitnessSpace) anovaWitnessGamma := by
          rw [infiniteDomain_anovaWitness_eq_univ]; trivial
        refine ⟨⟨z, hzX⟩, ?_, rfl⟩
        exact hz 0 (by simp)
    rw [himg, infiniteProductMeasure_def,
      Measure.infinitePi_pi (fun _ : ℕ ↦ anovaWitnessMeasure)
        (fun _ _ ↦ MeasurableSet.singleton _),
      Finset.prod_singleton, anovaWitnessMeasure_singleton]
    rw [ENNReal.ofReal_pos]
    positivity
  have : IsFiniteMeasure μX :=
    isFiniteMeasure_infiniteDomainMeasure_discrete (scalarKernel AnovaWitnessSpace)
      posSemidef_scalarKernel anovaWitnessGamma
  exact not_finiteDimensional_lp_of_disjoint μX S hS_meas hS_disj hS_pos
    (fun n ↦ measure_ne_top μX (S n))

/-- **Unconditional non-degenerate joint-hypothesis witness for Theorem 2.1**:
all standing and local hypotheses of Theorem 2.1 are jointly satisfied on the infinite-dimensional
ANOVA reproducing kernel Hilbert space `AnovaWitnessSpace` over `ℕ+ × Bool` with singleton weights
`anovaWitnessGamma`, and both `IsCompactOperator S_γ` and `limsup_{j → ∞} γ_{u_j} ‖S‖^{2|u_j|} = 0`
hold. -/
theorem theorem2_1_nonvacuity :
    ∃ (hL2 : ∀ f : AnovaWitnessSpace, MemLp (⇑f) 2 anovaWitnessMeasure)
      (hbdd : BddAbove (range fun u : activeSubsets anovaWitnessGamma ↦
        anovaWitnessGamma u.1 * ‖rkhsToL2CLM hL2‖ ^ (2 * u.1.card)))
      (hX_ae : ∀ᵐ z ∂(infiniteProductMeasure anovaWitnessMeasure),
        z ∈ infiniteDomain (scalarKernel AnovaWitnessSpace) anovaWitnessGamma),
      Nonempty (ℕ+ × Bool) ∧
      IsProbabilityMeasure anovaWitnessMeasure ∧
      SeparableSpace AnovaWitnessSpace ∧
      ¬ FiniteDimensional ℝ AnovaWitnessSpace ∧
      SeparableSpace (Lp ℝ 2 anovaWitnessMeasure) ∧
      ¬ FiniteDimensional ℝ (Lp ℝ 2 anovaWitnessMeasure) ∧
      (∀ (f : AnovaWitnessSpace) (c : ℝ), (∀ p : ℕ+ × Bool, f p = c) → f = 0) ∧
      IsAnovaKernel AnovaWitnessSpace anovaWitnessMeasure ∧
      IsCompactOperator ⇑(rkhsToL2CLM hL2) ∧
      Function.Injective (rkhsToL2CLM hL2) ∧
      0 < ‖rkhsToL2CLM hL2‖ ∧
      BijOn (fun n : ℕ ↦ ({n} : Finset ℕ)) univ (activeSubsets anovaWitnessGamma) ∧
      SeparableSpace
        (InfiniteVariateSpace (posSemidef_scalarKernel (H := AnovaWitnessSpace))
          anovaWitnessGamma) ∧
      ¬ FiniteDimensional ℝ
        (InfiniteVariateSpace (posSemidef_scalarKernel (H := AnovaWitnessSpace))
          anovaWitnessGamma) ∧
      SeparableSpace
        (Lp ℝ 2
          (infiniteDomainMeasure (scalarKernel AnovaWitnessSpace) anovaWitnessGamma
            anovaWitnessMeasure)) ∧
      ¬ FiniteDimensional ℝ
        (Lp ℝ 2
          (infiniteDomainMeasure (scalarKernel AnovaWitnessSpace) anovaWitnessGamma
            anovaWitnessMeasure)) ∧
      (∀ f : InfiniteVariateSpace (posSemidef_scalarKernel (H := AnovaWitnessSpace))
          anovaWitnessGamma,
        MemLp (⇑f) 2
          (infiniteDomainMeasure (scalarKernel AnovaWitnessSpace) anovaWitnessGamma
            anovaWitnessMeasure)) ∧
      IsCompactOperator
        ⇑(infiniteVariateToDomainL2CLM hL2 isAnovaKernel_anovaWitness
          injective_rkhsToL2CLM_anovaWitness anovaWitnessGamma hbdd hX_ae) ∧
      Filter.limsup
        (fun j : ℕ ↦
          anovaWitnessGamma {j} * ‖rkhsToL2CLM hL2‖ ^ (2 * ({j} : Finset ℕ).card))
        atTop = 0 := by
  have hX_ae : ∀ᵐ z ∂(infiniteProductMeasure anovaWitnessMeasure),
      z ∈ infiniteDomain (scalarKernel AnovaWitnessSpace) anovaWitnessGamma :=
    Eventually.of_forall fun z ↦ by rw [infiniteDomain_anovaWitness_eq_univ]; trivial
  have hlimsup :
      Filter.limsup
        (fun j : ℕ ↦
          anovaWitnessGamma {j} * ‖rkhsToL2CLM anovaWitness_memLp‖ ^ (2 * ({j} : Finset ℕ).card))
        atTop = 0 := by
    have htend :
        Tendsto
          (fun j : ℕ ↦
            anovaWitnessGamma {j} *
              ‖rkhsToL2CLM anovaWitness_memLp‖ ^ (2 * ({j} : Finset ℕ).card))
          atTop (𝓝 0) := by
      have heq :
          (fun j : ℕ ↦
            anovaWitnessGamma {j} *
              ‖rkhsToL2CLM anovaWitness_memLp‖ ^ (2 * ({j} : Finset ℕ).card)) =
            fun j : ℕ ↦ (1 / 2 : ℝ) ^ j * ‖rkhsToL2CLM anovaWitness_memLp‖ ^ 2 :=
        funext fun j ↦ by simp [anovaWitnessGamma_singleton]
      rw [heq]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (‖rkhsToL2CLM anovaWitness_memLp‖ ^ 2)
    exact htend.limsup_eq
  refine ⟨anovaWitness_memLp, bddAbove_anovaWitnessGamma, hX_ae,
    inferInstance, instIsProbabilityMeasureAnovaWitness,
    separableSpace_anovaWitnessSpace, not_finiteDimensional_anovaWitnessSpace,
    separableSpace_l2_anovaWitnessMeasure, not_finiteDimensional_l2_anovaWitnessMeasure,
    fun f c hf ↦ eq_zero_of_const_of_isAnovaKernel isAnovaKernel_anovaWitness hf,
    isAnovaKernel_anovaWitness, isCompactOperator_rkhsToL2CLM_anovaWitness,
    injective_rkhsToL2CLM_anovaWitness, pos_opNorm_rkhsToL2CLM_anovaWitness,
    bijOn_singleton_anovaWitnessGamma, separableSpace_infiniteVariate_anovaWitness,
    not_finiteDimensional_infiniteVariate_anovaWitness,
    separableSpace_l2_domain_anovaWitness, not_finiteDimensional_l2_domain_anovaWitness,
    fun f ↦ (Lp.memLp _).ae_eq
      (coeFn_infiniteVariateToDomainL2CLM anovaWitness_memLp isAnovaKernel_anovaWitness
        injective_rkhsToL2CLM_anovaWitness anovaWitnessGamma bddAbove_anovaWitnessGamma
        hX_ae f),
    (isCompactOperator_infiniteVariateToDomainL2CLM_iff_limsup_bijOn_eq_zero
      anovaWitness_memLp isAnovaKernel_anovaWitness isCompactOperator_rkhsToL2CLM_anovaWitness
      injective_rkhsToL2CLM_anovaWitness anovaWitnessGamma bddAbove_anovaWitnessGamma
      hX_ae bijOn_singleton_anovaWitnessGamma).mpr hlimsup,
    hlimsup⟩

end AnovaWitness

/-! ### 2. Disproof of Theorem 2.1 Without Full $\mu^{\mathbb{N}}$-Measure of $\mathcal{X}$ -/

section RefutationFullMeasure

/-- Unit singleton weights `γ_{\{n\}} = 1` and `γ_u = 0` for `|u| ≠ 1`. -/
def unitSingletonGamma (u : Finset ℕ) : ℝ :=
  if u.card = 1 then 1 else 0

/-- Evaluation of `unitSingletonGamma` on singleton sets `{n}`. -/
@[simp, grind =]
theorem unitSingletonGamma_singleton (n : ℕ) : unitSingletonGamma {n} = 1 := by
  simp [unitSingletonGamma]

/-- **Public counterexample refuting Theorem 2.1 without full
$\mu^{\mathbb{N}}$-measure of $\mathcal{X}$ (`README.md#formalization-notes` §1)**: even under all
standing and local hypotheses (nonempty `Ω`, probability measure `μ`, separable
infinite-dimensional `H` and `L²(Ω, μ)`, zero constants only, `IsAnovaKernel H μ`, compact
injective `S` with `‖S‖ > 0`, separable infinite-dimensional `H_γ`, and separable
infinite-dimensional `L²(X, μ^ℕ)` with `μ^ℕ(X) = 1 / 2 ∈ (0, 1)`), the operator
`S_γ : H_γ →L[ℝ] L²(X, μ^ℕ)` is continuous, compact, and nonzero with infinite-dimensional range,
even though `limsup_{k → ∞} γ_{u_k} ‖S‖^{2|u_k|} ≠ 0`. -/
theorem refutation_infDimThm_without_fullMeasure :
    ∃ (hL2 : ∀ f : ZeroAtomSpace, MemLp (⇑f) 2 zeroAtomMeasure)
      (hL2_γ : ∀ f : InfiniteVariateSpace (posSemidef_scalarKernel (H := ZeroAtomSpace))
          zeroAtomCounterGamma,
        MemLp (⇑f) 2
          (infiniteDomainMeasure (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma
            zeroAtomMeasure)),
      Nonempty ℕ ∧
      IsProbabilityMeasure zeroAtomMeasure ∧
      SeparableSpace ZeroAtomSpace ∧
      ¬ FiniteDimensional ℝ ZeroAtomSpace ∧
      SeparableSpace (Lp ℝ 2 zeroAtomMeasure) ∧
      ¬ FiniteDimensional ℝ (Lp ℝ 2 zeroAtomMeasure) ∧
      (∀ (f : ZeroAtomSpace) (c : ℝ), (∀ n : ℕ, f n = c) → f = 0) ∧
      IsAnovaKernel ZeroAtomSpace zeroAtomMeasure ∧
      IsCompactOperator ⇑(rkhsToL2CLM hL2) ∧
      Function.Injective (rkhsToL2CLM hL2) ∧
      0 < ‖rkhsToL2CLM hL2‖ ∧
      BijOn zeroAtomCounterEnum univ (activeSubsets zeroAtomCounterGamma) ∧
      infiniteProductMeasure zeroAtomMeasure
        (infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma) =
        ENNReal.ofReal (1 / 2) ∧
      ¬ (∀ᵐ z ∂(infiniteProductMeasure zeroAtomMeasure),
        z ∈ infiniteDomain (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma) ∧
      SeparableSpace
        (InfiniteVariateSpace (posSemidef_scalarKernel (H := ZeroAtomSpace))
          zeroAtomCounterGamma) ∧
      ¬ FiniteDimensional ℝ
        (InfiniteVariateSpace (posSemidef_scalarKernel (H := ZeroAtomSpace))
          zeroAtomCounterGamma) ∧
      SeparableSpace
        (Lp ℝ 2
          (infiniteDomainMeasure (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma
            zeroAtomMeasure)) ∧
      ¬ FiniteDimensional ℝ
        (Lp ℝ 2
          (infiniteDomainMeasure (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma
            zeroAtomMeasure)) ∧
      rkhsToL2CLM hL2_γ ≠ 0 ∧
      ¬ FiniteDimensional ℝ (LinearMap.range (rkhsToL2CLM hL2_γ).toLinearMap) ∧
      IsCompactOperator ⇑(rkhsToL2CLM hL2_γ) ∧
      Filter.limsup
        (fun k : ℕ ↦
          zeroAtomCounterGamma (zeroAtomCounterEnum k) *
            ‖rkhsToL2CLM hL2‖ ^ (2 * (zeroAtomCounterEnum k).card))
        atTop ≠ 0 ∧
      ¬ (IsCompactOperator ⇑(rkhsToL2CLM hL2_γ) ↔
        Filter.limsup
          (fun k : ℕ ↦
            zeroAtomCounterGamma (zeroAtomCounterEnum k) *
              ‖rkhsToL2CLM hL2‖ ^ (2 * (zeroAtomCounterEnum k).card))
          atTop = 0) := by
  let H_γ :=
    InfiniteVariateSpace (posSemidef_scalarKernel (H := ZeroAtomSpace)) zeroAtomCounterGamma
  let μX :=
    infiniteDomainMeasure (scalarKernel ZeroAtomSpace) zeroAtomCounterGamma zeroAtomMeasure
  have : IsFiniteMeasure μX :=
    isFiniteMeasure_infiniteDomainMeasure_discrete (scalarKernel ZeroAtomSpace)
      posSemidef_scalarKernel zeroAtomCounterGamma
  have : SeparableSpace H_γ := separableSpace_infiniteVariate_zeroAtomCounter
  have hint_diag : Integrable (fun z : infiniteDomain (scalarKernel ZeroAtomSpace)
      zeroAtomCounterGamma ↦ scalarKernel H_γ z z) μX := by
    refine Integrable.of_bound measurable_zeroAtomCounter_diag.aestronglyMeasurable 1 ?_
    filter_upwards [ae_zero_coord0_zeroAtomCounter] with z hz0
    rw [Real.norm_of_nonneg (posSemidef_scalarKernel (H := H_γ)).diag_nonneg]
    exact scalarKernel_zeroAtomCounter_le_one_of_zero hz0
  have hcpt_γ : IsCompactOperator ⇑(rkhsToL2CLM zeroAtomCounter_memLp) :=
    isCompactOperator_rkhsToL2CLM_of_integrable_scalarKernel_diag zeroAtomCounter_memLp hint_diag
  have hSγ_ne : rkhsToL2CLM zeroAtomCounter_memLp ≠ 0 := by
    intro h0
    have hr := not_finiteDimensional_range_rkhsToL2CLM_zeroAtomCounter
    have hrange0 : LinearMap.range (rkhsToL2CLM zeroAtomCounter_memLp).toLinearMap = ⊥ := by
      ext y
      simp [h0]
    rw [hrange0] at hr
    exact hr inferInstance
  let a : ℕ → ℝ := fun k ↦
    zeroAtomCounterGamma (zeroAtomCounterEnum k) *
      ‖rkhsToL2CLM zeroAtom_memLp‖ ^ (2 * (zeroAtomCounterEnum k).card)
  have ha_bdd : BddAbove (range a) := by
    refine ⟨max (‖rkhsToL2CLM zeroAtom_memLp‖ ^ 4) (‖rkhsToL2CLM zeroAtom_memLp‖ ^ 2), ?_⟩
    rintro _ ⟨k, rfl⟩
    by_cases hk : k % 2 = 0
    · obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hk
      dsimp only [a]
      rw [zeroAtomCounterEnum_two_mul, zeroAtomCounterGamma_pair_zero_succ, one_mul,
        Finset.card_pair (by omega)]
      exact le_max_left _ _
    · have hdiv : k = 2 * (k / 2) + 1 := by omega
      dsimp only [a]
      rw [hdiv, zeroAtomCounterEnum_two_mul_add_one, zeroAtomCounterGamma_singleton_succ,
        Finset.card_singleton, mul_one]
      have hpow : (1 / 2 : ℝ) ^ (k / 2 + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      calc
        (1 / 2 : ℝ) ^ (k / 2 + 1) * ‖rkhsToL2CLM zeroAtom_memLp‖ ^ 2
          ≤ 1 * ‖rkhsToL2CLM zeroAtom_memLp‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
        _ = ‖rkhsToL2CLM zeroAtom_memLp‖ ^ 2 := one_mul _
        _ ≤ max (‖rkhsToL2CLM zeroAtom_memLp‖ ^ 4) (‖rkhsToL2CLM zeroAtom_memLp‖ ^ 2) :=
            le_max_right _ _
  have ha_isBdd : Filter.IsBoundedUnder (· ≤ ·) atTop a := by
    obtain ⟨C, hC⟩ := ha_bdd
    exact ⟨C, Filter.eventually_map.mpr (Eventually.of_forall fun k ↦ @hC (a k) ⟨k, rfl⟩)⟩
  have ha_freq : ∃ᶠ k in atTop, ‖rkhsToL2CLM zeroAtom_memLp‖ ^ 4 ≤ a k := by
    rw [Filter.frequently_atTop]
    intro N
    refine ⟨2 * N, by omega, ?_⟩
    dsimp only [a]
    rw [zeroAtomCounterEnum_two_mul, zeroAtomCounterGamma_pair_zero_succ, one_mul,
      Finset.card_pair (by omega)]
  have hlimsup_ge : ‖rkhsToL2CLM zeroAtom_memLp‖ ^ 4 ≤ Filter.limsup a atTop :=
    Filter.le_limsup_of_frequently_le ha_freq ha_isBdd
  have hlimsup_ne : Filter.limsup a atTop ≠ 0 := by
    have hpos4 : 0 < ‖rkhsToL2CLM zeroAtom_memLp‖ ^ 4 :=
      pow_pos pos_opNorm_rkhsToL2CLM_zeroAtom 4
    linarith
  refine ⟨zeroAtom_memLp, zeroAtomCounter_memLp, inferInstance, instIsProbabilityMeasureZeroAtom,
    separableSpace_zeroAtomSpace, not_finiteDimensional_zeroAtomSpace,
    separableSpace_l2_zeroAtomMeasure, not_finiteDimensional_l2_zeroAtomMeasure,
    fun f c hf ↦ eq_zero_of_const_of_isAnovaKernel isAnovaKernel_zeroAtom hf,
    isAnovaKernel_zeroAtom, isCompactOperator_rkhsToL2CLM_zeroAtom,
    injective_rkhsToL2CLM_zeroAtom, pos_opNorm_rkhsToL2CLM_zeroAtom,
    bijOn_zeroAtomCounterEnum, infiniteProductMeasure_zeroAtomCounter_domain,
    not_ae_mem_infiniteDomain_zeroAtomCounter, separableSpace_infiniteVariate_zeroAtomCounter,
    not_finiteDimensional_infiniteVariate_zeroAtomCounter,
    separableSpace_l2_domain_zeroAtomCounter, not_finiteDimensional_l2_domain_zeroAtomCounter,
    hSγ_ne, not_finiteDimensional_range_rkhsToL2CLM_zeroAtomCounter, hcpt_γ, hlimsup_ne,
    fun hiff ↦ hlimsup_ne (hiff.mp hcpt_γ)⟩

end RefutationFullMeasure

/-! ### 3. Disproof of $L^2$-Orthogonality of $H_u$ and $H_v$ Without the ANOVA Condition -/

section RefutationOrthogonality

/-- Geometric probability weight `μ_i = 2^{-i}` on `ℕ+`. -/
def geomProbWeight (i : ℕ+) : ℝ :=
  (1 / 2 : ℝ) ^ (i : ℕ)

/-- Strict positivity of `geomProbWeight`. -/
theorem geomProbWeight_pos (i : ℕ+) : 0 < geomProbWeight i := by
  unfold geomProbWeight
  positivity

/-- Constant weight `ν_i = 1` on `ℕ+`. -/
def constOneWeight (_ : ℕ+) : ℝ :=
  1

/-- Strict positivity of `constOneWeight`. -/
theorem constOneWeight_pos (i : ℕ+) : 0 < constOneWeight i := by
  dsimp [constOneWeight]
  exact zero_lt_one

private lemma summable_geomProbWeight : Summable geomProbWeight := by
  rw [← Equiv.pnatEquivNat.symm.summable_iff]
  refine (summable_geometric_two.mul_left (1 / 2 : ℝ)).congr fun n ↦ ?_
  change (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ (n + 1)
  ring

private lemma tsum_geomProbWeight : ∑' i : ℕ+, geomProbWeight i = 1 := by
  rw [← Equiv.pnatEquivNat.symm.tsum_eq]
  have hterm : (fun n : ℕ ↦ geomProbWeight (Equiv.pnatEquivNat.symm n)) =
      fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := funext fun n ↦ by
    change (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n
    ring
  rw [hterm, tsum_mul_left, tsum_geometric_two]
  norm_num

/-- `weightedCountMeasure geomProbWeight` is a probability measure on `ℕ+`. -/
instance instIsProbabilityMeasureGeomProb :
    IsProbabilityMeasure (weightedCountMeasure geomProbWeight) where
  measure_univ := by
    rw [weightedCountMeasure_univ (fun i ↦ (geomProbWeight_pos i).le) summable_geomProbWeight,
      tsum_geomProbWeight, ENNReal.ofReal_one]

/-- Every function in `WeightedEll2 constOneWeight_pos` belongs to
`MemLp · 2 (weightedCountMeasure geomProbWeight)`. -/
theorem geomProb_memLp (f : WeightedEll2 constOneWeight_pos) :
    MemLp (⇑f) 2 (weightedCountMeasure geomProbWeight) := by
  refine memLp_weightedEll2_of_bddAbove constOneWeight_pos geomProbWeight_pos ?_ f
  refine ⟨1, ?_⟩
  rintro _ ⟨i, rfl⟩
  simp only [geomProbWeight, constOneWeight, div_one]
  exact pow_le_one₀ (by norm_num) (by norm_num)

/-- Two-singleton weights `γ_{\{0\}} = γ_{\{1\}} = 1` and `γ_u = 0` otherwise. -/
def twoSingletonGamma (u : Finset ℕ) : ℝ :=
  if u = {0} ∨ u = {1} then 1 else 0

private lemma finite_activeSubsets_twoSingletonGamma :
    (activeSubsets twoSingletonGamma).Finite := by
  refine ((Set.finite_singleton ({0} : Finset ℕ)).union
    (Set.finite_singleton ({1} : Finset ℕ))).subset fun u hu ↦ ?_
  rw [mem_activeSubsets_iff, twoSingletonGamma] at hu
  split_ifs at hu with h
  · rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · linarith

private lemma infiniteDomain_geomProb_eq_univ :
    infiniteDomain (scalarKernel (WeightedEll2 constOneWeight_pos)) twoSingletonGamma = univ := by
  ext x
  rw [mem_infiniteDomain_iff]
  have : Finite (activeSubsets twoSingletonGamma) :=
    finite_activeSubsets_twoSingletonGamma.to_subtype
  exact ⟨fun _ ↦ mem_univ _, fun _ ↦ Summable.of_finite⟩

/-- **Public counterexample refuting $L^2$-orthogonality of $H_u$ and $H_v$ without the ANOVA
zero-mean condition (`README.md#formalization-notes` §1)**: on `Ω = ℕ+` with `μ({i}) = 2^{-i}` and
unweighted
`ℓ²(ℕ+)` (`ν_i = 1`), all standing assumptions of Section 2 hold and `X = Ω^ℕ` for
`γ_{\{0\}} = γ_{\{1\}} = 1`, yet `H_{\{0\}}` and `H_{\{1\}}` have inner product `1 / 4 ≠ 0` in
`L²(Ω^ℕ, μ^ℕ)`. -/
theorem refutation_l2_orthogonality_without_anova :
    ∃ (hL2 : ∀ f : WeightedEll2 constOneWeight_pos,
        MemLp (⇑f) 2 (weightedCountMeasure geomProbWeight)),
      Nonempty ℕ+ ∧
      IsProbabilityMeasure (weightedCountMeasure geomProbWeight) ∧
      SeparableSpace (WeightedEll2 constOneWeight_pos) ∧
      ¬ FiniteDimensional ℝ (WeightedEll2 constOneWeight_pos) ∧
      SeparableSpace (Lp ℝ 2 (weightedCountMeasure geomProbWeight)) ∧
      ¬ FiniteDimensional ℝ (Lp ℝ 2 (weightedCountMeasure geomProbWeight)) ∧
      (∀ (f : WeightedEll2 constOneWeight_pos) (c : ℝ), (∀ i : ℕ+, f i = c) → f = 0) ∧
      IsCompactOperator ⇑(rkhsToL2CLM hL2) ∧
      Function.Injective (rkhsToL2CLM hL2) ∧
      0 < ‖rkhsToL2CLM hL2‖ ∧
      infiniteDomain (scalarKernel (WeightedEll2 constOneWeight_pos)) twoSingletonGamma = univ ∧
      ({0} : Finset ℕ) ≠ {1} ∧
      ∃ (f : SubsetSpace (posSemidef_scalarKernel (H := WeightedEll2 constOneWeight_pos)) {0})
        (g : SubsetSpace (posSemidef_scalarKernel (H := WeightedEll2 constOneWeight_pos)) {1}),
        ⟪subsetToInfiniteL2CLM hL2 {0} f, subsetToInfiniteL2CLM hL2 {1} g⟫_ℝ = 1 / 4 ∧
        ⟪subsetToInfiniteL2CLM hL2 {0} f, subsetToInfiniteL2CLM hL2 {1} g⟫_ℝ ≠ 0 := by
  have hconst_zero :
      ∀ (f : WeightedEll2 constOneWeight_pos) (c : ℝ), (∀ i : ℕ+, f i = c) → f = 0 := by
    intro f c hf
    have hsum := summable_sq_mul_of_weightedEll2 constOneWeight_pos f
    have hterm : (fun i : ℕ+ ↦ (f i) ^ 2 * constOneWeight i) = fun _ : ℕ+ ↦ c ^ 2 :=
      funext fun i ↦ by simp [hf i, constOneWeight]
    rw [hterm] at hsum
    have hc0 : c ^ 2 = 0 := by
      have htend := hsum.tendsto_cofinite_zero
      by_contra hne
      have hev := Metric.tendsto_nhds.mp htend (‖c ^ 2‖) (norm_pos_iff.mpr hne)
      rw [Filter.Eventually, mem_cofinite] at hev
      have hsub : (univ : Set ℕ+) ⊆ {i : ℕ+ | dist (c ^ 2) 0 < ‖c ^ 2‖}ᶜ := by
        intro i _
        simp
      exact Set.infinite_univ (hev.subset hsub)
    have hc : c = 0 := sq_eq_zero_iff.mp hc0
    exact RKHS.ext fun i ↦ by rw [hf i, hc, RKHS.coe_zero, Pi.zero_apply]
  have hcpt : IsCompactOperator ⇑(rkhsToL2CLM geomProb_memLp) := by
    rw [isCompactOperator_weightedEll2_iff_tendsto_atTop constOneWeight_pos geomProbWeight_pos
      geomProb_memLp]
    have heq : (fun n : ℕ ↦ geomProbWeight ⟨n + 1, Nat.succ_pos n⟩ /
        constOneWeight ⟨n + 1, Nat.succ_pos n⟩) = fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n :=
      funext fun n ↦ by
        simp only [geomProbWeight, constOneWeight, div_one, PNat.mk_coe]
        ring
    rw [heq]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (1 / 2 : ℝ)
  have hinj : Function.Injective (rkhsToL2CLM geomProb_memLp) := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    refine RKHS.ext fun i ↦ ?_
    rw [RKHS.coe_zero, Pi.zero_apply]
    have hae := coeFn_rkhsToL2CLM geomProb_memLp f
    rw [hf] at hae
    have hzero :
        (fun j : ℕ+ ↦ (0 : Lp ℝ 2 (weightedCountMeasure geomProbWeight)) j) =ᵐ[
          weightedCountMeasure geomProbWeight] 0 :=
      Lp.coeFn_zero ℝ 2 (weightedCountMeasure geomProbWeight)
    exact (ae_weightedCountMeasure_iff geomProbWeight_pos).mp (hae.symm.trans hzero) i
  have hpos_norm : 0 < ‖rkhsToL2CLM geomProb_memLp‖ := by
    let f₀ : WeightedEll2 constOneWeight_pos :=
      RKHS.kerFun (WeightedEll2 constOneWeight_pos) 1 1
    have hf₀ : f₀ ≠ 0 := by
      intro h0
      have hval : f₀ 1 = 1 := by
        dsimp only [f₀]
        rw [kerFun_one_apply, scalarKernel_weightedEll2]
        simp [constOneWeight]
      rw [h0, RKHS.coe_zero, Pi.zero_apply] at hval
      norm_num at hval
    have hSf₀ : rkhsToL2CLM geomProb_memLp f₀ ≠ 0 := fun h0 ↦
      hf₀ (hinj (h0.trans (map_zero _).symm))
    have hpos : 0 < ‖rkhsToL2CLM geomProb_memLp f₀‖ := norm_pos_iff.mpr hSf₀
    have hle := (rkhsToL2CLM geomProb_memLp).le_opNorm f₀
    by_contra hno
    have h0 : ‖rkhsToL2CLM geomProb_memLp‖ = 0 := le_antisymm (not_lt.mp hno) (norm_nonneg _)
    rw [h0, zero_mul] at hle
    linarith
  let f₀ : SubsetSpace (posSemidef_scalarKernel (H := WeightedEll2 constOneWeight_pos)) {0} :=
    RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := WeightedEll2 constOneWeight_pos)) {0})
      (fun _ ↦ (1 : ℕ+)) 1
  let g₁ : SubsetSpace (posSemidef_scalarKernel (H := WeightedEll2 constOneWeight_pos)) {1} :=
    RKHS.kerFun (SubsetSpace (posSemidef_scalarKernel (H := WeightedEll2 constOneWeight_pos)) {1})
      (fun _ ↦ (1 : ℕ+)) 1
  have hinner_val :
      ⟪subsetToInfiniteL2CLM geomProb_memLp {0} f₀,
        subsetToInfiniteL2CLM geomProb_memLp {1} g₁⟫_ℝ = 1 / 4 := by
    rw [L2.inner_def]
    let I01 : Finset ℕ := {0, 1}
    let S : Set (ℕ → ℕ+) := (I01 : Set ℕ).pi (fun _ : ℕ ↦ ({1} : Set ℕ+))
    have hS_meas : MeasurableSet S :=
      MeasurableSet.pi I01.countable_toSet fun _ _ ↦ MeasurableSet.singleton 1
    have hae :
        (fun z : ℕ → ℕ+ ↦
          ⟪subsetToInfiniteL2CLM geomProb_memLp {0} f₀ z,
            subsetToInfiniteL2CLM geomProb_memLp {1} g₁ z⟫_ℝ) =ᵐ[
          infiniteProductMeasure (weightedCountMeasure geomProbWeight)]
        S.indicator (1 : (ℕ → ℕ+) → ℝ) := by
      filter_upwards [coeFn_subsetToInfiniteL2CLM geomProb_memLp {0} f₀,
        coeFn_subsetToInfiniteL2CLM geomProb_memLp {1} g₁] with z hzf hzg
      rw [hzf, hzg, RCLike.inner_apply, conj_trivial]
      have hf_z : f₀ z = if z 0 = 1 then 1 else 0 := by
        dsimp only [f₀]
        rw [kerFun_one_apply, scalarKernel_subsetSpace, subsetKernel_def, Finset.prod_singleton,
          scalarKernel_weightedEll2]
        simp [constOneWeight]
      have hg_z : g₁ z = if z 1 = 1 then 1 else 0 := by
        dsimp only [g₁]
        rw [kerFun_one_apply, scalarKernel_subsetSpace, subsetKernel_def, Finset.prod_singleton,
          scalarKernel_weightedEll2]
        simp [constOneWeight]
      rw [hf_z, hg_z]
      by_cases hz0 : z 0 = 1 <;> by_cases hz1 : z 1 = 1
      · have hzS : z ∈ S := by
          intro i hi
          simp only [I01, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
            mem_singleton_iff] at hi
          rcases hi with rfl | rfl
          · exact hz0
          · exact hz1
        simp [hz0, hz1, hzS]
      · have hzS : z ∉ S := fun h ↦ hz1 (h 1 (by simp [I01]))
        simp [hz0, hz1, hzS]
      · have hzS : z ∉ S := fun h ↦ hz0 (h 0 (by simp [I01]))
        simp [hz0, hz1, hzS]
      · have hzS : z ∉ S := fun h ↦ hz0 (h 0 (by simp [I01]))
        simp [hz0, hz1, hzS]
    rw [integral_congr_ae hae, integral_indicator_one hS_meas, measureReal_def]
    have hmeas_S :
        infiniteProductMeasure (weightedCountMeasure geomProbWeight) S =
          ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) := by
      rw [infiniteProductMeasure_def]
      have hpi := Measure.infinitePi_pi (fun _ : ℕ ↦ weightedCountMeasure geomProbWeight)
        (s := I01) (t := fun _ : ℕ ↦ ({1} : Set ℕ+))
        (fun _ _ ↦ MeasurableSet.singleton 1)
      rw [hpi, Finset.prod_pair (by decide : (0 : ℕ) ≠ 1), weightedCountMeasure_singleton]
      simp [geomProbWeight]
    rw [hmeas_S, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  refine ⟨geomProb_memLp, inferInstance, instIsProbabilityMeasureGeomProb,
    separableSpace_weightedEll2 constOneWeight_pos,
    not_finiteDimensional_weightedEll2 constOneWeight_pos,
    separableSpace_l2_weightedCountMeasure geomProbWeight_pos,
    not_finiteDimensional_l2_weightedCountMeasure geomProbWeight_pos,
    hconst_zero, hcpt, hinj, hpos_norm, infiniteDomain_geomProb_eq_univ,
    by decide, f₀, g₁, hinner_val, ?_⟩
  rw [hinner_val]
  norm_num

end RefutationOrthogonality

end Papers.arxiv_2206_07432

end
