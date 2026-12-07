module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Dolbeault, David Krieg, Mario
   Ullrich, "A sharp upper bound for sampling numbers in $L_{2}$", arXiv:2204.12621,
   https://arxiv.org/abs/2204.12621, DOI: https://doi.org/10.1016/j.acha.2022.12.001. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.ExtendedWidth
public import PaperLib.Analysis.Approximation.SamplingNumber
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.HilbertSchmidt
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.Topology.Order.DecreasingRearrangement

/-!
# Hilbert Space Setting for $L^2$ Sampling Recovery in Separable RKHS

Formalization of Sections 1 and 2 of Dolbeault, Krieg, and Ullrich (`arXiv:2204.12621v2`):
the RKHS embedding $\mathrm{Id} \colon H \to L^2(\mu)$, trace--energy reconciliation, ordered SVD,
null-excised subdomain $D_0$, Fourier series, spectral projections $P_m$, and finite-rank lemma.

## Main declarations

* `Papers.arxiv_2204_12621.rkhsUnitBall`, `Papers.arxiv_2204_12621.rkhsFiniteTrace`,
  `Papers.arxiv_2204_12621.rkhsToLpCLM`: unit ball $F$, trace integrability, and continuous
  embedding $H \to L^2(\mu)$ via the sequential closed graph theorem.
* `Papers.arxiv_2204_12621.kolmogorovWidthE_rkhsUnitBall_eq_singularValue`,
  `Papers.arxiv_2204_12621.linearApproxWidthE_rkhsUnitBall_eq_kolmogorovWidthE`,
  `Papers.arxiv_2204_12621.nonlinApproxWidthE_rkhsUnitBall_eq_kolmogorovWidthE`: width
  coincidences on `rkhsUnitBall`.
* `Papers.arxiv_2204_12621.aestronglyMeasurable_kernel_diag`,
  `Papers.arxiv_2204_12621.lintegral_kernel_diag_eq_hilbertSchmidtEnergy`,
  `Papers.arxiv_2204_12621.rkhsFiniteTrace_iff_summable_singularValue_sq`,
  `Papers.arxiv_2204_12621.rkhsFiniteTrace_iff_summable_kolmogorovWidthE_sq`: trace--energy
  equivalence without assuming $\sigma$-finiteness of $\mu$.
* `Papers.arxiv_2204_12621.rkhsSingVal`, `Papers.arxiv_2204_12621.rkhsEffRank`,
  `Papers.arxiv_2204_12621.rkhsRightSingVec`, `Papers.arxiv_2204_12621.rkhsLeftSingVec`,
  `Papers.arxiv_2204_12621.rkhsNullExcised`,
  `Papers.arxiv_2204_12621.hasSum_fourierSeries_of_mem_rkhsNullExcised`,
  `Papers.arxiv_2204_12621.rkhsProj`, `Papers.arxiv_2204_12621.rkhsProjL2`: ordered SVD,
  full-measure domain $D_0$, kernel/Fourier expansions, and spectral projections.
* `Papers.arxiv_2204_12621.exists_exact_sampling_of_effRank_eq_coe`,
  `Papers.arxiv_2204_12621.finiteRank_samplingNumberE_eq_zero`: finite-rank lemma.

## Source correspondence

From `main.tex` (`arXiv:2204.12621v2`, Sections 1--2):
*  (L234--237),  (L446--473):
  `rkhsUnitBall`, `rkhsFiniteTrace`, `rkhsToLpCLM`,
  `kolmogorovWidthE_rkhsUnitBall_eq_singularValue`,
  `rkhsFiniteTrace_iff_summable_kolmogorovWidthE_sq`.
*  (L671--713),  (L708--711): `rkhsSingVal`,
  `rkhsEffRank`, `rkhsRightSingVec`, `rkhsLeftSingVec`, `rkhsNullExcised`,
  `hasSum_kernel_of_mem_rkhsNullExcised`, `hasSum_fourierSeries_of_mem_rkhsNullExcised`, `rkhsProj`.
* Finite-Rank Lemma (L718--741): `exists_exact_sampling_of_effRank_eq_coe`,
  `finiteRank_samplingNumberE_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_12621

open Filter InnerProductSpace MeasureTheory TopologicalSpace
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Unit Ball, Kernel Trace, Closed-Graph $L^2(\mu)$ Embedding, and Width Identities -/

section Embedding

variable (H : Type*) {D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [RKHS ℂ H D ℂ]

/-- The unit ball `F` of a complex reproducing kernel Hilbert space `H`, viewed in `D → ℂ`. -/
def rkhsUnitBall : Set (D → ℂ) :=
  (fun f : H ↦ (f : D → ℂ)) '' Metric.closedBall (0 : H) 1

theorem rkhsUnitBall_def :
    rkhsUnitBall H = (fun f : H ↦ (f : D → ℂ)) '' Metric.closedBall (0 : H) 1 := rfl

variable {H} in
@[simp]
theorem mem_rkhsUnitBall_iff {f : D → ℂ} :
    f ∈ rkhsUnitBall H ↔ ∃ g : H, ‖g‖ ≤ 1 ∧ (g : D → ℂ) = f := by
  simp [rkhsUnitBall_def]

variable {H} in
theorem coe_mem_rkhsUnitBall {g : H} (hg : ‖g‖ ≤ 1) : (g : D → ℂ) ∈ rkhsUnitBall H :=
  ⟨g, mem_closedBall_zero_iff.mpr hg, rfl⟩

variable {H} in
theorem memLp_rkhsUnitBall {mD : MeasurableSpace D} {μ : Measure D}
    (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ) : ∀ f ∈ rkhsUnitBall H, MemLp f 2 μ := by
  rintro _ ⟨g, _, rfl⟩; exact hmem g

/-- Extended linear approximation width of `rkhsUnitBall` equals its extended Kolmogorov width. -/
theorem linearApproxWidthE_rkhsUnitBall_eq_kolmogorovWidthE {mD : MeasurableSpace D}
    (μ : Measure D) (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ) (n : ℕ) :
    Metric.linearApproxWidthE ℂ
        (Set.range fun f : rkhsUnitBall H ↦ (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1) n =
      Metric.kolmogorovWidthE ℂ
        (Set.range fun f : rkhsUnitBall H ↦ (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1) n :=
  Metric.linearApproxWidthE_eq_kolmogorovWidthE ℂ _ n

/-- Extended nonlinear approximation width of `rkhsUnitBall` equals its Kolmogorov width. -/
theorem nonlinApproxWidthE_rkhsUnitBall_eq_kolmogorovWidthE {mD : MeasurableSpace D}
    (μ : Measure D) (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ) (n : ℕ) :
    Metric.nonlinApproxWidthE ℂ
        (Set.range fun f : rkhsUnitBall H ↦ (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1) n =
      Metric.kolmogorovWidthE ℂ
        (Set.range fun f : rkhsUnitBall H ↦ (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1) n :=
  Metric.nonlinApproxWidthE_eq_kolmogorovWidthE ℂ _ n

/-- The Kolmogorov $n$-width of `rkhsUnitBall` is bounded above by its $n$-th sampling number. -/
theorem kolmogorovWidthE_rkhsUnitBall_le_samplingNumberE {mD : MeasurableSpace D}
    (μ : Measure D) (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ) (n : ℕ) :
    Metric.kolmogorovWidthE ℂ
        (Set.range fun f : rkhsUnitBall H ↦ (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1) n ≤
      samplingNumberE ℂ μ (rkhsUnitBall H) n :=
  kolmogorovWidthE_range_toLp_le_samplingNumberE (memLp_rkhsUnitBall hmem) n

variable [CompleteSpace H]

/-- The finite-trace condition $\int_D K(x, x) \, d\mu(x) < \infty$ for a complex RKHS `H`. -/
def rkhsFiniteTrace {mD : MeasurableSpace D} (μ : Measure D) : Prop :=
  Integrable (fun x ↦ RCLike.re (RKHS.kernel H x x 1)) μ

theorem rkhsFiniteTrace_def {mD : MeasurableSpace D} (μ : Measure D) :
    rkhsFiniteTrace H μ ↔ Integrable (fun x ↦ RCLike.re (RKHS.kernel H x x 1)) μ := Iff.rfl

variable {mD : MeasurableSpace D} (μ : Measure D)

/-- The canonical continuous embedding $\mathrm{Id} \colon H \to L^2(\mu)$ via the sequential
closed graph theorem and pointwise evaluation bounds. -/
noncomputable def rkhsToLpCLM (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ) : H →L[ℂ] Lp ℂ 2 μ :=
  ContinuousLinearMap.ofSeqClosedGraph
    (g := {
      toFun := fun f ↦ (hmem f).toLp (f : D → ℂ)
      map_add' := fun f₁ f₂ ↦ Lp.ext (by
        filter_upwards [(hmem (f₁ + f₂)).coeFn_toLp,
          Lp.coeFn_add ((hmem f₁).toLp (f₁ : D → ℂ)) ((hmem f₂).toLp (f₂ : D → ℂ)),
          (hmem f₁).coeFn_toLp, (hmem f₂).coeFn_toLp] with x hx hadd h1 h2
        rw [hx, hadd, Pi.add_apply, h1, h2, RKHS.coe_add, Pi.add_apply])
      map_smul' := fun c f ↦ Lp.ext (by
        filter_upwards [(hmem (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((hmem f).toLp (f : D → ℂ)), (hmem f).coeFn_toLp] with x hx hsmul h1
        rw [hx, RingHom.id_apply, hsmul, Pi.smul_apply, h1, RKHS.coe_smul, Pi.smul_apply]) })
    fun u x y hu hgu ↦ by
      obtain ⟨ns, hns_mono, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hgu).exists_seq_tendsto_ae
      have hcoe : ∀ᵐ t ∂μ, ∀ i : ℕ,
          (((hmem (u (ns i))).toLp ((u (ns i) : H) : D → ℂ) : Lp ℂ 2 μ) : D → ℂ) t =
            (u (ns i) : D → ℂ) t :=
        ae_all_iff.mpr fun i ↦ (hmem (u (ns i))).coeFn_toLp
      refine Lp.ext ?_
      filter_upwards [hae, hcoe, (hmem x).coeFn_toLp] with t ht_ae ht_coe htx
      have ht_eval : Tendsto (fun i ↦ (u (ns i) : D → ℂ) t) atTop (𝓝 ((x : D → ℂ) t)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (g := fun i ↦ ‖u (ns i) - x‖ * √‖RKHS.kernel H t t‖)
          (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) ?_
        · rw [← Pi.sub_apply, ← RKHS.coe_sub]; exact RKHS.norm_apply_le (u (ns i) - x) t
        · simpa using (tendsto_iff_norm_sub_tendsto_zero.mp
            (hu.comp hns_mono.tendsto_atTop)).mul_const √‖RKHS.kernel H t t‖
      have ht_lhs : Tendsto (fun i ↦
          (((hmem (u (ns i))).toLp ((u (ns i) : H) : D → ℂ) : Lp ℂ 2 μ) : D → ℂ) t)
          atTop (𝓝 ((x : D → ℂ) t)) := by simpa only [ht_coe] using ht_eval
      exact (tendsto_nhds_unique ht_ae ht_lhs).trans htx.symm

@[simp]
theorem rkhsToLpCLM_apply (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ) (f : H) :
    rkhsToLpCLM H μ hmem f = (hmem f).toLp (f : D → ℂ) := rfl

theorem rkhsToLpCLM_coeFn_ae (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ) (f : H) :
    (rkhsToLpCLM H μ hmem f : D → ℂ) =ᵐ[μ] (f : D → ℂ) := (hmem f).coeFn_toLp

variable {H μ} in
theorem rkhsToLpCLM_inner {hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ} (f g : H) :
    ⟪rkhsToLpCLM H μ hmem f, rkhsToLpCLM H μ hmem g⟫_ℂ = ∫ x, star (f x) * g x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [rkhsToLpCLM_coeFn_ae H μ hmem f,
    rkhsToLpCLM_coeFn_ae H μ hmem g] with x hfx hgx
  simp only [hfx, hgx, RCLike.inner_apply, RCLike.star_def, mul_comm]

variable {H μ} in
theorem rkhsToLpCLM_enorm_sq {hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ} (f : H) :
    ‖rkhsToLpCLM H μ hmem f‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [rkhsToLpCLM_apply, Lp.eNorm_toLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal
    (by norm_num) ENNReal.ofNat_ne_top (hmem f).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num

theorem range_toLp_rkhsUnitBall_eq_image_closedBall (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ) :
    (Set.range fun f : rkhsUnitBall H ↦ (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1) =
      rkhsToLpCLM H μ hmem '' Metric.closedBall (0 : H) 1 := by
  ext y; constructor
  · rintro ⟨⟨_, ⟨g, hg, rfl⟩⟩, rfl⟩
    exact ⟨g, hg, Lp.ext ((hmem g).coeFn_toLp.trans (memLp_rkhsUnitBall hmem (g : D → ℂ)
      (coe_mem_rkhsUnitBall (mem_closedBall_zero_iff.mp hg))).coeFn_toLp.symm)⟩
  · rintro ⟨g, hg, rfl⟩
    have hmem_g := coe_mem_rkhsUnitBall (mem_closedBall_zero_iff.mp hg)
    exact ⟨⟨g, hmem_g⟩, Lp.ext ((memLp_rkhsUnitBall hmem _ hmem_g).coeFn_toLp.trans
      (hmem g).coeFn_toLp.symm)⟩

/-- The extended Kolmogorov $n$-width of `rkhsUnitBall` in $L^2(\mu)$ equals the $n$-th singular
value of `rkhsToLpCLM`. -/
theorem kolmogorovWidthE_rkhsUnitBall_eq_singularValue
    (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ) (n : ℕ) :
    Metric.kolmogorovWidthE ℂ
        (Set.range fun f : rkhsUnitBall H ↦ (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1) n =
      ((rkhsToLpCLM H μ hmem).singularValue n : ℝ≥0∞) := by
  rw [range_toLp_rkhsUnitBall_eq_image_closedBall H μ hmem,
    Metric.kolmogorovWidthE_image_closedBall_eq_kolmogorovNumber]
  congr 1; set T := rkhsToLpCLM H μ hmem
  refine (ContinuousLinearMap.le_singularValue_iff.mpr fun R hR ↦ by
    simpa [ContinuousLinearMap.kolmogorovNumber_eq_zero_of_rank_le hR] using
      R.kolmogorovNumber_add_le (T - R) n).antisymm
    (ContinuousLinearMap.le_kolmogorovNumber_iff.mpr fun W hW ↦ ?_)
  have : FiniteDimensional ℂ W :=
    Module.rank_lt_aleph0_iff.mp (hW.trans_lt Cardinal.natCast_lt_aleph0)
  have hR : (W.starProjection ∘L T).rank ≤ n := (LinearMap.rank_comp_le_left _ _).trans
    (by rwa [LinearMap.rank, Submodule.range_starProjection])
  refine (T.singularValue_le_nnnorm_sub hR).trans
    (ContinuousLinearMap.opNNNorm_le_bound _ _ fun x ↦ ?_)
  change ‖T x - W.starProjection (T x)‖ ≤ ‖W.mkQL ∘L T‖ * ‖x‖
  rw [← dist_eq_norm, W.dist_starProjection_eq_infDist (T x), ← W.norm_mkQL_apply (T x)]
  exact (W.mkQL ∘L T).le_opNorm x

end Embedding

/-! ### 2. Kernel Trace Reconciliation & Hilbert--Schmidt Equivalence -/

section TraceEnergy

private lemma countable_of_orthonormal {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [SeparableSpace E] {v : ι → E} (hv : Orthonormal ℂ v) :
    Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint
    (s := fun i ↦ Metric.ball (v i) (1 / 2)) (fun i j hij ↦ Metric.ball_disjoint_ball ?_)
    (fun _ ↦ Metric.isOpen_ball) fun i ↦ ⟨v i, Metric.mem_ball_self (by norm_num)⟩
  have hsq : (1 : ℝ) ≤ dist (v i) (v j) ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), hv.norm_eq_one i, hv.norm_eq_one j,
      hv.inner_eq_zero hij]; norm_num
  nlinarith [dist_nonneg (x := v i) (y := v j)]

private lemma kernel_one_eq_inner {H D : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H D ℂ] (x y : D) :
    RKHS.kernel H x y 1 = ⟪RKHS.kerFun H x 1, RKHS.kerFun H y 1⟫_ℂ := by
  simpa [RKHS.kerFun_apply] using (RKHS.kerFun_inner (H := H) x 1 (RKHS.kerFun H y 1)).symm

private lemma re_kernel_diag_eq_norm_kerFun_sq {H D : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H D ℂ] (x : D) :
    RCLike.re (RKHS.kernel H x x 1) = ‖RKHS.kerFun H x 1‖ ^ 2 := by
  rw [kernel_one_eq_inner, inner_self_eq_norm_sq_to_K]; norm_cast

private lemma kernel_diag_nonneg {H D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H D ℂ] (x : D) : 0 ≤ RCLike.re (RKHS.kernel H x x 1) := by
  rw [re_kernel_diag_eq_norm_kerFun_sq]; positivity

/-- The operator norm of $K(x, x) \in \mathcal{L}(\mathbb{C})$ equals $\mathrm{Re}\, K(x, x)(1)$.
-/
theorem norm_kernel_diag_eq_re {H D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H D ℂ] (x : D) :
    ‖RKHS.kernel H x x‖ = RCLike.re (RKHS.kernel H x x 1) := by
  rw [RKHS.norm_kernel_eq_norm_kerFun_sq, re_kernel_diag_eq_norm_kerFun_sq]
  have hle : ‖RKHS.kerFun H x‖ ≤ ‖RKHS.kerFun H x 1‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ by
      have hz : RKHS.kerFun H x z = z • RKHS.kerFun H x 1 := by
        simpa using (RKHS.kerFun H x).map_smul z 1
      rw [hz, norm_smul, mul_comm]
  rw [le_antisymm hle (by simpa using (RKHS.kerFun H x).le_opNorm (1 : ℂ))]

/-- A separable Hilbert space over `ℂ` admits a countable Hilbert basis. -/
theorem exists_countable_hilbertBasis (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E] :
    ∃ (w : Set E) (e : HilbertBasis w ℂ E), Countable w ∧ ⇑e = ((↑) : w → E) :=
  let ⟨w, e, he⟩ := exists_hilbertBasis ℂ E
  ⟨w, e, countable_of_orthonormal e.orthonormal, he⟩

variable {H D ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [RKHS ℂ H D ℂ]

/-- For any Hilbert basis `(eᵢ)` of `H` and `x : D`, `∑' i, ‖eᵢ x‖² = Re K(x, x)(1)`. -/
theorem hasSum_norm_sq_apply_kernel_diag (e : HilbertBasis ι ℂ H) (x : D) :
    HasSum (fun i ↦ ‖(e i) x‖ ^ 2) (RCLike.re (RKHS.kernel H x x 1)) := by
  have hsum := e.hasSum_norm_sq_inner (RKHS.kerFun H x 1)
  rw [← re_kernel_diag_eq_norm_kerFun_sq x] at hsum
  refine hsum.congr_fun fun i ↦ ?_
  have hinner : ⟪e i, RKHS.kerFun H x 1⟫_ℂ = star ((e i) x) := by simp
  rw [hinner, norm_star]

variable {mD : MeasurableSpace D} {μ : Measure D}

private lemma ennreal_kernel_diag_eq_tsum (e : HilbertBasis ι ℂ H) (x : D) :
    ENNReal.ofReal (RCLike.re (RKHS.kernel H x x 1)) = ∑' i : ι, ‖(e i) x‖ₑ ^ 2 := by
  have hs := hasSum_norm_sq_apply_kernel_diag e x
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs.summable]
  exact tsum_congr fun i ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private lemma aestronglyMeasurable_kernel_diag_of_countable
    (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ) (e : HilbertBasis ι ℂ H) [Countable ι] :
    AEStronglyMeasurable (fun x ↦ RCLike.re (RKHS.kernel H x x 1)) μ := by
  have heq : (fun x ↦ RCLike.re (RKHS.kernel H x x 1)) =
      fun x ↦ (∑' i : ι, ‖(e i) x‖ₑ ^ 2).toReal := by
    ext x; rw [← ennreal_kernel_diag_eq_tsum e x, ENNReal.toReal_ofReal (kernel_diag_nonneg x)]
  exact heq ▸ (ENNReal.measurable_toReal.comp_aemeasurable (AEMeasurable.tsum fun i ↦
    (hmem (e i)).aestronglyMeasurable.eNorm.pow_const 2)).aestronglyMeasurable

private lemma lintegral_kernel_diag_eq_hilbertSchmidtEnergy_of_countable
    (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ) (e : HilbertBasis ι ℂ H) [Countable ι] :
    ∫⁻ x, ENNReal.ofReal (RCLike.re (RKHS.kernel H x x 1)) ∂μ =
      (rkhsToLpCLM H μ hmem).hilbertSchmidtEnergy e := by
  simp_rw [ennreal_kernel_diag_eq_tsum e]
  rw [lintegral_tsum fun i ↦ (hmem (e i)).aestronglyMeasurable.eNorm.pow_const 2,
    ContinuousLinearMap.hilbertSchmidtEnergy_def]
  exact tsum_congr fun i ↦ (rkhsToLpCLM_enorm_sq (e i)).symm

variable [SeparableSpace H]

/-- When `H` is separable and embeds into $L^2(\mu)$, `x ↦ Re K(x, x)(1)` is
`AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_kernel_diag (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ) :
    AEStronglyMeasurable (fun x ↦ RCLike.re (RKHS.kernel H x x 1)) μ :=
  let ⟨_, e, hw, _⟩ := exists_countable_hilbertBasis H
  @aestronglyMeasurable_kernel_diag_of_countable _ _ _ _ _ _ _ _ _ hmem e hw

/-- Lebesgue integral of the kernel diagonal equals Hilbert--Schmidt energy of `rkhsToLpCLM`. -/
theorem lintegral_kernel_diag_eq_hilbertSchmidtEnergy
    (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ) (e : HilbertBasis ι ℂ H) :
    ∫⁻ x, ENNReal.ofReal (RCLike.re (RKHS.kernel H x x 1)) ∂μ =
      (rkhsToLpCLM H μ hmem).hilbertSchmidtEnergy e :=
  @lintegral_kernel_diag_eq_hilbertSchmidtEnergy_of_countable _ _ _ _ _ _ _ _ _ hmem e
    (countable_of_orthonormal e.orthonormal)

/-- Finite kernel trace is equivalent to finite Hilbert--Schmidt energy of `rkhsToLpCLM`. -/
theorem rkhsFiniteTrace_iff_hilbertSchmidtEnergy_ne_top
    (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ) (e : HilbertBasis ι ℂ H) :
    rkhsFiniteTrace H μ ↔ (rkhsToLpCLM H μ hmem).hilbertSchmidtEnergy e ≠ ∞ := by
  rw [rkhsFiniteTrace_def, ← lintegral_kernel_diag_eq_hilbertSchmidtEnergy hmem e]
  exact ⟨fun h ↦ (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall kernel_diag_nonneg)).mp h.hasFiniteIntegral |>.ne,
    fun h ↦ ⟨aestronglyMeasurable_kernel_diag hmem, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall kernel_diag_nonneg)).mpr h.lt_top⟩⟩

/-- Finite kernel trace is equivalent to square-summability of singular values of
`rkhsToLpCLM`. -/
theorem rkhsFiniteTrace_iff_summable_singularValue_sq
    (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ) :
    rkhsFiniteTrace H μ ↔
      Summable fun n ↦ ((rkhsToLpCLM H μ hmem).singularValue n : ℝ) ^ 2 := by
  obtain ⟨_, e, _, _⟩ := exists_countable_hilbertBasis H
  rw [rkhsFiniteTrace_iff_hilbertSchmidtEnergy_ne_top hmem e,
    (rkhsToLpCLM H μ hmem).hilbertSchmidtEnergy_ne_top_iff_summable_singularValue_sq e]

/-- Finite kernel trace is equivalent to square-summability of Kolmogorov $n$-widths of
`rkhsUnitBall`. -/
theorem rkhsFiniteTrace_iff_summable_kolmogorovWidthE_sq
    (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ) :
    rkhsFiniteTrace H μ ↔
      Summable fun n ↦
        (Metric.kolmogorovWidthE ℂ
          (Set.range fun f : rkhsUnitBall H ↦ (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1)
          n).toReal ^ 2 := by
  rw [rkhsFiniteTrace_iff_summable_singularValue_sq hmem]
  exact summable_congr fun n ↦ by
    rw [kolmogorovWidthE_rkhsUnitBall_eq_singularValue H μ hmem n, ENNReal.coe_toReal]

/-- Finite kernel trace implies compactness of `rkhsToLpCLM`. -/
theorem isCompactOperator_of_rkhsFiniteTrace
    (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ) (htrace : rkhsFiniteTrace H μ) :
    IsCompactOperator (rkhsToLpCLM H μ hmem) := by
  obtain ⟨_, e, _, _⟩ := exists_countable_hilbertBasis H
  exact ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top
    ((rkhsFiniteTrace_iff_hilbertSchmidtEnergy_ne_top hmem e).mp htrace)

/-- Square-summability of Kolmogorov widths of `rkhsUnitBall` implies compactness of
`rkhsToLpCLM`. -/
theorem isCompactOperator_of_summable_kolmogorovWidthE_sq
    (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ)
    (hsumm : Summable fun n ↦
      (Metric.kolmogorovWidthE ℂ
        (Set.range fun f : rkhsUnitBall H ↦ (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1)
        n).toReal ^ 2) :
    IsCompactOperator (rkhsToLpCLM H μ hmem) :=
  isCompactOperator_of_rkhsFiniteTrace hmem
    ((rkhsFiniteTrace_iff_summable_kolmogorovWidthE_sq hmem).mpr hsumm)

/-- Under finite trace, squared singular values sum to $\int_D K(x, x) \, d\mu(x)$. -/
theorem hasSum_singularValue_sq_eq_trace
    (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ) (htrace : rkhsFiniteTrace H μ) :
    HasSum (fun n ↦ ((rkhsToLpCLM H μ hmem).singularValue n : ℝ) ^ 2)
      (∫ x, RCLike.re (RKHS.kernel H x x 1) ∂μ) := by
  obtain ⟨_, e, _, _⟩ := exists_countable_hilbertBasis H
  have hsumm := (rkhsFiniteTrace_iff_summable_singularValue_sq hmem).mp htrace
  have hR := congrArg ENNReal.toReal
    (((rkhsToLpCLM H μ hmem).tsum_singularValue_sq_eq_hilbertSchmidtEnergy e).trans
      (lintegral_kernel_diag_eq_hilbertSchmidtEnergy hmem e).symm)
  rw [ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.pow_ne_top ENNReal.coe_ne_top,
    ← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall kernel_diag_nonneg)
      (aestronglyMeasurable_kernel_diag hmem)] at hR
  have htsum : ∑' n, ((rkhsToLpCLM H μ hmem).singularValue n : ℝ) ^ 2 =
      ∫ x, RCLike.re (RKHS.kernel H x x 1) ∂μ := by
    simpa only [ENNReal.toReal_pow, ENNReal.coe_toReal] using hR
  exact htsum ▸ hsumm.hasSum

theorem tsum_singularValue_sq_eq_trace
    (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ) (htrace : rkhsFiniteTrace H μ) :
    ∑' n, ((rkhsToLpCLM H μ hmem).singularValue n : ℝ) ^ 2 =
      ∫ x, RCLike.re (RKHS.kernel H x x 1) ∂μ :=
  (hasSum_singularValue_sq_eq_trace hmem htrace).tsum_eq

end TraceEnergy

/-! ### 3. Ordered SVD, Full-Measure Subdomain $D_0$, Fourier Expansion, and Projections -/

section SingularValues

variable (H : Type*) {D : Type*} {mD : MeasurableSpace D} (μ : Measure D)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H D ℂ]
  (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ)

/-- The $k$-th singular value $\sigma_k \ge 0$ of `rkhsToLpCLM H μ hmem`, nonincreasing. -/
noncomputable def rkhsSingVal (k : ℕ) : ℝ :=
  ((rkhsToLpCLM H μ hmem).singularValue k : ℝ)

theorem rkhsSingVal_def (k : ℕ) :
    rkhsSingVal H μ hmem k = ((rkhsToLpCLM H μ hmem).singularValue k : ℝ) :=
  rfl

/-- Effective rank `M : ℕ∞` of `rkhsToLpCLM H μ hmem`, counting strictly positive singular
values. -/
noncomputable def rkhsEffRank : ℕ∞ :=
  ⨆ k ∈ {k : ℕ | 0 < rkhsSingVal H μ hmem k}, ((k + 1 : ℕ) : ℕ∞)

theorem rkhsEffRank_def :
    rkhsEffRank H μ hmem =
      ⨆ k ∈ {k : ℕ | 0 < rkhsSingVal H μ hmem k}, ((k + 1 : ℕ) : ℕ∞) :=
  rfl

variable {H μ hmem}

theorem rkhsSingVal_nonneg (k : ℕ) : 0 ≤ rkhsSingVal H μ hmem k :=
  NNReal.coe_nonneg _

theorem rkhsSingVal_antitone : Antitone (rkhsSingVal H μ hmem) :=
  fun _ _ hmn ↦ NNReal.coe_le_coe.mpr ((rkhsToLpCLM H μ hmem).antitone_singularValue hmn)

theorem rkhsSingVal_zero : rkhsSingVal H μ hmem 0 = ‖rkhsToLpCLM H μ hmem‖ := by
  simp [rkhsSingVal_def, ContinuousLinearMap.singularValue_zero]

theorem kolmogorovWidthE_rkhsUnitBall_eq_ofReal_rkhsSingVal (n : ℕ) :
    Metric.kolmogorovWidthE ℂ
        (Set.range fun f : rkhsUnitBall H ↦ (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1) n =
      ENNReal.ofReal (rkhsSingVal H μ hmem n) := by
  rw [kolmogorovWidthE_rkhsUnitBall_eq_singularValue, rkhsSingVal_def,
    ENNReal.ofReal_coe_nnreal]

theorem toReal_kolmogorovWidthE_rkhsUnitBall (n : ℕ) :
    (Metric.kolmogorovWidthE ℂ
        (Set.range fun f : rkhsUnitBall H ↦ (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1)
        n).toReal =
      rkhsSingVal H μ hmem n := by
  rw [kolmogorovWidthE_rkhsUnitBall_eq_ofReal_rkhsSingVal,
    ENNReal.toReal_ofReal (rkhsSingVal_nonneg n)]

/-- `(k : ℕ∞) < rkhsEffRank H μ hmem` iff the $k$-th singular value is strictly positive. -/
theorem lt_rkhsEffRank_iff (k : ℕ) :
    (k : ℕ∞) < rkhsEffRank H μ hmem ↔ 0 < rkhsSingVal H μ hmem k := by
  rw [rkhsEffRank_def]
  refine ⟨fun hk ↦ ?_, fun hk ↦ (Nat.cast_lt.mpr (Nat.lt_succ_self k)).trans_le
    (le_iSup₂ (f := fun j _ ↦ ((j + 1 : ℕ) : ℕ∞)) k hk)⟩
  by_contra! hle
  have h0 : rkhsSingVal H μ hmem k = 0 := le_antisymm hle (rkhsSingVal_nonneg k)
  refine hk.not_ge (iSup₂_le fun j hj ↦ ?_)
  have hjk : j < k := by
    by_contra! hkj
    linarith [rkhsSingVal_antitone (H := H) (μ := μ) (hmem := hmem) hkj, Set.mem_ofPred_eq.mp hj]
  exact_mod_cast Nat.succ_le_of_lt hjk

theorem rkhsSingVal_eq_zero_of_effRank_le {k : ℕ} (hk : rkhsEffRank H μ hmem ≤ k) :
    rkhsSingVal H μ hmem k = 0 := by
  by_contra hne
  exact ((lt_rkhsEffRank_iff k).mpr
    (lt_of_le_of_ne (rkhsSingVal_nonneg k) (Ne.symm hne))).not_ge hk

theorem rkhsEffRank_le_iff {k : ℕ} :
    rkhsEffRank H μ hmem ≤ k ↔ rkhsSingVal H μ hmem k = 0 :=
  ⟨rkhsSingVal_eq_zero_of_effRank_le, fun hk0 ↦ by
    by_contra! hlt; exact ((lt_rkhsEffRank_iff k).mp hlt).ne' hk0⟩

theorem rkhsEffRank_eq_zero_iff :
    rkhsEffRank H μ hmem = 0 ↔ rkhsToLpCLM H μ hmem = 0 := by
  rw [← le_zero_iff, ← Nat.cast_zero (R := ℕ∞), rkhsEffRank_le_iff, rkhsSingVal_zero,
    norm_eq_zero]

theorem rkhsEffRank_eq_coe_iff {M_nat : ℕ} :
    rkhsEffRank H μ hmem = (M_nat : ℕ∞) ↔
      (∀ k < M_nat, 0 < rkhsSingVal H μ hmem k) ∧ rkhsSingVal H μ hmem M_nat = 0 := by
  refine ⟨fun hM ↦ ⟨fun k hk ↦ (lt_rkhsEffRank_iff k).mp (hM ▸ Nat.cast_lt.mpr hk),
    rkhsSingVal_eq_zero_of_effRank_le hM.le⟩, fun ⟨hpos, hzero⟩ ↦ ?_⟩
  refine le_antisymm (rkhsEffRank_le_iff.mpr hzero) ?_
  cases M_nat with
  | zero => exact bot_le
  | succ m =>
    exact le_iSup₂ (f := fun j _ ↦ ((j + 1 : ℕ) : ℕ∞)) m (hpos m (Nat.lt_succ_self m))

theorem hasSum_rkhsSingVal_sq_eq_trace [SeparableSpace H] (htrace : rkhsFiniteTrace H μ) :
    HasSum (fun n ↦ rkhsSingVal H μ hmem n ^ 2) (∫ x, RCLike.re (RKHS.kernel H x x 1) ∂μ) :=
  hasSum_singularValue_sq_eq_trace hmem htrace

theorem tsum_rkhsSingVal_sq_eq_trace [SeparableSpace H] (htrace : rkhsFiniteTrace H μ) :
    ∑' n, rkhsSingVal H μ hmem n ^ 2 = ∫ x, RCLike.re (RKHS.kernel H x x 1) ∂μ :=
  tsum_singularValue_sq_eq_trace hmem htrace

theorem summable_rkhsSingVal_sq [SeparableSpace H] (htrace : rkhsFiniteTrace H μ) :
    Summable fun n ↦ rkhsSingVal H μ hmem n ^ 2 :=
  (hasSum_rkhsSingVal_sq_eq_trace htrace).summable

end SingularValues

section OrderedSVD

private lemma exists_svd_equiv {ι : Type*} {σ : ι → ℝ} (hσ_pos : ∀ i, 0 < σ i)
    (hσ_tendsto : Tendsto σ cofinite (𝓝 0)) {s : ℕ → ℝ}
    (hs : ∀ n, s n = TauCeti.decreasingRearrangement σ n)
    {M : ℕ∞} (hM : ∀ n : ℕ, (n : ℕ∞) < M ↔ 0 < s n) :
    ∃ e : {n : ℕ // (n : ℕ∞) < M} ≃ ι, ∀ n, σ (e n) = s n.1 := by
  classical
  have hfin_lt : ∀ {a : ℝ}, 0 < a → {i : ι | a < σ i}.Finite := fun ha ↦
    (eventually_cofinite.mp (hσ_tendsto.eventually_lt_const ha)).subset fun _ hi ↦ not_lt.mpr hi.le
  have hset : ∀ {a : ℝ} (ha : 0 < a),
      {n : ℕ | a < s n} = Set.Iio (hfin_lt ha).toFinset.card := fun ha ↦ by
    simp_rw [hs]; exact TauCeti.setOf_lt_decreasingRearrangement ha.le (hfin_lt ha)
  have hfin_s : ∀ {a : ℝ}, 0 < a → {n : ℕ | a < s n}.Finite := fun ha ↦
    (hset ha) ▸ Set.finite_Iio _
  have hcard_lt : ∀ {a : ℝ} (ha : 0 < a),
      (hfin_s ha).toFinset.card = (hfin_lt ha).toFinset.card := fun ha ↦ by
    have : (hfin_s ha).toFinset = Finset.range (hfin_lt ha).toFinset.card := by
      ext n; simp [hset ha]
    rw [this, Finset.card_range]
  have hne_equiv : ∀ v : {v : ℝ // 0 < v},
      Nonempty ({n : {n : ℕ // (n : ℕ∞) < M} // s n.1 = v.1} ≃ {i : ι // σ i = v.1}) := by
    intro ⟨v, hv⟩
    let F_sub := (hfin_lt (half_pos hv)).toFinset.filter fun i ↦ σ i < v
    let a : ℝ := if hne : F_sub.Nonempty then max (v / 2) (F_sub.sup' hne σ) else v / 2
    have ha_ge : v / 2 ≤ a := by dsimp [a]; split_ifs <;> simp
    have ha_pos : 0 < a := (half_pos hv).trans_le ha_ge
    have ha_lt_v : a < v := by
      dsimp [a]; split_ifs with hne
      · exact max_lt (half_lt_self hv)
          ((Finset.sup'_lt_iff hne).2 fun i hi ↦ (Finset.mem_filter.1 hi).2)
      · exact half_lt_self hv
    have hgap_i (i : ι) : a < σ i ↔ v ≤ σ i := by
      refine ⟨fun hi ↦ ?_, fun hi ↦ ha_lt_v.trans_le hi⟩
      by_contra! hlt
      have him : i ∈ F_sub := Finset.mem_filter.2
        ⟨(hfin_lt (half_pos hv)).mem_toFinset.2 (ha_ge.trans_lt hi), hlt⟩
      have hle_a : σ i ≤ a := by
        dsimp [a]; split_ifs with hne
        · exact (Finset.le_sup' σ him).trans (le_max_right _ _)
        · exact False.elim (hne ⟨i, him⟩)
      exact hi.not_ge hle_a
    have hgap_s (n : ℕ) : a < s n ↔ v ≤ s n := by
      refine ⟨fun hn ↦ ?_, fun hn ↦ ha_lt_v.trans_le hn⟩
      rw [hs n] at hn ⊢
      obtain ⟨i, hi⟩ := TauCeti.exists_eq_decreasingRearrangement hσ_tendsto (ha_pos.trans hn)
      rw [← hi] at hn ⊢; exact (hgap_i i).mp hn
    let S_k := (hfin_s ha_pos).toFinset \ (hfin_s hv).toFinset
    let S_i := (hfin_lt ha_pos).toFinset \ (hfin_lt hv).toFinset
    have hSk (n : ℕ) : n ∈ S_k ↔ s n = v := by
      simp only [S_k, Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hgap_s, not_lt]
      exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩
    have hSi (i : ι) : i ∈ S_i ↔ σ i = v := by
      simp only [S_i, Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hgap_i, not_lt]
      exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩
    have hcard : S_k.card = S_i.card := by
      rw [Finset.card_sdiff_of_subset fun n hn ↦ (hfin_s ha_pos).mem_toFinset.mpr
            (ha_lt_v.trans ((hfin_s hv).mem_toFinset.mp hn)),
          Finset.card_sdiff_of_subset fun i hi ↦ (hfin_lt ha_pos).mem_toFinset.mpr
            (ha_lt_v.trans ((hfin_lt hv).mem_toFinset.mp hi)),
          hcard_lt ha_pos, hcard_lt hv]
    let eK : {n : {n : ℕ // (n : ℕ∞) < M} // s n.1 = v} ≃ S_k :=
      ⟨fun n ↦ ⟨n.1.1, (hSk n.1.1).2 n.2⟩,
       fun n ↦ ⟨⟨n.1, (hM n.1).2 ((hSk n.1).1 n.2 ▸ hv)⟩, (hSk n.1).1 n.2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    let eI : {i : ι // σ i = v} ≃ S_i :=
      ⟨fun i ↦ ⟨i.1, (hSi i.1).2 i.2⟩, fun i ↦ ⟨i.1, (hSi i.1).1 i.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact ⟨eK.trans ((Fintype.equivOfCardEq (by simpa using hcard)).trans eI.symm)⟩
  let φ := fun v ↦ Classical.choice (hne_equiv v)
  let fK : {n : ℕ // (n : ℕ∞) < M} → {v : ℝ // 0 < v} := fun n ↦ ⟨s n.1, (hM n.1).1 n.2⟩
  let fI : ι → {v : ℝ // 0 < v} := fun i ↦ ⟨σ i, hσ_pos i⟩
  let fib (v : {v : ℝ // 0 < v}) : {n // fK n = v} ≃ {i // fI i = v} :=
    (Equiv.subtypeEquivRight (q := fun n ↦ s n.1 = v.1) fun _ ↦ Subtype.ext_iff).trans
      ((φ v).trans (Equiv.subtypeEquivRight (p := fun i : ι ↦ fI i = v)
        (q := fun i : ι ↦ σ i = v.1) fun _ ↦ Subtype.ext_iff).symm)
  exact ⟨Equiv.ofFiberEquiv fib, fun n ↦ congrArg Subtype.val (Equiv.ofFiberEquiv_map fib n)⟩

variable {H D : Type*} {mD : MeasurableSpace D} {μ : Measure D}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H D ℂ]
  {hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ}

/-- Existence of an ordered singular value decomposition of a compact RKHS embedding
`rkhsToLpCLM H μ hmem` indexed by `{k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem}`. -/
theorem exists_ordered_svd (hcomp : IsCompactOperator (rkhsToLpCLM H μ hmem)) :
    ∃ (v : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem} → H)
      (w : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem} → Lp ℂ 2 μ),
      Orthonormal ℂ v ∧ Orthonormal ℂ w ∧
      HasSum (fun k ↦ (rkhsSingVal H μ hmem k.1 : ℂ) •
        InnerProductSpace.rankOne ℂ (w k) (v k)) (rkhsToLpCLM H μ hmem) := by
  obtain ⟨ι, e, f, σ, _, he, hf, hσ_pos, hσ_tendsto, hsum, hrearr⟩ :=
    hcomp.exists_orthonormal_hasSum_rankOne
  obtain ⟨e_idx, he_idx⟩ := exists_svd_equiv hσ_pos hσ_tendsto
    (fun n ↦ (rkhsSingVal_def H μ hmem n).trans (hrearr n)) lt_rkhsEffRank_iff
  refine ⟨e ∘ e_idx, f ∘ e_idx, he.comp _ e_idx.injective, hf.comp _ e_idx.injective, ?_⟩
  rw [← Equiv.hasSum_iff e_idx] at hsum
  refine hsum.congr_fun fun k ↦ congrArg (fun r : ℝ ↦
    (r : ℂ) • InnerProductSpace.rankOne ℂ (f (e_idx k)) (e (e_idx k))) (he_idx k).symm

variable (H μ hmem)

/-- Ordered right singular vectors $v_k = \sigma_k b_k \in H$ of `rkhsToLpCLM H μ hmem`
(equal to `0` for `k ≥ rkhsEffRank H μ hmem`), orthonormal on `{k // (k : ℕ∞) < M}`. -/
noncomputable def rkhsRightSingVec
    (hcomp : IsCompactOperator (rkhsToLpCLM H μ hmem)) (k : ℕ) : H :=
  if hk : (k : ℕ∞) < rkhsEffRank H μ hmem then (exists_ordered_svd hcomp).choose ⟨k, hk⟩ else 0

/-- Ordered left singular vectors $b_k = \sigma_k^{-1} v_k \in H$ of `rkhsToLpCLM H μ hmem`
(equal to `0` for `k ≥ rkhsEffRank H μ hmem`), orthonormal in $L^2(\mu)$ on `{k // k < M}`. -/
noncomputable def rkhsLeftSingVec
    (hcomp : IsCompactOperator (rkhsToLpCLM H μ hmem)) (k : ℕ) : H :=
  if (k : ℕ∞) < rkhsEffRank H μ hmem then
    ((rkhsSingVal H μ hmem k)⁻¹ : ℂ) • rkhsRightSingVec H μ hmem hcomp k
  else 0

variable {H μ hmem}

theorem rkhsRightSingVec_eq_zero_of_le (hcomp : IsCompactOperator (rkhsToLpCLM H μ hmem))
    {k : ℕ} (hk : rkhsEffRank H μ hmem ≤ k) : rkhsRightSingVec H μ hmem hcomp k = 0 :=
  dite_eq_right hk.not_gt

theorem rkhsLeftSingVec_eq_zero_of_le (hcomp : IsCompactOperator (rkhsToLpCLM H μ hmem))
    {k : ℕ} (hk : rkhsEffRank H μ hmem ≤ k) : rkhsLeftSingVec H μ hmem hcomp k = 0 :=
  ite_eq_right hk.not_gt

theorem rkhsLeftSingVec_eq_inv_smul_rightSingVec
    (hcomp : IsCompactOperator (rkhsToLpCLM H μ hmem)) {k : ℕ}
    (hk : (k : ℕ∞) < rkhsEffRank H μ hmem) :
    rkhsLeftSingVec H μ hmem hcomp k =
      ((rkhsSingVal H μ hmem k)⁻¹ : ℂ) • rkhsRightSingVec H μ hmem hcomp k :=
  ite_eq_left hk

theorem rkhsRightSingVec_eq_smul_leftSingVec
    (hcomp : IsCompactOperator (rkhsToLpCLM H μ hmem)) {k : ℕ}
    (hk : (k : ℕ∞) < rkhsEffRank H μ hmem) :
    rkhsRightSingVec H μ hmem hcomp k =
      (rkhsSingVal H μ hmem k : ℂ) • rkhsLeftSingVec H μ hmem hcomp k := by
  have hpos : (rkhsSingVal H μ hmem k : ℂ) ≠ 0 := by
    exact_mod_cast ((lt_rkhsEffRank_iff k).mp hk).ne'
  rw [rkhsLeftSingVec_eq_inv_smul_rightSingVec hcomp hk, smul_smul, mul_inv_cancel₀ hpos, one_smul]

theorem orthonormal_rkhsRightSingVec (hcomp : IsCompactOperator (rkhsToLpCLM H μ hmem)) :
    Orthonormal ℂ (fun k : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem} ↦
      rkhsRightSingVec H μ hmem hcomp k.1) := by
  have hv := (exists_ordered_svd hcomp).choose_spec.choose_spec.1
  exact ⟨fun k ↦ by simpa [rkhsRightSingVec, dite_eq_left k.2] using hv.1 k,
    fun i j hij ↦ by
      simpa [rkhsRightSingVec, dite_eq_left i.2, dite_eq_left j.2] using hv.2 hij⟩

private lemma rkhsToLpCLM_rightSingVec_eq_spec
    (hcomp : IsCompactOperator (rkhsToLpCLM H μ hmem))
    (k : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem}) :
    rkhsToLpCLM H μ hmem (rkhsRightSingVec H μ hmem hcomp k.1) =
      (rkhsSingVal H μ hmem k.1 : ℂ) • (exists_ordered_svd hcomp).choose_spec.choose k := by
  classical
  have hv := (exists_ordered_svd hcomp).choose_spec.choose_spec.1
  have hsum := (exists_ordered_svd hcomp).choose_spec.choose_spec.2.2
  have happly := (ContinuousLinearMap.apply ℂ (Lp ℂ 2 μ)
    ((exists_ordered_svd hcomp).choose k)).hasSum hsum
  simp only [ContinuousLinearMap.apply_apply] at happly
  have hcongr : (fun j : {j : ℕ // (j : ℕ∞) < rkhsEffRank H μ hmem} ↦
      ((rkhsSingVal H μ hmem j.1 : ℂ) • InnerProductSpace.rankOne ℂ
        ((exists_ordered_svd hcomp).choose_spec.choose j)
        ((exists_ordered_svd hcomp).choose j)) ((exists_ordered_svd hcomp).choose k)) =
      fun j ↦ if j = k then
        (rkhsSingVal H μ hmem k.1 : ℂ) • (exists_ordered_svd hcomp).choose_spec.choose k
      else 0 := by
    ext1 j
    rw [smul_apply, InnerProductSpace.rankOne_apply]
    by_cases hjk : j = k
    · subst hjk
      rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, hv.norm_eq_one j]; simp
    · rw [ite_eq_right hjk, hv.inner_eq_zero hjk, zero_smul, smul_zero]
  rw [hcongr] at happly
  rw [rkhsRightSingVec, dite_eq_left k.2]
  exact happly.unique (hasSum_ite_eq k _)

theorem orthonormal_rkhsToLpCLM_leftSingVec (hcomp : IsCompactOperator (rkhsToLpCLM H μ hmem)) :
    Orthonormal ℂ (fun k : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem} ↦
      rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp k.1)) := by
  have hw := (exists_ordered_svd hcomp).choose_spec.choose_spec.2.1
  have heq (k : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem}) :
      rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp k.1) =
        (exists_ordered_svd hcomp).choose_spec.choose k := by
    have hpos : (rkhsSingVal H μ hmem k.1 : ℂ) ≠ 0 := by
      exact_mod_cast ((lt_rkhsEffRank_iff k.1).mp k.2).ne'
    rw [rkhsLeftSingVec_eq_inv_smul_rightSingVec hcomp k.2, map_smul,
      rkhsToLpCLM_rightSingVec_eq_spec hcomp k, smul_smul, inv_mul_cancel₀ hpos, one_smul]
  exact ⟨fun k ↦ by dsimp only; rw [heq k]; exact hw.1 k,
    fun i j hij ↦ by dsimp only; rw [heq i, heq j]; exact hw.2 hij⟩

theorem rkhsToLpCLM_rightSingVec (hcomp : IsCompactOperator (rkhsToLpCLM H μ hmem))
    {k : ℕ} (hk : (k : ℕ∞) < rkhsEffRank H μ hmem) :
    rkhsToLpCLM H μ hmem (rkhsRightSingVec H μ hmem hcomp k) =
      (rkhsSingVal H μ hmem k : ℂ) •
        rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp k) := by
  rw [rkhsRightSingVec_eq_smul_leftSingVec hcomp hk, map_smul]

theorem hasSum_rkhsToLpCLM_rankOne (hcomp : IsCompactOperator (rkhsToLpCLM H μ hmem)) :
    HasSum (fun k : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem} ↦
        (rkhsSingVal H μ hmem k.1 : ℂ) • InnerProductSpace.rankOne ℂ
          (rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp k.1))
          (rkhsRightSingVec H μ hmem hcomp k.1))
      (rkhsToLpCLM H μ hmem) := by
  refine (exists_ordered_svd hcomp).choose_spec.choose_spec.2.2.congr_fun fun k ↦ ?_
  have hpos : (rkhsSingVal H μ hmem k.1 : ℂ) ≠ 0 := by
    exact_mod_cast ((lt_rkhsEffRank_iff k.1).mp k.2).ne'
  have hw_eq : (exists_ordered_svd hcomp).choose_spec.choose k =
      rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp k.1) := by
    rw [rkhsLeftSingVec_eq_inv_smul_rightSingVec hcomp k.2, map_smul,
      rkhsToLpCLM_rightSingVec_eq_spec hcomp k, smul_smul, inv_mul_cancel₀ hpos, one_smul]
  have hv_eq : (exists_ordered_svd hcomp).choose k = rkhsRightSingVec H μ hmem hcomp k.1 := by
    rw [rkhsRightSingVec, dite_eq_left k.2]
  rw [hw_eq, hv_eq]

/-- Fundamental SVD adjoint relation $\langle b_k, f \rangle_{L^2} =
\sigma_k^2 \langle b_k, f \rangle_H$ for `(k : ℕ∞) < rkhsEffRank H μ hmem`. -/
theorem inner_rkhsToLpCLM_leftSingVec_right
    (hcomp : IsCompactOperator (rkhsToLpCLM H μ hmem)) {k : ℕ}
    (hk : (k : ℕ∞) < rkhsEffRank H μ hmem) (f : H) :
    ⟪rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp k), rkhsToLpCLM H μ hmem f⟫_ℂ =
      ((rkhsSingVal H μ hmem k ^ 2 : ℝ) : ℂ) * ⟪rkhsLeftSingVec H μ hmem hcomp k, f⟫_ℂ := by
  classical
  let ι := rkhsToLpCLM H μ hmem; let b := rkhsLeftSingVec H μ hmem hcomp
  let v := rkhsRightSingVec H μ hmem hcomp
  let k0 : {j : ℕ // (j : ℕ∞) < rkhsEffRank H μ hmem} := ⟨k, hk⟩
  have hsum_f : HasSum (fun j : {j : ℕ // (j : ℕ∞) < rkhsEffRank H μ hmem} ↦
      ((rkhsSingVal H μ hmem j.1 : ℂ) * ⟪v j.1, f⟫_ℂ) • ι (b j.1)) (ι f) := by
    simpa only [ContinuousLinearMap.apply_apply, smul_apply,
      InnerProductSpace.rankOne_apply, smul_smul] using
      (ContinuousLinearMap.apply ℂ (Lp ℂ 2 μ) f).hasSum (hasSum_rkhsToLpCLM_rankOne hcomp)
  have hinner := (innerSL ℂ (ι (b k))).hasSum hsum_f
  have horth := orthonormal_rkhsToLpCLM_leftSingVec hcomp
  have hcongr : (fun j : {j : ℕ // (j : ℕ∞) < rkhsEffRank H μ hmem} ↦
      (innerSL ℂ (ι (b k))) (((rkhsSingVal H μ hmem j.1 : ℂ) * ⟪v j.1, f⟫_ℂ) • ι (b j.1))) =
      fun j ↦ if j = k0 then ((rkhsSingVal H μ hmem k : ℂ) * ⟪v k, f⟫_ℂ) else 0 := by
    ext1 j; simp only [innerSL_apply_apply, inner_smul_right]
    by_cases hjk : j = k0
    · have hn : ⟪ι (b k), ι (b k)⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, horth.norm_eq_one k0]; simp
      rw [hjk, show k0.1 = k from rfl, hn, mul_one, ite_eq_left rfl]
    · rw [horth.inner_eq_zero (fun h ↦ hjk h.symm), mul_zero, ite_eq_right hjk]
  rw [hcongr] at hinner
  have hval : ⟪ι (b k), ι f⟫_ℂ = (rkhsSingVal H μ hmem k : ℂ) * ⟪v k, f⟫_ℂ :=
    hinner.unique (hasSum_ite_eq k0 _)
  rw [hval, show v k = (rkhsSingVal H μ hmem k : ℂ) • b k from
    rkhsRightSingVec_eq_smul_leftSingVec hcomp hk, inner_smul_left,
    Complex.conj_ofReal, ← mul_assoc]
  push_cast; ring

theorem inner_rkhsToLpCLM_leftSingVec_left
    (hcomp : IsCompactOperator (rkhsToLpCLM H μ hmem)) {k : ℕ}
    (hk : (k : ℕ∞) < rkhsEffRank H μ hmem) (f : H) :
    ⟪rkhsToLpCLM H μ hmem f, rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp k)⟫_ℂ =
      ((rkhsSingVal H μ hmem k ^ 2 : ℝ) : ℂ) * ⟪f, rkhsLeftSingVec H μ hmem hcomp k⟫_ℂ := by
  rw [← inner_conj_symm, inner_rkhsToLpCLM_leftSingVec_right hcomp hk f, map_mul,
    Complex.conj_ofReal, inner_conj_symm]

theorem inner_rkhsToLpCLM_leftSingVec_eq_inner_smul
    (hcomp : IsCompactOperator (rkhsToLpCLM H μ hmem)) {k : ℕ}
    (hk : (k : ℕ∞) < rkhsEffRank H μ hmem) (f : H) :
    ⟪rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp k), rkhsToLpCLM H μ hmem f⟫_ℂ =
      ⟪((rkhsSingVal H μ hmem k ^ 2 : ℝ) : ℂ) • rkhsLeftSingVec H μ hmem hcomp k, f⟫_ℂ := by
  rw [inner_smul_left, Complex.conj_ofReal, inner_rkhsToLpCLM_leftSingVec_right hcomp hk f]

theorem inner_rkhsToLpCLM_leftSingVec_eq_singVal_mul_inner_right
    (hcomp : IsCompactOperator (rkhsToLpCLM H μ hmem)) {k : ℕ}
    (hk : (k : ℕ∞) < rkhsEffRank H μ hmem) (f : H) :
    ⟪rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp k), rkhsToLpCLM H μ hmem f⟫_ℂ =
      (rkhsSingVal H μ hmem k : ℂ) * ⟪rkhsRightSingVec H μ hmem hcomp k, f⟫_ℂ := by
  rw [rkhsRightSingVec_eq_smul_leftSingVec hcomp hk, inner_smul_left, Complex.conj_ofReal,
    ← mul_assoc, inner_rkhsToLpCLM_leftSingVec_right hcomp hk f]
  push_cast; ring

/-- Expansion of `rkhsToLpCLM H μ hmem f` in the $L^2(\mu)$-orthonormal system `(b_k)`. -/
theorem hasSum_rkhsToLpCLM_apply (hcomp : IsCompactOperator (rkhsToLpCLM H μ hmem)) (f : H) :
    HasSum (fun k : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem} ↦
        ⟪rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp k.1),
            rkhsToLpCLM H μ hmem f⟫_ℂ •
          rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp k.1))
      (rkhsToLpCLM H μ hmem f) := by
  refine ((ContinuousLinearMap.apply ℂ (Lp ℂ 2 μ) f).hasSum
    (hasSum_rkhsToLpCLM_rankOne hcomp)).congr_fun fun k ↦ ?_
  simp only [ContinuousLinearMap.apply_apply, smul_apply, InnerProductSpace.rankOne_apply,
    smul_smul, inner_rkhsToLpCLM_leftSingVec_eq_singVal_mul_inner_right hcomp k.2 f]

/-- Parseval identity for `‖rkhsToLpCLM H μ hmem f‖²` in terms of `⟪ι (b_k), ι f⟫`. -/
theorem hasSum_norm_sq_rkhsToLpCLM_apply
    (hcomp : IsCompactOperator (rkhsToLpCLM H μ hmem)) (f : H) :
    HasSum (fun k : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem} ↦
        ‖⟪rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp k.1),
          rkhsToLpCLM H μ hmem f⟫_ℂ‖ ^ 2)
      (‖rkhsToLpCLM H μ hmem f‖ ^ 2) := by
  have horth := orthonormal_rkhsToLpCLM_leftSingVec hcomp
  have hpair : Pairwise fun i j : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem} ↦
      ⟪⟪rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp i.1),
          rkhsToLpCLM H μ hmem f⟫_ℂ •
          rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp i.1),
        ⟪rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp j.1),
          rkhsToLpCLM H μ hmem f⟫_ℂ •
          rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp j.1)⟫_ℂ = 0 :=
    fun i j hij ↦ by
      simp only [inner_smul_left, inner_smul_right, horth.inner_eq_zero hij, mul_zero]
  refine (TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero hpair
    (hasSum_rkhsToLpCLM_apply hcomp f)).congr_fun fun k ↦ ?_
  rw [norm_smul, horth.norm_eq_one k, mul_one]

theorem rkhsRightSingVec_mem_orthogonal_ker
    (hcomp : IsCompactOperator (rkhsToLpCLM H μ hmem)) {k : ℕ}
    (hk : (k : ℕ∞) < rkhsEffRank H μ hmem) :
    rkhsRightSingVec H μ hmem hcomp k ∈ (rkhsToLpCLM H μ hmem).kerᗮ := by
  intro g hg
  have hzero : (rkhsSingVal H μ hmem k : ℂ) * ⟪rkhsRightSingVec H μ hmem hcomp k, g⟫_ℂ = 0 := by
    rw [← inner_rkhsToLpCLM_leftSingVec_eq_singVal_mul_inner_right hcomp hk g,
      ContinuousLinearMap.apply_val_ker _ ⟨g, hg⟩, inner_zero_right]
  have hσ : (rkhsSingVal H μ hmem k : ℂ) ≠ 0 := by
    exact_mod_cast ((lt_rkhsEffRank_iff k).mp hk).ne'
  rw [← inner_conj_symm, (mul_eq_zero.mp hzero).resolve_left hσ, map_zero]

private lemma mem_ker_of_forall_inner_rightSingVec_eq_zero
    (hcomp : IsCompactOperator (rkhsToLpCLM H μ hmem)) {g : H}
    (hg : ∀ k : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem},
      ⟪rkhsRightSingVec H μ hmem hcomp k.1, g⟫_ℂ = 0) :
    g ∈ (rkhsToLpCLM H μ hmem).ker := by
  have hsum := (ContinuousLinearMap.apply ℂ (Lp ℂ 2 μ) g).hasSum
    (hasSum_rkhsToLpCLM_rankOne hcomp)
  have hzero : HasSum
      (fun _ : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem} ↦ (0 : Lp ℂ 2 μ))
      (rkhsToLpCLM H μ hmem g) := hsum.congr_fun fun k ↦ by simp [hg k]
  exact hzero.unique hasSum_zero

/-- The closed span of `{rkhsRightSingVec k | k < M}` equals `(ker (rkhsToLpCLM H μ hmem))ᗮ`. -/
theorem topologicalClosure_span_rkhsRightSingVec
    (hcomp : IsCompactOperator (rkhsToLpCLM H μ hmem)) :
    (Submodule.span ℂ
        (Set.range fun k : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem} ↦
          rkhsRightSingVec H μ hmem hcomp k.1)).topologicalClosure =
      (rkhsToLpCLM H μ hmem).kerᗮ := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  refine congrArg Submodule.orthogonal (le_antisymm ?_ ?_)
  · intro g hg
    exact mem_ker_of_forall_inner_rightSingVec_eq_zero hcomp fun k ↦
      (Submodule.mem_orthogonal _ _).mp hg _ (Submodule.subset_span ⟨k, rfl⟩)
  · intro g hg
    rw [Submodule.mem_orthogonal]
    intro v hv
    refine Submodule.span_induction (fun _ ⟨k, hk⟩ ↦ ?_) (inner_zero_left _)
      (fun _ _ _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun c _ _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hv
    rw [← hk, ← inner_conj_symm, rkhsRightSingVec_mem_orthogonal_ker hcomp k.2 g hg, map_zero]

/-- Every vector in `(ker (rkhsToLpCLM H μ hmem))ᗮ` expands unconditionally in the right singular
vectors `(rkhsRightSingVec k)_{k < M}`. -/
theorem hasSum_rkhsRightSingVec_of_mem_orthogonal_ker
    (hcomp : IsCompactOperator (rkhsToLpCLM H μ hmem)) {g : H}
    (hg : g ∈ (rkhsToLpCLM H μ hmem).kerᗮ) :
    HasSum
      (fun k : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem} ↦
        ⟪rkhsRightSingVec H μ hmem hcomp k.1, g⟫_ℂ • rkhsRightSingVec H μ hmem hcomp k.1) g := by
  let v : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem} → (rkhsToLpCLM H μ hmem).kerᗮ :=
    fun k ↦ ⟨rkhsRightSingVec H μ hmem hcomp k.1, rkhsRightSingVec_mem_orthogonal_ker hcomp k.2⟩
  have hv : Orthonormal ℂ v := orthonormal_rkhsRightSingVec hcomp
  have horth_bot : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; rintro ⟨x, hx⟩ hperp
    have hker := mem_ker_of_forall_inner_rightSingVec_eq_zero hcomp fun k ↦ by
      simpa [v] using (Submodule.mem_orthogonal _ _).mp hperp _ (Submodule.subset_span ⟨k, rfl⟩)
    exact Subtype.ext ((Submodule.mem_bot ℂ).mp
      ((rkhsToLpCLM H μ hmem).ker.inf_orthogonal_eq_bot ▸ ⟨hker, hx⟩))
  let b := HilbertBasis.mkOfOrthogonalEqBot hv horth_bot
  refine (((rkhsToLpCLM H μ hmem).kerᗮ.subtypeL).hasSum
    (b.hasSum_repr ⟨g, hg⟩)).congr_fun fun k ↦ ?_
  have hcoe : (b k : H) = rkhsRightSingVec H μ hmem hcomp k.1 :=
    congrArg Subtype.val (congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hv horth_bot) k)
  simp only [Submodule.coe_subtypeL, Submodule.subtype_apply, SetLike.val_smul,
    b.repr_apply_apply, Submodule.coe_inner, hcoe]

end OrderedSVD

section NullExcisedAndFourier

variable (H : Type*) {D : Type*} {mD : MeasurableSpace D} (μ : Measure D)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
  [RKHS ℂ H D ℂ] (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ)

/-- Existence of a full-measure subdomain `D₀ : Set D` on which every element of
`(rkhsToLpCLM H μ hmem).ker` vanishes pointwise. -/
theorem exists_ker_basis_and_null_set :
    ∃ D₀ : Set D, μ D₀ᶜ = 0 ∧ ∀ g ∈ (rkhsToLpCLM H μ hmem).ker, ∀ x ∈ D₀, g x = 0 := by
  let K := (rkhsToLpCLM H μ hmem).ker
  obtain ⟨w, u, hw, _⟩ := exists_countable_hilbertBasis K
  refine ⟨(⋃ j : w, {x : D | (u j : H) x ≠ 0})ᶜ, ?_, ?_⟩
  · rw [compl_compl]
    have hcw : Countable w := hw
    refine measure_iUnion_null fun j ↦ ?_
    have hj_ker : rkhsToLpCLM H μ hmem (u j : H) = 0 := (u j).2
    have hae : ((u j : H) : D → ℂ) =ᵐ[μ] 0 := by
      filter_upwards [rkhsToLpCLM_coeFn_ae H μ hmem (u j : H),
        Lp.coeFn_zero ℂ 2 μ] with x hx hz
      rw [← hx, hj_ker, hz, Pi.zero_apply]
    exact ae_iff.mp hae
  · intro g hg x hx
    have hx_zero : ∀ j : w, (u j : H) x = 0 := fun j ↦ by
      by_contra hne; exact hx (Set.mem_iUnion.mpr ⟨j, hne⟩)
    have hsum := ((RKHS.eval H x).comp K.subtypeL).hasSum (u.hasSum_repr ⟨g, hg⟩)
    rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, RKHS.eval_apply] at hsum
    have hzero : HasSum (fun _ : w ↦ (0 : ℂ)) (g x) :=
      hsum.congr_fun fun j ↦ by simp [hx_zero j]
    exact hzero.unique hasSum_zero

/-- The full-measure subdomain $D_0 \subseteq D$ (`μ D₀ᶜ = 0`) on which every element of
`ker (rkhsToLpCLM H μ hmem)` vanishes pointwise. -/
noncomputable def rkhsNullExcised : Set D := (exists_ker_basis_and_null_set H μ hmem).choose

variable {H μ hmem}

theorem measure_compl_rkhsNullExcised : μ (rkhsNullExcised H μ hmem)ᶜ = 0 :=
  (exists_ker_basis_and_null_set H μ hmem).choose_spec.1

theorem apply_eq_zero_of_mem_ker_of_mem_rkhsNullExcised
    {g : H} (hg : g ∈ (rkhsToLpCLM H μ hmem).ker)
    {x : D} (hx : x ∈ rkhsNullExcised H μ hmem) : g x = 0 :=
  (exists_ker_basis_and_null_set H μ hmem).choose_spec.2 g hg x hx

/-- For every `x ∈ D₀`, the reproducing kernel function `RKHS.kerFun H x 1` lies in `(ker ι)ᗮ`. -/
theorem kerFun_mem_orthogonal_ker_of_mem_rkhsNullExcised
    {x : D} (hx : x ∈ rkhsNullExcised H μ hmem) :
    RKHS.kerFun H x 1 ∈ (rkhsToLpCLM H μ hmem).kerᗮ := by
  intro g hg
  rw [RKHS.inner_kerFun, apply_eq_zero_of_mem_ker_of_mem_rkhsNullExcised hg hx]; simp

theorem nonempty_rkhsNullExcised_of_pos_effRank
    (hpos : 0 < rkhsEffRank H μ hmem) : (rkhsNullExcised H μ hmem).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have huniv : μ Set.univ = 0 := by
    simpa [hempty] using measure_compl_rkhsNullExcised (H := H) (μ := μ) (hmem := hmem)
  have hsub : Subsingleton (Lp ℂ 2 μ) :=
    ⟨fun a b ↦ Lp.ext (measure_mono_null (Set.subset_univ _) huniv)⟩
  have hzero : rkhsToLpCLM H μ hmem = 0 := by ext1 f; exact hsub.elim _ _
  rw [rkhsEffRank_eq_zero_iff.mpr hzero] at hpos
  exact lt_irrefl 0 hpos

/-- Pointwise Fourier expansion `\eqref{eq:Fourier-series}` on $D_0$: for all `f : H` and
`x ∈ rkhsNullExcised H μ hmem`, `f x = ∑' k, ⟪ι (b_k), ι f⟫ * b_k x`. -/
theorem hasSum_fourierSeries_of_mem_rkhsNullExcised
    (hcomp : IsCompactOperator (rkhsToLpCLM H μ hmem)) (f : H) {x : D}
    (hx : x ∈ rkhsNullExcised H μ hmem) :
    HasSum (fun k : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem} ↦
        ⟪rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp k.1),
          rkhsToLpCLM H μ hmem f⟫_ℂ * rkhsLeftSingVec H μ hmem hcomp k.1 x)
      (f x) := by
  have hsum := (RCLike.hasSum_conj' ℂ).mpr ((innerSL ℂ f).hasSum
    (hasSum_rkhsRightSingVec_of_mem_orthogonal_ker hcomp
      (kerFun_mem_orthogonal_ker_of_mem_rkhsNullExcised hx)))
  rw [innerSL_apply_apply, RKHS.inner_kerFun, RCLike.inner_apply, one_mul,
    starRingEnd_self_apply] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [innerSL_apply_apply, inner_smul_right, map_mul, RKHS.inner_kerFun, RCLike.inner_apply,
    one_mul, starRingEnd_self_apply, inner_conj_symm,
    rkhsRightSingVec_eq_smul_leftSingVec hcomp k.2, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
    inner_smul_left, Complex.conj_ofReal, inner_rkhsToLpCLM_leftSingVec_right hcomp k.2 f]
  push_cast; ring

/-- Pointwise kernel expansion $K(x, y) = \sum_{k < M} \sigma_k^2 b_k(x) \overline{b_k(y)}$ for all
`x, y ∈ rkhsNullExcised H μ hmem`. -/
theorem hasSum_kernel_of_mem_rkhsNullExcised
    (hcomp : IsCompactOperator (rkhsToLpCLM H μ hmem)) {x y : D}
    (_hx : x ∈ rkhsNullExcised H μ hmem) (hy : y ∈ rkhsNullExcised H μ hmem) :
    HasSum (fun k : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem} ↦
        ((rkhsSingVal H μ hmem k.1 ^ 2 : ℝ) : ℂ) *
          rkhsLeftSingVec H μ hmem hcomp k.1 x * star (rkhsLeftSingVec H μ hmem hcomp k.1 y))
      (RKHS.kernel H x y 1) := by
  have hsum := (RKHS.eval H x).hasSum
    (hasSum_rkhsRightSingVec_of_mem_orthogonal_ker hcomp
      (kerFun_mem_orthogonal_ker_of_mem_rkhsNullExcised hy))
  rw [RKHS.eval_apply, RKHS.kerFun_apply] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [RKHS.eval_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
    rkhsRightSingVec_eq_smul_leftSingVec hcomp k.2, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
    inner_smul_left, Complex.conj_ofReal, RKHS.inner_kerFun, RCLike.inner_apply, one_mul,
    Complex.star_def]
  push_cast; ring

/-- Pointwise diagonal kernel expansion
$\mathrm{Re}\, K(x, x)(1) = \sum_{k < M} \sigma_k^2 \|b_k(x)\|^2$ for `x ∈ D₀`. -/
theorem hasSum_kernel_diag_of_mem_rkhsNullExcised
    (hcomp : IsCompactOperator (rkhsToLpCLM H μ hmem)) {x : D}
    (hx : x ∈ rkhsNullExcised H μ hmem) :
    HasSum (fun k : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem} ↦
        rkhsSingVal H μ hmem k.1 ^ 2 * ‖rkhsLeftSingVec H μ hmem hcomp k.1 x‖ ^ 2)
      (RCLike.re (RKHS.kernel H x x 1)) := by
  refine (Complex.reCLM.hasSum (hasSum_kernel_of_mem_rkhsNullExcised hcomp hx hx)).congr_fun
    fun k ↦ ?_
  have hmul : rkhsLeftSingVec H μ hmem hcomp k.1 x *
      star (rkhsLeftSingVec H μ hmem hcomp k.1 x) =
      ((‖rkhsLeftSingVec H μ hmem hcomp k.1 x‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, mul_comm, RCLike.conj_mul]; norm_cast
  rw [Complex.reCLM_apply, mul_assoc, hmul]; norm_cast

theorem tsum_kernel_diag_of_mem_rkhsNullExcised
    (hcomp : IsCompactOperator (rkhsToLpCLM H μ hmem)) {x : D}
    (hx : x ∈ rkhsNullExcised H μ hmem) :
    ∑' k : {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem},
        rkhsSingVal H μ hmem k.1 ^ 2 * ‖rkhsLeftSingVec H μ hmem hcomp k.1 x‖ ^ 2 =
      RCLike.re (RKHS.kernel H x x 1) :=
  (hasSum_kernel_diag_of_mem_rkhsNullExcised hcomp hx).tsum_eq

end NullExcisedAndFourier

section Projections

private lemma inner_orthSum_of_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {M : ℕ∞} {u : ℕ → E}
    (hu : Orthonormal ℂ fun k : {k : ℕ // (k : ℕ∞) < M} ↦ u k.1)
    (m : ℕ) (x : E) {k : ℕ} (hk : (k : ℕ∞) < M) :
    ⟪u k, ∑ j ∈ Finset.range m, if (j : ℕ∞) < M then ⟪u j, x⟫_ℂ • u j else 0⟫_ℂ =
      if k < m then ⟪u k, x⟫_ℂ else 0 := by
  classical
  rw [inner_sum]
  have hterm (j : ℕ) :
      ⟪u k, if (j : ℕ∞) < M then ⟪u j, x⟫_ℂ • u j else 0⟫_ℂ =
        if j = k then ⟪u k, x⟫_ℂ else 0 := by
    by_cases hjk : j = k
    · subst hjk
      rw [ite_eq_left hk, ite_eq_left rfl, inner_smul_right, inner_self_eq_norm_sq_to_K,
        hu.norm_eq_one ⟨j, hk⟩]; simp
    · rw [ite_eq_right hjk]; split_ifs with hj
      · have hne : (⟨k, hk⟩ : {i : ℕ // (i : ℕ∞) < M}) ≠ ⟨j, hj⟩ :=
          fun h ↦ hjk (congrArg Subtype.val h).symm
        rw [inner_smul_right, hu.inner_eq_zero hne, mul_zero]
      · exact inner_zero_right _
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_range]

private lemma orthProj_norm_facts {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {M : ℕ∞} {u : ℕ → E}
    (hu : Orthonormal ℂ fun k : {k : ℕ // (k : ℕ∞) < M} ↦ u k.1) (m : ℕ) (x : E) :
    let p := ∑ j ∈ Finset.range m, if (j : ℕ∞) < M then ⟪u j, x⟫_ℂ • u j else 0
    ⟪p, x - p⟫_ℂ = 0 ∧ ‖p‖ ^ 2 + ‖x - p‖ ^ 2 = ‖x‖ ^ 2 ∧ ‖p‖ ≤ ‖x‖ ∧ ‖x - p‖ ≤ ‖x‖ := by
  intro p
  have hperp : ⟪p, x - p⟫_ℂ = 0 := by
    rw [show p = _ from rfl, sum_inner]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    split_ifs with hkM
    · rw [inner_smul_left, inner_sub_right, inner_orthSum_of_orthonormal hu m x hkM,
        ite_eq_left (Finset.mem_range.mp hk), sub_self, mul_zero]
    · simp
  have hpyth : ‖p‖ ^ 2 + ‖x - p‖ ^ 2 = ‖x‖ ^ 2 := by
    have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero p (x - p) hperp
    rw [add_sub_cancel, ← sq, ← sq, ← sq] at hadd; exact hadd.symm
  exact ⟨hperp, hpyth,
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
      (by nlinarith [hpyth, sq_nonneg ‖x - p‖]),
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
      (by nlinarith [hpyth, sq_nonneg ‖p‖])⟩

private lemma hasSum_tail_of_lt {α : Type*} [AddCommMonoid α] [TopologicalSpace α] {M : ℕ∞}
    {m : ℕ} {f : {k : ℕ // (k : ℕ∞) < M} → α} {a : α} (hs : HasSum f a)
    (hzero : ∀ k, k.1 < m → f k = 0) :
    HasSum (fun k : {k : ℕ // m ≤ k ∧ (k : ℕ∞) < M} ↦ f ⟨k.1, k.2.2⟩) a := by
  let g : {k : ℕ // m ≤ k ∧ (k : ℕ∞) < M} → {k : ℕ // (k : ℕ∞) < M} := fun k ↦ ⟨k.1, k.2.2⟩
  refine (Function.Injective.hasSum_iff (f := f) (g := g)
    (fun (_ _ : {k : ℕ // m ≤ k ∧ (k : ℕ∞) < M}) (h : g _ = g _) ↦
      Subtype.ext (congrArg (fun z : {k : ℕ // (k : ℕ∞) < M} ↦ z.1) h))
    fun k hk ↦ hzero k ?_).mpr hs
  by_contra! hge; exact hk ⟨⟨k.1, hge, k.2⟩, rfl⟩

variable (H : Type*) {D : Type*} {mD : MeasurableSpace D} (μ : Measure D)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H D ℂ]
  (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ) (hcomp : IsCompactOperator (rkhsToLpCLM H μ hmem))

/-- The rank-at-most-`m` spectral projection $P_m \colon H \to H$ onto
$\mathrm{span}\{b_k : k < \min(m, M)\}$. -/
noncomputable def rkhsProj (m : ℕ) : H →L[ℂ] H :=
  ∑ k ∈ Finset.range m, if (k : ℕ∞) < rkhsEffRank H μ hmem then
    InnerProductSpace.rankOne ℂ
      (rkhsRightSingVec H μ hmem hcomp k) (rkhsRightSingVec H μ hmem hcomp k) else 0

theorem rkhsProj_def (m : ℕ) :
    rkhsProj H μ hmem hcomp m = ∑ k ∈ Finset.range m,
      if (k : ℕ∞) < rkhsEffRank H μ hmem then InnerProductSpace.rankOne ℂ
        (rkhsRightSingVec H μ hmem hcomp k) (rkhsRightSingVec H μ hmem hcomp k) else 0 := rfl

/-- The rank-at-most-`m` $L^2(\mu)$-orthogonal projection onto
$V_m = \mathrm{span}\{b_k : k < \min(m, M)\}$ in `Lp ℂ 2 μ`. -/
noncomputable def rkhsProjL2 (m : ℕ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  ∑ k ∈ Finset.range m, if (k : ℕ∞) < rkhsEffRank H μ hmem then InnerProductSpace.rankOne ℂ
    (rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp k))
    (rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp k)) else 0

theorem rkhsProjL2_def (m : ℕ) :
    rkhsProjL2 H μ hmem hcomp m = ∑ k ∈ Finset.range m,
      if (k : ℕ∞) < rkhsEffRank H μ hmem then InnerProductSpace.rankOne ℂ
        (rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp k))
        (rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp k)) else 0 := rfl

variable {H μ hmem hcomp}

@[simp]
theorem rkhsProj_apply (m : ℕ) (f : H) :
    rkhsProj H μ hmem hcomp m f = ∑ k ∈ Finset.range m,
      if (k : ℕ∞) < rkhsEffRank H μ hmem then
        ⟪rkhsRightSingVec H μ hmem hcomp k, f⟫_ℂ • rkhsRightSingVec H μ hmem hcomp k else 0 := by
  simp only [rkhsProj_def, sum_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> simp

@[simp]
theorem rkhsProjL2_apply (m : ℕ) (g : Lp ℂ 2 μ) :
    rkhsProjL2 H μ hmem hcomp m g = ∑ k ∈ Finset.range m,
      if (k : ℕ∞) < rkhsEffRank H μ hmem then
        ⟪rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp k), g⟫_ℂ •
          rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp k) else 0 := by
  simp only [rkhsProjL2_def, sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp

theorem rkhsProj_apply_eval (m : ℕ) (f : H) (x : D) :
    (rkhsProj H μ hmem hcomp m f) x = ∑ k ∈ Finset.range m,
      if (k : ℕ∞) < rkhsEffRank H μ hmem then
        ⟪rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp k),
            rkhsToLpCLM H μ hmem f⟫_ℂ * rkhsLeftSingVec H μ hmem hcomp k x else 0 := by
  rw [rkhsProj_apply, ← RKHS.eval_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hk
  · rw [RKHS.eval_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
      rkhsRightSingVec_eq_smul_leftSingVec hcomp hk, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
      inner_smul_left, Complex.conj_ofReal, inner_rkhsToLpCLM_leftSingVec_right hcomp hk f]
    push_cast; ring
  · simp

theorem rkhsToLpCLM_rkhsProj (m : ℕ) (f : H) :
    rkhsToLpCLM H μ hmem (rkhsProj H μ hmem hcomp m f) =
      rkhsProjL2 H μ hmem hcomp m (rkhsToLpCLM H μ hmem f) := by
  rw [rkhsProj_apply, rkhsProjL2_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hk
  · rw [map_smul, rkhsToLpCLM_rightSingVec hcomp hk, smul_smul, mul_comm,
      inner_rkhsToLpCLM_leftSingVec_eq_singVal_mul_inner_right hcomp hk f]
  · simp

theorem rkhsProjL2_range_rank_le (m : ℕ) :
    Module.rank ℂ (LinearMap.range (rkhsProjL2 H μ hmem hcomp m).toLinearMap) ≤ m := by
  classical
  let V : Submodule ℂ (Lp ℂ 2 μ) := Submodule.span ℂ ((Finset.range m).image
    (fun k ↦ rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp k)) : Set (Lp ℂ 2 μ))
  have hle : LinearMap.range (rkhsProjL2 H μ hmem hcomp m).toLinearMap ≤ V := by
    rintro _ ⟨g, rfl⟩
    rw [ContinuousLinearMap.coe_coe, rkhsProjL2_apply]
    refine Submodule.sum_mem V fun k hk ↦ ?_; split_ifs
    · exact Submodule.smul_mem V _
        (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hk)))
    · exact V.zero_mem
  refine (Submodule.rank_mono hle).trans ((rank_span_finset_le _).trans ?_)
  exact_mod_cast (Finset.card_image_le.trans (by simp))

theorem inner_rkhsRightSingVec_rkhsProj (m : ℕ) (f : H) {k : ℕ}
    (hk : (k : ℕ∞) < rkhsEffRank H μ hmem) :
    ⟪rkhsRightSingVec H μ hmem hcomp k, rkhsProj H μ hmem hcomp m f⟫_ℂ =
      if k < m then ⟪rkhsRightSingVec H μ hmem hcomp k, f⟫_ℂ else 0 := by
  rw [rkhsProj_apply]
  exact inner_orthSum_of_orthonormal (orthonormal_rkhsRightSingVec hcomp) m f hk

theorem inner_rkhsProj_sub (m : ℕ) (f : H) :
    ⟪rkhsProj H μ hmem hcomp m f, f - rkhsProj H μ hmem hcomp m f⟫_ℂ = 0 := by
  rw [rkhsProj_apply]; exact (orthProj_norm_facts (orthonormal_rkhsRightSingVec hcomp) m f).1

theorem norm_sq_rkhsProj_add_sub (m : ℕ) (f : H) :
    ‖rkhsProj H μ hmem hcomp m f‖ ^ 2 + ‖f - rkhsProj H μ hmem hcomp m f‖ ^ 2 = ‖f‖ ^ 2 := by
  rw [rkhsProj_apply]; exact (orthProj_norm_facts (orthonormal_rkhsRightSingVec hcomp) m f).2.1

theorem norm_rkhsProj_le (m : ℕ) (f : H) : ‖rkhsProj H μ hmem hcomp m f‖ ≤ ‖f‖ := by
  rw [rkhsProj_apply]; exact (orthProj_norm_facts (orthonormal_rkhsRightSingVec hcomp) m f).2.2.1

theorem norm_sub_rkhsProj_le (m : ℕ) (f : H) : ‖f - rkhsProj H μ hmem hcomp m f‖ ≤ ‖f‖ := by
  rw [rkhsProj_apply]; exact (orthProj_norm_facts (orthonormal_rkhsRightSingVec hcomp) m f).2.2.2

theorem inner_rkhsToLpCLM_leftSingVec_rkhsProjL2 (m : ℕ) (g : Lp ℂ 2 μ) {k : ℕ}
    (hk : (k : ℕ∞) < rkhsEffRank H μ hmem) :
    ⟪rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp k), rkhsProjL2 H μ hmem hcomp m g⟫_ℂ =
      if k < m then ⟪rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp k), g⟫_ℂ else 0 := by
  rw [rkhsProjL2_apply]
  exact inner_orthSum_of_orthonormal (orthonormal_rkhsToLpCLM_leftSingVec hcomp) m g hk

theorem inner_rkhsProjL2_sub (m : ℕ) (g : Lp ℂ 2 μ) :
    ⟪rkhsProjL2 H μ hmem hcomp m g, g - rkhsProjL2 H μ hmem hcomp m g⟫_ℂ = 0 := by
  rw [rkhsProjL2_apply]
  exact (orthProj_norm_facts (orthonormal_rkhsToLpCLM_leftSingVec hcomp) m g).1

theorem norm_sq_rkhsProjL2_add_sub (m : ℕ) (g : Lp ℂ 2 μ) :
    ‖rkhsProjL2 H μ hmem hcomp m g‖ ^ 2 + ‖g - rkhsProjL2 H μ hmem hcomp m g‖ ^ 2 = ‖g‖ ^ 2 := by
  rw [rkhsProjL2_apply]
  exact (orthProj_norm_facts (orthonormal_rkhsToLpCLM_leftSingVec hcomp) m g).2.1

theorem norm_rkhsProjL2_le (m : ℕ) (g : Lp ℂ 2 μ) : ‖rkhsProjL2 H μ hmem hcomp m g‖ ≤ ‖g‖ := by
  rw [rkhsProjL2_apply]
  exact (orthProj_norm_facts (orthonormal_rkhsToLpCLM_leftSingVec hcomp) m g).2.2.1

theorem norm_sub_rkhsProjL2_le (m : ℕ) (g : Lp ℂ 2 μ) :
    ‖g - rkhsProjL2 H μ hmem hcomp m g‖ ≤ ‖g‖ := by
  rw [rkhsProjL2_apply]
  exact (orthProj_norm_facts (orthonormal_rkhsToLpCLM_leftSingVec hcomp) m g).2.2.2

theorem rkhsProj_idem (m : ℕ) (f : H) :
    rkhsProj H μ hmem hcomp m (rkhsProj H μ hmem hcomp m f) = rkhsProj H μ hmem hcomp m f := by
  rw [rkhsProj_apply, rkhsProj_apply]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  split_ifs with hkM
  · rw [← rkhsProj_apply, inner_rkhsRightSingVec_rkhsProj m f hkM,
      ite_eq_left (Finset.mem_range.mp hk)]
  · rfl

theorem rkhsProjL2_idem (m : ℕ) (g : Lp ℂ 2 μ) :
    rkhsProjL2 H μ hmem hcomp m (rkhsProjL2 H μ hmem hcomp m g) =
      rkhsProjL2 H μ hmem hcomp m g := by
  rw [rkhsProjL2_apply, rkhsProjL2_apply]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  split_ifs with hkM
  · rw [← rkhsProjL2_apply, inner_rkhsToLpCLM_leftSingVec_rkhsProjL2 m g hkM,
      ite_eq_left (Finset.mem_range.mp hk)]
  · rfl

theorem hasSum_norm_sq_rkhsToLpCLM_sub_rkhsProj (m : ℕ) (f : H) :
    HasSum (fun k : {k : ℕ // m ≤ k ∧ (k : ℕ∞) < rkhsEffRank H μ hmem} ↦
        rkhsSingVal H μ hmem k.1 ^ 2 * ‖⟪rkhsRightSingVec H μ hmem hcomp k.1, f⟫_ℂ‖ ^ 2)
      (‖rkhsToLpCLM H μ hmem (f - rkhsProj H μ hmem hcomp m f)‖ ^ 2) := by
  refine (hasSum_tail_of_lt (hasSum_norm_sq_rkhsToLpCLM_apply hcomp
    (f - rkhsProj H μ hmem hcomp m f)) fun k hlt ↦ by
      rw [map_sub, rkhsToLpCLM_rkhsProj, inner_sub_right,
        inner_rkhsToLpCLM_leftSingVec_rkhsProjL2 m _ k.2, ite_eq_left hlt, sub_self, norm_zero,
        zero_pow two_ne_zero]).congr_fun fun k ↦ ?_
  have hinner : ⟪rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp k.1),
      rkhsToLpCLM H μ hmem (f - rkhsProj H μ hmem hcomp m f)⟫_ℂ =
      (rkhsSingVal H μ hmem k.1 : ℂ) * ⟪rkhsRightSingVec H μ hmem hcomp k.1, f⟫_ℂ := by
    rw [inner_rkhsToLpCLM_leftSingVec_eq_singVal_mul_inner_right hcomp k.2.2,
      inner_sub_right, inner_rkhsRightSingVec_rkhsProj m f k.2.2,
      ite_eq_right (not_lt.mpr k.2.1), sub_zero]
  dsimp only
  rw [hinner, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (rkhsSingVal_nonneg k.1)]

theorem tsum_norm_sq_inner_rightSingVec_tail_le (m : ℕ) (f : H) :
    ∑' k : {k : ℕ // m ≤ k ∧ (k : ℕ∞) < rkhsEffRank H μ hmem},
        ‖⟪rkhsRightSingVec H μ hmem hcomp k.1, f⟫_ℂ‖ ^ 2 ≤
      ‖f - rkhsProj H μ hmem hcomp m f‖ ^ 2 := by
  let emb : {k : ℕ // m ≤ k ∧ (k : ℕ∞) < rkhsEffRank H μ hmem} →
      {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem} := fun k ↦ ⟨k.1, k.2.2⟩
  have hemb : Function.Injective emb := fun _ _ h ↦ Subtype.ext (congrArg (·.1) h)
  have hcongr (k : {k : ℕ // m ≤ k ∧ (k : ℕ∞) < rkhsEffRank H μ hmem}) :
      ‖⟪rkhsRightSingVec H μ hmem hcomp k.1, f⟫_ℂ‖ ^ 2 =
        ‖⟪rkhsRightSingVec H μ hmem hcomp (emb k).1,
          f - rkhsProj H μ hmem hcomp m f⟫_ℂ‖ ^ 2 := by
    rw [inner_sub_right, inner_rkhsRightSingVec_rkhsProj m f k.2.2,
      ite_eq_right (not_lt.mpr k.2.1), sub_zero]
  simp_rw [hcongr]
  have hsumm := (orthonormal_rkhsRightSingVec hcomp).inner_products_summable
    (f - rkhsProj H μ hmem hcomp m f)
  exact (tsum_comp_le_tsum_of_inj hsumm (fun _ ↦ sq_nonneg _) hemb).trans
    ((orthonormal_rkhsRightSingVec hcomp).tsum_inner_products_le _)

/-- Tail error bound `‖ι (f - P_m f)‖_{L²} ≤ σ_m ‖f - P_m f‖_H`. -/
theorem norm_rkhsToLpCLM_sub_rkhsProj_le (m : ℕ) (f : H) :
    ‖rkhsToLpCLM H μ hmem (f - rkhsProj H μ hmem hcomp m f)‖ ≤
      rkhsSingVal H μ hmem m * ‖f - rkhsProj H μ hmem hcomp m f‖ := by
  classical
  let emb : {k : ℕ // m ≤ k ∧ (k : ℕ∞) < rkhsEffRank H μ hmem} →
      {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem} := fun k ↦ ⟨k.1, k.2.2⟩
  have hemb : Function.Injective emb := fun _ _ h ↦ Subtype.ext (congrArg (·.1) h)
  have hsum := hasSum_norm_sq_rkhsToLpCLM_sub_rkhsProj (hcomp := hcomp) m f
  have hsq : ‖rkhsToLpCLM H μ hmem (f - rkhsProj H μ hmem hcomp m f)‖ ^ 2 ≤
      (rkhsSingVal H μ hmem m * ‖f - rkhsProj H μ hmem hcomp m f‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le_of_sum_le hsum fun s ↦ ?_
    have h1 : ∑ k ∈ s, rkhsSingVal H μ hmem k.1 ^ 2 *
          ‖⟪rkhsRightSingVec H μ hmem hcomp k.1, f⟫_ℂ‖ ^ 2 ≤
        ∑ k ∈ s, rkhsSingVal H μ hmem m ^ 2 *
          ‖⟪rkhsRightSingVec H μ hmem hcomp (emb k).1,
            f - rkhsProj H μ hmem hcomp m f⟫_ℂ‖ ^ 2 := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [show ⟪rkhsRightSingVec H μ hmem hcomp k.1, f⟫_ℂ =
          ⟪rkhsRightSingVec H μ hmem hcomp (emb k).1, f - rkhsProj H μ hmem hcomp m f⟫_ℂ by
        rw [show (emb k).1 = k.1 from rfl, inner_sub_right,
          inner_rkhsRightSingVec_rkhsProj m f k.2.2,
          ite_eq_right (not_lt.mpr k.2.1), sub_zero]]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (rkhsSingVal_nonneg k.1) (rkhsSingVal_antitone k.2.1) 2) (sq_nonneg _)
    rw [← Finset.mul_sum] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      ((Finset.sum_image fun a _ b _ hab ↦ hemb hab).symm.trans_le
        ((orthonormal_rkhsRightSingVec hcomp).sum_inner_products_le
          (f - rkhsProj H μ hmem hcomp m f))) (sq_nonneg _))
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (rkhsSingVal_nonneg m) (norm_nonneg _)) two_ne_zero).mp hsq

/-- Global tail error bound `‖ι f - ι (P_m f)‖_{L²} ≤ σ_m ‖f‖_H`. -/
theorem norm_rkhsToLpCLM_sub_rkhsProj_le' (m : ℕ) (f : H) :
    ‖rkhsToLpCLM H μ hmem f - rkhsToLpCLM H μ hmem (rkhsProj H μ hmem hcomp m f)‖ ≤
      rkhsSingVal H μ hmem m * ‖f‖ := by
  rw [← map_sub]; exact (norm_rkhsToLpCLM_sub_rkhsProj_le m f).trans
    (mul_le_mul_of_nonneg_left (norm_sub_rkhsProj_le m f) (rkhsSingVal_nonneg m))

/-- Pointwise tail expansion of `(f - P_m f)(x)` for `x ∈ D₀`, used in Section 5. -/
theorem hasSum_sub_rkhsProj_of_mem_rkhsNullExcised [SeparableSpace H] (m : ℕ) (f : H) {x : D}
    (hx : x ∈ rkhsNullExcised H μ hmem) :
    HasSum (fun k : {k : ℕ // m ≤ k ∧ (k : ℕ∞) < rkhsEffRank H μ hmem} ↦
        ⟪rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp k.1),
          rkhsToLpCLM H μ hmem f⟫_ℂ * rkhsLeftSingVec H μ hmem hcomp k.1 x)
      ((f - rkhsProj H μ hmem hcomp m f) x) := by
  refine (hasSum_tail_of_lt (hasSum_fourierSeries_of_mem_rkhsNullExcised hcomp
    (f - rkhsProj H μ hmem hcomp m f) hx) fun k hlt ↦ by
      rw [map_sub, rkhsToLpCLM_rkhsProj, inner_sub_right,
        inner_rkhsToLpCLM_leftSingVec_rkhsProjL2 m _ k.2, ite_eq_left hlt, sub_self,
        zero_mul]).congr_fun fun k ↦ ?_
  rw [map_sub, rkhsToLpCLM_rkhsProj, inner_sub_right,
    inner_rkhsToLpCLM_leftSingVec_rkhsProjL2 m _ k.2.2, ite_eq_right (not_lt.mpr k.2.1), sub_zero]

end Projections

/-! ### 4. Finite-Rank Lemma -/

section FiniteRank

variable {H D : Type*} {mD : MeasurableSpace D} {μ : Measure D}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
  [RKHS ℂ H D ℂ] {hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ}

/-- **Finite-rank sampling representation (`main.tex` L718--741).** When `rkhsEffRank H μ hmem` is
a finite natural number `M_nat`, there exist `M_nat` nodes `x : Fin M_nat → D` in
`rkhsNullExcised H μ hmem` and `φ : Fin M_nat → H` such that
`rkhsToLpCLM H μ hmem f = ∑ i, f (x i) • rkhsToLpCLM H μ hmem (φ i)`. -/
theorem exists_exact_sampling_of_effRank_eq_coe
    (hcomp : IsCompactOperator (rkhsToLpCLM H μ hmem)) {M_nat : ℕ}
    (hM : rkhsEffRank H μ hmem = (M_nat : ℕ∞)) :
    ∃ (x : Fin M_nat → D) (φ : Fin M_nat → H),
      (∀ i, x i ∈ rkhsNullExcised H μ hmem) ∧
      ∀ f : H, rkhsToLpCLM H μ hmem f = ∑ i : Fin M_nat, f (x i) • rkhsToLpCLM H μ hmem (φ i) := by
  classical
  cases M_nat with
  | zero =>
    have hzero : rkhsToLpCLM H μ hmem = 0 := rkhsEffRank_eq_zero_iff.mp hM
    exact ⟨Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun f ↦ by simp [hzero]⟩
  | succ m =>
    let D₀ := rkhsNullExcised H μ hmem
    obtain ⟨x₀, hx₀⟩ := nonempty_rkhsNullExcised_of_pos_effRank
      (hM ▸ Nat.cast_lt.mpr (Nat.succ_pos m))
    let v : D₀ → (Fin (m + 1) → ℂ) := fun x k ↦ rkhsLeftSingVec H μ hmem hcomp k.1 x.1
    obtain ⟨κ, a₀, _, hspan₀, hli₀⟩ := exists_linearIndependent' ℂ v
    have : Finite κ := hli₀.finite
    let r := Nat.card κ; let eκ : Fin r ≃ κ := (Finite.equivFin κ).symm; let a := a₀ ∘ eκ
    have hli : LinearIndependent ℂ (v ∘ a) := hli₀.comp eκ eκ.injective
    have hspan : Submodule.span ℂ (Set.range (v ∘ a)) = Submodule.span ℂ (Set.range v) := by
      rw [← Function.comp_assoc, Set.range_comp, eκ.surjective.range_eq, Set.image_univ]
      exact hspan₀
    have hr : r ≤ m + 1 := by simpa using hli.fintype_card_le_finrank
    let B : Module.Basis (Fin r) ℂ (Submodule.span ℂ (Set.range (v ∘ a))) := Module.Basis.span hli
    have hcoord_ext : ∀ i : Fin r, ∃ c : (Fin (m + 1) → ℂ) →ₗ[ℂ] ℂ,
        ∀ w (hw : w ∈ Submodule.span ℂ (Set.range (v ∘ a))), c w = B.coord i ⟨w, hw⟩ := fun i ↦ by
      obtain ⟨c, hc⟩ := LinearMap.exists_extend (B.coord i)
      exact ⟨c, fun w hw ↦ by simpa using LinearMap.congr_fun hc ⟨w, hw⟩⟩
    choose c hc using hcoord_ext
    let ψ : Fin r → H := fun i ↦ ∑ k : Fin (m + 1), c i (Pi.single k 1) •
      rkhsLeftSingVec H μ hmem hcomp k.1
    have hψ_eval (i : Fin r) (y : D₀) :
        ψ i y.1 = B.coord i ⟨v y, hspan.symm ▸ Submodule.subset_span ⟨y, rfl⟩⟩ := by
      have hv_eq : v y = ∑ k : Fin (m + 1), v y k • Pi.single k (1 : ℂ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      have hc_eq : c i (v y) = ∑ k : Fin (m + 1), c i (Pi.single k 1) * v y k := by
        conv_lhs => rw [hv_eq, map_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
      have hψ_pt : ψ i y.1 = ∑ k : Fin (m + 1), c i (Pi.single k 1) * v y k := by
        dsimp [ψ]; rw [← RKHS.eval_apply, map_sum]; simp [v, RKHS.eval_apply]
      rw [hψ_pt, ← hc_eq, hc i (v y) (hspan.symm ▸ Submodule.subset_span ⟨y, rfl⟩)]
    have hrecon (f : H) (y : D₀) : f y.1 = ∑ i : Fin r, f (a i).1 * ψ i y.1 := by
      let eI : Fin (m + 1) ≃ {k : ℕ // (k : ℕ∞) < rkhsEffRank H μ hmem} :=
        ⟨fun k ↦ ⟨k.1, lt_of_lt_of_eq (Nat.cast_lt.mpr k.2) hM.symm⟩,
         fun k ↦ ⟨k.1, Nat.cast_lt.mp (lt_of_lt_of_eq k.2 hM)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      have hf_sum (z : D₀) : f z.1 = ∑ k : Fin (m + 1),
          ⟪rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp k.1),
            rkhsToLpCLM H μ hmem f⟫_ℂ * v z k := by
        have hsum := hasSum_fourierSeries_of_mem_rkhsNullExcised hcomp f z.2
        rw [← eI.hasSum_iff] at hsum; simpa [eI, v] using hsum.tsum_eq.symm
      have hv_sum : v y = ∑ i : Fin r, ψ i y.1 • v (a i) := by
        have hrep := congrArg Subtype.val
          (B.sum_repr ⟨v y, hspan.symm ▸ Submodule.subset_span ⟨y, rfl⟩⟩)
        rw [Submodule.coe_sum] at hrep
        refine hrep.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [Submodule.coe_smul, hψ_eval i y, Module.Basis.coord_apply, Module.Basis.coe_span_apply]
        rfl
      have hb_sum (k : Fin (m + 1)) : v y k = ∑ i : Fin r, ψ i y.1 * v (a i) k := by
        simpa [Finset.sum_apply, smul_eq_mul] using congrFun hv_sum k
      calc
        f y.1 = ∑ k : Fin (m + 1),
            ⟪rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp k.1),
              rkhsToLpCLM H μ hmem f⟫_ℂ * ∑ i : Fin r, ψ i y.1 * v (a i) k := by
            rw [hf_sum y]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hb_sum k]
        _ = ∑ i : Fin r, (∑ k : Fin (m + 1),
              ⟪rkhsToLpCLM H μ hmem (rkhsLeftSingVec H μ hmem hcomp k.1),
                rkhsToLpCLM H μ hmem f⟫_ℂ * v (a i) k) * ψ i y.1 := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ i : Fin r, f (a i).1 * ψ i y.1 :=
            Finset.sum_congr rfl fun i _ ↦ by rw [← hf_sum (a i)]
    let x' : Fin (m + 1) → D := fun j ↦ if hj : j.1 < r then (a ⟨j.1, hj⟩).1 else x₀
    let φ' : Fin (m + 1) → H := fun j ↦ if hj : j.1 < r then ψ ⟨j.1, hj⟩ else 0
    refine ⟨x', φ', fun j ↦ by dsimp [x']; split_ifs; exacts [(a _).2, hx₀], fun f ↦ Lp.ext ?_⟩
    rw [show (∑ i : Fin (m + 1), f (x' i) • rkhsToLpCLM H μ hmem (φ' i) : Lp ℂ 2 μ) =
      rkhsToLpCLM H μ hmem (∑ i : Fin (m + 1), f (x' i) • φ' i) by simp [map_sum, map_smul]]
    filter_upwards [rkhsToLpCLM_coeFn_ae H μ hmem f,
      rkhsToLpCLM_coeFn_ae H μ hmem (∑ i : Fin (m + 1), f (x' i) • φ' i),
      ae_iff.mpr (measure_compl_rkhsNullExcised (H := H) (μ := μ) (hmem := hmem))] with
        y hfy hsy hyD₀
    rw [hfy, hsy, hrecon f ⟨y, hyD₀⟩]
    have h_rhs : (∑ i : Fin (m + 1), f (x' i) • φ' i) y =
        ∑ i : Fin (m + 1), f (x' i) * φ' i y := by
      rw [← RKHS.eval_apply, map_sum]; simp [RKHS.eval_apply]
    rw [h_rhs]; conv_rhs =>
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (m + 1) ↦ j.1 < r),
        Finset.sum_eq_zero (s := Finset.univ.filter fun j : Fin (m + 1) ↦ ¬j.1 < r)
          fun j hj ↦ by simp [φ', (Finset.mem_filter.mp hj).2], add_zero]
    exact Finset.sum_bij (fun i _ ↦ Fin.castLE hr i)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun _ _ _ _ h ↦ Fin.castLE_injective hr h)
      (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      fun i _ ↦ by simp [x', φ']

/-- **Finite-rank lemma (`main.tex` L718--720).** If `rkhsEffRank H μ hmem = (M_nat : ℕ∞)`, then
`samplingNumberE ℂ μ (rkhsUnitBall H) n = 0` for all `n ≥ M_nat`. -/
theorem finiteRank_samplingNumberE_eq_zero [Nonempty D]
    (hcomp : IsCompactOperator (rkhsToLpCLM H μ hmem)) {M_nat : ℕ}
    (hM : rkhsEffRank H μ hmem = (M_nat : ℕ∞)) {n : ℕ} (hn : M_nat ≤ n) :
    samplingNumberE ℂ μ (rkhsUnitBall H) n = 0 := by
  refine le_antisymm ((samplingNumberE_antitone ℂ μ (rkhsUnitBall H) hn).trans ?_) bot_le
  obtain ⟨x, φ, _, hrep⟩ := exists_exact_sampling_of_effRank_eq_coe hcomp hM
  rw [samplingNumberE_eq_iInf_memLp]
  refine iInf_le_of_le x (iInf_le_of_le (fun i ↦ (φ i : D → ℂ))
    (iInf_le_of_le (fun i ↦ hmem (φ i)) (iSup_le fun f ↦ ?_)))
  obtain ⟨g, _, hgf⟩ := (mem_rkhsUnitBall_iff).mp f.2
  have hae : (fun t ↦ f.1 t - ∑ i, f.1 (x i) * φ i t) =ᵐ[μ] 0 := by
    have hsum_ae : ⇑(∑ i : Fin M_nat, g (x i) • rkhsToLpCLM H μ hmem (φ i)) =ᵐ[μ]
        fun t ↦ ∑ i : Fin M_nat, g (x i) * φ i t := by
      refine (Lp.coeFn_fun_finsetSum Finset.univ _).trans ?_
      have hcoord (i : Fin M_nat) : ∀ᵐ t ∂μ,
          (g (x i) • rkhsToLpCLM H μ hmem (φ i)) t = g (x i) * φ i t := by
        filter_upwards [Lp.coeFn_smul (g (x i)) (rkhsToLpCLM H μ hmem (φ i)),
          rkhsToLpCLM_coeFn_ae H μ hmem (φ i)] with t hsmul hcoe
        rw [hsmul, Pi.smul_apply, hcoe, smul_eq_mul]
      filter_upwards [Filter.eventually_all.mpr hcoord] with t ht
      exact Finset.sum_congr rfl fun i _ ↦ ht i
    filter_upwards [rkhsToLpCLM_coeFn_ae H μ hmem g,
      (congrArg (fun z : Lp ℂ 2 μ ↦ (z : D → ℂ)) (hrep g) ▸ hsum_ae)] with t hgt hsumt
    rw [Pi.zero_apply, ← hgf, ← hgt, hsumt, sub_self]
  rw [eLpNorm_congr_ae hae, eLpNorm_zero]

end FiniteRank

end Papers.arxiv_2204_12621
