module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joel M. Cohen, Mauro Pagliacci, Massimo A
   Picardello, "Universal properties of the isotropic Laplace operator on homogeneous trees",
   arXiv:2202.07772 (v2), https://arxiv.org/abs/2202.07772 (DOI:
   https://doi.org/10.1016/j.aim.2022.108311). Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.ContactProcessPhaseTransition.RegularTree
public import Papers.arxiv_2202_07772.FunctionSpace

/-!
# Continuity, Surjectivity, and Exponential Hypercyclicity on Homogeneous Trees

Formalizes Sections 3 (`prop:continuity`, `eq:P-lambda_is_open_on_a_suitable_subspace`,
`lemma:surjectivity`) and 4 (`def:hypercyclic`, `prop:non_hypercyclicity`, `theo:hypercyclicity`)
of `arxiv-2202.07772` on a homogeneous tree `G : SimpleGraph V` of degree `q + 1` (`2 ≤ q`) rooted
at `o : V`:

1. **Restricted operator and right inverse (`Papers.«arxiv_2202_07772».transitionSubOp`,
   `Papers.«arxiv_2202_07772».transitionSubRightInv`)**: restricts
   $P - \lambda I = \Delta - (\lambda - 1)I$ to the faithful Banach function space
   `PolyharmonicBanachSpace` ($Y_{\lambda, R}(E)$), proves exact pointwise agreement with
   `isotropicTransition` and `isotropicLaplacian`, proves the operator-norm bound
   $\lVert P - \lambda I \rVert \le R$ (and $\le 1$ when $R \le 1$), and constructs the explicit
   right inverse $R_{\mathrm{inv}}$ satisfying $(P - \lambda I) R_{\mathrm{inv}} h = h$ and
   $\lVert R_{\mathrm{inv}} h \rVert = R^{-1} \lVert h \rVert$, establishing surjectivity onto
   $Y_{\lambda, R}(E)$.
2. **Dense generalized kernel & hypercyclicity dichotomy
   (`Papers.«arxiv_2202_07772».dense_iUnion_ker_pow_transitionSubOp`,
   `Papers.«arxiv_2202_07772».not_isHypercyclic_transitionSubOp`,
   `Papers.«arxiv_2202_07772».isTopologicallyMixing_exp_transitionSubOp`,
   `Papers.«arxiv_2202_07772».isHypercyclic_exp_transitionSubOp`)**: proves density of
   $\bigcup_{n \in \mathbb{N}} \ker((P - \lambda I)^n)$, deduces non-hypercyclicity of
   $P - \lambda I$ when $0 < R \le 1$, and establishes topological mixing (for every complex Banach
   space $E$) and hypercyclicity (for every separable complex Banach space $E$, and canonically for
   `PolyharmonicLpOneSpace`) of $\exp(t(P - \lambda I)) = \exp(t(\Delta - (\lambda - 1)I))$ for
   every $t \neq 0$.
3. **Non-separability obstruction & concrete non-vacuity realization
   (`Papers.«arxiv_2202_07772».not_isHypercyclic_any_fullMeasureSpace`,
   `Papers.«arxiv_2202_07772».regularTree_polyharmonic_hypercyclicity`)**: proves that the full
   complex Borel measure space `ComplexMeasureBanach (hG.GeodesicRay o)` produces a non-separable
   function space with no hypercyclic continuous linear operators, and realizes the complete
   dichotomy on `SimpleGraph.regularTreeGraph (q + 1)`.

## Main declarations

- `Papers.«arxiv_2202_07772».transitionSubOp`,
  `Papers.«arxiv_2202_07772».transitionSubOp_def`,
  `Papers.«arxiv_2202_07772».transitionSubOp_coe`,
  `Papers.«arxiv_2202_07772».transitionSubOp_coe_laplacian`,
  `Papers.«arxiv_2202_07772».opNorm_transitionSubOp_le`,
  `Papers.«arxiv_2202_07772».opNorm_transitionSubOp_le_one`
- `Papers.«arxiv_2202_07772».transitionSubRightInv`,
  `Papers.«arxiv_2202_07772».transitionSubRightInv_def`,
  `Papers.«arxiv_2202_07772».transitionSubOp_transitionSubRightInv`,
  `Papers.«arxiv_2202_07772».norm_transitionSubRightInv_apply`,
  `Papers.«arxiv_2202_07772».surjective_transitionSubOp`
- `Papers.«arxiv_2202_07772».dense_iUnion_ker_pow_transitionSubOp`,
  `Papers.«arxiv_2202_07772».not_isHypercyclic_transitionSubOp`,
  `Papers.«arxiv_2202_07772».isTopologicallyMixing_exp_transitionSubOp`,
  `Papers.«arxiv_2202_07772».isHypercyclic_exp_transitionSubOp`
- `Papers.«arxiv_2202_07772».not_separableSpace_fullMeasureSpace`,
  `Papers.«arxiv_2202_07772».dist_poissonKernel_fullMeasureSpace_of_ne`,
  `Papers.«arxiv_2202_07772».not_isHypercyclic_any_fullMeasureSpace`,
  `Papers.«arxiv_2202_07772».not_isHypercyclic_exp_fullMeasureSpace`
- `Papers.«arxiv_2202_07772».not_isHypercyclic_transitionSubOp_lpOne`,
  `Papers.«arxiv_2202_07772».isTopologicallyMixing_exp_transitionSubOp_lpOne`,
  `Papers.«arxiv_2202_07772».isHypercyclic_exp_transitionSubOp_lpOne`,
  `Papers.«arxiv_2202_07772».regularTree_polyharmonic_hypercyclicity`,
  `Papers.«arxiv_2202_07772».regularTree_polyharmonic_hypercyclicity_of_notMem`

## Source correspondence

- `prop:continuity`: `transitionSubOp`, `transitionSubOp_coe`, `transitionSubOp_coe_laplacian`,
  `opNorm_transitionSubOp_le`, `opNorm_transitionSubOp_le_one`.
- `eq:P-lambda_is_open_on_a_suitable_subspace`, `lemma:surjectivity`: `transitionSubRightInv`,
  `transitionSubOp_transitionSubRightInv`, `norm_transitionSubRightInv_apply`,
  `surjective_transitionSubOp`.
- `def:hypercyclic`, `prop:non_hypercyclicity`: `not_isHypercyclic_transitionSubOp`,
  `not_isHypercyclic_transitionSubOp_lpOne`.
- `theo:hypercyclicity`: `dense_iUnion_ker_pow_transitionSubOp`,
  `isTopologicallyMixing_exp_transitionSubOp`, `isHypercyclic_exp_transitionSubOp`,
  `isTopologicallyMixing_exp_transitionSubOp_lpOne`,
  `isHypercyclic_exp_transitionSubOp_lpOne`,
  `regularTree_polyharmonic_hypercyclicity`,
  `regularTree_polyharmonic_hypercyclicity_of_notMem`.
-/

@[expose] public section

namespace Papers.«arxiv_2202_07772»

open MeasureTheory SimpleGraph
open scoped Topology

/-! ### Continuity, Surjectivity, and Hypercyclicity Dichotomy on `PolyharmonicBanachSpace` -/

section OperatorsAndDynamics

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
  {hG : G.IsTree} {q : ℕ} {hq : 2 ≤ q} {hreg : G.IsRegularOfDegree (q + 1)}
  {o : V} {lam : ℂ} {R : ℝ} [Fact (0 < R)] {hR : R < specDist q lam}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {ι : E →L[ℂ] ComplexMeasureBanach (hG.GeodesicRay o)}

/-- Restriction of $P - \lambda I = \Delta - (\lambda - 1)I$ as a continuous $\mathbb{C}$-linear
operator on `PolyharmonicBanachSpace`. -/
noncomputable def transitionSubOp (hι : Function.Injective ι) :
    PolyharmonicBanachSpace hG hq hreg o lam R hR ι →L[ℂ]
      PolyharmonicBanachSpace hG hq hreg o lam R hR ι :=
  ((PolyharmonicBanachSpace.ofWeightedSeqₗᵢ
      hι).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (weightedShift E R)).comp
    (PolyharmonicBanachSpace.toWeightedSeqₗᵢ hι).toContinuousLinearEquiv.toContinuousLinearMap

/-- Defining shift conjugation for `transitionSubOp`. -/
theorem transitionSubOp_def (hι : Function.Injective ι)
    (f : PolyharmonicBanachSpace hG hq hreg o lam R hR ι) :
    transitionSubOp hι f =
      PolyharmonicBanachSpace.ofWeightedSeqₗᵢ hι
        (weightedShift E R (PolyharmonicBanachSpace.toWeightedSeqₗᵢ hι f)) := rfl

/-- Exact pointwise action of `transitionSubOp` as $(P - \lambda I) f$. -/
theorem transitionSubOp_coe (hι : Function.Injective ι)
    (f : PolyharmonicBanachSpace hG hq hreg o lam R hR ι) :
    ⇑(transitionSubOp hι f) =
      (isotropicTransition G q - lam • (LinearMap.id : Module.End ℂ (V → ℂ))) ⇑f := by
  have hR0 : 0 < R := Fact.out
  have hlam : lam ∉ l2Spectrum q := fun hmem ↦ by
    have h0 : specDist q lam = 0 := by rw [specDist_def, Metric.infDist_zero_of_mem hmem]
    linarith
  obtain ⟨M, hM, hbound⟩ := exists_cauchy_bound_kernelDerivPow hq hR0 hR
  have hbound' : ∀ j : ℕ, ∀ h : ℤ,
      ‖kernelDerivPow q j h lam‖ ≤ factorialWeight R j * M ^ h.natAbs := fun j h ↦ by
    simpa [factorialWeight_def] using hbound j h
  let σ : WeightedSeqSpace E R := PolyharmonicBanachSpace.toWeightedSeqₗᵢ hι f
  have hf_coe : ⇑f = evalPoissonSeries hG q o lam (WeightedSeqSpace.mapCLM R ι σ) := by
    ext x
    have hf_eq : PolyharmonicBanachSpace.ofWeightedSeqₗᵢ hι σ = f :=
      PolyharmonicBanachSpace.ofWeightedSeqₗᵢ_toWeightedSeqₗᵢ hι f
    rw [← hf_eq]; rfl
  rw [hf_coe, transitionSub_evalPoissonSeries hG hq hreg o hlam hM hbound',
    ← WeightedSeqSpace.mapCLM_weightedShift R ι σ]
  rfl

/-- Exact pointwise action of `transitionSubOp` as $(\Delta - (\lambda - 1)I) f$. -/
theorem transitionSubOp_coe_laplacian (hι : Function.Injective ι)
    (f : PolyharmonicBanachSpace hG hq hreg o lam R hR ι) :
    ⇑(transitionSubOp hι f) =
      (isotropicLaplacian G q - (lam - 1) • (LinearMap.id : Module.End ℂ (V → ℂ))) ⇑f := by
  rw [isotropicLaplacian_sub_smul_eq, transitionSubOp_coe]

/-- Continuity bound: `‖transitionSubOp hι‖ ≤ R`. -/
theorem opNorm_transitionSubOp_le (hι : Function.Injective ι) :
    ‖transitionSubOp (hG := hG) (hq := hq) (hreg := hreg) (o := o) (lam := lam) (R := R)
      (hR := hR) (ι := ι) hι‖ ≤ R := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Fact.out : 0 < R).le fun f ↦ ?_
  rw [transitionSubOp_def, (PolyharmonicBanachSpace.ofWeightedSeqₗᵢ hι).norm_map]
  simpa [PolyharmonicBanachSpace.norm_def] using
    norm_weightedShift_apply_le (PolyharmonicBanachSpace.toWeightedSeqₗᵢ hι f)

/-- Unscaled continuity bound: when `0 < R ≤ 1`, `‖transitionSubOp hι‖ ≤ 1`. -/
theorem opNorm_transitionSubOp_le_one (hι : Function.Injective ι) (hR1 : R ≤ 1) :
    ‖transitionSubOp (hG := hG) (hq := hq) (hreg := hreg) (o := o) (lam := lam) (R := R)
      (hR := hR) (ι := ι) hι‖ ≤ 1 :=
  (opNorm_transitionSubOp_le hι).trans hR1

/-- Explicit continuous right inverse of `transitionSubOp` on `PolyharmonicBanachSpace`. -/
noncomputable def transitionSubRightInv (hι : Function.Injective ι) :
    PolyharmonicBanachSpace hG hq hreg o lam R hR ι →L[ℂ]
      PolyharmonicBanachSpace hG hq hreg o lam R hR ι :=
  ((PolyharmonicBanachSpace.ofWeightedSeqₗᵢ
      hι).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (weightedRightInv E R)).comp
    (PolyharmonicBanachSpace.toWeightedSeqₗᵢ hι).toContinuousLinearEquiv.toContinuousLinearMap

/-- Defining shift-right-inverse conjugation for `transitionSubRightInv`. -/
theorem transitionSubRightInv_def (hι : Function.Injective ι)
    (f : PolyharmonicBanachSpace hG hq hreg o lam R hR ι) :
    transitionSubRightInv hι f =
      PolyharmonicBanachSpace.ofWeightedSeqₗᵢ hι
        (weightedRightInv E R (PolyharmonicBanachSpace.toWeightedSeqₗᵢ hι f)) := rfl

/-- Exact right-inverse identity `transitionSubOp hι (transitionSubRightInv hι h) = h`. -/
@[simp]
theorem transitionSubOp_transitionSubRightInv (hι : Function.Injective ι)
    (h : PolyharmonicBanachSpace hG hq hreg o lam R hR ι) :
    transitionSubOp hι (transitionSubRightInv hι h) = h := by
  simp [transitionSubOp_def, transitionSubRightInv_def]

/-- Exact norm scaling `‖transitionSubRightInv hι h‖ = R⁻¹ * ‖h‖` (exact isometry when
`R = 1`). -/
theorem norm_transitionSubRightInv_apply (hι : Function.Injective ι)
    (h : PolyharmonicBanachSpace hG hq hreg o lam R hR ι) :
    ‖transitionSubRightInv hι h‖ = R⁻¹ * ‖h‖ := by
  rw [transitionSubRightInv_def, (PolyharmonicBanachSpace.ofWeightedSeqₗᵢ hι).norm_map,
    norm_weightedRightInv_apply, (PolyharmonicBanachSpace.toWeightedSeqₗᵢ hι).norm_map]

/-- Surjectivity of $P - \lambda I$: `transitionSubOp hι` is surjective onto
`PolyharmonicBanachSpace` for every `0 < R < specDist q lam`. -/
theorem surjective_transitionSubOp (hι : Function.Injective ι) :
    Function.Surjective (transitionSubOp (hG := hG) (hq := hq) (hreg := hreg) (o := o)
      (lam := lam) (R := R) (hR := hR) (ι := ι) hι) := fun h ↦
  ⟨transitionSubRightInv hι h, transitionSubOp_transitionSubRightInv hι h⟩

private lemma transitionSubOp_ofWeightedSeqₗᵢ (hι : Function.Injective ι)
    (σ : WeightedSeqSpace E R) :
    transitionSubOp hι (PolyharmonicBanachSpace.ofWeightedSeqₗᵢ (hG := hG) (hq := hq)
      (hreg := hreg) (o := o) (lam := lam) (R := R) (hR := hR) (ι := ι) hι σ) =
      PolyharmonicBanachSpace.ofWeightedSeqₗᵢ hι (weightedShift E R σ) := by
  simp [transitionSubOp_def]

private lemma pow_transitionSubOp_eq (hι : Function.Injective ι) (k : ℕ)
    (σ : WeightedSeqSpace E R) :
    ((transitionSubOp (hG := hG) (hq := hq) (hreg := hreg) (o := o) (lam := lam)
        (R := R) (hR := hR) (ι := ι) hι ^ k)
      (PolyharmonicBanachSpace.ofWeightedSeqₗᵢ hι σ)) =
    PolyharmonicBanachSpace.ofWeightedSeqₗᵢ hι ((weightedShift E R ^ k) σ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Dynamics.clm_pow_apply_eq_iterate, Function.iterate_succ_apply',
      ← Dynamics.clm_pow_apply_eq_iterate, ih, transitionSubOp_ofWeightedSeqₗᵢ]
    congr 1
    rw [Dynamics.clm_pow_apply_eq_iterate, Dynamics.clm_pow_apply_eq_iterate,
      Function.iterate_succ_apply']

private lemma toLinearMap_pow_apply' {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (A : Y →L[ℂ] Y) (n : ℕ) (y : Y) : (A.toLinearMap ^ n) y = (A ^ n) y := by
  induction n generalizing y with
  | zero => simp
  | succ n ih => simp [pow_succ', ih]

/-- Density of the generalized kernel $\bigcup_{n \in \mathbb{N}} \ker((P - \lambda I)^n)$ in
`PolyharmonicBanachSpace`. -/
theorem dense_iUnion_ker_pow_transitionSubOp (hι : Function.Injective ι) :
    Dense (⋃ n : ℕ, (LinearMap.ker ((transitionSubOp (hG := hG) (hq := hq) (hreg := hreg)
      (o := o) (lam := lam) (R := R) (hR := hR) (ι := ι) hι).toLinearMap ^ n) :
      Set (PolyharmonicBanachSpace hG hq hreg o lam R hR ι))) := by
  let e := PolyharmonicBanachSpace.ofWeightedSeqₗᵢ (hG := hG) (hq := hq) (hreg := hreg) (o := o)
    (lam := lam) (R := R) (hR := hR) (ι := ι) hι
  have heq : (⋃ n : ℕ, (LinearMap.ker ((transitionSubOp (hG := hG) (hq := hq) (hreg := hreg)
      (o := o) (lam := lam) (R := R) (hR := hR) (ι := ι) hι).toLinearMap ^ n) :
      Set (PolyharmonicBanachSpace hG hq hreg o lam R hR ι))) =
      e '' (⋃ n : ℕ, (LinearMap.ker ((weightedShift E R).toLinearMap ^ n) :
        Set (WeightedSeqSpace E R))) := by
    ext f
    simp only [Set.mem_iUnion, SetLike.mem_coe, LinearMap.mem_ker, Set.mem_image,
      toLinearMap_pow_apply']
    constructor
    · intro ⟨n, hn⟩
      refine ⟨PolyharmonicBanachSpace.toWeightedSeqₗᵢ hι f, ⟨n, ?_⟩,
        PolyharmonicBanachSpace.ofWeightedSeqₗᵢ_toWeightedSeqₗᵢ hι f⟩
      have h1 := pow_transitionSubOp_eq (hG := hG) (hq := hq) (hreg := hreg) (o := o) (lam := lam)
        (R := R) (hR := hR) (ι := ι) hι n (PolyharmonicBanachSpace.toWeightedSeqₗᵢ hι f)
      rw [show e (PolyharmonicBanachSpace.toWeightedSeqₗᵢ hι f) = f from
        PolyharmonicBanachSpace.ofWeightedSeqₗᵢ_toWeightedSeqₗᵢ hι f, hn] at h1
      exact e.injective (h1.symm.trans (map_zero e).symm)
    · rintro ⟨σ, ⟨n, hn⟩, rfl⟩
      refine ⟨n, ?_⟩
      rw [pow_transitionSubOp_eq, hn, map_zero]
  rw [heq]
  exact e.surjective.denseRange.dense_image e.continuous dense_iUnion_ker_pow_weightedShift

/-- Non-hypercyclicity of $P - \lambda I$: for `0 < R ≤ 1` and nontrivial `E`,
`transitionSubOp` is not hypercyclic on `PolyharmonicBanachSpace`. -/
theorem not_isHypercyclic_transitionSubOp [Nontrivial E] (hι : Function.Injective ι)
    (hR1 : R ≤ 1) :
    ¬ Dynamics.IsHypercyclic (transitionSubOp (hG := hG) (hq := hq) (hreg := hreg) (o := o)
      (lam := lam) (R := R) (hR := hR) (ι := ι) hι) := by
  let _ : Nontrivial (PolyharmonicBanachSpace hG hq hreg o lam R hR ι) :=
    PolyharmonicBanachSpace.nontrivial hι
  let e := PolyharmonicBanachSpace.ofWeightedSeqₗᵢ (hG := hG) (hq := hq) (hreg := hreg) (o := o)
    (lam := lam) (R := R) (hR := hR) (ι := ι) hι
  refine Dynamics.not_isHypercyclic_of_tendsto_zero fun f ↦ ?_
  have hpow : ∀ n : ℕ, (transitionSubOp hι ^ n) f =
      e ((weightedShift E R ^ n) (PolyharmonicBanachSpace.toWeightedSeqₗᵢ hι f)) := fun n ↦ by
    have h := pow_transitionSubOp_eq (hG := hG) (hq := hq) (hreg := hreg) (o := o) (lam := lam)
      (R := R) (hR := hR) (ι := ι) hι n (PolyharmonicBanachSpace.toWeightedSeqₗᵢ hι f)
    simpa [e] using h
  simp_rw [hpow]
  change Filter.Tendsto (fun n ↦ e ((weightedShift E R ^ n) _)) Filter.atTop (𝓝 0)
  rw [← map_zero e]
  exact (e.continuous.tendsto 0).comp
    (tendsto_weightedShift_pow_zero hR1 (PolyharmonicBanachSpace.toWeightedSeqₗᵢ hι f))

/-- Topological mixing of $\exp(t(P - \lambda I))$: for any complex Banach space `E`,
`0 < R < specDist q lam`, and `t ≠ 0`, `NormedSpace.exp (t • transitionSubOp hι)` is
topologically mixing on `PolyharmonicBanachSpace`. -/
theorem isTopologicallyMixing_exp_transitionSubOp [CompleteSpace E]
    (hι : Function.Injective ι) {t : ℂ} (ht : t ≠ 0) :
    Dynamics.IsTopologicallyMixing
      (⇑(NormedSpace.exp (t • transitionSubOp (hG := hG) (hq := hq) (hreg := hreg) (o := o)
        (lam := lam) (R := R) (hR := hR) (ι := ι) hι))) :=
  Dynamics.isTopologicallyMixing_exp_of_surjective_dense_iUnion_ker_pow
    (surjective_transitionSubOp hι) (dense_iUnion_ker_pow_transitionSubOp hι) ht

/-- Hypercyclicity of $\exp(t(P - \lambda I))$: for any separable complex Banach space `E` with
continuous injective embedding `ι`, `0 < R < specDist q lam`, and `t ≠ 0`,
`NormedSpace.exp (t • transitionSubOp hι)` is hypercyclic on `PolyharmonicBanachSpace`. -/
theorem isHypercyclic_exp_transitionSubOp [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (hι : Function.Injective ι) {t : ℂ} (ht : t ≠ 0) :
    Dynamics.IsHypercyclic
      (NormedSpace.exp (t • transitionSubOp (hG := hG) (hq := hq) (hreg := hreg) (o := o)
        (lam := lam) (R := R) (hR := hR) (ι := ι) hι)) :=
  Dynamics.isHypercyclic_exp_of_surjective_dense_iUnion_ker_pow
    (surjective_transitionSubOp hι) (dense_iUnion_ker_pow_transitionSubOp hι) ht

/-- Non-separability of the full measure space: on the full complex Borel measure space
$Y_{\lambda, R}(\mathrm{ComplexMeasureBanach}\,(\partial T))$, the function space is
non-separable. -/
theorem not_separableSpace_fullMeasureSpace :
    ¬ TopologicalSpace.SeparableSpace
      (PolyharmonicBanachSpace hG hq hreg o lam R hR
        (ContinuousLinearMap.id ℂ (ComplexMeasureBanach (hG.GeodesicRay o)))) :=
  PolyharmonicBanachSpace.not_separableSpace (fun _ _ h ↦ h)
    (not_separableSpace_complexMeasureBanach_geodesicRay hG hreg hq o)

/-- Explicit uncountable $2$-separated Poisson-kernel family `{K(·, ξ | λ) : ξ ∈ ∂T}` inside
the full measure-norm space $Y_{\lambda, R}(\mathrm{ComplexMeasureBanach}\,(\partial T))$. -/
theorem dist_poissonKernel_fullMeasureSpace_of_ne {ξ η : hG.GeodesicRay o} (hne : ξ ≠ η) :
    dist
      (PolyharmonicBanachSpace.ofWeightedSeqₗᵢ (hG := hG) (hq := hq) (hreg := hreg) (o := o)
        (lam := lam) (R := R) (hR := hR)
        (ι := ContinuousLinearMap.id ℂ (ComplexMeasureBanach (hG.GeodesicRay o)))
        (fun _ _ h ↦ h) (WeightedSeqSpace.single R 0 (diracMeasure ξ 1)))
      (PolyharmonicBanachSpace.ofWeightedSeqₗᵢ (hG := hG) (hq := hq) (hreg := hreg) (o := o)
        (lam := lam) (R := R) (hR := hR)
        (ι := ContinuousLinearMap.id ℂ (ComplexMeasureBanach (hG.GeodesicRay o)))
        (fun _ _ h ↦ h) (WeightedSeqSpace.single R 0 (diracMeasure η 1))) = 2 := by
  let ι₀ := ContinuousLinearMap.id ℂ (ComplexMeasureBanach (hG.GeodesicRay o))
  have hι₀ : Function.Injective ι₀ := fun _ _ h ↦ h
  let e := PolyharmonicBanachSpace.ofWeightedSeqₗᵢ (hG := hG) (hq := hq) (hreg := hreg) (o := o)
    (lam := lam) (R := R) (hR := hR) (ι := ι₀) hι₀
  change dist (e (WeightedSeqSpace.single R 0 (diracMeasure ξ 1)))
    (e (WeightedSeqSpace.single R 0 (diracMeasure η 1))) = 2
  rw [dist_eq_norm, ← map_sub, e.norm_map, WeightedSeqSpace.norm_def]
  have h0 : (WeightedSeqSpace.single R 0 (diracMeasure ξ 1) -
      WeightedSeqSpace.single R 0 (diracMeasure η 1)) =
      WeightedSeqSpace.single R 0 (diracMeasure ξ 1 - diracMeasure η 1) := by
    ext j; by_cases hj : j = 0 <;> simp [hj]
  rw [h0, ← WeightedSeqSpace.norm_def, WeightedSeqSpace.norm_single, factorialWeight_zero, one_mul,
    norm_diracMeasure_sub_of_ne hne]

/-- Non-separability obstruction: no continuous `ℂ`-linear operator (and in particular not
$\exp(t(P - \lambda I))$) is hypercyclic on the non-separable full measure-norm space
$Y_{\lambda, R}(\mathrm{ComplexMeasureBanach}\,(\partial T))$. -/
theorem not_isHypercyclic_any_fullMeasureSpace
    (U : PolyharmonicBanachSpace hG hq hreg o lam R hR
        (ContinuousLinearMap.id ℂ (ComplexMeasureBanach (hG.GeodesicRay o))) →L[ℂ]
      PolyharmonicBanachSpace hG hq hreg o lam R hR
        (ContinuousLinearMap.id ℂ (ComplexMeasureBanach (hG.GeodesicRay o)))) :
    ¬ Dynamics.IsHypercyclic U :=
  Dynamics.not_isHypercyclic_of_not_separableSpace not_separableSpace_fullMeasureSpace U

/-- Specialization of non-hypercyclicity to $\exp(t(P - \lambda I))$ on the full measure-norm
space. -/
theorem not_isHypercyclic_exp_fullMeasureSpace (t : ℂ) :
    ¬ Dynamics.IsHypercyclic
      (NormedSpace.exp (t • transitionSubOp (hG := hG) (hq := hq) (hreg := hreg) (o := o)
        (lam := lam) (R := R) (hR := hR)
        (ι := ContinuousLinearMap.id ℂ (ComplexMeasureBanach (hG.GeodesicRay o)))
        (fun _ _ h ↦ h))) :=
  not_isHypercyclic_any_fullMeasureSpace _

/-- Non-hypercyclicity on `PolyharmonicLpOneSpace`: for `0 < R ≤ 1`,
`transitionSubOp` is not hypercyclic. -/
theorem not_isHypercyclic_transitionSubOp_lpOne (hR1 : R ≤ 1) :
    ¬ Dynamics.IsHypercyclic
      (transitionSubOp (hG := hG) (hq := hq) (hreg := hreg) (o := o) (lam := lam) (R := R)
        (hR := hR)
        (ι := (boundaryUniformLpOneToComplexMeasure hG hreg
          (by omega : 1 ≤ q) o).toContinuousLinearMap)
        (boundaryUniformLpOneToComplexMeasure hG hreg (by omega : 1 ≤ q) o).injective) :=
  let _ : Nontrivial (Lp ℂ 1 (hG.boundaryUniformMeasure hreg (by omega : 1 ≤ q) o)) :=
    nontrivial_lp_one_boundaryUniformMeasure hG hreg (by omega : 1 ≤ q) o
  not_isHypercyclic_transitionSubOp
    (boundaryUniformLpOneToComplexMeasure hG hreg (by omega : 1 ≤ q) o).injective hR1

/-- Topological mixing on `PolyharmonicLpOneSpace`: for `0 < R < specDist q lam` and
`t ≠ 0`, $\exp(t(P - \lambda I))$ is topologically mixing. -/
theorem isTopologicallyMixing_exp_transitionSubOp_lpOne {t : ℂ} (ht : t ≠ 0) :
    Dynamics.IsTopologicallyMixing
      (⇑(NormedSpace.exp
        (t • transitionSubOp (hG := hG) (hq := hq) (hreg := hreg) (o := o) (lam := lam) (R := R)
          (hR := hR)
          (ι := (boundaryUniformLpOneToComplexMeasure hG hreg
            (by omega : 1 ≤ q) o).toContinuousLinearMap)
          (boundaryUniformLpOneToComplexMeasure hG hreg
            (by omega : 1 ≤ q) o).injective))) :=
  isTopologicallyMixing_exp_transitionSubOp
    (boundaryUniformLpOneToComplexMeasure hG hreg (by omega : 1 ≤ q) o).injective ht

/-- Hypercyclicity on `PolyharmonicLpOneSpace`: for `0 < R < specDist q lam` and `t ≠ 0`,
$\exp(t(P - \lambda I))$ is hypercyclic. -/
theorem isHypercyclic_exp_transitionSubOp_lpOne {t : ℂ} (ht : t ≠ 0) :
    Dynamics.IsHypercyclic
      (NormedSpace.exp
        (t • transitionSubOp (hG := hG) (hq := hq) (hreg := hreg) (o := o) (lam := lam) (R := R)
          (hR := hR)
          (ι := (boundaryUniformLpOneToComplexMeasure hG hreg
            (by omega : 1 ≤ q) o).toContinuousLinearMap)
          (boundaryUniformLpOneToComplexMeasure hG hreg
            (by omega : 1 ≤ q) o).injective)) :=
  let _ : TopologicalSpace.SeparableSpace
      (Lp ℂ 1 (hG.boundaryUniformMeasure hreg (by omega : 1 ≤ q) o)) :=
    hG.separableSpace_Lp_boundaryUniformMeasure hreg (by omega : 1 ≤ q) o 1 ENNReal.one_ne_top
  isHypercyclic_exp_transitionSubOp
    (boundaryUniformLpOneToComplexMeasure hG hreg (by omega : 1 ≤ q) o).injective ht

end OperatorsAndDynamics

/-! ### Concrete Non-Vacuity Realization on `SimpleGraph.regularTreeGraph (q + 1)` -/

section RegularTreeWitness

/-- Concrete non-vacuity realization on the canonical `(q + 1)`-regular tree
`SimpleGraph.regularTreeGraph (q + 1)` rooted at `SimpleGraph.regularTreeRoot (q + 1)`:
for every `2 ≤ q`, `λ ∉ l2Spectrum q`, `0 < R < specDist q lam` with `R ≤ 1`, and `t ≠ 0`,
`PolyharmonicLpOneSpace` is nontrivial, `P - λ I` is surjective and not hypercyclic,
`exp (t • (P - λ I))` is hypercyclic and topologically mixing on `PolyharmonicLpOneSpace`,
and no continuous linear operator is hypercyclic on the full measure-norm space. -/
theorem regularTree_polyharmonic_hypercyclicity {q : ℕ} (hq : 2 ≤ q) {lam : ℂ}
    (R : ℝ) [Fact (0 < R)] (hR : R < specDist q lam) (hR1 : R ≤ 1) {t : ℂ} (ht : t ≠ 0) :
    let hG := SimpleGraph.isTree_regularTreeGraph (q + 1)
    let hreg := SimpleGraph.isRegularOfDegree_regularTreeGraph (q + 1)
    let o := SimpleGraph.regularTreeRoot (q + 1)
    let ι_lp := boundaryUniformLpOneToComplexMeasure hG hreg (by omega : 1 ≤ q) o
    let T_lp := transitionSubOp (hG := hG) (hq := hq) (hreg := hreg) (o := o) (lam := lam)
      (R := R) (hR := hR) (ι := ι_lp.toContinuousLinearMap) ι_lp.injective
    Nontrivial (PolyharmonicLpOneSpace hG hq hreg o lam R hR) ∧
      Function.Surjective T_lp ∧
      ¬ Dynamics.IsHypercyclic T_lp ∧
      Dynamics.IsHypercyclic (NormedSpace.exp (t • T_lp)) ∧
      Dynamics.IsTopologicallyMixing (⇑(NormedSpace.exp (t • T_lp))) ∧
      ¬ Dynamics.IsHypercyclic
        (NormedSpace.exp (t • transitionSubOp (hG := hG) (hq := hq) (hreg := hreg) (o := o)
          (lam := lam) (R := R) (hR := hR)
          (ι := ContinuousLinearMap.id ℂ (ComplexMeasureBanach (hG.GeodesicRay o)))
          (fun _ _ h ↦ h))) := by
  dsimp only
  let hG := SimpleGraph.isTree_regularTreeGraph (q + 1)
  let hreg := SimpleGraph.isRegularOfDegree_regularTreeGraph (q + 1)
  let o := SimpleGraph.regularTreeRoot (q + 1)
  let _ : Nontrivial (Lp ℂ 1 (hG.boundaryUniformMeasure hreg (by omega : 1 ≤ q) o)) :=
    nontrivial_lp_one_boundaryUniformMeasure hG hreg (by omega : 1 ≤ q) o
  refine ⟨PolyharmonicBanachSpace.nontrivial
      (boundaryUniformLpOneToComplexMeasure hG hreg (by omega : 1 ≤ q) o).injective,
    surjective_transitionSubOp (boundaryUniformLpOneToComplexMeasure hG hreg
      (by omega : 1 ≤ q) o).injective,
    not_isHypercyclic_transitionSubOp_lpOne (hG := hG) (hreg := hreg) (o := o) hR1,
    isHypercyclic_exp_transitionSubOp_lpOne (hG := hG) (hreg := hreg) (o := o) ht,
    isTopologicallyMixing_exp_transitionSubOp_lpOne (hG := hG) (hreg := hreg) (o := o) ht,
    not_isHypercyclic_exp_fullMeasureSpace (hG := hG) (hreg := hreg) (o := o) t⟩

/-- Concrete existence of a valid radius `R = min 1 (specDist q lam / 2)` for every
`2 ≤ q`, `λ ∉ l2Spectrum q`, and `t ≠ 0` on `SimpleGraph.regularTreeGraph (q + 1)`. -/
theorem regularTree_polyharmonic_hypercyclicity_of_notMem {q : ℕ} (hq : 2 ≤ q) {lam : ℂ}
    (hlam : lam ∉ l2Spectrum q) {t : ℂ} (ht : t ≠ 0) :
    ∃ (R : ℝ) (_ : Fact (0 < R)) (hR : R < specDist q lam),
      let hG := SimpleGraph.isTree_regularTreeGraph (q + 1)
      let hreg := SimpleGraph.isRegularOfDegree_regularTreeGraph (q + 1)
      let o := SimpleGraph.regularTreeRoot (q + 1)
      let ι_lp := boundaryUniformLpOneToComplexMeasure hG hreg (by omega : 1 ≤ q) o
      let T_lp := transitionSubOp (hG := hG) (hq := hq) (hreg := hreg) (o := o) (lam := lam)
        (R := R) (hR := hR) (ι := ι_lp.toContinuousLinearMap) ι_lp.injective
      Nontrivial (PolyharmonicLpOneSpace hG hq hreg o lam R hR) ∧
        Function.Surjective T_lp ∧
        ¬ Dynamics.IsHypercyclic T_lp ∧
        Dynamics.IsHypercyclic (NormedSpace.exp (t • T_lp)) ∧
        Dynamics.IsTopologicallyMixing (⇑(NormedSpace.exp (t • T_lp))) := by
  have hsd : 0 < specDist q lam := specDist_pos hlam
  let R : ℝ := min 1 (specDist q lam / 2)
  have hR_pos : 0 < R := lt_min zero_lt_one (half_pos hsd)
  have hR_lt : R < specDist q lam := (min_le_right _ _).trans_lt (half_lt_self hsd)
  have hR1 : R ≤ 1 := min_le_left _ _
  have _ : Fact (0 < R) := ⟨hR_pos⟩
  obtain ⟨h1, h2, h3, h4, h5, _⟩ :=
    regularTree_polyharmonic_hypercyclicity hq R hR_lt hR1 ht
  exact ⟨R, ⟨hR_pos⟩, hR_lt, h1, h2, h3, h4, h5⟩

end RegularTreeWitness

end Papers.«arxiv_2202_07772»
