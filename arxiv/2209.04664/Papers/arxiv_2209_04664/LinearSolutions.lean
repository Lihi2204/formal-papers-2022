module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kramkov, Mihai Sîrbu, "Backward
   martingale transport and Fitzpatrick functions in pseudo-Euclidean spaces", arXiv:2209.04664,
   https://arxiv.org/abs/2209.04664, DOI: https://doi.org/10.1214/23-aap1998. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04664.LinearAlgebra
public import Papers.arxiv_2209_04664.OptimalityChar

/-!
# Linear Backward Martingale Transport and Affine Optimal Sets (Section 4, Theorem 9)

Formalization of Theorem 9 (`\label{th:9}`) from Section 4 (`\label{sec:linear}`) of Kramkov
and Sîrbu, *Backward martingale transport and Fitzpatrick functions in pseudo-Euclidean spaces*
(`arXiv:2209.04664v1`), under standard Lean axioms:

- **Theorem 9 (`\label{th:9}`, `affine_optimal_set_iff_linear_martingale`)**: For
  $S \in \mathcal{S}^d_m$ and a square-integrable $\mathbb{R}^d$-valued random variable $Y$ with
  positive-definite covariance matrix $\Sigma > 0$ and law $\nu = \mathrm{law}(Y)$, an
  optimal set $G \in \mathfrak{M}(S)$ for `\eqref{eq:6}` is an affine subspace of $\mathbb{R}^d$
  if and only if $X := \mathbb{E}[Y] + P(Y - \mathbb{E}[Y])$ satisfies the martingale property
  $\mathbb{E}[Y \mid X] = X$, where $P$ is the unique idempotent matrix of Theorem 7. In this
  case, $\mathrm{law}(X, Y)$ is the unique optimal plan for `\eqref{eq:4}` and
  $G = \{\mathbb{E}[Y] + P(x - \mathbb{E}[Y]) \mid x \in \mathbb{R}^d\}$ is the unique optimal
  affine subspace; moreover, if $G = \mathrm{supp}(\mathrm{law}(X))$, then $G$ is the
  unique optimal set for `\eqref{eq:6}`.

## Source correspondence

Corresponds to `bmt-plan.tex` (`arXiv:2209.04664v1`), Section 4
(`\label{sec:linear}`): Theorem 9 (`\label{th:9}`, `\eqref{eq:22}`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Pointwise

namespace Papers.arxiv_2209_04664

/-! ### 1. Mean, covariance matrix, and conditional-expectation bridges -/

section ProbabilisticSetup

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Mean vector $\mathbb{E}[Y] = \int Y \, d\mathbb{P}$ of an $\mathbb{R}^d$-valued random
variable. -/
def rvMean (Pmeas : Measure Ω) (Y : Ω → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ∫ ω, Y ω ∂Pmeas

/-- Covariance matrix $\Sigma_{ij} = \mathbb{E}[(Y^i - \mathbb{E}[Y^i])(Y^j - \mathbb{E}[Y^j])]$
of an $\mathbb{R}^d$-valued random variable. -/
def rvCovMatrix (Pmeas : Measure Ω) (Y : Ω → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ ω, (Y ω i - rvMean Pmeas Y i) * (Y ω j - rvMean Pmeas Y j) ∂Pmeas

theorem rvCovMatrix_def (Pmeas : Measure Ω) (Y : Ω → EuclideanSpace ℝ (Fin d)) :
    rvCovMatrix Pmeas Y =
      Matrix.of fun i j ↦ ∫ ω, (Y ω i - rvMean Pmeas Y i) * (Y ω j - rvMean Pmeas Y j) ∂Pmeas :=
  rfl

lemma hasFiniteMoment_two_map_of_memLp
    {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY : MemLp Y 2 Pmeas) :
    TauCeti.HasFiniteMoment 2 (Pmeas.map Y) := by
  refine (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (by norm_num) (by norm_num)
    (0 : EuclideanSpace ℝ (Fin d)) (Pmeas.map Y)).2 ?_
  rw [lintegral_map' (by fun_prop) hY.aemeasurable]
  have hint_sq : Integrable (fun ω ↦ ‖Y ω‖ ^ (2 : ℝ)) Pmeas :=
    hY.integrable_norm_rpow (by norm_num) (by norm_num)
  have hlt : ∫⁻ ω, ‖‖Y ω‖ ^ (2 : ℝ)‖ₑ ∂Pmeas < ⊤ := hint_sq.2
  have hcongr : ∀ ω, edist (0 : EuclideanSpace ℝ (Fin d)) (Y ω) ^ (2 : ℝ≥0∞).toReal =
      ‖‖Y ω‖ ^ (2 : ℝ)‖ₑ := fun ω ↦ by
    rw [ENNReal.toReal_ofNat, edist_zero_left, ENNReal.rpow_ofNat, eNorm_eq_nnNorm]
    simp
  simp_rw [hcongr]
  exact hlt.ne

lemma integrable_coord_sub_mean_sq
    {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY : MemLp Y 2 Pmeas) (i : Fin d) :
    Integrable (fun ω ↦ ((Y ω).ofLp i - (rvMean Pmeas Y).ofLp i) ^ 2) Pmeas := by
  have hintY : Integrable Y Pmeas :=
    memLp_one_iff_integrable.mp (hY.mono_exponent (by norm_num))
  have hcoord_sq : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) Pmeas := by
    have h := hY.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa [Real.rpow_two] using h
  let pi : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hcoord_i : Integrable (fun ω ↦ (Y ω).ofLp i) Pmeas := pi.integrable_comp hintY
  have hdom : Integrable (fun ω ↦ 2 * ‖Y ω‖ ^ 2 + 2 * ((rvMean Pmeas Y).ofLp i) ^ 2) Pmeas :=
    (hcoord_sq.const_mul 2).add (integrable_const _)
  have hae_sq : AEStronglyMeasurable
      (fun ω ↦ ((Y ω).ofLp i - (rvMean Pmeas Y).ofLp i) ^ 2) Pmeas :=
    ((hcoord_i.aestronglyMeasurable.sub aestronglyMeasurable_const).mul
      (hcoord_i.aestronglyMeasurable.sub aestronglyMeasurable_const)).congr
      (Filter.Eventually.of_forall fun ω ↦ (sq _).symm)
  refine hdom.mono' hae_sq (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_sq]
  have habs : |(Y ω).ofLp i| ≤ ‖Y ω‖ := PiLp.norm_apply_le (Y ω) i
  have hsq_le : ((Y ω).ofLp i) ^ 2 ≤ ‖Y ω‖ ^ 2 := by
    nlinarith [habs, norm_nonneg (Y ω), abs_nonneg ((Y ω).ofLp i), sq_abs ((Y ω).ofLp i)]
  nlinarith [sq_nonneg ((Y ω).ofLp i + (rvMean Pmeas Y).ofLp i)]

lemma integrable_coord_sub_mean_mul
    {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY : MemLp Y 2 Pmeas) (i j : Fin d) :
    Integrable (fun ω ↦ ((Y ω).ofLp i - (rvMean Pmeas Y).ofLp i) *
      ((Y ω).ofLp j - (rvMean Pmeas Y).ofLp j)) Pmeas := by
  have hi := integrable_coord_sub_mean_sq hY i
  have hj := integrable_coord_sub_mean_sq hY j
  let pi : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
  let pj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hae_m : AEStronglyMeasurable (fun ω ↦ ((Y ω).ofLp i - (rvMean Pmeas Y).ofLp i) *
      ((Y ω).ofLp j - (rvMean Pmeas Y).ofLp j)) Pmeas := by
    have hintY : Integrable Y Pmeas :=
      memLp_one_iff_integrable.mp (hY.mono_exponent (by norm_num))
    have hci : AEStronglyMeasurable (fun ω ↦ (Y ω).ofLp i) Pmeas :=
      (pi.integrable_comp hintY).aestronglyMeasurable
    have hcj : AEStronglyMeasurable (fun ω ↦ (Y ω).ofLp j) Pmeas :=
      (pj.integrable_comp hintY).aestronglyMeasurable
    exact (hci.sub aestronglyMeasurable_const).mul (hcj.sub aestronglyMeasurable_const)
  refine ((hi.add hj).const_mul (1 / 2 : ℝ)).mono' hae_m (Filter.Eventually.of_forall ?_)
  intro ω
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rcases abs_cases (((Y ω).ofLp i - (rvMean Pmeas Y).ofLp i) *
      ((Y ω).ofLp j - (rvMean Pmeas Y).ofLp j)) with ⟨habs, _⟩ | ⟨habs, _⟩
  · rw [habs]
    nlinarith [sq_nonneg ((Y ω).ofLp i - (rvMean Pmeas Y).ofLp i -
      ((Y ω).ofLp j - (rvMean Pmeas Y).ofLp j))]
  · rw [habs]
    nlinarith [sq_nonneg ((Y ω).ofLp i - (rvMean Pmeas Y).ofLp i +
      ((Y ω).ofLp j - (rvMean Pmeas Y).ofLp j))]

lemma rvCovMatrix_isSymm (Pmeas : Measure Ω) (Y : Ω → EuclideanSpace ℝ (Fin d)) :
    (rvCovMatrix Pmeas Y).IsSymm := by
  ext i j
  simp [rvCovMatrix, mul_comm]

private lemma integrable_finset_sum_aux {ι : Type*} (s : Finset ι)
    {Pmeas : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) Pmeas) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) Pmeas := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {ι : Type*} (s : Finset ι)
    {Pmeas : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) Pmeas) :
    ∫ ω, ∑ i ∈ s, f i ω ∂Pmeas = ∑ i ∈ s, ∫ ω, f i ω ∂Pmeas := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

lemma rvCovMatrix_quadForm
    {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY : MemLp Y 2 Pmeas)
    (u v : EuclideanSpace ℝ (Fin d)) :
    u.ofLp ⬝ᵥ (rvCovMatrix Pmeas Y *ᵥ v.ofLp) =
      ∫ ω, ⟪u, Y ω - rvMean Pmeas Y⟫_ℝ * ⟪v, Y ω - rvMean Pmeas Y⟫_ℝ ∂Pmeas := by
  have hsum_eq :
      (fun ω ↦ ⟪u, Y ω - rvMean Pmeas Y⟫_ℝ * ⟪v, Y ω - rvMean Pmeas Y⟫_ℝ) =
      fun ω ↦ ∑ i : Fin d, ∑ j : Fin d,
        (u.ofLp i * v.ofLp j) *
          (((Y ω).ofLp i - (rvMean Pmeas Y).ofLp i) *
            ((Y ω).ofLp j - (rvMean Pmeas Y).ofLp j)) := by
    ext ω
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, WithLp.ofLp_sub,
      Pi.sub_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum_eq, integral_finset_sum_aux Finset.univ fun i _ ↦
    integrable_finset_sum_aux Finset.univ fun j _ ↦
      (integrable_coord_sub_mean_mul hY i j).const_mul _]
  simp_rw [integral_finset_sum_aux Finset.univ fun j _ ↦
      (integrable_coord_sub_mean_mul hY _ j).const_mul _,
    integral_const_mul, dotProduct, Matrix.mulVec, dotProduct]
  simp only [rvCovMatrix, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [rvMean]
  simp only [← integral_const_mul, ← integral_mul_const]
  congr 1
  ext ω
  ring

lemma rvCovMatrix_posSemidef
    {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY : MemLp Y 2 Pmeas) :
    (rvCovMatrix Pmeas Y).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (rvCovMatrix_isSymm Pmeas Y), fun v ↦ ?_⟩
  simp only [star_trivial]
  have h := rvCovMatrix_quadForm hY (WithLp.toLp 2 v) (WithLp.toLp 2 v)
  rw [h]
  exact integral_nonneg fun ω ↦ mul_self_nonneg _

lemma rvCovMatrix_bilinear_lin
    {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY : MemLp Y 2 Pmeas)
    (A B : Matrix (Fin d) (Fin d) ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ⟪u, A.toEuclideanLin (Y ω - rvMean Pmeas Y)⟫_ℝ *
        ⟪v, B.toEuclideanLin (Y ω - rvMean Pmeas Y)⟫_ℝ ∂Pmeas =
      u.ofLp ⬝ᵥ ((A * rvCovMatrix Pmeas Y * Bᵀ) *ᵥ v.ofLp) := by
  let u' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Aᵀ *ᵥ u.ofLp)
  let v' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Bᵀ *ᵥ v.ofLp)
  have h1 : ∀ w : EuclideanSpace ℝ (Fin d), ⟪u, A.toEuclideanLin w⟫_ℝ = ⟪u', w⟫_ℝ := by
    intro w
    have hAw : (A.toEuclideanLin w).ofLp = A *ᵥ w.ofLp := rfl
    simp only [u', PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hAw,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have h2 : ∀ w : EuclideanSpace ℝ (Fin d), ⟪v, B.toEuclideanLin w⟫_ℝ = ⟪v', w⟫_ℝ := by
    intro w
    have hBw : (B.toEuclideanLin w).ofLp = B *ᵥ w.ofLp := rfl
    simp only [v', PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hBw,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [h1, h2]
  rw [← rvCovMatrix_quadForm hY u' v']
  dsimp [u', v']
  calc (Aᵀ *ᵥ u.ofLp) ⬝ᵥ (rvCovMatrix Pmeas Y *ᵥ (Bᵀ *ᵥ v.ofLp))
      = (rvCovMatrix Pmeas Y *ᵥ (Bᵀ *ᵥ v.ofLp)) ⬝ᵥ (Aᵀ *ᵥ u.ofLp) := dotProduct_comm _ _
    _ = ((rvCovMatrix Pmeas Y *ᵥ (Bᵀ *ᵥ v.ofLp)) ᵥ* Aᵀ) ⬝ᵥ u.ofLp :=
          Matrix.dotProduct_mulVec _ _ _
    _ = (A *ᵥ (rvCovMatrix Pmeas Y *ᵥ (Bᵀ *ᵥ v.ofLp))) ⬝ᵥ u.ofLp := by
          rw [Matrix.vecMul_transpose]
    _ = u.ofLp ⬝ᵥ ((A * rvCovMatrix Pmeas Y * Bᵀ) *ᵥ v.ofLp) := by
          rw [dotProduct_comm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

lemma isMartingaleCoupling_map_iff_condExp_ae_eq
    {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {X Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hX_int : Integrable X Pmeas) (hY_int : Integrable Y Pmeas) :
    IsMartingaleCoupling Prod.fst Prod.snd (Pmeas.map (fun ω ↦ (X ω, Y ω))) ↔
      Pmeas[Y | MeasurableSpace.comap X inferInstance] =ᵐ[Pmeas] X := by
  have hmX : MeasurableSpace.comap X inferInstance ≤ ‹MeasurableSpace Ω› := hX_meas.comap_le
  have hXY_meas : Measurable (fun ω ↦ (X ω, Y ω)) := hX_meas.prodMk hY_meas
  have hfst_int : Integrable (Prod.fst : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)) (Pmeas.map (fun ω ↦ (X ω, Y ω))) :=
    (integrable_map_measure continuous_fst.aestronglyMeasurable hXY_meas.aemeasurable).mpr hX_int
  have hsnd_int : Integrable (Prod.snd : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)) (Pmeas.map (fun ω ↦ (X ω, Y ω))) :=
    (integrable_map_measure continuous_snd.aestronglyMeasurable hXY_meas.aemeasurable).mpr hY_int
  rw [isMartingaleCoupling_iff_forall_setIntegral_eq]
  refine ⟨fun ⟨_, _, _, _, hmart⟩ ↦ ?_, fun hcond ↦
    ⟨inferInstance, measurable_fst, hfst_int, hsnd_int, fun B hB ↦ ?_⟩⟩
  · symm
    refine ae_eq_condExp_of_forall_setIntegral_eq hmX hY_int
      (fun s _ _ ↦ hX_int.integrableOn) (fun s hs _ ↦ ?_) ?_
    · rcases hs with ⟨B, hB, rfl⟩
      have h1 : ∫ ω in X ⁻¹' B, X ω ∂Pmeas =
          ∫ p in Prod.fst ⁻¹' B, p.1 ∂(Pmeas.map (fun ω ↦ (X ω, Y ω))) := by
        have hpre : (fun ω ↦ (X ω, Y ω)) ⁻¹' (Prod.fst ⁻¹' B) = X ⁻¹' B := rfl
        rw [← hpre, ← setIntegral_map (measurable_fst hB)
          continuous_fst.aestronglyMeasurable hXY_meas.aemeasurable]
      have h2 : ∫ ω in X ⁻¹' B, Y ω ∂Pmeas =
          ∫ p in Prod.fst ⁻¹' B, p.2 ∂(Pmeas.map (fun ω ↦ (X ω, Y ω))) := by
        have hpre : (fun ω ↦ (X ω, Y ω)) ⁻¹' (Prod.fst ⁻¹' B) = X ⁻¹' B := rfl
        rw [← hpre, ← setIntegral_map (measurable_fst hB)
          continuous_snd.aestronglyMeasurable hXY_meas.aemeasurable]
      rw [h1, h2, hmart B hB]
    · exact (comap_measurable X).stronglyMeasurable.aestronglyMeasurable
  · have hs : MeasurableSet[MeasurableSpace.comap X inferInstance] (X ⁻¹' B) := ⟨B, hB, rfl⟩
    have h1 : ∫ p in Prod.fst ⁻¹' B, p.1 ∂(Pmeas.map (fun ω ↦ (X ω, Y ω))) =
        ∫ ω in X ⁻¹' B, X ω ∂Pmeas := by
      have hpre : (fun ω ↦ (X ω, Y ω)) ⁻¹' (Prod.fst ⁻¹' B) = X ⁻¹' B := rfl
      rw [← hpre, ← setIntegral_map (measurable_fst hB)
        continuous_fst.aestronglyMeasurable hXY_meas.aemeasurable]
    have h2 : ∫ p in Prod.fst ⁻¹' B, p.2 ∂(Pmeas.map (fun ω ↦ (X ω, Y ω))) =
        ∫ ω in X ⁻¹' B, Y ω ∂Pmeas := by
      have hpre : (fun ω ↦ (X ω, Y ω)) ⁻¹' (Prod.fst ⁻¹' B) = X ⁻¹' B := rfl
      rw [← hpre, ← setIntegral_map (measurable_fst hB)
        continuous_snd.aestronglyMeasurable hXY_meas.aemeasurable]
    rw [h1, h2, ← setIntegral_congr_ae (hmX _ hs) (hcond.mono fun ω hω _ ↦ hω),
      setIntegral_condExp hmX hY_int hs]

private lemma unique_plan_of_ae_eq_graph
    {Pmeas : Measure Ω}
    {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY_meas : Measurable Y)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hf_meas : Measurable f)
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ_snd : γ.map Prod.snd = Pmeas.map Y)
    (hγ_supp : ∀ p ∈ γ.support, p.1 = f p.2) :
    γ = Pmeas.map (fun ω ↦ (f (Y ω), Y ω)) := by
  have hae_supp : ∀ᵐ p ∂γ, p ∈ γ.support := by
    rw [ae_iff]
    change γ γ.supportᶜ = 0
    exact MeasureTheory.Measure.measure_compl_support (μ := γ)
  have hae_id : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (f p.2, p.2)) =ᵐ[γ] id :=
    hae_supp.mono fun p hp ↦ Prod.ext (hγ_supp p hp).symm rfl
  have h1 : γ = γ.map (fun p ↦ (f p.2, p.2)) := by
    rw [Measure.map_congr hae_id, Measure.map_id]
  let g : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) := fun y ↦ (f y, y)
  have hg_meas : Measurable g := hf_meas.prodMk measurable_id
  have hcomp : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (f p.2, p.2)) =
      g ∘ Prod.snd := rfl
  rw [h1, hcomp, ← Measure.map_map hg_meas measurable_snd, hγ_snd,
    Measure.map_map hg_meas hY_meas]
  rfl

end ProbabilisticSetup

/-! ### 2. Theorem 9 (`\label{th:9}`): Affine optimal sets and linear martingales -/

section Theorem9

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private lemma condExp_inner_ortho
    {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {X Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hX_meas : Measurable X) (hX : MemLp X 2 Pmeas) (hY : MemLp Y 2 Pmeas)
    (hcond : Pmeas[Y | MeasurableSpace.comap X inferInstance] =ᵐ[Pmeas] X)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ⟪v, X ω - rvMean Pmeas X⟫_ℝ * ⟪u, Y ω - X ω⟫_ℝ ∂Pmeas = 0 := by
  have hmX : MeasurableSpace.comap X inferInstance ≤ ‹MeasurableSpace Ω› := hX_meas.comap_le
  have hintY : Integrable Y Pmeas :=
    memLp_one_iff_integrable.mp (hY.mono_exponent (by norm_num))
  let g : Ω → ℝ := fun ω ↦ ⟪v, X ω - rvMean Pmeas X⟫_ℝ
  have hg_meas : StronglyMeasurable[MeasurableSpace.comap X inferInstance] g :=
    ((continuous_const.inner (continuous_id.sub continuous_const)).measurable.comp
      (comap_measurable X)).stronglyMeasurable
  have hg_memLp : MemLp g 2 Pmeas :=
    (innerSL ℝ v).lipschitzWith.comp_memLp (map_zero _) (hX.sub (memLp_const _))
  have huY_memLp : MemLp (fun ω ↦ ⟪u, Y ω⟫_ℝ) 2 Pmeas :=
    (innerSL ℝ u).lipschitzWith.comp_memLp (map_zero _) hY
  have huX_memLp : MemLp (fun ω ↦ ⟪u, X ω⟫_ℝ) 2 Pmeas :=
    (innerSL ℝ u).lipschitzWith.comp_memLp (map_zero _) hX
  have hint_gY : Integrable (fun ω ↦ g ω * ⟪u, Y ω⟫_ℝ) Pmeas := hg_memLp.integrable_mul huY_memLp
  have hint_gX : Integrable (fun ω ↦ g ω * ⟪u, X ω⟫_ℝ) Pmeas := hg_memLp.integrable_mul huX_memLp
  have hcond_u : Pmeas[fun ω ↦ ⟪u, Y ω⟫_ℝ | MeasurableSpace.comap X inferInstance] =ᵐ[Pmeas]
      fun ω ↦ ⟪u, X ω⟫_ℝ := by
    have h1 := ContinuousLinearMap.comp_condExp_comm hintY (innerSL ℝ u)
      (m := MeasurableSpace.comap X inferInstance)
    exact h1.symm.trans (hcond.mono fun ω hω ↦ congrArg (innerSL ℝ u) hω)
  have heq1 : ∫ ω, g ω * ⟪u, Y ω⟫_ℝ ∂Pmeas =
      ∫ ω, Pmeas[fun ω' ↦ g ω' * ⟪u, Y ω'⟫_ℝ | MeasurableSpace.comap X inferInstance] ω ∂Pmeas :=
    (integral_condExp hmX).symm
  have heq2 : Pmeas[fun ω' ↦ g ω' * ⟪u, Y ω'⟫_ℝ | MeasurableSpace.comap X inferInstance] =ᵐ[Pmeas]
      fun ω' ↦ g ω' * ⟪u, X ω'⟫_ℝ :=
    (condExp_mul_of_stronglyMeasurable_left hg_meas hint_gY
      ((innerSL ℝ u).integrable_comp hintY)).trans
      (hcond_u.mono fun ω hω ↦ by dsimp only [Pi.mul_apply]; rw [hω])
  have heq3 : ∫ ω, g ω * ⟪u, Y ω⟫_ℝ ∂Pmeas = ∫ ω, g ω * ⟪u, X ω⟫_ℝ ∂Pmeas :=
    heq1.trans (integral_congr_ae heq2)
  have hsub_fn : (fun ω ↦ g ω * ⟪u, Y ω - X ω⟫_ℝ) =
      fun ω ↦ g ω * ⟪u, Y ω⟫_ℝ - g ω * ⟪u, X ω⟫_ℝ := by
    ext ω
    rw [inner_sub_right, mul_sub]
  rw [hsub_fn, integral_sub hint_gY hint_gX, heq3, sub_self]

/-- **Theorem 9 (`\label{th:9}`, `\eqref{eq:22}`)**: Let $S \in \mathcal{S}^d_m$ and
$Y \in \mathcal{L}_2(\mathbb{R}^d)$ on $(\Omega, \mathcal{F}, \mathbb{P})$ with positive-definite
covariance matrix $\Sigma > 0$ and law $\nu := \mathrm{law}(Y)$. Let $P$ be the unique
idempotent matrix satisfying Theorem 7 (`existsUnique_idempotent_proj`). Then:
- `(a)` An optimal set $G \in \mathfrak{M}(S)$ for `\eqref{eq:6}` is an affine subspace of
  $\mathbb{R}^d$
if and only if
- `(b)` $X := \mathbb{E}[Y] + P(Y - \mathbb{E}[Y])$ satisfies $\mathbb{E}[Y \mid X] = X$
  $\mathbb{P}$-almost surely.

In this case, $\mathrm{law}(X, Y)$ is the unique optimal plan for `\eqref{eq:4}` and
$$G_0 := \{\mathbb{E}[Y] + P(x - \mathbb{E}[Y]) \mid x \in \mathbb{R}^d\}$$
is the unique affine optimal set for `\eqref{eq:6}`. Moreover, if $G_0 =
\mathrm{supp}(\mathrm{law}(X))$, then $G_0$ is the unique optimal set for
`\eqref{eq:6}`. -/
theorem affine_optimal_set_iff_linear_martingale
    {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ} (hS : IsPseudoEuclideanMatrix S m)
    {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY_meas : Measurable Y)
    (hY : MemLp Y 2 Pmeas) (hSigma : (rvCovMatrix Pmeas Y).PosDef) :
    let ν := Pmeas.map Y
    let P := Classical.choose (existsUnique_idempotent_proj hS hSigma)
    let μY := rvMean Pmeas Y
    let X : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ μY + P.toEuclideanLin (Y ω - μY)
    let G₀ : Set (EuclideanSpace ℝ (Fin d)) :=
      {z | ∃ x : EuclideanSpace ℝ (Fin d), z = μY + P.toEuclideanLin (x - μY)}
    ((∃ G : Set (EuclideanSpace ℝ (Fin d)),
        (∃ A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), (A : Set _) = G) ∧
        IsMaximalSMonotone S G ∧
        ∀ G', IsMaximalSMonotone S G' → dualValue S ν G ≤ dualValue S ν G') ↔
      Pmeas[Y | MeasurableSpace.comap X inferInstance] =ᵐ[Pmeas] X) ∧
    (Pmeas[Y | MeasurableSpace.comap X inferInstance] =ᵐ[Pmeas] X →
      IsBackwardMartingalePlan ν (Pmeas.map (fun ω ↦ (X ω, Y ω))) ∧
      (∀ γ', IsBackwardMartingalePlan ν γ' →
        primalValue S γ' ≤ primalValue S (Pmeas.map (fun ω ↦ (X ω, Y ω)))) ∧
      (∀ γ', IsBackwardMartingalePlan ν γ' →
        primalValue S (Pmeas.map (fun ω ↦ (X ω, Y ω))) ≤ primalValue S γ' →
        γ' = Pmeas.map (fun ω ↦ (X ω, Y ω))) ∧
      IsMaximalSMonotone S G₀ ∧
      (∀ G', IsMaximalSMonotone S G' → dualValue S ν G₀ ≤ dualValue S ν G') ∧
      (∀ G', IsMaximalSMonotone S G' →
        (∃ A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), (A : Set _) = G') →
        (∀ H, IsMaximalSMonotone S H → dualValue S ν G' ≤ dualValue S ν H) →
        G' = G₀) ∧
      (G₀ = (Pmeas.map X).support →
        ∀ G', IsMaximalSMonotone S G' →
          (∀ H, IsMaximalSMonotone S H → dualValue S ν G' ≤ dualValue S ν H) →
          G' = G₀)) := by
  intro ν P μY X G₀
  have hP_spec := Classical.choose_spec (existsUnique_idempotent_proj hS hSigma)
  obtain ⟨⟨hP_idem, hPSigma_symm, hSP_symm, hPSigma_psd, hIPSigma_psd, hSP_psd, hSIP_nsd⟩,
    hP_uniq⟩ := hP_spec
  obtain ⟨⟨Q, R⟩, ⟨hQ, hR, hsum, hQSQ, hRSR, hQSR⟩, _⟩ := existsUnique_riccati_decomp hS hSigma
  have hP_props := idempotent_proj_properties hS hSigma hP_idem hPSigma_symm hSP_symm
    hPSigma_psd hIPSigma_psd hSP_psd hSIP_nsd hQ hR hsum hQSQ hRSR hQSR
  have hU_pd : (S * (2 • P - 1)).PosDef := hP_props.2.2.2.2
  have hG₀_char := (affine_maximal_strictly_sMonotone_iff hS G₀).mpr
    ⟨μY, P, hP_idem, hSP_symm, hSP_psd, hSIP_nsd, hU_pd, rfl⟩
  have hG₀_max : IsMaximalSMonotone S G₀ := hG₀_char.2.1
  have hG₀_sproj : ∀ y, sProj S G₀ y = {μY + P.toEuclideanLin (y - μY)} :=
    sProj_affine_maximal_strictly_sMonotone hS hP_idem hSP_symm hSP_psd hSIP_nsd hU_pd rfl
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hY_meas.aemeasurable).mpr inferInstance
  have hν_mom : TauCeti.HasFiniteMoment 2 ν := hasFiniteMoment_two_map_of_memLp hY
  have hintY : Integrable Y Pmeas :=
    memLp_one_iff_integrable.mp (hY.mono_exponent (by norm_num))
  have hX_meas : Measurable X := by fun_prop
  have hX_memLp : MemLp X 2 Pmeas := by
    have hlin : MemLp (fun ω ↦ P.toEuclideanLin.toContinuousLinearMap (Y ω - μY)) 2 Pmeas :=
      P.toEuclideanLin.toContinuousLinearMap.lipschitzWith.comp_memLp (map_zero _)
        (hY.sub (memLp_const μY))
    exact (memLp_const μY).add hlin
  have hintX : Integrable X Pmeas :=
    memLp_one_iff_integrable.mp (hX_memLp.mono_exponent (by norm_num))
  have h_b_imp :
      Pmeas[Y | MeasurableSpace.comap X inferInstance] =ᵐ[Pmeas] X →
      IsBackwardMartingalePlan ν (Pmeas.map (fun ω ↦ (X ω, Y ω))) ∧
      (∀ γ', IsBackwardMartingalePlan ν γ' →
        primalValue S γ' ≤ primalValue S (Pmeas.map (fun ω ↦ (X ω, Y ω)))) ∧
      (∀ γ', IsBackwardMartingalePlan ν γ' →
        primalValue S (Pmeas.map (fun ω ↦ (X ω, Y ω))) ≤ primalValue S γ' →
        γ' = Pmeas.map (fun ω ↦ (X ω, Y ω))) ∧
      IsMaximalSMonotone S G₀ ∧
      (∀ G', IsMaximalSMonotone S G' → dualValue S ν G₀ ≤ dualValue S ν G') := by
    intro hcond
    let γ₀ := Pmeas.map (fun ω ↦ (X ω, Y ω))
    have hXY_meas : Measurable (fun ω ↦ (X ω, Y ω)) := hX_meas.prodMk hY_meas
    have hγ₀_prob : IsProbabilityMeasure γ₀ :=
      (Measure.isProbabilityMeasure_map_iff hXY_meas.aemeasurable).mpr inferInstance
    have hγ₀_mom : TauCeti.HasFiniteMoment 2 γ₀ := by
      refine (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (by norm_num) (by norm_num)
        ((0 : EuclideanSpace ℝ (Fin d)), (0 : EuclideanSpace ℝ (Fin d))) γ₀).2 ?_
      rw [lintegral_map' (by fun_prop) hXY_meas.aemeasurable]
      have hX_mom_lt : ∫⁻ ω, edist (0 : EuclideanSpace ℝ (Fin d)) (X ω) ^ (2 : ℝ≥0∞).toReal ∂Pmeas <
          ⊤ := by
        have h := (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (by norm_num)
          (by norm_num) (0 : EuclideanSpace ℝ (Fin d)) (Pmeas.map X)).1
          (hasFiniteMoment_two_map_of_memLp hX_memLp)
        rw [lintegral_map' (by fun_prop) hX_meas.aemeasurable] at h
        exact lt_top_iff_ne_top.mpr h
      have hY_mom_lt : ∫⁻ ω, edist (0 : EuclideanSpace ℝ (Fin d)) (Y ω) ^ (2 : ℝ≥0∞).toReal ∂Pmeas <
          ⊤ := by
        have h := (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (by norm_num)
          (by norm_num) (0 : EuclideanSpace ℝ (Fin d)) ν).1 hν_mom
        rw [lintegral_map' (by fun_prop) hY_meas.aemeasurable] at h
        exact lt_top_iff_ne_top.mpr h
      have hsum_lt : ∫⁻ ω, (edist (0 : EuclideanSpace ℝ (Fin d)) (X ω) ^ (2 : ℝ≥0∞).toReal +
          edist (0 : EuclideanSpace ℝ (Fin d)) (Y ω) ^ (2 : ℝ≥0∞).toReal) ∂Pmeas < ⊤ := by
        rw [lintegral_add_left' (by fun_prop)]
        exact ENNReal.add_lt_top.mpr ⟨hX_mom_lt, hY_mom_lt⟩
      refine ne_of_lt ((lintegral_mono fun ω ↦ ?_).trans_lt hsum_lt)
      simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, Prod.edist_eq]
      rcases max_cases (edist (0 : EuclideanSpace ℝ (Fin d)) (X ω))
          (edist (0 : EuclideanSpace ℝ (Fin d)) (Y ω)) with ⟨hmax, _⟩ | ⟨hmax, _⟩
      · rw [hmax]; exact le_self_add
      · rw [hmax]; exact le_add_self
    have hγ₀_snd : γ₀.map Prod.snd = ν := by
      rw [Measure.map_map measurable_snd hXY_meas]
      rfl
    have hγ₀_mart : IsMartingaleCoupling Prod.fst Prod.snd γ₀ :=
      (isMartingaleCoupling_map_iff_condExp_ae_eq hX_meas hY_meas hintX hintY).mpr hcond
    have hγ₀_plan : IsBackwardMartingalePlan ν γ₀ := ⟨hγ₀_prob, hγ₀_mom, hγ₀_snd, hγ₀_mart⟩
    have hγ₀_supp : ∀ p ∈ γ₀.support, p.1 ∈ sProj S G₀ p.2 := by
      let C : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
        {p | p.1 = μY + P.toEuclideanLin (p.2 - μY)}
      have hC_cl : IsClosed C :=
        isClosed_eq continuous_fst
          (continuous_const.add (P.toEuclideanLin.toContinuousLinearMap.continuous.comp
            (continuous_snd.sub continuous_const)))
      have hnullC : γ₀ Cᶜ = 0 := by
        rw [Measure.map_apply hXY_meas hC_cl.measurableSet.compl]
        have hempty : (fun ω ↦ (X ω, Y ω)) ⁻¹' Cᶜ = ∅ := by
          ext ω; simp [C, X]
        rw [hempty, measure_empty]
      intro p hp
      rw [hG₀_sproj, mem_singleton_iff]
      by_contra hnot
      exact Measure.subset_compl_support_of_isOpen hC_cl.isOpen_compl hnullC hnot hp
    obtain ⟨hγ₀_opt, hG₀_opt⟩ :=
      (optimal_iff_mem_sProj_support hS hν_mom hγ₀_plan hG₀_max).mpr hγ₀_supp
    refine ⟨hγ₀_plan, hγ₀_opt, fun γ' hγ' hge' ↦ ?_, hG₀_max, hG₀_opt⟩
    have hsupp' : ∀ p ∈ γ'.support, p.1 ∈ sProj S G₀ p.2 :=
      (optimal_iff_mem_sProj_support hS hν_mom hγ' hG₀_max).mp
        ⟨fun γ'' hγ'' ↦ (hγ₀_opt γ'' hγ'').trans hge', hG₀_opt⟩
    have hsupp'_eq : ∀ p ∈ γ'.support, p.1 = μY + P.toEuclideanLin (p.2 - μY) := fun p hp ↦ by
      have h := hsupp' p hp
      rwa [hG₀_sproj, mem_singleton_iff] at h
    exact unique_plan_of_ae_eq_graph hY_meas (fun y ↦ μY + P.toEuclideanLin (y - μY))
      (by fun_prop) hγ'.map_snd_eq hsupp'_eq
  have h_a_imp :
      ∀ G : Set (EuclideanSpace ℝ (Fin d)),
        (∃ A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), (A : Set _) = G) →
        IsMaximalSMonotone S G →
        (∀ G', IsMaximalSMonotone S G' → dualValue S ν G ≤ dualValue S ν G') →
        Pmeas[Y | MeasurableSpace.comap X inferInstance] =ᵐ[Pmeas] X ∧ G = G₀ := by
    rintro G ⟨A, hAG⟩ hG_max hG_opt
    obtain ⟨γ₀, G_star, hγ₀_plan, hG_star_max, heq₀, hγ₀_opt, _⟩ :=
      exists_optimal_primal_and_dual hS hν_mom
    have : IsProbabilityMeasure γ₀ := hγ₀_plan.isProbabilityMeasure
    have hsupp_G : ∀ p ∈ γ₀.support, p.1 ∈ sProj S G p.2 :=
      (optimal_iff_mem_sProj_support hS hν_mom hγ₀_plan hG_max).mp ⟨hγ₀_opt, hG_opt⟩
    have hG_ne : G.Nonempty := by
      have hsupp_ne : γ₀.support.Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have h0 : γ₀ Set.univ = 0 := by
          have h1 : γ₀ γ₀.supportᶜ = 0 :=
            MeasureTheory.Measure.measure_compl_support (μ := γ₀)
          rwa [hempty, Set.compl_empty] at h1
        rw [measure_univ] at h0
        exact one_ne_zero h0
      obtain ⟨p, hp⟩ := hsupp_ne
      exact ⟨p.1, (mem_sProj_iff.mp (hsupp_G p hp)).1⟩
    have hstrict : ∀ x ∈ G, ∀ y ∈ G, x ≠ y → 0 < pseudoSq S (x - y) := by
      intro x₀ hx₀ x₁ hx₁ hne
      by_contra hle0
      have hge0 : 0 ≤ pseudoSq S (x₁ - x₀) := hG_max.isSMonotone x₁ hx₁ x₀ hx₀
      have hle0' : ¬0 < pseudoSq S (x₁ - x₀) := by
        rwa [← neg_sub, pseudoSq_neg]
      have hsq0 : pseudoSq S (x₁ - x₀) = 0 := le_antisymm (not_lt.mp hle0') hge0
      have hline : ∀ t : ℝ, x₀ + t • (x₁ - x₀) ∈ G := by
        intro t
        rw [← hAG] at hx₀ hx₁ ⊢
        have hv : x₁ -ᵥ x₀ ∈ A.direction := AffineSubspace.vsub_mem_direction hx₁ hx₀
        have hmem := AffineSubspace.vadd_mem_of_mem_direction (A.direction.smul_mem t hv) hx₀
        simpa [vsub_eq_sub, vadd_eq_add, add_comm] using hmem
      have hfitz_top : ∀ y : EuclideanSpace ℝ (Fin d),
          pseudoInner S (y - x₀) (x₁ - x₀) ≠ 0 → fitzpatrickS S G y = ⊤ := by
        intro y hortho
        rw [fitzpatrickS_def]
        refine eq_top_iff.mpr (le_of_forall_lt fun b hb ↦ lt_iSup_iff.mpr ?_)
        set r : ℝ := b.toReal
        set c₀ : ℝ := pseudoInner S x₀ y - (1 / 2 : ℝ) * pseudoSq S x₀
        set α : ℝ := pseudoInner S (y - x₀) (x₁ - x₀)
        let t : ℝ := (|r - c₀| + 1) / α
        refine ⟨x₀ + t • (x₁ - x₀), lt_iSup_iff.mpr ⟨hline t,
          (EReal.le_coe_toReal hb.ne).trans_lt (EReal.coe_lt_coe_iff.mpr ?_)⟩⟩
        have hval : pseudoInner S (x₀ + t • (x₁ - x₀)) y -
            (1 / 2 : ℝ) * pseudoSq S (x₀ + t • (x₁ - x₀)) = c₀ + t * α := by
          rw [pseudoInner_add_left, pseudoInner_smul_left, pseudoSq_add hS.isSymm]
          simp only [pseudoSq_def] at hsq0 ⊢
          rw [pseudoInner_smul_left, pseudoInner_symm hS.isSymm (x₁ - x₀) (t • (x₁ - x₀)),
            pseudoInner_smul_left, hsq0]
          have hsym1 : pseudoInner S x₀ (t • (x₁ - x₀)) =
              t * pseudoInner S x₀ (x₁ - x₀) := by
            rw [pseudoInner_symm hS.isSymm x₀ (t • (x₁ - x₀)), pseudoInner_smul_left,
              pseudoInner_symm hS.isSymm (x₁ - x₀) x₀]
          have hsym2 : pseudoInner S (x₁ - x₀) y = pseudoInner S y (x₁ - x₀) :=
            pseudoInner_symm hS.isSymm (x₁ - x₀) y
          have hsub_in : pseudoInner S (y - x₀) (x₁ - x₀) =
              pseudoInner S y (x₁ - x₀) - pseudoInner S x₀ (x₁ - x₀) :=
            pseudoInner_sub_left S y x₀ (x₁ - x₀)
          simp only [c₀, α, pseudoSq_def]
          rw [hsym1, hsym2, hsub_in]
          ring
        rw [hval]
        have htα : t * α = |r - c₀| + 1 := div_mul_cancel₀ _ hortho
        rw [htα]
        linarith [le_abs_self (r - c₀)]
      have hdual_lt_top : dualValue S ν G < ⊤ := by
        have hle : dualValue S ν G ≤ dualValue S ν G_star := hG_opt G_star hG_star_max
        rw [← heq₀] at hle
        exact hle.trans_lt (EReal.coe_lt_top _)
      have hae_fin_ν : ∀ᵐ y ∂ν, fitzpatrickS S G y ≠ ⊤ := by
        obtain ⟨⟨_, hlsc_ψ, _, _⟩, _, _⟩ :=
          fitzpatrickS_closed_convex_and_sandwich hS hG_max
        let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun y ↦
          (fitzpatrickS S G y - (((1 / 2 : ℝ) * pseudoSq S y : ℝ) : EReal)).toENNReal
        have hg_meas : Measurable g := by
          have hm1 : Measurable (fitzpatrickS S G) := hlsc_ψ.measurable
          have hm2 : Measurable (fun y ↦ (((1 / 2 : ℝ) * pseudoSq S y : ℝ) : EReal)) :=
            measurable_coe_real_ereal.comp (measurable_const.mul (continuous_pseudoSq S).measurable)
          exact (hm1.sub hm2).ereal_toENNReal
        have hlint_lt : ∫⁻ y, g y ∂ν < ⊤ := by
          by_contra htop
          rw [not_lt, top_le_iff] at htop
          have hd : dualValue S ν G = ⊤ := by
            change (((∫⁻ y, g y ∂ν : ℝ≥0∞) : EReal) +
              (((1 / 2 : ℝ) * ∫ y, pseudoSq S y ∂ν : ℝ) : EReal)) = ⊤
            rw [htop]
            exact EReal.top_add_coe _
          rw [hd] at hdual_lt_top
          exact lt_irrefl ⊤ hdual_lt_top
        have hae_g : ∀ᵐ y ∂ν, g y ≠ ⊤ := (ae_lt_top hg_meas hlint_lt.ne).mono fun y hy ↦ hy.ne
        refine hae_g.mono fun y hy hyt ↦ hy ?_
        dsimp [g]
        rw [hyt, ← EReal.coe_mul, EReal.top_sub_coe]
        rfl
      have hae_ortho : ∀ᵐ ω ∂Pmeas, pseudoInner S (Y ω - x₀) (x₁ - x₀) = 0 := by
        have hae_y : ∀ᵐ y ∂ν, pseudoInner S (y - x₀) (x₁ - x₀) = 0 :=
          hae_fin_ν.mono fun y hy ↦ by_contra fun hortho ↦ hy (hfitz_top y hortho)
        exact ae_of_ae_map hY_meas.aemeasurable hae_y
      let v : EuclideanSpace ℝ (Fin d) := S.toEuclideanLin (x₁ - x₀)
      have hv_ne : v ≠ 0 := by
        intro hv0
        have hlin_eq : S.toEuclideanLin (x₁ - x₀) = S.toEuclideanLin 0 := by simp [v, hv0]
        have hmul_eq : S *ᵥ (x₁ - x₀).ofLp = S *ᵥ 0 := congrArg WithLp.ofLp hlin_eq
        have hinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS.2.1
        have hdiff0 : (x₁ - x₀).ofLp = 0 := by
          calc (x₁ - x₀).ofLp = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ (x₁ - x₀).ofLp :=
                (Matrix.one_mulVec _).symm
            _ = (S⁻¹ * S) *ᵥ (x₁ - x₀).ofLp := by rw [hinv]
            _ = S⁻¹ *ᵥ (S *ᵥ (x₁ - x₀).ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
            _ = S⁻¹ *ᵥ (S *ᵥ 0) := by rw [hmul_eq]
            _ = 0 := by simp
        exact hne (sub_eq_zero.mp (congrArg (WithLp.toLp 2) hdiff0)).symm
      have hae_inner : ∀ᵐ ω ∂Pmeas, ⟪v, Y ω - x₀⟫_ℝ = 0 :=
        hae_ortho.mono fun ω hω ↦ by
          dsimp [v]
          rw [real_inner_comm, ← pseudoInner_eq_inner_toEuclideanLin]
          exact hω
      have hint_zero : ∫ ω, ⟪v, Y ω - x₀⟫_ℝ ∂Pmeas = 0 := by
        rw [integral_congr_ae hae_inner, integral_zero]
      have hmean_inner : ⟪v, μY - x₀⟫_ℝ = 0 := by
        have hcomp : ∫ ω, ⟪v, Y ω - x₀⟫_ℝ ∂Pmeas =
            innerSL ℝ v (∫ ω, (Y ω - x₀) ∂Pmeas) :=
          ContinuousLinearMap.integral_comp_comm (innerSL ℝ v)
            (hintY.sub (integrable_const x₀))
        have h1 : ∫ ω, ⟪v, Y ω - x₀⟫_ℝ ∂Pmeas = ⟪v, μY - x₀⟫_ℝ := by
          rw [hcomp, integral_sub hintY (integrable_const x₀),
            integral_const, probReal_univ, one_smul]
          rfl
        rwa [h1] at hint_zero
      have hae_centered : ∀ᵐ ω ∂Pmeas, ⟪v, Y ω - μY⟫_ℝ = 0 :=
        hae_inner.mono fun ω hω ↦ by
          have hdecomp : Y ω - μY = (Y ω - x₀) - (μY - x₀) := by abel
          rw [hdecomp, inner_sub_right, hω, hmean_inner, sub_zero]
      have hquad0 : v.ofLp ⬝ᵥ (rvCovMatrix Pmeas Y *ᵥ v.ofLp) = 0 := by
        rw [rvCovMatrix_quadForm hY v v]
        have hae_sq0 : (fun ω ↦ ⟪v, Y ω - μY⟫_ℝ * ⟪v, Y ω - μY⟫_ℝ) =ᵐ[Pmeas] 0 :=
          hae_centered.mono fun ω hω ↦ by simp [hω]
        rw [integral_congr_ae hae_sq0]
        simp
      have hv_lp_ne : v.ofLp ≠ 0 := fun h ↦ hv_ne (congrArg (WithLp.toLp 2) h)
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hSigma).2 hv_lp_ne
      simp only [star_trivial] at hpos
      linarith
    obtain ⟨x₀, Ptilde, hPtilde_idem, hSPtilde_symm, hSPtilde_psd, hSIPtilde_nsd, hUtilde_pd,
      hG_eq⟩ :=
      (affine_maximal_strictly_sMonotone_iff hS G).mp ⟨⟨A, hAG, hG_ne⟩, hG_max, hstrict⟩
    have hG_sproj : ∀ y, sProj S G y = {x₀ + Ptilde.toEuclideanLin (y - x₀)} :=
      sProj_affine_maximal_strictly_sMonotone hS hPtilde_idem hSPtilde_symm hSPtilde_psd
        hSIPtilde_nsd hUtilde_pd hG_eq
    let Xtilde : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ x₀ + Ptilde.toEuclideanLin (Y ω - x₀)
    have hXtilde_meas : Measurable Xtilde := by fun_prop
    have hXtilde_memLp : MemLp Xtilde 2 Pmeas :=
      (memLp_const x₀).add
        (Ptilde.toEuclideanLin.toContinuousLinearMap.lipschitzWith.comp_memLp (map_zero _)
          (hY.sub (memLp_const x₀)))
    have hintXtilde : Integrable Xtilde Pmeas :=
      memLp_one_iff_integrable.mp (hXtilde_memLp.mono_exponent (by norm_num))
    have hsupp_G_eq : ∀ p ∈ γ₀.support, p.1 = x₀ + Ptilde.toEuclideanLin (p.2 - x₀) :=
      fun p hp ↦ by
        have h := hsupp_G p hp
        rwa [hG_sproj, mem_singleton_iff] at h
    have hγ₀_eq : γ₀ = Pmeas.map (fun ω ↦ (Xtilde ω, Y ω)) :=
      unique_plan_of_ae_eq_graph hY_meas (fun y ↦ x₀ + Ptilde.toEuclideanLin (y - x₀))
        (by fun_prop) hγ₀_plan.map_snd_eq hsupp_G_eq
    have hcond_Xtilde : Pmeas[Y | MeasurableSpace.comap Xtilde inferInstance] =ᵐ[Pmeas] Xtilde := by
      rw [← isMartingaleCoupling_map_iff_condExp_ae_eq hXtilde_meas hY_meas hintXtilde hintY,
        ← hγ₀_eq]
      exact hγ₀_plan.isMartingaleCoupling
    have hmean_Xtilde : rvMean Pmeas Xtilde = μY := by
      have h1 := integral_condExp (Measurable.comap_le hXtilde_meas) (f := Y) (μ := Pmeas)
      rw [integral_congr_ae hcond_Xtilde] at h1
      exact h1
    have hfix_μY : x₀ + Ptilde.toEuclideanLin (μY - x₀) = μY := by
      have h2 : rvMean Pmeas Xtilde = x₀ + Ptilde.toEuclideanLin (μY - x₀) := by
        dsimp [rvMean, Xtilde, μY]
        have hadd : ∫ ω, (x₀ + Ptilde.toEuclideanLin (Y ω - x₀)) ∂Pmeas =
            ∫ ω, x₀ ∂Pmeas + ∫ ω, Ptilde.toEuclideanLin (Y ω - x₀) ∂Pmeas :=
          integral_add (integrable_const x₀)
            (Ptilde.toEuclideanLin.toContinuousLinearMap.integrable_comp
              (hintY.sub (integrable_const x₀)))
        have hcomp : ∫ ω, Ptilde.toEuclideanLin (Y ω - x₀) ∂Pmeas =
            Ptilde.toEuclideanLin (∫ ω, (Y ω - x₀) ∂Pmeas) :=
          ContinuousLinearMap.integral_comp_comm Ptilde.toEuclideanLin.toContinuousLinearMap
            (hintY.sub (integrable_const x₀))
        rw [hadd, integral_const, probReal_univ, one_smul, hcomp,
          integral_sub hintY (integrable_const x₀), integral_const, probReal_univ, one_smul]
      exact h2.symm.trans hmean_Xtilde
    have hXtilde_centered : ∀ ω, Xtilde ω = μY + Ptilde.toEuclideanLin (Y ω - μY) := by
      intro ω
      have hdiff : Y ω - x₀ = (Y ω - μY) + (μY - x₀) := by abel
      dsimp [Xtilde]
      rw [hdiff, map_add, ← add_assoc, add_comm x₀ (Ptilde.toEuclideanLin (Y ω - μY)),
        add_assoc, hfix_μY]
      abel
    have hortho_Ptilde : Ptilde * rvCovMatrix Pmeas Y * (1 - Ptilde)ᵀ = 0 := by
      ext i j
      let u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.basisFun (Fin d) ℝ j
      let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.basisFun (Fin d) ℝ i
      have h0 := condExp_inner_ortho hXtilde_meas hXtilde_memLp hY hcond_Xtilde u v
      have hsub_YXtilde : ∀ ω, Y ω - Xtilde ω = (1 - Ptilde).toEuclideanLin (Y ω - μY) := by
        intro ω
        rw [hXtilde_centered ω]
        ext k
        simp
        ring
      have hsub_Xtildeμ : ∀ ω, Xtilde ω - rvMean Pmeas Xtilde =
          Ptilde.toEuclideanLin (Y ω - μY) := by
        intro ω
        rw [hmean_Xtilde, hXtilde_centered ω]
        abel
      simp_rw [hsub_Xtildeμ, hsub_YXtilde] at h0
      rw [rvCovMatrix_bilinear_lin hY Ptilde (1 - Ptilde) v u] at h0
      simpa [u, v, dotProduct, Matrix.mulVec] using h0
    have hSigma_symm : (rvCovMatrix Pmeas Y).IsSymm := rvCovMatrix_isSymm Pmeas Y
    have hPtildeSigma_symm : (Ptilde * rvCovMatrix Pmeas Y).IsSymm := by
      have h1 : Ptilde * rvCovMatrix Pmeas Y - Ptilde * rvCovMatrix Pmeas Y * Ptildeᵀ = 0 := by
        simpa [Matrix.transpose_sub, Matrix.transpose_one, Matrix.mul_sub, Matrix.mul_one] using
          hortho_Ptilde
      have heq : Ptilde * rvCovMatrix Pmeas Y = Ptilde * rvCovMatrix Pmeas Y * Ptildeᵀ :=
        sub_eq_zero.mp h1
      calc (Ptilde * rvCovMatrix Pmeas Y)ᵀ = (Ptilde * rvCovMatrix Pmeas Y * Ptildeᵀ)ᵀ := by
            nth_rw 1 [heq]
        _ = Ptilde * (rvCovMatrix Pmeas Y)ᵀ * Ptildeᵀ := by simp [Matrix.mul_assoc]
        _ = Ptilde * rvCovMatrix Pmeas Y * Ptildeᵀ := by rw [hSigma_symm.eq]
        _ = Ptilde * rvCovMatrix Pmeas Y := heq.symm
    have hPtildeSigma_psd : (Ptilde * rvCovMatrix Pmeas Y).PosSemidef := by
      have h1 : Ptilde * rvCovMatrix Pmeas Y - Ptilde * rvCovMatrix Pmeas Y * Ptildeᵀ = 0 := by
        simpa [Matrix.transpose_sub, Matrix.transpose_one, Matrix.mul_sub, Matrix.mul_one] using
          hortho_Ptilde
      have heq : Ptilde * rvCovMatrix Pmeas Y = Ptilde * rvCovMatrix Pmeas Y * Ptildeᴴ := by
        simpa using sub_eq_zero.mp h1
      rw [heq]
      exact (rvCovMatrix_posSemidef hY).mul_mul_conjTranspose_same Ptilde
    have hIPtildeSigma_psd : ((1 - Ptilde) * rvCovMatrix Pmeas Y).PosSemidef := by
      have h1 : (1 - Ptilde) * rvCovMatrix Pmeas Y * (1 - Ptilde)ᵀ =
          (1 - Ptilde) * rvCovMatrix Pmeas Y - (1 - Ptilde) * rvCovMatrix Pmeas Y * Ptildeᵀ := by
        rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.mul_sub, Matrix.mul_one]
      have h2 : (1 - Ptilde) * rvCovMatrix Pmeas Y * Ptildeᵀ = 0 := by
        have ht := congrArg Matrix.transpose hortho_Ptilde
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero,
          hSigma_symm.eq, ← Matrix.mul_assoc] at ht
        exact ht
      rw [h2, sub_zero] at h1
      have heq : (1 - Ptilde) * rvCovMatrix Pmeas Y =
          (1 - Ptilde) * rvCovMatrix Pmeas Y * (1 - Ptilde)ᴴ := by
        simpa using h1.symm
      rw [heq]
      exact (rvCovMatrix_posSemidef hY).mul_mul_conjTranspose_same (1 - Ptilde)
    have hPtilde_eq_P : Ptilde = P :=
      hP_uniq Ptilde ⟨hPtilde_idem, hPtildeSigma_symm, hSPtilde_symm, hPtildeSigma_psd,
        hIPtildeSigma_psd, hSPtilde_psd, hSIPtilde_nsd⟩
    have hX_eq_Xtilde : X = Xtilde := by
      ext ω k
      rw [hXtilde_centered ω, hPtilde_eq_P]
    have hG_eq_G₀ : G = G₀ := by
      rw [hG_eq, hPtilde_eq_P]
      have hfix' : x₀ + P.toEuclideanLin (μY - x₀) = μY := by rwa [← hPtilde_eq_P]
      have hPfix : P.toEuclideanLin (μY - x₀) = μY - x₀ := eq_sub_of_add_eq' hfix'
      ext z
      simp only [G₀, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨x, ?_⟩
        have h2 : x - μY = (x - x₀) - (μY - x₀) := by abel
        rw [h2, map_sub P.toEuclideanLin (x - x₀) (μY - x₀), hPfix]
        abel
      · rintro ⟨x, rfl⟩
        refine ⟨x, ?_⟩
        have h2 : x - μY = (x - x₀) - (μY - x₀) := by abel
        rw [h2, map_sub P.toEuclideanLin (x - x₀) (μY - x₀), hPfix]
        abel
    rw [hX_eq_Xtilde]
    exact ⟨hcond_Xtilde, hG_eq_G₀⟩
  refine ⟨⟨fun ⟨G, hG_aff, hG_max, hG_opt⟩ ↦ (h_a_imp G hG_aff hG_max hG_opt).1,
      fun hcond ↦ ⟨G₀, hG₀_char.1.elim (fun A hA ↦ ⟨A, hA.1⟩), (h_b_imp hcond).2.2.2⟩⟩, ?_⟩
  intro hcond
  obtain ⟨h1, h2, h3, h4, h5⟩ := h_b_imp hcond
  refine ⟨h1, h2, h3, h4, h5,
    fun G' hG'_max hG'_aff hG'_opt ↦ (h_a_imp G' hG'_aff hG'_max hG'_opt).2, ?_⟩
  intro hsupp_eq G' hG'_max hG'_opt
  have hsupp_sproj : ∀ p ∈ (Pmeas.map (fun ω ↦ (X ω, Y ω))).support, p.1 ∈ sProj S G' p.2 :=
    (optimal_iff_mem_sProj_support hS hν_mom h1 hG'_max).mp ⟨h2, hG'_opt⟩
  have hfst_eq : (Pmeas.map (fun ω ↦ (X ω, Y ω))).map Prod.fst = Pmeas.map X := by
    rw [Measure.map_map measurable_fst (hX_meas.prodMk hY_meas)]
    rfl
  have hsub_pre : (Pmeas.map (fun ω ↦ (X ω, Y ω))).support ⊆ Prod.fst ⁻¹' G' :=
    fun p hp ↦ (mem_sProj_iff.mp (hsupp_sproj p hp)).1
  have hzero : ((Pmeas.map (fun ω ↦ (X ω, Y ω))).map Prod.fst) G'ᶜ = 0 := by
    rw [Measure.map_apply measurable_fst hG'_max.isClosed.isOpen_compl.measurableSet]
    exact measure_mono_null (Set.compl_subset_compl.mpr hsub_pre)
      MeasureTheory.Measure.measure_compl_support
  have hsub : G₀ ⊆ G' := by
    rw [hsupp_eq, ← hfst_eq]
    intro x hx
    by_contra hx_not
    exact Measure.subset_compl_support_of_isOpen hG'_max.isClosed.isOpen_compl hzero hx_not hx
  exact hG₀_max.eq_of_subset hG'_max.isSMonotone hsub

end Theorem9

end Papers.arxiv_2209_04664
