module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Randles, Laurent Saloff-Coste,
   "On-diagonal asymptotics for heat kernels of a class of inhomogeneous partial differential
   operators", arXiv:2206.05865, https://arxiv.org/abs/2206.05865, DOI:
   https://doi.org/10.1016/j.jde.2023.03.011. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Papers.arxiv_2206_05865.ConvolutionBasics
public import Papers.arxiv_2206_05865.Defs
public import Papers.arxiv_2206_05865.Homogeneous
public import Papers.arxiv_2206_05865.OnDiagonal
public import Papers.arxiv_2206_05865.TechnicalEstimates
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Local Limit Theorem and Convolution Power Asymptotics (`arxiv-2206.05865`, Section 5)

Formalization of the main local limit theorem and supremum-norm asymptotics for convolution powers
on `ℤ^a × ℤ^b` from Section 5 of Randles–Saloff-Coste (`arXiv:2206.05865`), *On-diagonal
asymptotics for heat kernels of a class of inhomogeneous partial differential operators*. All
results are proved under standard Lean axioms.

## Main declarations

- `lem_rTildeExponentLimit`, `lem_rTildeExponentLimit_of_isLittleO`: uniform convergence
  `exp (n * R̃ (n^{-G} ξ)) → 1` on compact sets from subhomogeneity / little-o remainder decay.
- `lem_compactSetFromIntegrability`: uniform tail integrability of
  `ξ ↦ exp (-n * P̃ (n^{-G} ξ) / 2)` outside a compact set `K ⊆ ℝ^a × ℝ^b`.
- `thm_LLT`, `thm_LLT_of_log`: uniform local limit theorem for convolution powers `φ^{(n)}`
  against the inhomogeneous heat kernel `H_P^n(x - nα)` at rate `o(n^{-μ_φ})`.
- `cor_convSupNorm_asymp`: two-sided supremum-norm asymptotic `‖φ^{(n)}‖_∞ ≍ n^{-μ_φ}` for
  `n ≥ 1` when `α = 0`.
- `cor_convSupNorm_trueAsymptotic`: exact limit `n^{μ_φ} ‖φ^{(n)}‖_∞ → H_{P_∞}^1(0)` when
  `α = 0` and `{t^{E₁ - E₂}}` is contracting.

## Source correspondence

- `InHomOnDiagEst_ArXiv.tex`, Section 5:
  `\label{lem:RTildeExponentLimit}` (`lem_rTildeExponentLimit`,
  `lem_rTildeExponentLimit_of_isLittleO`),
  `\label{lem:CompactSetFromIntegrability}` (`lem_compactSetFromIntegrability`),
  `\label{thm:LLT}` (`thm_LLT`, `thm_LLT_of_log`), and
  `\label{cor:ConvSupNorm}` (`cor_convSupNorm_asymp`, `cor_convSupNorm_trueAsymptotic`).

## Formalization Notes

- In the proof of `\label{thm:LLT}`, the sign in the exponent `e^{-n R̃(ξ)}` in the displayed bound
  for the main integral is a minor typographical error for `e^{n R̃(ξ)}` (matching the preceding
  line and `\label{lem:RTildeExponentLimit}`); we use the correct exponent `e^{n R̃(ξ)}`.
-/

namespace Papers.arxiv_2206_05865

open Filter MeasureTheory Topology

public section

/-! ### Private measure, scaling, and norm helpers -/

section PrivateHelpers

private lemma volume_isAddHaarMeasure_prod {a b : ℕ} :
    (volume : Measure (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

private lemma integrable_exp_neg_mul_prod {a b : ℕ}
    {P : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ}
    (hP : IsPositiveHomogeneous P) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun ξ => Real.exp (-ε * P ξ)) := by
  have : (volume :
      Measure (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))).IsAddHaarMeasure :=
    volume_isAddHaarMeasure_prod
  exact integrable_exp_neg_mul volume hP hε

private lemma integrable_comp_oneParamGroup_iff {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {μ : Measure V} [μ.IsAddHaarMeasure]
    {F : Type*} [NormedAddCommGroup F]
    (G : V →L[ℝ] V) {t : ℝ} (ht : 0 < t) (f : V → F) :
    Integrable (fun ξ => f (oneParamGroup G t ξ)) μ ↔ Integrable f μ := by
  have hdet_pos : 0 < LinearMap.det (oneParamGroup G t).toLinearMap :=
    oneParamGroup_det_pos G ht
  have hdet_ne : LinearMap.det (oneParamGroup G t).toLinearMap ≠ 0 := hdet_pos.ne'
  let e : V ≃L[ℝ] V :=
    ((oneParamGroup G t).toLinearMap.equivOfDetNeZero hdet_ne).toContinuousLinearEquiv
  have he_map : Measure.map e μ =
      ENNReal.ofReal |(LinearMap.det (oneParamGroup G t).toLinearMap)⁻¹| • μ :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar μ hdet_ne
  have hc_pos : 0 < |(LinearMap.det (oneParamGroup G t).toLinearMap)⁻¹| :=
    abs_pos.mpr (inv_ne_zero hdet_ne)
  have hc_ne0 : ENNReal.ofReal |(LinearMap.det (oneParamGroup G t).toLinearMap)⁻¹| ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hc_pos).ne'
  have h1 : Integrable (fun ξ => f (e.toHomeomorph.toMeasurableEquiv ξ)) μ ↔
      Integrable f (Measure.map e.toHomeomorph.toMeasurableEquiv μ) :=
    (e.toHomeomorph.toMeasurableEquiv.measurableEmbedding.integrable_map_iff).symm
  have hmap_eq : Measure.map e.toHomeomorph.toMeasurableEquiv μ = Measure.map e μ := rfl
  have hfun : (fun ξ => f (e.toHomeomorph.toMeasurableEquiv ξ)) =
      (fun ξ => f (oneParamGroup G t ξ)) := rfl
  rw [← hfun, h1, hmap_eq, he_map, integrable_smul_measure hc_ne0 ENNReal.ofReal_ne_top]

private lemma setIntegral_image_oneParamGroup {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {μ : Measure V} [μ.IsAddHaarMeasure]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : V →L[ℝ] V) {t : ℝ} (ht : 0 < t) {S : Set V} (hS : MeasurableSet S) (f : V → F) :
    ∫ ξ in (oneParamGroup G t) '' S, f ξ ∂μ =
      t ^ (LinearMap.trace ℝ V G.toLinearMap) •
        ∫ η in S, f (oneParamGroup G t η) ∂μ := by
  have hbij := oneParamGroup_bijective G ht
  have hdet_ne : LinearMap.det (oneParamGroup G t).toLinearMap ≠ 0 :=
    (oneParamGroup_det_pos G ht).ne'
  let e : V ≃L[ℝ] V :=
    ((oneParamGroup G t).toLinearMap.equivOfDetNeZero hdet_ne).toContinuousLinearEquiv
  have hmeas_img : MeasurableSet ((oneParamGroup G t) '' S) := by
    have heq : (oneParamGroup G t) '' S = e '' S := rfl
    rw [heq]
    exact e.toHomeomorph.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr hS
  have hind : (fun η => ((oneParamGroup G t) '' S).indicator f (oneParamGroup G t η)) =
      S.indicator (fun η => f (oneParamGroup G t η)) := by
    funext η
    by_cases hη : η ∈ S
    · have hmem : oneParamGroup G t η ∈ (oneParamGroup G t) '' S := ⟨η, hη, rfl⟩
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hη]
    · have hnot : oneParamGroup G t η ∉ (oneParamGroup G t) '' S := by
        rintro ⟨η', hη', heq⟩
        exact hη (hbij.1 heq ▸ hη')
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hη]
  have hint := integral_comp_oneParamGroup (μ := μ) G ht (((oneParamGroup G t) '' S).indicator f)
  rw [hind, integral_indicator hS, integral_indicator hmeas_img] at hint
  have hpow : t ^ (LinearMap.trace ℝ V G.toLinearMap) *
      t ^ (-(LinearMap.trace ℝ V G.toLinearMap)) = 1 := by
    rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
  calc ∫ ξ in (oneParamGroup G t) '' S, f ξ ∂μ
      = (1 : ℝ) • ∫ ξ in (oneParamGroup G t) '' S, f ξ ∂μ := (one_smul _ _).symm
    _ = (t ^ (LinearMap.trace ℝ V G.toLinearMap) *
          t ^ (-(LinearMap.trace ℝ V G.toLinearMap))) •
          ∫ ξ in (oneParamGroup G t) '' S, f ξ ∂μ := by rw [hpow]
    _ = t ^ (LinearMap.trace ℝ V G.toLinearMap) •
          (t ^ (-(LinearMap.trace ℝ V G.toLinearMap)) •
            ∫ ξ in (oneParamGroup G t) '' S, f ξ ∂μ) := mul_smul _ _ _
    _ = t ^ (LinearMap.trace ℝ V G.toLinearMap) •
          ∫ η in S, f (oneParamGroup G t η) ∂μ := by rw [← hint]

private lemma continuous_shearMap {V W : Type*}
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [TopologicalSpace W]
    {Q : W → V} (hQ : Continuous Q) : Continuous (shearMap Q) := by
  have heq : (shearHomeomorph hQ : V × W → V × W) = shearMap Q :=
    funext (shearHomeomorph_apply hQ)
  exact heq ▸ (shearHomeomorph hQ).continuous

private lemma nmh_map_zero_local {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {P₂ : V → ℝ} {Q : W → V} {E₂ : V →L[ℝ] V} {F₂ : W →L[ℝ] W}
    (hP₂ : IsPositiveHomogeneous P₂) (hQ : IsNondegenerateMultivariateHomogeneous Q)
    (hE₂ : E₂ ∈ ExpSet P₂) (hHom₂ : IsHomogeneousPair Q E₂ F₂) : Q 0 = 0 := by
  have hPQ := (comp_nmh hP₂ hQ hE₂ hHom₂).1
  have hPQ0 : (P₂ ∘ Q) 0 = 0 :=
    (isPositiveDefinite_iff.mp (isPositiveHomogeneous_iff.mp hPQ).2.1).2 0 |>.mpr rfl
  exact (isPositiveDefinite_iff.mp (isPositiveHomogeneous_iff.mp hP₂).2.1).2 (Q 0) |>.mp hPQ0

private lemma pTilde_oneParamGroup_mul {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {P₁ P₂ : V → ℝ} {Q : W → V}
    {E₁ E₂ : V →L[ℝ] V} {F₂ : W →L[ℝ] W}
    (hE₁ : E₁ ∈ ExpSet P₁) (hE₂ : E₂ ∈ ExpSet P₂)
    (hHom₂ : IsHomogeneousPair Q E₂ F₂) (hcomm : Commute E₁ E₂)
    {t : ℝ} (ht : 0 < t) (p : V × W) :
    t⁻¹ * ((fun q : V × W => P₁ (q.1 + Q q.2) + P₂ q.1)
        (shearMap Q (oneParamGroup (E₁.prodMap F₂) t p))) =
      P₁ p.1 + P₂ (oneParamGroup (E₁ - E₂) t p.1 - Q p.2) := by
  rcases p with ⟨η, ζ⟩
  rw [oneParamGroup_prodMap, shearMap_apply]
  dsimp only
  rw [sub_add_cancel, ← (mem_expSet_iff.mp hE₁) t ht η,
    ← (isHomogeneousPair_iff.mp hHom₂) t ht ζ]
  have hE₁_eq : oneParamGroup E₁ t η =
      oneParamGroup E₂ t (oneParamGroup (E₁ - E₂) t η) := by
    have hcomm2 : Commute E₂ (E₁ - E₂) := Commute.sub_right hcomm.symm rfl
    have hadd := oneParamGroup_add_of_commute hcomm2 t
    rw [add_sub_cancel] at hadd
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using
      congr_arg (fun f : V →L[ℝ] V => f η) hadd
  rw [hE₁_eq, ← map_sub, ← (mem_expSet_iff.mp hE₂) t ht _, ← mul_add,
    ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]

private lemma trace_prodMap_eq_mu {a b : ℕ}
    {P₁ P₂ : EuclideanSpace ℝ (Fin a) → ℝ}
    {Q : EuclideanSpace ℝ (Fin b) → EuclideanSpace ℝ (Fin a)}
    (hP₁ : IsPositiveHomogeneous P₁) (hP₂ : IsPositiveHomogeneous P₂)
    (hQ : IsNondegenerateMultivariateHomogeneous Q)
    {E₁ E₂ : EuclideanSpace ℝ (Fin a) →L[ℝ] EuclideanSpace ℝ (Fin a)}
    {F₂ : EuclideanSpace ℝ (Fin b) →L[ℝ] EuclideanSpace ℝ (Fin b)}
    (hE₁ : E₁ ∈ ExpSet P₁) (hE₂ : E₂ ∈ ExpSet P₂)
    (hHom₂ : IsHomogeneousPair Q E₂ F₂) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))
        (E₁.prodMap F₂).toLinearMap =
      homOrder P₁ + homOrder (P₂ ∘ (-Q)) := by
  change LinearMap.trace ℝ _ (E₁.toLinearMap.prodMap F₂.toLinearMap) = _
  have hneg : P₂ ∘ (-Q) = P₂ ∘ fun ζ => -Q ζ := rfl
  rw [LinearMap.trace_prodMap', homOrder_eq_trace hP₁ hE₁, hneg,
    (comp_neg_nmh hP₂ hQ hE₂ hHom₂).2.2]

private lemma norm_exp_neg_I_mul_real (r : ℝ) :
    ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (-Complex.I * (r : ℂ)).re = 0 := by simp [Complex.mul_re]
  rw [hre, Real.exp_zero]

private lemma prodInner_sub_smul_left {a b : ℕ}
    (x α ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) (t : ℝ) :
    prodInner (x - t • α) ξ = prodInner x ξ - t * prodInner α ξ := by
  simp only [prodInner_apply, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
    inner_sub_left, inner_smul_left, RCLike.conj_to_real]
  ring

private lemma prodInner_add_right {a b : ℕ}
    (x ξ₁ ξ₂ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    prodInner x (ξ₁ + ξ₂) = prodInner x ξ₁ + prodInner x ξ₂ := by
  simp only [prodInner_apply, Prod.fst_add, Prod.snd_add, inner_add_right]
  ring

private lemma tendsto_rpow_mul_pow_atTop_nhds_zero (μ : ℝ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ μ * ρ ^ n) atTop (𝓝 0) := by
  have hpos : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ0 hρ1)
  have hlim :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero μ (-Real.log ρ) hpos).comp
      tendsto_natCast_atTop_atTop
  refine hlim.congr fun n => ?_
  dsimp only [Function.comp_apply]
  congr 1
  rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hρ0]

private lemma exists_closedBall_compl_integral_lt {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    {g : E → ℝ} (hg_int : Integrable g μ) (hg_nn : ∀ ξ, 0 ≤ g ξ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∫ ξ in (Metric.closedBall (0 : E) R)ᶜ, g ξ ∂μ < ε := by
  have hlim : Tendsto
      (fun k : ℕ => ∫ ξ, ((Metric.closedBall (0 : E) (k : ℝ))ᶜ).indicator g ξ ∂μ)
      atTop (𝓝 (∫ _ : E, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence g ?_ hg_int ?_ ?_
    · intro k
      exact hg_int.aestronglyMeasurable.indicator Metric.isClosed_closedBall.measurableSet.compl
    · intro k
      refine Filter.Eventually.of_forall fun ξ => ?_
      by_cases hξ : ξ ∈ (Metric.closedBall (0 : E) (k : ℝ))ᶜ
      · rw [Set.indicator_of_mem hξ, Real.norm_of_nonneg (hg_nn ξ)]
      · rw [Set.indicator_of_notMem hξ, norm_zero]
        exact hg_nn ξ
    · refine Filter.Eventually.of_forall fun ξ => ?_
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ‖ξ‖) fun k hk => ?_
      have hmem : ξ ∈ Metric.closedBall (0 : E) (k : ℝ) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact le_trans (Nat.le_ceil ‖ξ‖) (Nat.cast_le.mpr hk)
      exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem) g
  rw [integral_zero] at hlim
  have hlim' : Tendsto
      (fun k : ℕ => ∫ ξ in (Metric.closedBall (0 : E) (k : ℝ))ᶜ, g ξ ∂μ)
      atTop (𝓝 0) := by
    refine hlim.congr fun k => ?_
    exact integral_indicator Metric.isClosed_closedBall.measurableSet.compl
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp hlim' ε hε)
  refine ⟨(k : ℝ), Nat.cast_nonneg k, ?_⟩
  have hdist := hk k le_rfl
  rw [Real.dist_eq, sub_zero] at hdist
  exact lt_of_le_of_lt (le_abs_self _) hdist

end PrivateHelpers

/-! ### 1. Lemma 5.3: Uniform exponential convergence on compact sets -/

section ExponentLimit

/-- If `Rtilde` is subhomogeneous with respect to `G`, then `exp (n * Rtilde (n^{-G} ξ)) → 1`
uniformly on every compact set `K`. -/
theorem lem_rTildeExponentLimit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Rtilde : E → ℂ} {G : E →L[ℝ] E} (hSub : IsSubhomogeneous Rtilde G)
    {K : Set E} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ ξ ∈ K,
      ‖Complex.exp ((n : ℂ) * Rtilde (oneParamGroup G (n : ℝ)⁻¹ ξ)) - 1‖ < ε := by
  let δ : ℝ := min 1 (ε / 4)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by linarith)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have h2δ_lt : 2 * δ < ε := by
    have h1 : δ ≤ ε / 4 := min_le_right _ _
    linarith
  obtain ⟨t₀, ht₀_pos, ht₀⟩ := (isSubhomogeneous_iff.mp hSub) δ hδ_pos K hK
  let N : ℕ := max 1 (Nat.ceil t₀⁻¹ + 1)
  refine ⟨N, le_max_left _ _, fun n hn ξ hξ => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have ht_pos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have ht_le : (n : ℝ)⁻¹ ≤ t₀ := by
    have hceil : t₀⁻¹ < (n : ℝ) := by
      have h1 : (Nat.ceil t₀⁻¹ + 1 : ℕ) ≤ n := le_trans (le_max_right _ _) hn
      have h2 : (Nat.ceil t₀⁻¹ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
      linarith [Nat.le_ceil t₀⁻¹]
    calc (n : ℝ)⁻¹ ≤ (t₀⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr ht₀_pos) hceil.le
      _ = t₀ := inv_inv t₀
  have hR_le := ht₀ (n : ℝ)⁻¹ ⟨ht_pos, ht_le⟩ ξ hξ
  have hnorm_le : ‖(n : ℂ) * Rtilde (oneParamGroup G (n : ℝ)⁻¹ ξ)‖ ≤ δ := by
    rw [norm_mul, Complex.norm_natCast]
    calc (n : ℝ) * ‖Rtilde (oneParamGroup G (n : ℝ)⁻¹ ξ)‖
        ≤ (n : ℝ) * (δ * (n : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hR_le hn_pos.le
      _ = δ := by field_simp [hn_pos.ne']
  have hexp_le := Complex.norm_exp_sub_one_le (le_trans hnorm_le hδ_le1)
  linarith

/-- Specialization of `lem_rTildeExponentLimit` to `G = E₁.prodMap F₂` and `R ∘ shearMap Q`
when `R =o[𝓝 0] P`. -/
theorem lem_rTildeExponentLimit_of_isLittleO {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {P₁ P₂ : V → ℝ} {Q : W → V} {R : V × W → ℂ}
    {E₁ E₂ : V →L[ℝ] V} {F₂ : W →L[ℝ] W}
    (hP₁ : IsPositiveHomogeneous P₁) (hP₂ : IsPositiveHomogeneous P₂)
    (hQ : IsNondegenerateMultivariateHomogeneous Q)
    (hE₁ : E₁ ∈ ExpSet P₁) (hE₂ : E₂ ∈ ExpSet P₂)
    (hHom₂ : IsHomogeneousPair Q E₂ F₂)
    (hcomm : Commute E₁ E₂) (hne : IsNonExpanding (E₁ - E₂))
    (hR : Asymptotics.IsLittleO (𝓝 (0 : V × W)) R
      (fun p : V × W => P₁ (p.1 + Q p.2) + P₂ p.1))
    {K : Set (V × W)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ ξ ∈ K,
      ‖Complex.exp ((n : ℂ) *
        (R ∘ shearMap Q) (oneParamGroup (E₁.prodMap F₂) (n : ℝ)⁻¹ ξ)) - 1‖ < ε := by
  have hQCont : Continuous Q := (isNondegenerateMultivariateHomogeneous_iff.mp hQ).1
  have hQ0 : Q 0 = 0 := nmh_map_zero_local hP₂ hQ hE₂ hHom₂
  have hR_tilde : Asymptotics.IsLittleO (𝓝 (0 : V × W)) (R ∘ shearMap Q)
      ((fun p : V × W => P₁ (p.1 + Q p.2) + P₂ p.1) ∘ shearMap Q) :=
    (isLittleO_shearMap_iff hQCont hQ0).mp hR
  have hSub := isSubhomogeneous_of_isLittleO hP₁ hP₂ hQ hE₁ hE₂ hHom₂ hcomm hne hR_tilde
  exact lem_rTildeExponentLimit hSub hK hε

end ExponentLimit

/-! ### 2. Lemma 5.4: Uniform tail integrability outside a compact set -/

section TailIntegrability

/-- Uniform tail integrability: for every `ε > 0`, there exists a compact set `K ⊆ ℝ^a × ℝ^b`
outside which `∫_{Kᶜ} exp (-n * P̃ (n^{-G} ξ) / 2) dξ < ε` uniformly for all `n ≥ 1`. -/
theorem lem_compactSetFromIntegrability {a b : ℕ}
    {P₁ P₂ : EuclideanSpace ℝ (Fin a) → ℝ}
    {Q : EuclideanSpace ℝ (Fin b) → EuclideanSpace ℝ (Fin a)}
    (hP₁ : IsPositiveHomogeneous P₁) (hP₂ : IsPositiveHomogeneous P₂)
    (hQ : IsNondegenerateMultivariateHomogeneous Q)
    {E₁ E₂ : EuclideanSpace ℝ (Fin a) →L[ℝ] EuclideanSpace ℝ (Fin a)}
    {F₁ F₂ : EuclideanSpace ℝ (Fin b) →L[ℝ] EuclideanSpace ℝ (Fin b)}
    (hE₁ : E₁ ∈ ExpSet P₁) (hE₂ : E₂ ∈ ExpSet P₂)
    (hHom₁ : IsHomogeneousPair Q E₁ F₁) (hHom₂ : IsHomogeneousPair Q E₂ F₂)
    (hcomm : Commute E₁ E₂) (hne : IsNonExpanding (E₁ - E₂))
    {ε : ℝ} (hε : 0 < ε) :
    let Ptilde : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
      fun ξ => (fun p => P₁ (p.1 + Q p.2) + P₂ p.1) (shearMap Q ξ)
    let G := E₁.prodMap F₂
    ∃ K : Set (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)),
      IsCompact K ∧ ∀ n : ℕ, 1 ≤ n →
        ∫ ξ in Kᶜ, Real.exp (-(n : ℝ) * Ptilde (oneParamGroup G (n : ℝ)⁻¹ ξ) / 2) < ε := by
  dsimp only
  have hP₁Cont := (isPositiveHomogeneous_iff.mp hP₁).1
  have hP₂Cont := (isPositiveHomogeneous_iff.mp hP₂).1
  have hQCont := (isNondegenerateMultivariateHomogeneous_iff.mp hQ).1
  let Q₁ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
    fun p => P₁ p.1 + (P₁ ∘ fun ζ => -Q ζ) p.2
  have hQ₁ : IsPositiveHomogeneous Q₁ := hP₁.prod_add (comp_neg_nmh hP₁ hQ hE₁ hHom₁).1
  obtain ⟨C, _, M, _, hC_pos, _, _, _, hlarge⟩ :=
    p2p1_largeTime_est hP₁ hP₂ hE₁ hE₂ hcomm hne
  let g : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
    fun ξ => Real.exp (M / 2) * Real.exp (-(C / 2) * Q₁ ξ)
  have hg_int : Integrable g :=
    (integrable_exp_neg_mul_prod hQ₁ (half_pos hC_pos)).const_mul (Real.exp (M / 2))
  have hg_nn : ∀ ξ, 0 ≤ g ξ := fun ξ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  obtain ⟨R, _, hR_lt⟩ := exists_closedBall_compl_integral_lt hg_int hg_nn hε
  refine ⟨Metric.closedBall 0 R, isCompact_closedBall 0 R, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
  have ht_mem : (n : ℝ)⁻¹ ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨inv_pos.mpr hn_pos, inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hn)⟩
  let f : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
    fun ξ => Real.exp (-(n : ℝ) *
      ((fun p => P₁ (p.1 + Q p.2) + P₂ p.1)
        (shearMap Q (oneParamGroup (E₁.prodMap F₂) (n : ℝ)⁻¹ ξ))) / 2)
  have hf_le : ∀ ξ, f ξ ≤ g ξ := fun ξ => by
    dsimp only [f, g]
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hscale := pTilde_oneParamGroup_mul hE₁ hE₂ hHom₂ hcomm ht_mem.1 ξ
    rw [inv_inv] at hscale
    have hlo := (hlarge ξ.1 (-Q ξ.2) (n : ℝ)⁻¹ ht_mem).1
    rw [← sub_eq_add_neg, ← hscale] at hlo
    dsimp only [Q₁, Function.comp_apply]
    linarith
  have hf_cont : Continuous f := by
    have hPCont : Continuous (fun p : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) =>
        P₁ (p.1 + Q p.2) + P₂ p.1) :=
      (hP₁Cont.comp (continuous_fst.add (hQCont.comp continuous_snd))).add
        (hP₂Cont.comp continuous_fst)
    have hPtildeCont : Continuous (fun ξ =>
        (fun p : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) =>
          P₁ (p.1 + Q p.2) + P₂ p.1) (shearMap Q ξ)) :=
      hPCont.comp (continuous_shearMap hQCont)
    exact Real.continuous_exp.comp
      (((continuous_const.mul
        (hPtildeCont.comp (oneParamGroup (E₁.prodMap F₂) (n : ℝ)⁻¹).continuous)).div_const 2))
  have hf_int : IntegrableOn f (Metric.closedBall 0 R)ᶜ := by
    refine hg_int.integrableOn.mono' hf_cont.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro ξ
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hf_le ξ
  calc ∫ ξ in (Metric.closedBall 0 R)ᶜ, f ξ
      ≤ ∫ ξ in (Metric.closedBall 0 R)ᶜ, g ξ :=
        setIntegral_mono_on hf_int hg_int.integrableOn
          Metric.isClosed_closedBall.measurableSet.compl (fun ξ _ => hf_le ξ)
    _ < ε := hR_lt

end TailIntegrability

/-! ### 3. Theorem 5.1: Uniform local limit theorem -/

section LocalLimitTheorem

private lemma integrable_exp_neg_half_mul_pTilde {a b : ℕ}
    {P₁ P₂ : EuclideanSpace ℝ (Fin a) → ℝ}
    {Q : EuclideanSpace ℝ (Fin b) → EuclideanSpace ℝ (Fin a)}
    (hP₁ : IsPositiveHomogeneous P₁) (hP₂ : IsPositiveHomogeneous P₂)
    (hQ : IsNondegenerateMultivariateHomogeneous Q)
    {E₁ E₂ : EuclideanSpace ℝ (Fin a) →L[ℝ] EuclideanSpace ℝ (Fin a)}
    {F₁ F₂ : EuclideanSpace ℝ (Fin b) →L[ℝ] EuclideanSpace ℝ (Fin b)}
    (hE₁ : E₁ ∈ ExpSet P₁) (hE₂ : E₂ ∈ ExpSet P₂)
    (hHom₁ : IsHomogeneousPair Q E₁ F₁) (hHom₂ : IsHomogeneousPair Q E₂ F₂)
    (hcomm : Commute E₁ E₂) (hne : IsNonExpanding (E₁ - E₂))
    {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) =>
      Real.exp (-(n : ℝ) *
        ((fun p => P₁ (p.1 + Q p.2) + P₂ p.1) (shearMap Q ξ)) / 2)) := by
  have : (volume :
      Measure (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))).IsAddHaarMeasure :=
    volume_isAddHaarMeasure_prod
  have hP₁Cont := (isPositiveHomogeneous_iff.mp hP₁).1
  have hP₂Cont := (isPositiveHomogeneous_iff.mp hP₂).1
  have hQCont := (isNondegenerateMultivariateHomogeneous_iff.mp hQ).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
  have ht_mem : (n : ℝ)⁻¹ ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨inv_pos.mpr hn_pos, inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hn)⟩
  let Q₁ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
    fun p => P₁ p.1 + (P₁ ∘ fun ζ => -Q ζ) p.2
  have hQ₁ : IsPositiveHomogeneous Q₁ := hP₁.prod_add (comp_neg_nmh hP₁ hQ hE₁ hHom₁).1
  obtain ⟨C, _, M, _, hC_pos, _, _, _, hlarge⟩ :=
    p2p1_largeTime_est hP₁ hP₂ hE₁ hE₂ hcomm hne
  have hdom : Integrable (fun ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) =>
      Real.exp (M / 2) * Real.exp (-(C / 2) * Q₁ ξ)) :=
    (integrable_exp_neg_mul_prod hQ₁ (half_pos hC_pos)).const_mul (Real.exp (M / 2))
  have hPtildeCont : Continuous (fun ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) =>
      (fun p => P₁ (p.1 + Q p.2) + P₂ p.1) (shearMap Q ξ)) :=
    ((hP₁Cont.comp (continuous_fst.add (hQCont.comp continuous_snd))).add
      (hP₂Cont.comp continuous_fst)).comp (continuous_shearMap hQCont)
  have hint_scaled : Integrable (fun ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) =>
      Real.exp (-(n : ℝ) * ((fun p => P₁ (p.1 + Q p.2) + P₂ p.1)
        (shearMap Q (oneParamGroup (E₁.prodMap F₂) (n : ℝ)⁻¹ ξ))) / 2)) := by
    have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) =>
        Real.exp (-(n : ℝ) * ((fun p => P₁ (p.1 + Q p.2) + P₂ p.1)
          (shearMap Q (oneParamGroup (E₁.prodMap F₂) (n : ℝ)⁻¹ ξ))) / 2)) :=
      Real.continuous_exp.comp
        ((continuous_const.mul
          (hPtildeCont.comp (oneParamGroup (E₁.prodMap F₂) (n : ℝ)⁻¹).continuous)).div_const 2)
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hscale := pTilde_oneParamGroup_mul hE₁ hE₂ hHom₂ hcomm ht_mem.1 ξ
    rw [inv_inv] at hscale
    have hlo := (hlarge ξ.1 (-Q ξ.2) (n : ℝ)⁻¹ ht_mem).1
    rw [← sub_eq_add_neg, ← hscale] at hlo
    dsimp only [Q₁, Function.comp_apply]
    linarith
  exact (integrable_comp_oneParamGroup_iff (E₁.prodMap F₂) ht_mem.1 _).mp hint_scaled

private lemma exists_nat_image_oneParamGroup_subset {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E →L[ℝ] E} (hGc : IsContracting G)
    {K 𝒰 : Set E} (hK : IsCompact K) (h𝒰_open : IsOpen 𝒰) (h𝒰_zero : 0 ∈ 𝒰) :
    ∃ N₁ : ℕ, 1 ≤ N₁ ∧ ∀ n ≥ N₁, (oneParamGroup G (n : ℝ)⁻¹) '' K ⊆ 𝒰 := by
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp h𝒰_open 0 h𝒰_zero
  obtain ⟨R_K, hR_K⟩ := hK.isBounded.subset_closedBall 0
  let R₁ : ℝ := max R_K 1
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨δ', hδ'_pos, hδ'⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (isContracting_iff.mp hGc) (δ / R₁) (div_pos hδ_pos hR₁_pos)
  let N₁ : ℕ := max 1 (Nat.ceil δ'⁻¹ + 1)
  refine ⟨N₁, le_max_left _ _, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have ht_pos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have ht_lt : (n : ℝ)⁻¹ < δ' := by
    have hceil : δ'⁻¹ < (n : ℝ) := by
      have h1 : (Nat.ceil δ'⁻¹ + 1 : ℕ) ≤ n := le_trans (le_max_right _ _) hn
      have h2 : (Nat.ceil δ'⁻¹ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
      linarith [Nat.le_ceil δ'⁻¹]
    calc (n : ℝ)⁻¹ < (δ'⁻¹)⁻¹ := inv_strictAnti₀ (inv_pos.mpr hδ'_pos) hceil
      _ = δ' := inv_inv δ'
  have hnorm_G : ‖oneParamGroup G (n : ℝ)⁻¹‖ < δ / R₁ := by
    have h1 := hδ' ht_pos (by rwa [Real.dist_eq, sub_zero, abs_of_pos ht_pos])
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
  rintro _ ⟨ξ, hξ, rfl⟩
  apply hball
  rw [Metric.mem_ball, dist_zero_right]
  have hnorm_ξ : ‖ξ‖ ≤ R₁ := le_trans
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hR_K hξ) (le_max_left _ _)
  rcases eq_or_lt_of_le (norm_nonneg ξ) with h0 | hpos
  · have hξ0 : ξ = 0 := norm_eq_zero.mp h0.symm
    rw [hξ0, map_zero, norm_zero]
    exact hδ_pos
  · calc ‖oneParamGroup G (n : ℝ)⁻¹ ξ‖
        ≤ ‖oneParamGroup G (n : ℝ)⁻¹‖ * ‖ξ‖ := ContinuousLinearMap.le_opNorm _ _
      _ < (δ / R₁) * ‖ξ‖ := mul_lt_mul_of_pos_right hnorm_G hpos
      _ ≤ (δ / R₁) * R₁ := mul_le_mul_of_nonneg_left hnorm_ξ (div_pos hδ_pos hR₁_pos).le
      _ = δ := div_mul_cancel₀ δ hR₁_pos.ne'

private lemma setIntegral_shearMap_preimage {a b : ℕ}
    {Q : EuclideanSpace ℝ (Fin b) → EuclideanSpace ℝ (Fin a)} (hQ : Continuous Q)
    (S : Set (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)))
    (f : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℂ) :
    ∫ ξ in shearMap Q ⁻¹' S, f (shearMap Q ξ) = ∫ ξ in S, f ξ := by
  have hfun : ((shearHomeomorph hQ).toMeasurableEquiv :
      EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → _) = shearMap Q :=
    funext (shearHomeomorph_apply hQ)
  have hmp : MeasurePreserving (shearHomeomorph hQ).toMeasurableEquiv
      (volume : Measure (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))) volume := by
    rw [Measure.volume_eq_prod, hfun]
    exact shearMap_measurePreserving hQ volume volume
  have heq := hmp.setIntegral_preimage_emb
    (shearHomeomorph hQ).toMeasurableEquiv.measurableEmbedding f S
  rw [hfun] at heq
  exact heq

private lemma setIntegral_shift_preimage {a b : ℕ}
    (ξ₀ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))
    (𝒪₀ : Set (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)))
    (f : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℂ) :
    ∫ η in (fun η => η - ξ₀) ⁻¹' 𝒪₀, f η = ∫ ξ in 𝒪₀, f (ξ + ξ₀) := by
  have : (volume :
      Measure (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))).IsAddHaarMeasure :=
    volume_isAddHaarMeasure_prod
  have hmp : MeasurePreserving (Homeomorph.addRight ξ₀).toMeasurableEquiv
      (volume : Measure (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))) volume :=
    measurePreserving_add_right volume ξ₀
  have hpre : (Homeomorph.addRight ξ₀).toMeasurableEquiv ⁻¹' ((fun η => η - ξ₀) ⁻¹' 𝒪₀) = 𝒪₀ := by
    ext ξ
    simp
  have heq := hmp.setIntegral_preimage_emb
    (Homeomorph.addRight ξ₀).toMeasurableEquiv.measurableEmbedding f ((fun η => η - ξ₀) ⁻¹' 𝒪₀)
  rw [hpre] at heq
  exact heq.symm

/-- Uniform local limit theorem for convolution powers `φ^{(n)}` on `ℤ^a × ℤ^b` with inhomogeneous
principal symbol `P(η, ζ) = P₁(η + Q ζ) + P₂(η)`. -/
theorem thm_LLT {a b : ℕ}
    (φ : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ)
    (ξ₀ α : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))
    {P₁ P₂ : EuclideanSpace ℝ (Fin a) → ℝ}
    {Q : EuclideanSpace ℝ (Fin b) → EuclideanSpace ℝ (Fin a)}
    (hP₁ : IsPositiveHomogeneous P₁) (hP₂ : IsPositiveHomogeneous P₂)
    (hQ : IsNondegenerateMultivariateHomogeneous Q)
    {E₁ E₂ : EuclideanSpace ℝ (Fin a) →L[ℝ] EuclideanSpace ℝ (Fin a)}
    {F₁ F₂ : EuclideanSpace ℝ (Fin b) →L[ℝ] EuclideanSpace ℝ (Fin b)}
    (hE₁ : E₁ ∈ ExpSet P₁) (hE₂ : E₂ ∈ ExpSet P₂)
    (hHom₁ : IsHomogeneousPair Q E₁ F₁) (hHom₂ : IsHomogeneousPair Q E₂ F₂)
    (hcomm : Commute E₁ E₂) (hne : IsNonExpanding (E₁ - E₂))
    (hmax_one : ‖fourierTransform φ ξ₀‖ = 1)
    (hmax_le : ∀ ξ, ‖fourierTransform φ ξ‖ ≤ 1)
    (hunique : ∀ ξ ∈ torusBox a b, ‖fourierTransform φ ξ‖ = 1 → ξ = ξ₀)
    {𝒪 : Set (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))}
    (h𝒪_open : IsOpen 𝒪) (h𝒪_zero : 0 ∈ 𝒪)
    (R : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℂ)
    (hR_cont : ContinuousOn R 𝒪)
    (hR_littleO : Asymptotics.IsLittleO (𝓝 0) R (fun p => P₁ (p.1 + Q p.2) + P₂ p.1))
    (hΓ : ∀ ξ ∈ 𝒪, fourierTransform φ (ξ + ξ₀) = fourierTransform φ ξ₀ *
      Complex.exp (Complex.I * (prodInner α ξ : ℂ) - ((P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1 : ℝ) : ℂ) +
        R ξ)) :
    let P : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
      fun p => P₁ (p.1 + Q p.2) + P₂ p.1
    let μ_φ : ℝ := homOrder P₁ + homOrder (P₂ ∘ (-Q))
    ∀ ε > 0, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ x : (Fin a → ℤ) × (Fin b → ℤ),
      ‖convPower φ n x - (fourierTransform φ ξ₀) ^ n *
          Complex.exp (-Complex.I * (prodInner (latToEuclid x) ξ₀ : ℂ)) *
          heatKernel (fun ξ => (P ξ : ℂ)) (n : ℝ) (latToEuclid x - (n : ℝ) • α)‖ <
        ε * (n : ℝ) ^ (-μ_φ) := by
  dsimp only
  intro ε hε
  have hVolHaar : (volume :
      Measure (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))).IsAddHaarMeasure :=
    volume_isAddHaarMeasure_prod
  let P : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
    fun p => P₁ (p.1 + Q p.2) + P₂ p.1
  let Ptilde : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ := P ∘ shearMap Q
  let Rtilde : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℂ := R ∘ shearMap Q
  let G := E₁.prodMap F₂
  let μ_φ : ℝ := homOrder P₁ + homOrder (P₂ ∘ (-Q))
  have hP₁Cont := (isPositiveHomogeneous_iff.mp hP₁).1
  have hP₂Cont := (isPositiveHomogeneous_iff.mp hP₂).1
  have hQCont := (isNondegenerateMultivariateHomogeneous_iff.mp hQ).1
  have hP₁_nn : ∀ v, 0 ≤ P₁ v :=
    (isPositiveDefinite_iff.mp (isPositiveHomogeneous_iff.mp hP₁).2.1).1
  have hP₂_nn : ∀ v, 0 ≤ P₂ v :=
    (isPositiveDefinite_iff.mp (isPositiveHomogeneous_iff.mp hP₂).2.1).1
  have hP_nn : ∀ ξ, 0 ≤ P ξ := fun ξ => add_nonneg (hP₁_nn _) (hP₂_nn _)
  have hPtilde_nn : ∀ ξ, 0 ≤ Ptilde ξ := fun ξ => hP_nn (shearMap Q ξ)
  have hPCont : Continuous P :=
    (hP₁Cont.comp (continuous_fst.add (hQCont.comp continuous_snd))).add
      (hP₂Cont.comp continuous_fst)
  have hQ0 : Q 0 = 0 := nmh_map_zero_local hP₂ hQ hE₂ hHom₂
  have htr : LinearMap.trace ℝ _ G.toLinearMap = μ_φ :=
    trace_prodMap_eq_mu hP₁ hP₂ hQ hE₁ hE₂ hHom₂
  -- Step 1: Shrink 𝒪 to 𝒪₀ so 𝒪_ξ₀ ⊆ shiftedTorus ξ₀ and ‖R ξ‖ ≤ P ξ / 2 on 𝒪₀
  obtain ⟨W₂, hW₂_open, hW₂_zero, hW₂_le⟩ :=
    (isLittleO_iff_forall_nhds hP_nn).mp hR_littleO (1 / 2) (by norm_num)
  let 𝒪₀ : Set (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :=
    𝒪 ∩ W₂ ∩ ((fun ξ => ξ + ξ₀) ⁻¹' interior (shiftedTorus ξ₀))
  have h𝒪₀_open : IsOpen 𝒪₀ :=
    (h𝒪_open.inter hW₂_open).inter
      ((continuous_id.add continuous_const).isOpen_preimage _ isOpen_interior)
  have h𝒪₀_zero : 0 ∈ 𝒪₀ :=
    ⟨⟨h𝒪_zero, hW₂_zero⟩, by simpa using mem_interior_shiftedTorus ξ₀⟩
  let 𝒪_ξ₀ : Set (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :=
    (fun η => η - ξ₀) ⁻¹' 𝒪₀
  have h𝒪_ξ₀_open : IsOpen 𝒪_ξ₀ :=
    (continuous_id.sub continuous_const).isOpen_preimage _ h𝒪₀_open
  have hξ₀_mem : ξ₀ ∈ 𝒪_ξ₀ := by simpa [𝒪_ξ₀] using h𝒪₀_zero
  have h𝒪_ξ₀_sub : 𝒪_ξ₀ ⊆ shiftedTorus ξ₀ := fun η hη => by
    have hmem : (η - ξ₀) + ξ₀ ∈ interior (shiftedTorus ξ₀) := hη.2
    rw [sub_add_cancel] at hmem
    exact interior_subset hmem
  let 𝒰 : Set (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) := shearMap Q ⁻¹' 𝒪₀
  have h𝒰_open : IsOpen 𝒰 := (continuous_shearMap hQCont).isOpen_preimage _ h𝒪₀_open
  have h𝒰_zero : 0 ∈ 𝒰 := by
    have hT0 : shearMap Q (0 : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) = 0 := by
      rw [Prod.zero_eq_mk, shearMap_apply, hQ0, sub_zero]
    simpa [𝒰, hT0] using h𝒪₀_zero
  have hRtilde_half : ∀ ξ ∈ 𝒰, ‖Rtilde ξ‖ ≤ Ptilde ξ / 2 := fun ξ hξ => by
    have h := hW₂_le (shearMap Q ξ) hξ.1.2
    simpa [Rtilde, Ptilde, div_eq_inv_mul] using h
  -- Step 2: Compact set K from Lemma 5.4
  obtain ⟨K, hK_comp, hK_tail⟩ :=
    lem_compactSetFromIntegrability hP₁ hP₂ hQ hE₁ hE₂ hHom₁ hHom₂ hcomm hne
      (show 0 < ε / 4 by linarith)
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  let mK : ℝ := (volume K).toReal
  have hmK_nn : 0 ≤ mK := ENNReal.toReal_nonneg
  have hmK_pos : 0 < mK + 1 := by linarith
  -- Step 3: Choose N₁, N₂, N₃
  have hGc : IsContracting G :=
    isContracting_prodMap (hP₁.isContracting_of_mem_expSet hE₁)
      (hQ.isContracting_right hHom₂ (hP₂.isContracting_of_mem_expSet hE₂))
  obtain ⟨N₁, hN₁_pos, hN₁⟩ :=
    exists_nat_image_oneParamGroup_subset hGc hK_comp h𝒰_open h𝒰_zero
  obtain ⟨N₂, hN₂_pos, hN₂⟩ :=
    lem_rTildeExponentLimit_of_isLittleO hP₁ hP₂ hQ hE₁ hE₂ hHom₂ hcomm hne hR_littleO hK_comp
      (show 0 < ε / (4 * (mK + 1)) by positivity)
  have hmax_torus : ∀ ξ ∈ shiftedTorus (0 : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)),
      ‖fourierTransform φ ξ‖ ≤ 1 := fun ξ _ => hmax_le ξ
  have huniq_torus : ∀ ξ ∈ shiftedTorus (0 : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)),
      ‖fourierTransform φ ξ‖ = 1 → ξ = ξ₀ := by
    rw [shiftedTorus_zero]; exact hunique
  obtain ⟨ρ, hρ0, hρ1, hρ_bd⟩ :=
    exists_bound_lt_one_on_shiftedTorus_diff hmax_torus huniq_torus h𝒪_ξ₀_open hξ₀_mem
  have hρ_lim := tendsto_rpow_mul_pow_atTop_nhds_zero μ_φ hρ0 hρ1
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hρ_lim (ε / 4) (by linarith)
  let N : ℕ := max 1 (max N₁ (max N₂ N₃))
  refine ⟨N, le_max_left _ _, fun n hn x => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnN₁ : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hnN₂ : N₂ ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hnN₃ : N₃ ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have ht_pos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hpi_ge1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hcd_le1 : ((2 * Real.pi) ^ (a + b))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ hpi_ge1)
  have hcd_pos : 0 < ((2 * Real.pi) ^ (a + b))⁻¹ := by positivity
  have hnorm_cd : ‖((2 * (Real.pi : ℂ)) ^ (a + b))⁻¹‖ = ((2 * Real.pi) ^ (a + b))⁻¹ := by
    rw [norm_inv, norm_pow,
      show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg hpi_pos.le]
  have hnorm_phase : ‖(fourierTransform φ ξ₀) ^ n *
      Complex.exp (-Complex.I * (prodInner (latToEuclid x) ξ₀ : ℂ))‖ = 1 := by
    rw [norm_mul, norm_pow, hmax_one, one_pow, one_mul, norm_exp_neg_I_mul_real]
  -- Step 4: Express convPower - main term via Fourier inversion on shiftedTorus ξ₀
  let F_torus : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℂ :=
    fun ξ => (fourierTransform φ ξ) ^ n *
      Complex.exp (-Complex.I * (prodInner (latToEuclid x) ξ : ℂ))
  let F_hk : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℂ :=
    fun ξ => Complex.exp (-(n : ℂ) * (P ξ : ℂ)) *
      Complex.exp (-Complex.I * (prodInner (latToEuclid x - (n : ℝ) • α) ξ : ℂ))
  have hF_torus_cont : Continuous F_torus := by
    have hinner : Continuous (fun ξ => prodInner (latToEuclid x) ξ) := by
      simp_rw [prodInner_apply]
      exact (continuous_const.inner continuous_fst).add (continuous_const.inner continuous_snd)
    exact ((continuous_fourierTransform φ).pow n).mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hinner)))
  have hF_torus_int : IntegrableOn F_torus (shiftedTorus ξ₀) := by
    have hfin : volume (shiftedTorus ξ₀) < ⊤ := by
      rw [volume_shiftedTorus]; exact ENNReal.ofReal_lt_top
    have hconst : IntegrableOn (fun _ => (1 : ℝ)) (shiftedTorus ξ₀) :=
      integrableOn_const hfin.ne
    refine hconst.mono' hF_torus_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only [F_torus]
    rw [norm_mul, norm_pow, norm_exp_neg_I_mul_real, mul_one]
    exact pow_le_one₀ (norm_nonneg _) (hmax_le ξ)
  have hsplit_torus : ∫ ξ in shiftedTorus ξ₀, F_torus ξ =
      (∫ ξ in shiftedTorus ξ₀ \ 𝒪_ξ₀, F_torus ξ) + ∫ ξ in 𝒪_ξ₀, F_torus ξ := by
    have hunion : (shiftedTorus ξ₀ \ 𝒪_ξ₀) ∪ 𝒪_ξ₀ = shiftedTorus ξ₀ :=
      Set.sdiff_union_of_subset h𝒪_ξ₀_sub
    conv_lhs => rw [← hunion]
    exact setIntegral_union Set.disjoint_sdiff_left h𝒪_ξ₀_open.measurableSet
      (hF_torus_int.mono_set Set.sdiff_subset) (hF_torus_int.mono_set h𝒪_ξ₀_sub)
  have hdiff_eq : convPower φ n x - (fourierTransform φ ξ₀) ^ n *
        Complex.exp (-Complex.I * (prodInner (latToEuclid x) ξ₀ : ℂ)) *
        heatKernel (fun ξ => (P ξ : ℂ)) (n : ℝ) (latToEuclid x - (n : ℝ) • α) =
      ((2 * (Real.pi : ℂ)) ^ (a + b))⁻¹ * (∫ ξ in shiftedTorus ξ₀ \ 𝒪_ξ₀, F_torus ξ) +
      ((2 * (Real.pi : ℂ)) ^ (a + b))⁻¹ *
        ((∫ ξ in 𝒪_ξ₀, F_torus ξ) -
          (fourierTransform φ ξ₀) ^ n *
            Complex.exp (-Complex.I * (prodInner (latToEuclid x) ξ₀ : ℂ)) *
            ∫ ξ, F_hk ξ) := by
    rw [convPower_fourier_inversion_shifted φ n ξ₀ x, heatKernel_apply]
    simp only [Complex.ofReal_natCast]
    change ((2 * (Real.pi : ℂ)) ^ (a + b))⁻¹ * (∫ ξ in shiftedTorus ξ₀, F_torus ξ) -
        (fourierTransform φ ξ₀) ^ n *
          Complex.exp (-Complex.I * (prodInner (latToEuclid x) ξ₀ : ℂ)) *
          (((2 * (Real.pi : ℂ)) ^ (a + b))⁻¹ * ∫ ξ, F_hk ξ) = _
    rw [hsplit_torus]
    ring
  -- Term A: Outer torus piece shiftedTorus ξ₀ \ 𝒪_ξ₀
  have hTermA : ‖((2 * (Real.pi : ℂ)) ^ (a + b))⁻¹ *
      (∫ ξ in shiftedTorus ξ₀ \ 𝒪_ξ₀, F_torus ξ)‖ < (ε / 4) * (n : ℝ) ^ (-μ_φ) := by
    have hmeas_diff : MeasurableSet (shiftedTorus ξ₀ \ 𝒪_ξ₀) :=
      (measurableSet_shiftedTorus ξ₀).diff h𝒪_ξ₀_open.measurableSet
    have hfin_diff : volume (shiftedTorus ξ₀ \ 𝒪_ξ₀) < ⊤ :=
      lt_of_le_of_lt (measure_mono Set.sdiff_subset)
        (by rw [volume_shiftedTorus]; exact ENNReal.ofReal_lt_top)
    have hvol_le : (volume (shiftedTorus ξ₀ \ 𝒪_ξ₀)).toReal ≤ (2 * Real.pi) ^ (a + b) := by
      rw [← volume_real_shiftedTorus ξ₀]
      exact ENNReal.toReal_mono (by rw [volume_shiftedTorus]; exact ENNReal.ofReal_ne_top)
        (measure_mono Set.sdiff_subset)
    have hbd_int : ‖∫ ξ in shiftedTorus ξ₀ \ 𝒪_ξ₀, F_torus ξ‖ ≤
        (2 * Real.pi) ^ (a + b) * ρ ^ n := by
      calc ‖∫ ξ in shiftedTorus ξ₀ \ 𝒪_ξ₀, F_torus ξ‖
          ≤ ∫ ξ in shiftedTorus ξ₀ \ 𝒪_ξ₀, ‖F_torus ξ‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in shiftedTorus ξ₀ \ 𝒪_ξ₀, ρ ^ n := by
            refine setIntegral_mono_on (hF_torus_int.mono_set Set.sdiff_subset).norm
              (integrableOn_const hfin_diff.ne) hmeas_diff fun ξ hξ => ?_
            dsimp only [F_torus]
            rw [norm_mul, norm_pow, norm_exp_neg_I_mul_real, mul_one]
            exact pow_le_pow_left₀ (norm_nonneg _) (hρ_bd ξ hξ) n
        _ = (volume (shiftedTorus ξ₀ \ 𝒪_ξ₀)).toReal * ρ ^ n := by
            rw [setIntegral_const, smul_eq_mul]; rfl
        _ ≤ (2 * Real.pi) ^ (a + b) * ρ ^ n :=
            mul_le_mul_of_nonneg_right hvol_le (pow_nonneg hρ0.le n)
    have hρn_lt : (n : ℝ) ^ μ_φ * ρ ^ n < ε / 4 := by
      have h := hN₃ n hnN₃
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos hn_pos μ_φ).le (pow_nonneg hρ0.le n))] at h
      exact h
    have hpow_inv : (n : ℝ) ^ (-μ_φ) * ((n : ℝ) ^ μ_φ * ρ ^ n) = ρ ^ n := by
      rw [← mul_assoc, ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    calc ‖((2 * (Real.pi : ℂ)) ^ (a + b))⁻¹ * (∫ ξ in shiftedTorus ξ₀ \ 𝒪_ξ₀, F_torus ξ)‖
        = ((2 * Real.pi) ^ (a + b))⁻¹ * ‖∫ ξ in shiftedTorus ξ₀ \ 𝒪_ξ₀, F_torus ξ‖ := by
          rw [norm_mul, hnorm_cd]
      _ ≤ ((2 * Real.pi) ^ (a + b))⁻¹ * ((2 * Real.pi) ^ (a + b) * ρ ^ n) :=
          mul_le_mul_of_nonneg_left hbd_int hcd_pos.le
      _ = ρ ^ n := by
          rw [← mul_assoc, inv_mul_cancel₀ (pow_pos hpi_pos _).ne', one_mul]
      _ = (n : ℝ) ^ (-μ_φ) * ((n : ℝ) ^ μ_φ * ρ ^ n) := hpow_inv.symm
      _ < (n : ℝ) ^ (-μ_φ) * (ε / 4) :=
          mul_lt_mul_of_pos_left hρn_lt (Real.rpow_pos_of_pos hn_pos _)
      _ = (ε / 4) * (n : ℝ) ^ (-μ_φ) := mul_comm _ _
  -- Step 5: Shift 𝒪_ξ₀ to 𝒪₀, factor out phase, apply shearMap Q
  let F_loc : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℂ :=
    fun ξ => Complex.exp ((n : ℂ) * R ξ) * F_hk ξ
  have hloc_eq : ∀ ξ ∈ 𝒪₀, F_torus (ξ + ξ₀) =
      ((fourierTransform φ ξ₀) ^ n *
        Complex.exp (-Complex.I * (prodInner (latToEuclid x) ξ₀ : ℂ))) * F_loc ξ := by
    intro ξ hξ
    dsimp only [F_torus, F_loc, F_hk]
    rw [hΓ ξ hξ.1.1, mul_pow, ← Complex.exp_nat_mul, prodInner_add_right,
      prodInner_sub_smul_left]
    have hP_eq : ((P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1 : ℝ) : ℂ) = (P ξ : ℂ) := rfl
    rw [hP_eq, mul_assoc ((fourierTransform φ ξ₀) ^ n),
      mul_assoc ((fourierTransform φ ξ₀) ^ n)]
    congr 1
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hshift_eq : ∫ η in 𝒪_ξ₀, F_torus η =
      ((fourierTransform φ ξ₀) ^ n *
        Complex.exp (-Complex.I * (prodInner (latToEuclid x) ξ₀ : ℂ))) *
        ∫ ξ in 𝒪₀, F_loc ξ := by
    rw [setIntegral_shift_preimage ξ₀ 𝒪₀ F_torus,
      setIntegral_congr_fun h𝒪₀_open.measurableSet hloc_eq, integral_const_mul]
  have hinner_norm : ‖((2 * (Real.pi : ℂ)) ^ (a + b))⁻¹ *
      ((∫ ξ in 𝒪_ξ₀, F_torus ξ) -
        (fourierTransform φ ξ₀) ^ n *
          Complex.exp (-Complex.I * (prodInner (latToEuclid x) ξ₀ : ℂ)) *
          ∫ ξ, F_hk ξ)‖ ≤
      ‖(∫ ξ in 𝒰, F_loc (shearMap Q ξ)) - ∫ ξ, F_hk (shearMap Q ξ)‖ := by
    rw [hshift_eq, ← mul_sub, norm_mul, norm_mul, hnorm_cd, hnorm_phase, one_mul]
    have hshear1 : ∫ ξ in 𝒰, F_loc (shearMap Q ξ) = ∫ ξ in 𝒪₀, F_loc ξ :=
      setIntegral_shearMap_preimage hQCont 𝒪₀ F_loc
    have hshear2 : ∫ ξ, F_hk (shearMap Q ξ) = ∫ ξ, F_hk ξ := by
      have h := setIntegral_shearMap_preimage hQCont Set.univ F_hk
      simpa only [Set.preimage_univ, Measure.restrict_univ] using h
    rw [hshear1, hshear2]
    exact mul_le_of_le_one_left (norm_nonneg _) hcd_le1
  -- Step 6: Split 𝒰 and ℝ^d along K_n = n^{-G}(K) ⊆ 𝒰
  let K_n : Set (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :=
    (oneParamGroup G (n : ℝ)⁻¹) '' K
  have hKn_sub : K_n ⊆ 𝒰 := hN₁ n hnN₁
  have hKn_comp : IsCompact K_n := hK_comp.image (oneParamGroup G (n : ℝ)⁻¹).continuous
  have hKn_meas : MeasurableSet K_n := hKn_comp.isClosed.measurableSet
  have hexp_half_int : Integrable (fun ξ => Real.exp (-(n : ℝ) * Ptilde ξ / 2)) :=
    integrable_exp_neg_half_mul_pTilde hP₁ hP₂ hQ hE₁ hE₂ hHom₁ hHom₂ hcomm hne hn1
  have hF_loc_T_cont : ContinuousOn (fun ξ => F_loc (shearMap Q ξ)) 𝒰 := by
    have hR_T : ContinuousOn Rtilde 𝒰 :=
      hR_cont.comp (continuous_shearMap hQCont).continuousOn (fun ξ hξ => hξ.1.1)
    have hinner : Continuous (fun ξ => prodInner (latToEuclid x - (n : ℝ) • α) (shearMap Q ξ)) := by
      simp_rw [prodInner_apply]
      have hT := continuous_shearMap hQCont
      exact (continuous_const.inner (continuous_fst.comp hT)).add
        (continuous_const.inner (continuous_snd.comp hT))
    have hhk_T : Continuous (fun ξ => F_hk (shearMap Q ξ)) :=
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (hPCont.comp (continuous_shearMap hQCont))))).mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hinner)))
    exact (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hR_T)).mul
      hhk_T.continuousOn
  have hF_loc_T_norm : ∀ ξ ∈ 𝒰,
      ‖F_loc (shearMap Q ξ)‖ ≤ Real.exp (-(n : ℝ) * Ptilde ξ / 2) := fun ξ hξ => by
    dsimp only [F_loc, F_hk]
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, norm_exp_neg_I_mul_real, mul_one,
      ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hre1 : ((n : ℂ) * R (shearMap Q ξ)).re = (n : ℝ) * (Rtilde ξ).re := by
      simp [Rtilde, Complex.mul_re]
    have hre2 : (-(n : ℂ) * (P (shearMap Q ξ) : ℂ)).re = -(n : ℝ) * Ptilde ξ := by
      simp [Ptilde, Complex.mul_re]
    rw [hre1, hre2]
    have hre_le : (Rtilde ξ).re ≤ Ptilde ξ / 2 :=
      le_trans (Complex.re_le_norm _) (hRtilde_half ξ hξ)
    nlinarith
  have hF_hk_T_norm : ∀ ξ, ‖F_hk (shearMap Q ξ)‖ = Real.exp (-(n : ℝ) * Ptilde ξ) := fun ξ => by
    dsimp only [F_hk]
    rw [norm_mul, Complex.norm_exp, norm_exp_neg_I_mul_real, mul_one]
    have hre : (-(n : ℂ) * (P (shearMap Q ξ) : ℂ)).re = -(n : ℝ) * Ptilde ξ := by
      simp [Ptilde, Complex.mul_re]
    rw [hre]
  have hF_loc_T_int : IntegrableOn (fun ξ => F_loc (shearMap Q ξ)) 𝒰 := by
    refine hexp_half_int.integrableOn.mono'
      (hF_loc_T_cont.aestronglyMeasurable h𝒰_open.measurableSet) ?_
    filter_upwards [ae_restrict_mem h𝒰_open.measurableSet] with ξ hξ
    exact hF_loc_T_norm ξ hξ
  have hF_hk_T_int : Integrable (fun ξ => F_hk (shearMap Q ξ)) := by
    have hinner : Continuous (fun ξ => prodInner (latToEuclid x - (n : ℝ) • α) (shearMap Q ξ)) := by
      simp_rw [prodInner_apply]
      have hT := continuous_shearMap hQCont
      exact (continuous_const.inner (continuous_fst.comp hT)).add
        (continuous_const.inner (continuous_snd.comp hT))
    have hcont : Continuous (fun ξ => F_hk (shearMap Q ξ)) :=
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (hPCont.comp (continuous_shearMap hQCont))))).mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hinner)))
    refine hexp_half_int.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
    rw [hF_hk_T_norm ξ]
    exact Real.exp_le_exp.mpr (by nlinarith [hPtilde_nn ξ])
  have hsplit_U : ∫ ξ in 𝒰, F_loc (shearMap Q ξ) =
      (∫ ξ in K_n, F_loc (shearMap Q ξ)) + ∫ ξ in 𝒰 \ K_n, F_loc (shearMap Q ξ) := by
    have hunion : K_n ∪ (𝒰 \ K_n) = 𝒰 := Set.union_sdiff_cancel hKn_sub
    conv_lhs => rw [← hunion]
    exact setIntegral_union disjoint_sdiff_self_right
      (h𝒰_open.measurableSet.diff hKn_meas)
      (hF_loc_T_int.mono_set hKn_sub) (hF_loc_T_int.mono_set Set.sdiff_subset)
  have hsplit_all : ∫ ξ, F_hk (shearMap Q ξ) =
      (∫ ξ in K_n, F_hk (shearMap Q ξ)) + ∫ ξ in K_nᶜ, F_hk (shearMap Q ξ) := by
    rw [← integral_add_compl hKn_meas hF_hk_T_int]
  have htri : ‖(∫ ξ in 𝒰, F_loc (shearMap Q ξ)) - ∫ ξ, F_hk (shearMap Q ξ)‖ ≤
      ‖∫ ξ in K_n, (F_loc (shearMap Q ξ) - F_hk (shearMap Q ξ))‖ +
        ‖∫ ξ in 𝒰 \ K_n, F_loc (shearMap Q ξ)‖ +
        ‖∫ ξ in K_nᶜ, F_hk (shearMap Q ξ)‖ := by
    rw [hsplit_U, hsplit_all]
    have hsub_int : (∫ ξ in K_n, F_loc (shearMap Q ξ)) - (∫ ξ in K_n, F_hk (shearMap Q ξ)) =
        ∫ ξ in K_n, (F_loc (shearMap Q ξ) - F_hk (shearMap Q ξ)) :=
      (integral_sub (hF_loc_T_int.mono_set hKn_sub) hF_hk_T_int.integrableOn).symm
    have hrearr : ((∫ ξ in K_n, F_loc (shearMap Q ξ)) + ∫ ξ in 𝒰 \ K_n, F_loc (shearMap Q ξ)) -
        ((∫ ξ in K_n, F_hk (shearMap Q ξ)) + ∫ ξ in K_nᶜ, F_hk (shearMap Q ξ)) =
        ((∫ ξ in K_n, (F_loc (shearMap Q ξ) - F_hk (shearMap Q ξ))) +
          ∫ ξ in 𝒰 \ K_n, F_loc (shearMap Q ξ)) -
          ∫ ξ in K_nᶜ, F_hk (shearMap Q ξ) := by
      rw [← hsub_int]; ring
    rw [hrearr]
    have h1 := norm_sub_le
      ((∫ ξ in K_n, (F_loc (shearMap Q ξ) - F_hk (shearMap Q ξ))) +
        ∫ ξ in 𝒰 \ K_n, F_loc (shearMap Q ξ))
      (∫ ξ in K_nᶜ, F_hk (shearMap Q ξ))
    have h2 := norm_add_le
      (∫ ξ in K_n, (F_loc (shearMap Q ξ) - F_hk (shearMap Q ξ)))
      (∫ ξ in 𝒰 \ K_n, F_loc (shearMap Q ξ))
    linarith
  have hinv_rpow : ((n : ℝ)⁻¹) ^ μ_φ = (n : ℝ) ^ (-μ_φ) := by
    rw [Real.inv_rpow hn_pos.le, Real.rpow_neg hn_pos.le]
  -- Term B: Core compact piece K_n
  have hTermB : ‖∫ ξ in K_n, (F_loc (shearMap Q ξ) - F_hk (shearMap Q ξ))‖ <
      (ε / 4) * (n : ℝ) ^ (-μ_φ) := by
    have hdiff_norm : ∀ ξ ∈ K_n,
        ‖F_loc (shearMap Q ξ) - F_hk (shearMap Q ξ)‖ ≤
          ‖Complex.exp ((n : ℂ) * Rtilde ξ) - 1‖ := fun ξ _ => by
      have heq : F_loc (shearMap Q ξ) - F_hk (shearMap Q ξ) =
          (Complex.exp ((n : ℂ) * Rtilde ξ) - 1) * F_hk (shearMap Q ξ) := by
        dsimp only [F_loc, Rtilde, Function.comp_apply]; ring
      rw [heq, norm_mul, hF_hk_T_norm ξ]
      have hexp_le1 : Real.exp (-(n : ℝ) * Ptilde ξ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hPtilde_nn ξ])
      exact mul_le_of_le_one_right (norm_nonneg _) hexp_le1
    have hR_exp_cont : ContinuousOn (fun ξ => ‖Complex.exp ((n : ℂ) * Rtilde ξ) - 1‖) K_n := by
      have hR_T : ContinuousOn Rtilde K_n :=
        hR_cont.comp (continuous_shearMap hQCont).continuousOn (fun ξ hξ => (hKn_sub hξ).1.1)
      exact ((Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul hR_T)).sub continuousOn_const).norm
    have hR_exp_int_Kn : IntegrableOn (fun ξ => ‖Complex.exp ((n : ℂ) * Rtilde ξ) - 1‖) K_n :=
      hR_exp_cont.integrableOn_compact hKn_comp
    have hR_exp_int_K : IntegrableOn
        (fun η => ‖Complex.exp ((n : ℂ) * Rtilde (oneParamGroup G (n : ℝ)⁻¹ η)) - 1‖) K := by
      have hcont : ContinuousOn
          (fun η => ‖Complex.exp ((n : ℂ) * Rtilde (oneParamGroup G (n : ℝ)⁻¹ η)) - 1‖) K :=
        hR_exp_cont.comp (oneParamGroup G (n : ℝ)⁻¹).continuous.continuousOn
          (fun η hη => ⟨η, hη, rfl⟩)
      exact hcont.integrableOn_compact hK_comp
    have hchg := setIntegral_image_oneParamGroup (μ := (volume : Measure _)) G ht_pos hK_meas
      (fun ξ => ‖Complex.exp ((n : ℂ) * Rtilde ξ) - 1‖)
    rw [htr, hinv_rpow, smul_eq_mul] at hchg
    have hK_int_le : ∫ η in K,
        ‖Complex.exp ((n : ℂ) * Rtilde (oneParamGroup G (n : ℝ)⁻¹ η)) - 1‖ ≤
        mK * (ε / (4 * (mK + 1))) := by
      calc ∫ η in K, ‖Complex.exp ((n : ℂ) * Rtilde (oneParamGroup G (n : ℝ)⁻¹ η)) - 1‖
          ≤ ∫ _ in K, (ε / (4 * (mK + 1))) :=
            setIntegral_mono_on hR_exp_int_K
              (integrableOn_const hK_comp.measure_lt_top.ne) hK_meas
              (fun η hη => (hN₂ n hnN₂ η hη).le)
        _ = mK * (ε / (4 * (mK + 1))) := by
            rw [setIntegral_const, smul_eq_mul]; rfl
    have hmK_lt : mK * (ε / (4 * (mK + 1))) < ε / 4 := by
      have h1 : mK / (mK + 1) < 1 := (div_lt_one hmK_pos).mpr (by linarith)
      calc mK * (ε / (4 * (mK + 1)))
          = (mK / (mK + 1)) * (ε / 4) := by field_simp [hmK_pos.ne']
        _ < 1 * (ε / 4) := mul_lt_mul_of_pos_right h1 (by linarith)
        _ = ε / 4 := one_mul _
    calc ‖∫ ξ in K_n, (F_loc (shearMap Q ξ) - F_hk (shearMap Q ξ))‖
        ≤ ∫ ξ in K_n, ‖F_loc (shearMap Q ξ) - F_hk (shearMap Q ξ)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ξ in K_n, ‖Complex.exp ((n : ℂ) * Rtilde ξ) - 1‖ :=
          setIntegral_mono_on
            ((hF_loc_T_int.mono_set hKn_sub).sub hF_hk_T_int.integrableOn).norm
            hR_exp_int_Kn hKn_meas hdiff_norm
      _ = (n : ℝ) ^ (-μ_φ) *
            ∫ η in K, ‖Complex.exp ((n : ℂ) * Rtilde (oneParamGroup G (n : ℝ)⁻¹ η)) - 1‖ := hchg
      _ ≤ (n : ℝ) ^ (-μ_φ) * (mK * (ε / (4 * (mK + 1)))) :=
          mul_le_mul_of_nonneg_left hK_int_le (Real.rpow_pos_of_pos hn_pos _).le
      _ < (n : ℝ) ^ (-μ_φ) * (ε / 4) :=
          mul_lt_mul_of_pos_left hmK_lt (Real.rpow_pos_of_pos hn_pos _)
      _ = (ε / 4) * (n : ℝ) ^ (-μ_φ) := mul_comm _ _
  -- Shared tail bound on K_nᶜ
  have hTail_Kn : ∫ ξ in K_nᶜ, Real.exp (-(n : ℝ) * Ptilde ξ / 2) <
      (ε / 4) * (n : ℝ) ^ (-μ_φ) := by
    have hcompl_eq : K_nᶜ = (oneParamGroup G (n : ℝ)⁻¹) '' Kᶜ := by
      have hbij := oneParamGroup_bijective G ht_pos
      ext ξ
      constructor
      · intro hξ
        obtain ⟨η, rfl⟩ := hbij.2 ξ
        refine ⟨η, fun hη => hξ ⟨η, hη, rfl⟩, rfl⟩
      · rintro ⟨η, hη, rfl⟩ ⟨η', hη', heq⟩
        exact hη (hbij.1 heq ▸ hη')
    have hchg := setIntegral_image_oneParamGroup (μ := (volume : Measure _)) G ht_pos hK_meas.compl
      (fun ξ => Real.exp (-(n : ℝ) * Ptilde ξ / 2))
    rw [← hcompl_eq, htr, hinv_rpow, smul_eq_mul] at hchg
    rw [hchg, mul_comm (ε / 4)]
    exact mul_lt_mul_of_pos_left (hK_tail n hn1) (Real.rpow_pos_of_pos hn_pos _)
  -- Term C: 𝒰 \ K_n
  have hTermC : ‖∫ ξ in 𝒰 \ K_n, F_loc (shearMap Q ξ)‖ < (ε / 4) * (n : ℝ) ^ (-μ_φ) := by
    calc ‖∫ ξ in 𝒰 \ K_n, F_loc (shearMap Q ξ)‖
        ≤ ∫ ξ in 𝒰 \ K_n, ‖F_loc (shearMap Q ξ)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ ξ in 𝒰 \ K_n, Real.exp (-(n : ℝ) * Ptilde ξ / 2) :=
          setIntegral_mono_on (hF_loc_T_int.mono_set Set.sdiff_subset).norm
            hexp_half_int.integrableOn (h𝒰_open.measurableSet.diff hKn_meas)
            (fun ξ hξ => hF_loc_T_norm ξ hξ.1)
      _ ≤ ∫ ξ in K_nᶜ, Real.exp (-(n : ℝ) * Ptilde ξ / 2) :=
          setIntegral_mono_set hexp_half_int.integrableOn
            (Filter.Eventually.of_forall fun ξ => (Real.exp_pos _).le)
            (Filter.Eventually.of_forall fun ξ hξ => hξ.2)
      _ < (ε / 4) * (n : ℝ) ^ (-μ_φ) := hTail_Kn
  -- Term D: K_nᶜ
  have hTermD : ‖∫ ξ in K_nᶜ, F_hk (shearMap Q ξ)‖ < (ε / 4) * (n : ℝ) ^ (-μ_φ) := by
    calc ‖∫ ξ in K_nᶜ, F_hk (shearMap Q ξ)‖
        ≤ ∫ ξ in K_nᶜ, ‖F_hk (shearMap Q ξ)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ ξ in K_nᶜ, Real.exp (-(n : ℝ) * Ptilde ξ / 2) :=
          setIntegral_mono_on hF_hk_T_int.integrableOn.norm hexp_half_int.integrableOn
            hKn_meas.compl fun ξ _ => by
              rw [hF_hk_T_norm ξ]
              exact Real.exp_le_exp.mpr (by nlinarith [hPtilde_nn ξ])
      _ < (ε / 4) * (n : ℝ) ^ (-μ_φ) := hTail_Kn
  -- Combine all four pieces
  rw [hdiff_eq]
  have hadd := norm_add_le
    (((2 * (Real.pi : ℂ)) ^ (a + b))⁻¹ * (∫ ξ in shiftedTorus ξ₀ \ 𝒪_ξ₀, F_torus ξ))
    (((2 * (Real.pi : ℂ)) ^ (a + b))⁻¹ *
      ((∫ ξ in 𝒪_ξ₀, F_torus ξ) -
        (fourierTransform φ ξ₀) ^ n *
          Complex.exp (-Complex.I * (prodInner (latToEuclid x) ξ₀ : ℂ)) *
          ∫ ξ, F_hk ξ))
  linarith [hadd, hTermA, hinner_norm, htri, hTermB, hTermC, hTermD]

/-- Logarithmic-expansion form of the uniform local limit theorem, deriving the exponential
representation on a shrunk neighborhood of `0` from
`Complex.log (φ̂(ξ + ξ₀) / φ̂(ξ₀)) = i α·ξ - P(ξ) + R(ξ)`. -/
theorem thm_LLT_of_log {a b : ℕ}
    (φ : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ)
    (ξ₀ α : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))
    {P₁ P₂ : EuclideanSpace ℝ (Fin a) → ℝ}
    {Q : EuclideanSpace ℝ (Fin b) → EuclideanSpace ℝ (Fin a)}
    (hP₁ : IsPositiveHomogeneous P₁) (hP₂ : IsPositiveHomogeneous P₂)
    (hQ : IsNondegenerateMultivariateHomogeneous Q)
    {E₁ E₂ : EuclideanSpace ℝ (Fin a) →L[ℝ] EuclideanSpace ℝ (Fin a)}
    {F₁ F₂ : EuclideanSpace ℝ (Fin b) →L[ℝ] EuclideanSpace ℝ (Fin b)}
    (hE₁ : E₁ ∈ ExpSet P₁) (hE₂ : E₂ ∈ ExpSet P₂)
    (hHom₁ : IsHomogeneousPair Q E₁ F₁) (hHom₂ : IsHomogeneousPair Q E₂ F₂)
    (hcomm : Commute E₁ E₂) (hne : IsNonExpanding (E₁ - E₂))
    (hmax_one : ‖fourierTransform φ ξ₀‖ = 1)
    (hmax_le : ∀ ξ, ‖fourierTransform φ ξ‖ ≤ 1)
    (hunique : ∀ ξ ∈ torusBox a b, ‖fourierTransform φ ξ‖ = 1 → ξ = ξ₀)
    {𝒪 : Set (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))}
    (h𝒪_open : IsOpen 𝒪) (h𝒪_zero : 0 ∈ 𝒪)
    (R : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℂ)
    (hR_cont : ContinuousOn R 𝒪)
    (hR_littleO : Asymptotics.IsLittleO (𝓝 0) R (fun p => P₁ (p.1 + Q p.2) + P₂ p.1))
    (hΓ_log : ∀ ξ ∈ 𝒪,
      Complex.log (fourierTransform φ (ξ + ξ₀) / fourierTransform φ ξ₀) =
        Complex.I * (prodInner α ξ : ℂ) - ((P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1 : ℝ) : ℂ) + R ξ) :
    let P : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
      fun p => P₁ (p.1 + Q p.2) + P₂ p.1
    let μ_φ : ℝ := homOrder P₁ + homOrder (P₂ ∘ (-Q))
    ∀ ε > 0, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ x : (Fin a → ℤ) × (Fin b → ℤ),
      ‖convPower φ n x - (fourierTransform φ ξ₀) ^ n *
          Complex.exp (-Complex.I * (prodInner (latToEuclid x) ξ₀ : ℂ)) *
          heatKernel (fun ξ => (P ξ : ℂ)) (n : ℝ) (latToEuclid x - (n : ℝ) • α)‖ <
        ε * (n : ℝ) ^ (-μ_φ) := by
  have hne0 : fourierTransform φ ξ₀ ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hmax_one]; exact one_ne_zero)
  let 𝒪₁ : Set (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :=
    (fun ξ => fourierTransform φ (ξ + ξ₀)) ⁻¹' {0}ᶜ
  have h𝒪₁_open : IsOpen 𝒪₁ :=
    ((continuous_fourierTransform φ).comp (continuous_id.add continuous_const)).isOpen_preimage _
      isClosed_singleton.isOpen_compl
  have h𝒪₁_zero : 0 ∈ 𝒪₁ := by simpa [𝒪₁] using hne0
  refine thm_LLT φ ξ₀ α hP₁ hP₂ hQ hE₁ hE₂ hHom₁ hHom₂ hcomm hne hmax_one hmax_le hunique
    (h𝒪_open.inter h𝒪₁_open) ⟨h𝒪_zero, h𝒪₁_zero⟩ R
    (hR_cont.mono Set.inter_subset_left) hR_littleO fun ξ hξ => ?_
  have hdiv_ne : fourierTransform φ (ξ + ξ₀) / fourierTransform φ ξ₀ ≠ 0 :=
    div_ne_zero hξ.2 hne0
  rw [← hΓ_log ξ hξ.1, Complex.exp_log hdiv_ne, mul_div_cancel₀ _ hne0]

end LocalLimitTheorem

/-! ### 4. Corollary 5.2: Convolution-power supremum-norm asymptotics -/

section SupNormCorollary

private lemma norm_convPower_bounds_of_LLT {a b : ℕ}
    {φ : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ}
    {ξ₀ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)}
    {P : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ}
    {μ_φ ε : ℝ} {n : ℕ}
    (hmax_one : ‖fourierTransform φ ξ₀‖ = 1)
    (honDiag_nn : 0 ≤ onDiag P (n : ℝ))
    (hllt : ∀ x : (Fin a → ℤ) × (Fin b → ℤ),
      ‖convPower φ n x - (fourierTransform φ ξ₀) ^ n *
          Complex.exp (-Complex.I * (prodInner (latToEuclid x) ξ₀ : ℂ)) *
          heatKernel (fun ξ => (P ξ : ℂ)) (n : ℝ) (latToEuclid x - (n : ℝ) • 0)‖ <
        ε * (n : ℝ) ^ (-μ_φ)) :
    onDiag P (n : ℝ) - ε * (n : ℝ) ^ (-μ_φ) ≤ latSupNorm (convPower φ n) ∧
      latSupNorm (convPower φ n) ≤ onDiag P (n : ℝ) + ε * (n : ℝ) ^ (-μ_φ) := by
  have hzero : ‖convPower φ n 0 - (fourierTransform φ ξ₀) ^ n * (onDiag P (n : ℝ) : ℂ)‖ <
      ε * (n : ℝ) ^ (-μ_φ) := by
    have h0 := hllt 0
    simpa only [latToEuclid_zero, prodInner_zero_left, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one, smul_zero, sub_zero, heatKernel_real_zero] using h0
  constructor
  · have hnorm_diag : ‖(fourierTransform φ ξ₀) ^ n * (onDiag P (n : ℝ) : ℂ)‖ =
        onDiag P (n : ℝ) := by
      rw [norm_mul, norm_pow, hmax_one, one_pow, one_mul, Complex.norm_real,
        Real.norm_of_nonneg honDiag_nn]
    have htri : ‖(fourierTransform φ ξ₀) ^ n * (onDiag P (n : ℝ) : ℂ)‖ ≤
        ‖convPower φ n 0 - (fourierTransform φ ξ₀) ^ n * (onDiag P (n : ℝ) : ℂ)‖ +
          ‖convPower φ n 0‖ := by
      rw [← norm_neg (convPower φ n 0 - _), neg_sub]
      calc ‖(fourierTransform φ ξ₀) ^ n * (onDiag P (n : ℝ) : ℂ)‖
          = ‖((fourierTransform φ ξ₀) ^ n * (onDiag P (n : ℝ) : ℂ) - convPower φ n 0) +
              convPower φ n 0‖ := by congr 1; ring
        _ ≤ ‖(fourierTransform φ ξ₀) ^ n * (onDiag P (n : ℝ) : ℂ) - convPower φ n 0‖ +
              ‖convPower φ n 0‖ := norm_add_le _ _
    rw [hnorm_diag] at htri
    have hle := norm_apply_le_latSupNorm (convPower φ n) 0
    linarith
  · refine latSupNorm_le (convPower φ n) fun x => ?_
    have hx := hllt x
    simp only [smul_zero, sub_zero] at hx
    have hmain : ‖(fourierTransform φ ξ₀) ^ n *
        Complex.exp (-Complex.I * (prodInner (latToEuclid x) ξ₀ : ℂ)) *
        heatKernel (fun ξ => (P ξ : ℂ)) (n : ℝ) (latToEuclid x)‖ ≤ onDiag P (n : ℝ) := by
      rw [norm_mul, norm_mul, norm_pow, hmax_one, one_pow, one_mul,
        norm_exp_neg_I_mul_real, one_mul]
      exact norm_heatKernel_le_onDiag P (n : ℝ) (latToEuclid x)
    have htri : ‖convPower φ n x‖ ≤
        ‖convPower φ n x - (fourierTransform φ ξ₀) ^ n *
          Complex.exp (-Complex.I * (prodInner (latToEuclid x) ξ₀ : ℂ)) *
          heatKernel (fun ξ => (P ξ : ℂ)) (n : ℝ) (latToEuclid x)‖ +
        ‖(fourierTransform φ ξ₀) ^ n *
          Complex.exp (-Complex.I * (prodInner (latToEuclid x) ξ₀ : ℂ)) *
          heatKernel (fun ξ => (P ξ : ℂ)) (n : ℝ) (latToEuclid x)‖ := by
      calc ‖convPower φ n x‖
          = ‖(convPower φ n x - (fourierTransform φ ξ₀) ^ n *
              Complex.exp (-Complex.I * (prodInner (latToEuclid x) ξ₀ : ℂ)) *
              heatKernel (fun ξ => (P ξ : ℂ)) (n : ℝ) (latToEuclid x)) +
            (fourierTransform φ ξ₀) ^ n *
              Complex.exp (-Complex.I * (prodInner (latToEuclid x) ξ₀ : ℂ)) *
              heatKernel (fun ξ => (P ξ : ℂ)) (n : ℝ) (latToEuclid x)‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
    linarith

/-- Two-sided supremum-norm asymptotic for convolution powers: when `α = 0`,
`‖φ^{(n)}‖_∞ ≍ n^{-μ_φ}` for all `n ≥ 1`. -/
theorem cor_convSupNorm_asymp {a b : ℕ}
    (φ : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ)
    (ξ₀ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))
    {P₁ P₂ : EuclideanSpace ℝ (Fin a) → ℝ}
    {Q : EuclideanSpace ℝ (Fin b) → EuclideanSpace ℝ (Fin a)}
    (hP₁ : IsPositiveHomogeneous P₁) (hP₂ : IsPositiveHomogeneous P₂)
    (hQ : IsNondegenerateMultivariateHomogeneous Q)
    {E₁ E₂ : EuclideanSpace ℝ (Fin a) →L[ℝ] EuclideanSpace ℝ (Fin a)}
    {F₁ F₂ : EuclideanSpace ℝ (Fin b) →L[ℝ] EuclideanSpace ℝ (Fin b)}
    (hE₁ : E₁ ∈ ExpSet P₁) (hE₂ : E₂ ∈ ExpSet P₂)
    (hHom₁ : IsHomogeneousPair Q E₁ F₁) (hHom₂ : IsHomogeneousPair Q E₂ F₂)
    (hcomm : Commute E₁ E₂) (hne : IsNonExpanding (E₁ - E₂))
    (hmax_one : ‖fourierTransform φ ξ₀‖ = 1)
    (hmax_le : ∀ ξ, ‖fourierTransform φ ξ‖ ≤ 1)
    (hunique : ∀ ξ ∈ torusBox a b, ‖fourierTransform φ ξ‖ = 1 → ξ = ξ₀)
    {𝒪 : Set (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))}
    (h𝒪_open : IsOpen 𝒪) (h𝒪_zero : 0 ∈ 𝒪)
    (R : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℂ)
    (hR_cont : ContinuousOn R 𝒪)
    (hR_littleO : Asymptotics.IsLittleO (𝓝 0) R (fun p => P₁ (p.1 + Q p.2) + P₂ p.1))
    (hΓ : ∀ ξ ∈ 𝒪, fourierTransform φ (ξ + ξ₀) = fourierTransform φ ξ₀ *
      Complex.exp (-((P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1 : ℝ) : ℂ) + R ξ)) :
    let μ_φ : ℝ := homOrder P₁ + homOrder (P₂ ∘ (-Q))
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ ∀ n : ℕ, 1 ≤ n →
      C * (n : ℝ) ^ (-μ_φ) ≤ latSupNorm (convPower φ n) ∧
        latSupNorm (convPower φ n) ≤ C' * (n : ℝ) ^ (-μ_φ) := by
  dsimp only
  let P : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
    fun p => P₁ (p.1 + Q p.2) + P₂ p.1
  let μ_φ : ℝ := homOrder P₁ + homOrder (P₂ ∘ (-Q))
  have hΓ0 : ∀ ξ ∈ 𝒪, fourierTransform φ (ξ + ξ₀) = fourierTransform φ ξ₀ *
      Complex.exp (Complex.I * (prodInner 0 ξ : ℂ) - (P ξ : ℂ) + R ξ) := fun ξ hξ => by
    simpa only [prodInner_zero_left, Complex.ofReal_zero, mul_zero, zero_sub] using hΓ ξ hξ
  obtain ⟨c₁, c₂, hc₁_pos, hc₂_pos, honDiag⟩ :=
    asympEquivOn_iff.mp (thm_onDiagonal hP₁ hP₂ hQ hE₁ hE₂ hHom₁ hHom₂ hcomm hne).2.2
  obtain ⟨N, hN_pos, hLLT⟩ :=
    thm_LLT φ ξ₀ 0 hP₁ hP₂ hQ hE₁ hE₂ hHom₁ hHom₂ hcomm hne hmax_one hmax_le hunique
      h𝒪_open h𝒪_zero R hR_cont hR_littleO hΓ0 (c₁ / 2) (half_pos hc₁_pos)
  have hft_ne0 : fourierTransform φ ξ₀ ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hmax_one]; exact one_ne_zero)
  let r : ℕ → ℝ := fun k => (k : ℝ) ^ μ_φ * latSupNorm (convPower φ k)
  have hr_pos : ∀ k : ℕ, 1 ≤ k → 0 < r k := fun k hk =>
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk)) _)
      (latSupNorm_convPower_pos φ hft_ne0 k)
  let S : Finset ℝ := (Finset.Ico 1 N).image r
  let S_lo : Finset ℝ := insert (c₁ / 2) S
  let S_hi : Finset ℝ := insert (c₂ + c₁ / 2) S
  let C : ℝ := S_lo.min' (Finset.insert_nonempty _ _)
  let C' : ℝ := S_hi.max' (Finset.insert_nonempty _ _)
  have hC_pos : 0 < C := by
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hyS
    · exact half_pos hc₁_pos
    · rcases Finset.mem_image.mp hyS with ⟨k, hk, rfl⟩
      exact hr_pos k (Finset.mem_Ico.mp hk).1
  have hC'_pos : 0 < C' :=
    lt_of_lt_of_le (by linarith) (Finset.le_max' S_hi _ (Finset.mem_insert_self _ _))
  refine ⟨C, C', hC_pos, hC'_pos, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hpow_pos : 0 < (n : ℝ) ^ (-μ_φ) := Real.rpow_pos_of_pos hn_pos _
  by_cases hge : N ≤ n
  · have hdiag := honDiag (n : ℝ) (Nat.one_le_cast.mpr hn)
    have hdiag_nn : 0 ≤ onDiag P (n : ℝ) := le_trans (mul_pos hc₁_pos hpow_pos).le hdiag.1
    have hbds := norm_convPower_bounds_of_LLT hmax_one hdiag_nn (hLLT n hge)
    have hC_le : C ≤ c₁ / 2 := Finset.min'_le S_lo _ (Finset.mem_insert_self _ _)
    have hC'_ge : c₂ + c₁ / 2 ≤ C' := Finset.le_max' S_hi _ (Finset.mem_insert_self _ _)
    constructor
    · calc C * (n : ℝ) ^ (-μ_φ)
          ≤ (c₁ / 2) * (n : ℝ) ^ (-μ_φ) := mul_le_mul_of_nonneg_right hC_le hpow_pos.le
        _ ≤ onDiag P (n : ℝ) - (c₁ / 2) * (n : ℝ) ^ (-μ_φ) := by linarith [hdiag.1]
        _ ≤ latSupNorm (convPower φ n) := hbds.1
    · calc latSupNorm (convPower φ n)
          ≤ onDiag P (n : ℝ) + (c₁ / 2) * (n : ℝ) ^ (-μ_φ) := hbds.2
        _ ≤ (c₂ + c₁ / 2) * (n : ℝ) ^ (-μ_φ) := by linarith [hdiag.2]
        _ ≤ C' * (n : ℝ) ^ (-μ_φ) := mul_le_mul_of_nonneg_right hC'_ge hpow_pos.le
  · push Not at hge
    have hmemS : r n ∈ S := Finset.mem_image.mpr ⟨n, Finset.mem_Ico.mpr ⟨hn, hge⟩, rfl⟩
    have hC_le : C ≤ r n := Finset.min'_le S_lo _ (Finset.mem_insert_of_mem hmemS)
    have hC'_ge : r n ≤ C' := Finset.le_max' S_hi _ (Finset.mem_insert_of_mem hmemS)
    have hcancel : r n * (n : ℝ) ^ (-μ_φ) = latSupNorm (convPower φ n) := by
      dsimp only [r]
      rw [mul_right_comm, ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, one_mul]
    constructor
    · rw [← hcancel]
      exact mul_le_mul_of_nonneg_right hC_le hpow_pos.le
    · rw [← hcancel]
      exact mul_le_mul_of_nonneg_right hC'_ge hpow_pos.le

/-- Exact supremum-norm asymptotic for convolution powers: when `α = 0` and `{t^{E₁ - E₂}}` is
contracting, `n^{μ_φ} ‖φ^{(n)}‖_∞ → H_{P_∞}^1(0)` as `n → ∞`. -/
theorem cor_convSupNorm_trueAsymptotic {a b : ℕ}
    (φ : (Fin a → ℤ) × (Fin b → ℤ) →₀ ℂ)
    (ξ₀ : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))
    {P₁ P₂ : EuclideanSpace ℝ (Fin a) → ℝ}
    {Q : EuclideanSpace ℝ (Fin b) → EuclideanSpace ℝ (Fin a)}
    (hP₁ : IsPositiveHomogeneous P₁) (hP₂ : IsPositiveHomogeneous P₂)
    (hQ : IsNondegenerateMultivariateHomogeneous Q)
    {E₁ E₂ : EuclideanSpace ℝ (Fin a) →L[ℝ] EuclideanSpace ℝ (Fin a)}
    {F₁ F₂ : EuclideanSpace ℝ (Fin b) →L[ℝ] EuclideanSpace ℝ (Fin b)}
    (hE₁ : E₁ ∈ ExpSet P₁) (hE₂ : E₂ ∈ ExpSet P₂)
    (hHom₁ : IsHomogeneousPair Q E₁ F₁) (hHom₂ : IsHomogeneousPair Q E₂ F₂)
    (hcomm : Commute E₁ E₂) (hc : IsContracting (E₁ - E₂))
    (hmax_one : ‖fourierTransform φ ξ₀‖ = 1)
    (hmax_le : ∀ ξ, ‖fourierTransform φ ξ‖ ≤ 1)
    (hunique : ∀ ξ ∈ torusBox a b, ‖fourierTransform φ ξ‖ = 1 → ξ = ξ₀)
    {𝒪 : Set (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))}
    (h𝒪_open : IsOpen 𝒪) (h𝒪_zero : 0 ∈ 𝒪)
    (R : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℂ)
    (hR_cont : ContinuousOn R 𝒪)
    (hR_littleO : Asymptotics.IsLittleO (𝓝 0) R (fun p => P₁ (p.1 + Q p.2) + P₂ p.1))
    (hΓ : ∀ ξ ∈ 𝒪, fourierTransform φ (ξ + ξ₀) = fourierTransform φ ξ₀ *
      Complex.exp (-((P₁ (ξ.1 + Q ξ.2) + P₂ ξ.1 : ℝ) : ℂ) + R ξ)) :
    let μ_φ : ℝ := homOrder P₁ + homOrder (P₂ ∘ (-Q))
    Tendsto (fun n : ℕ => (n : ℝ) ^ μ_φ * latSupNorm (convPower φ n)) atTop
      (𝓝 (onDiag (fun p => P₁ p.1 + P₂ (-Q p.2)) 1)) := by
  dsimp only
  let P : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → ℝ :=
    fun p => P₁ (p.1 + Q p.2) + P₂ p.1
  let μ_φ : ℝ := homOrder P₁ + homOrder (P₂ ∘ (-Q))
  let L : ℝ := onDiag (fun p => P₁ p.1 + P₂ (-Q p.2)) 1
  have hΓ0 : ∀ ξ ∈ 𝒪, fourierTransform φ (ξ + ξ₀) = fourierTransform φ ξ₀ *
      Complex.exp (Complex.I * (prodInner 0 ξ : ℂ) - (P ξ : ℂ) + R ξ) := fun ξ hξ => by
    simpa only [prodInner_zero_left, Complex.ofReal_zero, mul_zero, zero_sub] using hΓ ξ hξ
  have htrue :=
    (thm_trueAsymptotic_atTop hP₁ hP₂ hQ hE₁ hE₂ hHom₁ hHom₂ hcomm hc).1.comp
      tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp htrue (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂_pos, hLLT⟩ :=
    thm_LLT φ ξ₀ 0 hP₁ hP₂ hQ hE₁ hE₂ hHom₁ hHom₂ hcomm hc.isNonExpanding
      hmax_one hmax_le hunique h𝒪_open h𝒪_zero R hR_cont hR_littleO hΓ0 (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans hN₂_pos (le_trans (le_max_right _ _) hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hpow_pos : 0 < (n : ℝ) ^ μ_φ := Real.rpow_pos_of_pos hn_pos _
  have hdiag_nn : 0 ≤ onDiag P (n : ℝ) := by
    rw [onDiag_apply]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => (Real.exp_pos _).le)
  have hbds := norm_convPower_bounds_of_LLT hmax_one hdiag_nn
    (hLLT n (le_trans (le_max_right _ _) hn))
  have hpow_cancel : (n : ℝ) ^ μ_φ * (n : ℝ) ^ (-μ_φ) = 1 := by
    rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
  have hlo : (n : ℝ) ^ μ_φ * onDiag P (n : ℝ) - ε / 2 ≤
      (n : ℝ) ^ μ_φ * latSupNorm (convPower φ n) := by
    have h1 := mul_le_mul_of_nonneg_left hbds.1 hpow_pos.le
    rw [mul_sub, ← mul_assoc, mul_comm ((n : ℝ) ^ μ_φ) (ε / 2), mul_assoc, hpow_cancel,
      mul_one] at h1
    exact h1
  have hhi : (n : ℝ) ^ μ_φ * latSupNorm (convPower φ n) ≤
      (n : ℝ) ^ μ_φ * onDiag P (n : ℝ) + ε / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hbds.2 hpow_pos.le
    rw [mul_add, ← mul_assoc, mul_comm ((n : ℝ) ^ μ_φ) (ε / 2), mul_assoc, hpow_cancel,
      mul_one] at h1
    exact h1
  have hdist_diag : |(n : ℝ) ^ μ_φ * onDiag P (n : ℝ) - L| < ε / 2 := by
    simpa only [Real.dist_eq, Function.comp_apply] using hN₁ n (le_trans (le_max_left _ _) hn)
  rw [Real.dist_eq, abs_lt]
  have hdist_lr := abs_lt.mp hdist_diag
  constructor <;> linarith

end SupNormCorollary

end

end Papers.arxiv_2206_05865
