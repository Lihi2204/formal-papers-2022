module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to a certain ultrahyperbolic equation", arXiv:2210.17413,
   https://arxiv.org/abs/2210.17413. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_17413.MorseStationaryPhase
public import Papers.arxiv_2210_17413.PrincipalValue
public import Papers.arxiv_2210_17413.PrincipalValueChangeVar
public import Papers.arxiv_2210_17413.StationaryPhaseAsymp

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Auxiliary Lemmas for Multidimensional Principal-Value Stationary Phase

Supporting principal-value reflection, cutoff multiplication, Schwartz slice bounds, and
$x'$-integrated 1D principal-value oscillatory asymptotics used in `Lemma 4`
of M. N. Demchenko, *Asymptotic properties of solutions to a certain ultrahyperbolic equation*
(`arXiv:2210.17413`).

## Main declarations

- `pvIntegral1D_comp_neg`: parity reflection $\mathrm{v.p.}\int z^{-1} G(-z)\,dz =
  -\mathrm{v.p.}\int z^{-1} G(z)\,dz$.
- `cutoffMulPVSchwartz`: multiplication of a Schwartz function on $E' \times \mathbb{R}$ by a
  smooth compactly supported cutoff.
- `pvIntegral_eq_integral_of_inv_mul`: reduction of
  $\mathrm{v.p.}\int y^{-1} (y G(x', y)) H\,dx'\,dy$ to a standard Bochner integral.
- `integral_pvIntegral1D_cexp_asymp`: $O(s^{-N})$ asymptotic expansion of the $x'$-integrated 1D
  principal-value oscillatory integral with phase $\Phi_0(x') + \sigma_0 z$.

## Source correspondence

- `main.tex` (`arXiv:2210.17413`), lines 580–655.
-/

@[expose] public section

namespace Papers.arxiv_2210_17413

open Asymptotics Complex Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace RealInnerProductSpace SchwartzMap unitInterval

section PVStationaryPhaseHelpers

lemma hasTemperateGrowth_cexp_linear (s : ℝ) :
    Function.HasTemperateGrowth (fun z : ℝ ↦ Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))) := by
  have heq : (fun z : ℝ ↦ Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))) =
      fun z : ℝ ↦ (Real.cos (s * z) : ℂ) + Complex.I * (Real.sin (s * z) : ℂ) := by
    ext z
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  rw [heq]
  have hcos : Function.HasTemperateGrowth (fun z : ℝ ↦ Real.cos (s * z)) :=
    Real.hasTemperateGrowth_cos.comp
      ((Function.HasTemperateGrowth.const s).mul Function.HasTemperateGrowth.id')
  have hsin : Function.HasTemperateGrowth (fun z : ℝ ↦ Real.sin (s * z)) :=
    Real.hasTemperateGrowth_sin.comp
      ((Function.HasTemperateGrowth.const s).mul Function.HasTemperateGrowth.id')
  exact (Complex.hasTemperateGrowth_ofReal.comp hcos).add
    ((Function.HasTemperateGrowth.const Complex.I).mul
      (Complex.hasTemperateGrowth_ofReal.comp hsin))

lemma pvIntegral1D_const_mul (c : ℂ) (G : 𝓢(ℝ, ℂ)) :
    pvIntegral1D (fun z : ℝ ↦ c * G z) = c * pvIntegral1D G := by
  let cG : 𝓢(ℝ, ℂ) := c • G
  have hcG : (fun z : ℝ ↦ c * G z) = (cG : ℝ → ℂ) :=
    funext fun z ↦ by simp [cG, smul_eq_mul]
  rw [hcG]
  refine tendsto_nhds_unique (tendsto_pvTruncated1D cG) ?_
  refine ((tendsto_pvTruncated1D G).const_mul c).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε _
  rw [← integral_const_mul]
  refine setIntegral_congr_fun
    (isOpen_lt continuous_const continuous_abs).measurableSet fun z _ ↦ ?_
  simp only [cG, smul_apply, smul_eq_mul]
  ring

/-- Parity reflection for 1D Cauchy principal value integrals:
$\mathrm{v.p.}\int_{\mathbb{R}} \frac{1}{z} G(-z)\,dz =
-\mathrm{v.p.}\int_{\mathbb{R}} \frac{1}{z} G(z)\,dz$. -/
lemma pvIntegral1D_comp_neg (G : 𝓢(ℝ, ℂ)) :
    pvIntegral1D (fun z : ℝ ↦ G (-z)) = -pvIntegral1D G := by
  let G_neg : 𝓢(ℝ, ℂ) :=
    { toFun := fun z ↦ G (-z)
      smooth' := (G.smooth (⊤ : ℕ∞)).comp contDiff_neg
      decay' := fun p m ↦ by
        obtain ⟨C, hC⟩ := G.decay p m
        refine ⟨C, fun z ↦ ?_⟩
        have hit : iteratedFDeriv ℝ m (fun w : ℝ ↦ G (-w)) z =
            (iteratedFDeriv ℝ m G (-z)).compContinuousLinearMap
              fun _ ↦ -ContinuousLinearMap.id ℝ ℝ :=
          ContinuousLinearMap.iteratedFDeriv_comp_right (-ContinuousLinearMap.id ℝ ℝ)
            ((G.smooth (⊤ : ℕ∞)).of_le (by simp : (m : WithTop ℕ∞) ≤ ∞)) z
            (le_refl (m : WithTop ℕ∞))
        rw [hit]
        have hprod : (∏ _ : Fin m, ‖(-ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ)‖) ≤ 1 := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_neg,
            ContinuousLinearMap.norm_id, one_pow, le_rfl]
        have hnorm : ‖(iteratedFDeriv ℝ m G (-z)).compContinuousLinearMap
            fun _ ↦ -ContinuousLinearMap.id ℝ ℝ‖ ≤ ‖iteratedFDeriv ℝ m G (-z)‖ :=
          (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
            ((mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans (mul_one _).le)
        calc ‖z‖ ^ p * ‖(iteratedFDeriv ℝ m G (-z)).compContinuousLinearMap
                fun _ ↦ -ContinuousLinearMap.id ℝ ℝ‖
            ≤ ‖-z‖ ^ p * ‖iteratedFDeriv ℝ m G (-z)‖ := by rw [norm_neg]; gcongr
          _ ≤ C := hC.2 (-z) }
  have hlim_neg : Tendsto (fun ε : ℝ ↦ ∫ z in {z : ℝ | ε < |z|}, ((z : ℂ))⁻¹ * G_neg z)
      (𝓝[>] (0 : ℝ)) (𝓝 (-pvIntegral1D G)) := by
    refine ((tendsto_pvTruncated1D G).neg).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding
      (fun z : ℝ ↦ ((z : ℂ))⁻¹ * G z) {z : ℝ | ε < |z|}
    have hpre : Neg.neg ⁻¹' {z : ℝ | ε < |z|} = {z : ℝ | ε < |z|} := by
      ext z; simp [abs_neg]
    rw [hpre] at hcomp
    rw [← hcomp, ← integral_neg]
    refine setIntegral_congr_fun
      (isOpen_lt continuous_const continuous_abs).measurableSet fun z _ ↦ ?_
    have hgn : G_neg z = G (-z) := rfl
    rw [hgn]
    simp [inv_neg, neg_mul]
  exact tendsto_nhds_unique (tendsto_pvTruncated1D G_neg) hlim_neg

/-- `pvIntegral` of `G` when `(x', y) ↦ y⁻¹ * G (x', y)` is globally integrable equals the
ordinary Bochner integral. -/
lemma pvIntegral_eq_integral_of_snd_zero {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    (G : 𝓢(E' × ℝ, ℂ)) (hG_int : Integrable (fun q : E' × ℝ ↦ ((q.2 : ℂ))⁻¹ * G q) volume) :
    pvIntegral G = ∫ q : E' × ℝ, ((q.2 : ℂ))⁻¹ * G q := by
  have hmeas_set : ∀ ε : ℝ, MeasurableSet {q : E' × ℝ | ε < |q.2|} := fun ε ↦
    (isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).measurableSet
  have hae : ∀ᵐ q : E' × ℝ ∂volume, q.2 ≠ 0 := by
    have hnull : volume {q : E' × ℝ | q.2 = 0} = 0 := by
      have hset : {q : E' × ℝ | q.2 = 0} = (univ : Set E') ×ˢ ({(0 : ℝ)} : Set ℝ) := by
        ext q; simp
      rw [hset, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
    simpa [ae_iff] using hnull
  have hlim : Tendsto (pvTruncated G) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ q : E' × ℝ, ((q.2 : ℂ))⁻¹ * G q)) := by
    have hdom := tendsto_integral_filter_of_dominated_convergence
      (F := fun (ε : ℝ) (q : E' × ℝ) ↦
        ({r : E' × ℝ | ε < |r.2|}.indicator (fun r : E' × ℝ ↦ ((r.2 : ℂ))⁻¹ * G r)) q)
      (f := fun q : E' × ℝ ↦ ((q.2 : ℂ))⁻¹ * G q)
      (l := 𝓝[>] (0 : ℝ))
      (fun q : E' × ℝ ↦ ‖((q.2 : ℂ))⁻¹ * G q‖)
      (Eventually.of_forall fun ε ↦ (hG_int.indicator (hmeas_set ε)).aestronglyMeasurable)
      (Eventually.of_forall fun ε ↦ ae_of_all _ fun q ↦ by
        by_cases hq : ε < |q.2|
        · rw [indicator_of_mem hq]
        · rw [indicator_of_notMem hq, norm_zero]
          exact norm_nonneg _)
      hG_int.norm
      ?_
    · refine hdom.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε _
      rw [pvTruncated_def, integral_indicator (hmeas_set ε)]
    · filter_upwards [hae] with q hq0
      have habs : 0 < |q.2| := abs_pos.mpr hq0
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT habs] with ε hε
      simp [hε.2]
  exact tendsto_nhds_unique (tendsto_pvTruncated G) hlim

lemma hasPolyComplexDerivBound_ofReal_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {χ : E → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_supp : HasCompactSupport χ) :
    HasPolyComplexDerivBound (fun q : E ↦ (χ q : ℂ)) := by
  refine ⟨Complex.ofRealCLM.contDiff.comp hχ_cd, fun k ↦ ?_⟩
  have hcont : Continuous (fun r : E ↦ ‖iteratedFDeriv ℝ k χ r‖) :=
    ((hχ_cd.of_le (by simp : (k : WithTop ℕ∞) ≤ ∞)).continuous_iteratedFDeriv
      (le_refl (k : WithTop ℕ∞))).norm
  have hsupp : HasCompactSupport (fun r : E ↦ ‖iteratedFDeriv ℝ k χ r‖) :=
    (hχ_supp.iteratedFDeriv (𝕜 := ℝ) (n := k)).norm
  obtain ⟨C, hC⟩ := hcont.bddAbove_range_of_hasCompactSupport hsupp
  refine ⟨max C 1, 0, zero_lt_one.trans_le (le_max_right C 1), fun q ↦ ?_⟩
  have heq : (fun r : E ↦ (χ r : ℂ)) = ⇑Complex.ofRealLI ∘ χ := rfl
  have h1 := Complex.ofRealLI.norm_iteratedFDeriv_comp_left
    (f := χ) (x := q) (i := k) (n := ∞) (hχ_cd.contDiffAt.of_le (by simp)) (by simp)
  rw [heq, h1, pow_zero, mul_one]
  exact (hC ⟨q, rfl⟩).trans (le_max_left C 1)

lemma hasPolyDerivativeBound_of_hasTemperateGrowth {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℝ} (hg : g.HasTemperateGrowth) : HasPolyDerivativeBound g := by
  refine ⟨hg.1, fun k ↦ ?_⟩
  obtain ⟨M, C, hb⟩ := hg.2 k
  refine ⟨max C 1, M, zero_lt_one.trans_le (le_max_right C 1), fun x ↦ ?_⟩
  have h1 : 1 ≤ (1 + ‖x‖) ^ M := one_le_pow₀ (by linarith [norm_nonneg x])
  calc ‖iteratedFDeriv ℝ k g x‖ ≤ C * (1 + ‖x‖) ^ M := hb x
    _ ≤ max C 1 * (1 + ‖x‖) ^ M := by gcongr; exact le_max_left C 1

lemma hasPolyDerivativeBound_comp_prod_left {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {Φ : E' × ℝ → ℝ} (hΦ : HasPolyDerivativeBound Φ) (x' : E') :
    HasPolyDerivativeBound (fun y : ℝ ↦ Φ (x', y)) := by
  have hΦ_tg : Φ.HasTemperateGrowth := ⟨hΦ.1, fun k ↦ let ⟨C, M, _, hb⟩ := hΦ.2 k; ⟨M, C, hb⟩⟩
  have hinr : (fun y : ℝ ↦ (x', y)).HasTemperateGrowth := by
    have heq : (fun y : ℝ ↦ (x', y)) =
        fun y : ℝ ↦ ContinuousLinearMap.inr ℝ E' ℝ y + (x', 0) := by ext y <;> simp
    rw [heq]
    exact (ContinuousLinearMap.inr ℝ E' ℝ).hasTemperateGrowth.add
      (Function.HasTemperateGrowth.const (x', 0))
  exact hasPolyDerivativeBound_of_hasTemperateGrowth (hΦ_tg.comp hinr)

lemma pvIntegral_add {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    (F₁ F₂ : 𝓢(E' × ℝ, ℂ)) :
    pvIntegral (F₁ + F₂) = pvIntegral F₁ + pvIntegral F₂ := by
  have htrunc : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      pvTruncated (F₁ + F₂) ε = pvTruncated F₁ ε + pvTruncated F₂ ε := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hmeas : MeasurableSet {q : E' × ℝ | ε < |q.2|} :=
      (isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).measurableSet
    have hint : ∀ F : 𝓢(E' × ℝ, ℂ),
        IntegrableOn (fun q : E' × ℝ ↦ ((q.2 : ℂ))⁻¹ * F q)
          {q : E' × ℝ | ε < |q.2|} volume := fun F ↦ by
      refine (schwartz_integrable_prod F).integrableOn.bdd_mul (c := ε⁻¹) ?_ ?_
      · exact (Complex.continuous_ofReal.comp continuous_snd).measurable.inv.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem hmeas] with q hq
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
        exact inv_anti₀ hε hq.le
    rw [pvTruncated_def, pvTruncated_def, pvTruncated_def, ← integral_add (hint F₁) (hint F₂)]
    refine setIntegral_congr_fun hmeas fun q _ ↦ by simp [mul_add]
  exact tendsto_nhds_unique (tendsto_pvTruncated (F₁ + F₂))
    (((tendsto_pvTruncated F₁).add (tendsto_pvTruncated F₂)).congr'
      (htrunc.mono fun _ h ↦ h.symm))

/-- Non-stationary phase rapid decay on a product `E' × ℝ` (equipped with the max-norm, while
transporting to the inner product space `WithLp 2 (E' × ℝ)` via `WithLp.volume_preserving_ofLp`).
-/
lemma nonstationaryPhase_schwartz_decay_prod {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    (G : 𝓢(E' × ℝ, ℂ)) {Φ : E' × ℝ → ℝ} (hΦ : HasPolyDerivativeBound Φ)
    {C : ℝ} (hC : 0 < C) (hlb : ∀ q ∈ tsupport (G : E' × ℝ → ℂ), C ≤ ‖fderiv ℝ Φ q‖) (N : ℕ) :
    (fun s : ℝ ↦ ∫ q : E' × ℝ, G q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ))) =O[atTop]
      (fun s : ℝ ↦ |s| ^ (-(N : ℝ))) := by
  let L : WithLp 2 (E' × ℝ) ≃L[ℝ] E' × ℝ := WithLp.prodContinuousLinearEquiv 2 ℝ E' ℝ
  let G_lp : 𝓢(WithLp 2 (E' × ℝ), ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L G
  let Φ_lp : WithLp 2 (E' × ℝ) → ℝ := Φ ∘ L
  have hΦ_tg : Φ.HasTemperateGrowth := ⟨hΦ.1, fun k ↦ let ⟨C₀, M₀, _, hb⟩ := hΦ.2 k; ⟨M₀, C₀, hb⟩⟩
  have hΦ_lp : HasPolyDerivativeBound Φ_lp :=
    hasPolyDerivativeBound_of_hasTemperateGrowth
      (hΦ_tg.comp L.toContinuousLinearMap.hasTemperateGrowth)
  have hL_norm : ‖(L.symm : E' × ℝ →L[ℝ] WithLp 2 (E' × ℝ))‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun q ↦ ?_
    have hsq : ‖(L.symm : E' × ℝ →L[ℝ] WithLp 2 (E' × ℝ)) q‖ ^ 2 = ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by
      simpa [L] using WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 q)
    have hq_sq : ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 ≤ 2 * ‖q‖ ^ 2 + 2 * ‖q‖ ^ 2 := by
      have h1 : ‖q.1‖ ≤ ‖q‖ := le_max_left _ _
      have h2 : ‖q.2‖ ≤ ‖q‖ := le_max_right _ _
      nlinarith [norm_nonneg q, norm_nonneg q.1, norm_nonneg q.2]
    have h4 : ‖(L.symm : E' × ℝ →L[ℝ] WithLp 2 (E' × ℝ)) q‖ ^ 2 ≤ (2 * ‖q‖) ^ 2 := by linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h4
  have hgrad_lb : ∀ x ∈ tsupport (G_lp : WithLp 2 (E' × ℝ) → ℂ),
      (C / 2) * (1 + ‖x‖) ^ (-((0 : ℕ) : ℝ)) ≤ ‖∇ Φ_lp x‖ := by
    intro x hx
    simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one]
    have hx_supp : L x ∈ tsupport (G : E' × ℝ → ℂ) := by
      by_contra hnot
      have hev : (G_lp : WithLp 2 (E' × ℝ) → ℂ) =ᶠ[𝓝 x] 0 := by
        filter_upwards [L.continuous.continuousAt.eventually
          (notMem_tsupport_iff_eventuallyEq.mp hnot)] with y hy
        simpa [G_lp, SchwartzMap.compCLMOfContinuousLinearEquiv_apply] using hy
      exact notMem_tsupport_iff_eventuallyEq.mpr hev hx
    have hfd_eq : fderiv ℝ Φ (L x) =
        (fderiv ℝ Φ_lp x).comp (L.symm : E' × ℝ →L[ℝ] WithLp 2 (E' × ℝ)) := by
      have hd : DifferentiableAt ℝ Φ_lp x :=
        (hΦ_lp.1.contDiffAt.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt (by decide)
      have heq : Φ = Φ_lp ∘ L.symm := by ext q; simp [Φ_lp, L]
      rw [heq]
      exact (hd.hasFDerivAt.comp (L x)
        (by simpa [L] using
          (L.symm : E' × ℝ →L[ℝ] WithLp 2 (E' × ℝ)).hasFDerivAt (x := L x))).fderiv
    have hnorm_fd : ‖fderiv ℝ Φ (L x)‖ ≤ ‖∇ Φ_lp x‖ * 2 := by
      rw [hfd_eq]
      calc ‖(fderiv ℝ Φ_lp x).comp (L.symm : E' × ℝ →L[ℝ] WithLp 2 (E' × ℝ))‖
          ≤ ‖fderiv ℝ Φ_lp x‖ * ‖(L.symm : E' × ℝ →L[ℝ] WithLp 2 (E' × ℝ))‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ = ‖∇ Φ_lp x‖ * ‖(L.symm : E' × ℝ →L[ℝ] WithLp 2 (E' × ℝ))‖ := by
            rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
        _ ≤ ‖∇ Φ_lp x‖ * 2 := by gcongr
    linarith [hlb (L x) hx_supp]
  have hdec := nonstationaryPhase_schwartz_decay G_lp hΦ_lp (half_pos hC) (M := 0) hgrad_lb N
  refine hdec.congr' (Eventually.of_forall fun s ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  simpa [G_lp, Φ_lp, L, SchwartzMap.compCLMOfContinuousLinearEquiv_apply] using
    (WithLp.volume_preserving_ofLp E' ℝ).integral_comp
      (MeasurableEquiv.toLp 2 (E' × ℝ)).symm.measurableEmbedding
      (fun q : E' × ℝ ↦ G q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ)))


/-- Smooth compactly supported cutoff multiplication on `E' × ℝ`. -/
noncomputable def cutoffMulPVSchwartz {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {χ : E' × ℝ → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_supp : HasCompactSupport χ)
    (F : 𝓢(E' × ℝ, ℂ)) : 𝓢(E' × ℝ, ℂ) :=
  mulPolyComplexSchwartz (hasPolyComplexDerivBound_ofReal_comp hχ_cd hχ_supp) F

@[simp]
lemma cutoffMulPVSchwartz_apply {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {χ : E' × ℝ → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_supp : HasCompactSupport χ)
    (F : 𝓢(E' × ℝ, ℂ)) (q : E' × ℝ) :
    cutoffMulPVSchwartz hχ_cd hχ_supp F q = (χ q : ℂ) * F q := by
  dsimp only [cutoffMulPVSchwartz]
  rw [mulPolyComplexSchwartz_apply]

/-- If `F q = q.2 * G q` for `q.2 ≠ 0` and `H` is measurable and bounded by `1`, then the
principal-value integral `pvIntegral (fun q ↦ F q * H q)` equals the ordinary Bochner integral
`∫ q, G q * H q`. -/
lemma pvIntegral_eq_integral_of_inv_mul {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    (F G : 𝓢(E' × ℝ, ℂ)) {H : E' × ℝ → ℂ} (hH_meas : Measurable H) (hH_norm : ∀ q, ‖H q‖ ≤ 1)
    (hFG : ∀ q : E' × ℝ, q.2 ≠ 0 → F q = (q.2 : ℂ) * G q) :
    pvIntegral (fun q : E' × ℝ ↦ F q * H q) = ∫ q : E' × ℝ, G q * H q := by
  have hG_int : Integrable (G : E' × ℝ → ℂ) volume := schwartz_integrable_prod G
  have hint : Integrable (fun q : E' × ℝ ↦ G q * H q) volume :=
    hG_int.norm.mono' ((G.continuous.measurable.mul hH_meas).aestronglyMeasurable)
      (ae_of_all _ fun q ↦ by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left (hH_norm q) (norm_nonneg _)).trans (mul_one _).le)
  have hmeas_set : ∀ ε : ℝ, MeasurableSet {q : E' × ℝ | ε < |q.2|} := fun ε ↦
    (isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).measurableSet
  have hae : ∀ᵐ q : E' × ℝ ∂volume, q.2 ≠ 0 := by
    have hnull : volume {q : E' × ℝ | q.2 = 0} = 0 := by
      have hset : {q : E' × ℝ | q.2 = 0} = (univ : Set E') ×ˢ ({(0 : ℝ)} : Set ℝ) := by
        ext q; simp
      rw [hset, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
    simpa [ae_iff] using hnull
  have hlim : Tendsto (pvTruncated (fun q : E' × ℝ ↦ F q * H q)) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ q : E' × ℝ, G q * H q)) := by
    have hdom := tendsto_integral_filter_of_dominated_convergence
      (F := fun (ε : ℝ) (q : E' × ℝ) ↦
        ({r : E' × ℝ | ε < |r.2|}.indicator (fun r : E' × ℝ ↦ G r * H r)) q)
      (f := fun q : E' × ℝ ↦ G q * H q)
      (l := 𝓝[>] (0 : ℝ))
      (fun q : E' × ℝ ↦ ‖G q‖)
      (Eventually.of_forall fun ε ↦ (hint.indicator (hmeas_set ε)).aestronglyMeasurable)
      (Eventually.of_forall fun ε ↦ ae_of_all _ fun q ↦ by
        by_cases hq : ε < |q.2|
        · rw [indicator_of_mem hq, norm_mul]
          exact (mul_le_mul_of_nonneg_left (hH_norm q) (norm_nonneg _)).trans (mul_one _).le
        · rw [indicator_of_notMem hq, norm_zero]
          exact norm_nonneg _)
      hG_int.norm
      ?_
    · refine hdom.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [pvTruncated_def, integral_indicator (hmeas_set ε)]
      refine setIntegral_congr_fun (hmeas_set ε) fun q (hq : ε < |q.2|) ↦ ?_
      have hq0 : q.2 ≠ 0 := abs_pos.mp (lt_trans hε hq)
      rw [hFG q hq0, ← mul_assoc, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hq0)]
    · filter_upwards [hae] with q hq0
      have habs : 0 < |q.2| := abs_pos.mpr hq0
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT habs] with ε hε
      simp [hε.2]
  exact hlim.limUnder_eq

/-- Schwartz seminorm of a 1D slice `z ↦ E (x', z)` is bounded by the joint Schwartz seminorm
of `E`. -/
lemma schwartzFunctional_schwartzSlice_le {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] (E : 𝓢(E' × ℝ, ℂ)) (m p : ℕ) (x' : E') :
    schwartzFunctional m p (schwartzSlice E x') ≤ schwartzFunctional m p E := by
  refine ciSup_le fun j ↦ ciSup_le fun z ↦ ?_
  have hcomp : (schwartzSlice E x' : ℝ → ℂ) =
      (E : E' × ℝ → ℂ) ∘ (fun w : ℝ ↦ (x', w)) := rfl
  have hiter : iteratedFDeriv ℝ j.1 (schwartzSlice E x') z =
      (iteratedFDeriv ℝ j.1 E (x', z)).compContinuousLinearMap
        fun _ ↦ ContinuousLinearMap.inr ℝ E' ℝ := by
    have hcomp_add : (E : E' × ℝ → ℂ) ∘ (fun w : ℝ ↦ (x', w)) =
        (fun q : E' × ℝ ↦ E ((x', 0) + q)) ∘ (ContinuousLinearMap.inr ℝ E' ℝ) := by
      ext w; simp
    have hcd_add : ContDiff ℝ j.1 (fun q : E' × ℝ ↦ E ((x', (0 : ℝ)) + q)) :=
      ((E.smooth (⊤ : ℕ∞)).comp (contDiff_const (c := (x', (0 : ℝ))) |>.add contDiff_id)).of_le
        (by simp : (j.1 : WithTop ℕ∞) ≤ ∞)
    have h1 := ContinuousLinearMap.iteratedFDeriv_comp_right (ContinuousLinearMap.inr ℝ E' ℝ)
      hcd_add z (le_refl (j.1 : WithTop ℕ∞))
    have h2 : iteratedFDeriv ℝ j.1 (fun q : E' × ℝ ↦ E ((x', 0) + q))
        (ContinuousLinearMap.inr ℝ E' ℝ z) = iteratedFDeriv ℝ j.1 E (x', z) := by
      simpa [ContinuousLinearMap.inr_apply] using
        (iteratedFDeriv_comp_add_left (𝕜 := ℝ) j.1 (f := (E : E' × ℝ → ℂ))
          (x', (0 : ℝ)) (ContinuousLinearMap.inr ℝ E' ℝ z))
    rw [hcomp, hcomp_add]
    change iteratedFDeriv ℝ j.1
        ((fun q : E' × ℝ ↦ E ((x', (0 : ℝ)) + q)) ∘ ContinuousLinearMap.inr ℝ E' ℝ) z = _
    rw [h1, h2]
  have hnorm_le : ‖iteratedFDeriv ℝ j.1 (schwartzSlice E x') z‖ ≤
      ‖iteratedFDeriv ℝ j.1 E (x', z)‖ := by
    rw [hiter]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hinr : ‖ContinuousLinearMap.inr ℝ E' ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by simp
    have hprod : (∏ _ : Fin j.1, ‖ContinuousLinearMap.inr ℝ E' ℝ‖) ≤ 1 := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact (pow_le_pow_left₀ (norm_nonneg _) hinr j.1).trans (one_pow j.1).le
    calc ‖iteratedFDeriv ℝ j.1 E (x', z)‖ * ∏ _ : Fin j.1, ‖ContinuousLinearMap.inr ℝ E' ℝ‖
        ≤ ‖iteratedFDeriv ℝ j.1 E (x', z)‖ * 1 := by gcongr
      _ = ‖iteratedFDeriv ℝ j.1 E (x', z)‖ := mul_one _
  have hz_le : ‖z‖ ≤ ‖(x', z)‖ := le_max_right _ _
  have h1x : 1 ≤ 1 + ‖(x', z)‖ := by linarith [norm_nonneg (x', z)]
  have hb := norm_iteratedFDeriv_le_schwartzFunctional E (Nat.le_of_lt_succ j.2) p (x', z)
  calc (1 + ‖z‖) ^ p * ‖iteratedFDeriv ℝ j.1 (schwartzSlice E x') z‖
      ≤ (1 + ‖(x', z)‖) ^ p * ‖iteratedFDeriv ℝ j.1 E (x', z)‖ := by gcongr
    _ ≤ schwartzFunctional m p E := hb

/-- Uniform $O(s^{-N})$ asymptotic expansion of the $x'$-integrated 1D principal-value oscillatory
integral $\int_{E'} \left(\mathrm{v.p.}\int_{\mathbb{R}} \frac{1}{z} E(x', z)
e^{i s (\Phi_0(x') + \sigma_0 z)}\,dz\right) dx'$ for compactly supported $E \in \mathcal{S}$. -/
lemma integral_pvIntegral1D_cexp_asymp {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    (E : 𝓢(E' × ℝ, ℂ)) (hE_supp : HasCompactSupport (E : E' × ℝ → ℂ))
    {Φ₀ : E' → ℝ} (hΦ₀ : ContDiff ℝ ∞ Φ₀)
    {σ₀ : ℤ} (hσ₀ : σ₀ = 1 ∨ σ₀ = -1) (N : ℕ) :
    (fun s : ℝ ↦
      (∫ x' : E', pvIntegral1D (fun z : ℝ ↦
        E (x', z) * Complex.exp (Complex.I * ((s * (Φ₀ x' + (σ₀ : ℝ) * z) : ℝ) : ℂ)))) -
        Complex.I * (Real.pi : ℂ) * (σ₀ : ℂ) *
          ∫ x' : E', E (x', 0) * Complex.exp (Complex.I * ((s * Φ₀ x' : ℝ) : ℂ))) =O[atTop]
      (fun s : ℝ ↦ s ^ (-(N : ℝ))) := by
  obtain ⟨R₀, hR₀⟩ := hE_supp.isBounded.subset_closedBall (0 : E' × ℝ)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hE_vanish : ∀ x' : E', x' ∉ closedBall (0 : E') R → ∀ z : ℝ, E (x', z) = 0 := by
    intro x' hx' z
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hle := mem_closedBall.mp (hR₀ hmem)
    rw [dist_zero_right, Prod.norm_def, max_le_iff] at hle
    exact hx' (mem_closedBall.mpr (by rw [dist_zero_right]; exact hle.1.trans (le_max_left _ _)))
  obtain ⟨C₀, hC₀_pos, h1D⟩ := norm_pvIntegral1D_cexp_sub_le_uniform N
  let M_sf : ℝ := schwartzFunctional (N + 1) 2 E
  have hM_nn : 0 ≤ M_sf := schwartzFunctional_nonneg _ _ _
  have hpt_bound : ∀ (x' : E') {s : ℝ}, 0 < s →
      ‖pvIntegral1D (fun z : ℝ ↦
          E (x', z) * Complex.exp (Complex.I * ((s * (Φ₀ x' + (σ₀ : ℝ) * z) : ℝ) : ℂ))) -
        Complex.I * (Real.pi : ℂ) * (σ₀ : ℂ) *
          (E (x', 0) * Complex.exp (Complex.I * ((s * Φ₀ x' : ℝ) : ℂ)))‖ ≤
        C₀ * M_sf * s ^ (-(N : ℝ)) := by
    intro x' s hs
    have hfac : pvIntegral1D (fun z : ℝ ↦
          E (x', z) * Complex.exp (Complex.I * ((s * (Φ₀ x' + (σ₀ : ℝ) * z) : ℝ) : ℂ))) =
        Complex.exp (Complex.I * ((s * Φ₀ x' : ℝ) : ℂ)) *
          pvIntegral1D (fun z : ℝ ↦
            (schwartzSlice E x') z * Complex.exp (Complex.I * ((s * (σ₀ : ℝ) * z : ℝ) : ℂ))) := by
      let G_sl : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ
        (fun z : ℝ ↦ Complex.exp (Complex.I * ((s * (σ₀ : ℝ) * z : ℝ) : ℂ))) (schwartzSlice E x')
      have hG_sl : (G_sl : ℝ → ℂ) = fun z : ℝ ↦
          (schwartzSlice E x') z * Complex.exp (Complex.I * ((s * (σ₀ : ℝ) * z : ℝ) : ℂ)) :=
        funext fun z ↦ by
          rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_cexp_linear (s * (σ₀ : ℝ))),
            smul_eq_mul, mul_comm]
      have heq : (fun z : ℝ ↦
            E (x', z) * Complex.exp (Complex.I * ((s * (Φ₀ x' + (σ₀ : ℝ) * z) : ℝ) : ℂ))) =
          fun z : ℝ ↦ Complex.exp (Complex.I * ((s * Φ₀ x' : ℝ) : ℂ)) * G_sl z := by
        ext z
        rw [hG_sl]
        dsimp only
        rw [schwartzSlice_apply, show s * (Φ₀ x' + (σ₀ : ℝ) * z) =
            s * Φ₀ x' + s * (σ₀ : ℝ) * z by ring,
          Complex.ofReal_add, Complex.ofReal_mul, mul_add, Complex.exp_add]
        ring
      rw [heq, ← hG_sl]
      exact pvIntegral1D_const_mul _ G_sl
    rw [hfac]
    have hrew : Complex.exp (Complex.I * ((s * Φ₀ x' : ℝ) : ℂ)) *
          pvIntegral1D (fun z : ℝ ↦
            (schwartzSlice E x') z * Complex.exp (Complex.I * ((s * (σ₀ : ℝ) * z : ℝ) : ℂ))) -
        Complex.I * (Real.pi : ℂ) * (σ₀ : ℂ) *
          (E (x', 0) * Complex.exp (Complex.I * ((s * Φ₀ x' : ℝ) : ℂ))) =
        Complex.exp (Complex.I * ((s * Φ₀ x' : ℝ) : ℂ)) *
          (pvIntegral1D (fun z : ℝ ↦
            (schwartzSlice E x') z * Complex.exp (Complex.I * ((s * (σ₀ : ℝ) * z : ℝ) : ℂ))) -
            Complex.I * (Real.pi : ℂ) * (σ₀ : ℂ) * (schwartzSlice E x') 0) := by
      rw [schwartzSlice_apply]; ring
    rw [hrew, norm_mul,
      show Complex.I * ((s * Φ₀ x' : ℝ) : ℂ) = ((s * Φ₀ x' : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    have hsf_le := schwartzFunctional_schwartzSlice_le E (N + 1) 2 x'
    rcases hσ₀ with rfl | rfl
    · simp only [Int.cast_one, mul_one]
      exact (h1D (schwartzSlice E x') hs).trans (by gcongr)
    · simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one]
      let G_neg : 𝓢(ℝ, ℂ) :=
        { toFun := fun z ↦ (schwartzSlice E x') (-z)
          smooth' := ((schwartzSlice E x').smooth (⊤ : ℕ∞)).comp contDiff_neg
          decay' := fun p m ↦ by
            obtain ⟨C, hC⟩ := (schwartzSlice E x').decay p m
            refine ⟨C, fun z ↦ ?_⟩
            have hit : iteratedFDeriv ℝ m (fun w : ℝ ↦ (schwartzSlice E x') (-w)) z =
                (iteratedFDeriv ℝ m (schwartzSlice E x') (-z)).compContinuousLinearMap
                  fun _ ↦ -ContinuousLinearMap.id ℝ ℝ :=
              ContinuousLinearMap.iteratedFDeriv_comp_right (-ContinuousLinearMap.id ℝ ℝ)
                (((schwartzSlice E x').smooth (⊤ : ℕ∞)).of_le
                  (by simp : (m : WithTop ℕ∞) ≤ ∞)) z (le_refl (m : WithTop ℕ∞))
            rw [hit]
            have hprod : (∏ _ : Fin m, ‖(-ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ)‖) ≤ 1 := by
              simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              have h1 : ‖(-ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ)‖ ≤ 1 := by simp
              exact (pow_le_pow_left₀ (norm_nonneg _) h1 m).trans (one_pow m).le
            have hnorm : ‖(iteratedFDeriv ℝ m (schwartzSlice E x') (-z)).compContinuousLinearMap
                fun _ ↦ -ContinuousLinearMap.id ℝ ℝ‖ ≤
                ‖iteratedFDeriv ℝ m (schwartzSlice E x') (-z)‖ :=
              (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
                ((mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans (mul_one _).le)
            calc ‖z‖ ^ p * ‖(iteratedFDeriv ℝ m (schwartzSlice E x') (-z)).compContinuousLinearMap
                    fun _ ↦ -ContinuousLinearMap.id ℝ ℝ‖
                ≤ ‖-z‖ ^ p * ‖iteratedFDeriv ℝ m (schwartzSlice E x') (-z)‖ := by
                  rw [norm_neg]; gcongr
              _ ≤ C := hC.2 (-z) }
      have hG_sf : schwartzFunctional (N + 1) 2 G_neg ≤ M_sf := by
        refine (ciSup_le fun j ↦ ciSup_le fun z ↦ ?_).trans hsf_le
        have hit : iteratedFDeriv ℝ j.1 G_neg z =
            (iteratedFDeriv ℝ j.1 (schwartzSlice E x') (-z)).compContinuousLinearMap
              fun _ ↦ -ContinuousLinearMap.id ℝ ℝ :=
          ContinuousLinearMap.iteratedFDeriv_comp_right (-ContinuousLinearMap.id ℝ ℝ)
            (((schwartzSlice E x').smooth (⊤ : ℕ∞)).of_le
              (by simp : (j.1 : WithTop ℕ∞) ≤ ∞)) z (le_refl (j.1 : WithTop ℕ∞))
        rw [hit]
        have hprod : (∏ _ : Fin j.1, ‖(-ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ)‖) ≤ 1 := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have h1 : ‖(-ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ)‖ ≤ 1 := by simp
          exact (pow_le_pow_left₀ (norm_nonneg _) h1 j.1).trans (one_pow j.1).le
        have hnorm : ‖(iteratedFDeriv ℝ j.1 (schwartzSlice E x') (-z)).compContinuousLinearMap
            fun _ ↦ -ContinuousLinearMap.id ℝ ℝ‖ ≤
            ‖iteratedFDeriv ℝ j.1 (schwartzSlice E x') (-z)‖ :=
          (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
            ((mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans (mul_one _).le)
        calc (1 + ‖z‖) ^ 2 *
              ‖(iteratedFDeriv ℝ j.1 (schwartzSlice E x') (-z)).compContinuousLinearMap
                fun _ ↦ -ContinuousLinearMap.id ℝ ℝ‖
            ≤ (1 + ‖-z‖) ^ 2 * ‖iteratedFDeriv ℝ j.1 (schwartzSlice E x') (-z)‖ := by
              rw [norm_neg]; gcongr
          _ ≤ schwartzFunctional (N + 1) 2 (schwartzSlice E x') :=
              norm_iteratedFDeriv_le_schwartzFunctional (schwartzSlice E x')
                (Nat.le_of_lt_succ j.2) 2 (-z)
      have hneg_pv : pvIntegral1D (fun z : ℝ ↦
            (schwartzSlice E x') z * Complex.exp (Complex.I * ((-(s * z) : ℝ) : ℂ))) =
          -pvIntegral1D (fun z : ℝ ↦
            G_neg z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))) := by
        let H_pos : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ
          (fun z : ℝ ↦ Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))) G_neg
        have htg := hasTemperateGrowth_cexp_linear s
        have hH_pos : (H_pos : ℝ → ℂ) =
            fun z ↦ G_neg z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ)) :=
          funext fun z ↦ by rw [SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul, mul_comm]
        have hH_neg : (fun z : ℝ ↦ H_pos (-z)) =
            fun z ↦ (schwartzSlice E x') z * Complex.exp (Complex.I * ((-(s * z) : ℝ) : ℂ)) := by
          ext z
          rw [hH_pos]
          dsimp only
          have hgn : G_neg (-z) = (schwartzSlice E x') z := by
            change (schwartzSlice E x') (- -z) = _
            rw [neg_neg]
          rw [hgn]
          congr 2
          push_cast; ring
        rw [← hH_neg, pvIntegral1D_comp_neg H_pos, hH_pos]
      have heq_arg : (fun z : ℝ ↦
            (schwartzSlice E x') z * Complex.exp (Complex.I * ((-s * z : ℝ) : ℂ))) =
          fun z : ℝ ↦
            (schwartzSlice E x') z * Complex.exp (Complex.I * ((-(s * z) : ℝ) : ℂ)) := by
        ext z; congr 1; rw [show (-s * z : ℝ) = -(s * z) by ring]
      have hgn0 : G_neg 0 = (schwartzSlice E x') 0 := by
        change (schwartzSlice E x') (-0) = _
        rw [neg_zero]
      have hsub_eq : -pvIntegral1D (fun z : ℝ ↦
            G_neg z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))) -
          -(Complex.I * (Real.pi : ℂ)) * (schwartzSlice E x') 0 =
        -(pvIntegral1D (fun z : ℝ ↦
            G_neg z * Complex.exp (Complex.I * ((s * z : ℝ) : ℂ))) -
          Complex.I * (Real.pi : ℂ) * G_neg 0) := by
        rw [hgn0]; ring
      rw [heq_arg, hneg_pv, hsub_eq, norm_neg]
      exact (h1D G_neg hs).trans (by gcongr)
  let volR : ℝ := (volume (closedBall (0 : E') R)).toReal
  refine IsBigO.of_bound (C₀ * M_sf * volR) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : (∫ x' : E', pvIntegral1D (fun z : ℝ ↦
        E (x', z) * Complex.exp (Complex.I * ((s * (Φ₀ x' + (σ₀ : ℝ) * z) : ℝ) : ℂ)))) =
      ∫ x' in closedBall (0 : E') R, pvIntegral1D (fun z : ℝ ↦
        E (x', z) * Complex.exp (Complex.I * ((s * (Φ₀ x' + (σ₀ : ℝ) * z) : ℝ) : ℂ))) := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x' hx' ↦ ?_).symm
    have hz0 : (fun z : ℝ ↦
        E (x', z) * Complex.exp (Complex.I * ((s * (Φ₀ x' + (σ₀ : ℝ) * z) : ℝ) : ℂ))) = 0 := by
      ext z; simp [hE_vanish x' hx' z]
    rw [hz0]
    exact tendsto_nhds_unique (tendsto_pvTruncated1D 0) (by simp)
  have h2 : (∫ x' : E', E (x', 0) * Complex.exp (Complex.I * ((s * Φ₀ x' : ℝ) : ℂ))) =
      ∫ x' in closedBall (0 : E') R,
        E (x', 0) * Complex.exp (Complex.I * ((s * Φ₀ x' : ℝ) : ℂ)) := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x' hx' ↦ ?_).symm
    simp [hE_vanish x' hx' 0]
  have hint1 : IntegrableOn (fun x' : E' ↦ pvIntegral1D (fun z : ℝ ↦
        E (x', z) * Complex.exp (Complex.I * ((s * (Φ₀ x' + (σ₀ : ℝ) * z) : ℝ) : ℂ))))
      (closedBall (0 : E') R) volume := by
    refine (IntegrableOn.of_bound (isCompact_closedBall (0 : E') R).measure_lt_top
      ?_ (C₀ * M_sf * s ^ (-(N : ℝ)) + Real.pi * schwartzFunctional 0 0 E) ?_)
    · refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
        (f := fun (k : ℕ) (x' : E') ↦ ∫ z in {z : ℝ | ((k + 1 : ℝ))⁻¹ < |z|},
          ((z : ℂ))⁻¹ * (E (x', z) *
            Complex.exp (Complex.I * ((s * (Φ₀ x' + (σ₀ : ℝ) * z) : ℝ) : ℂ)))) ?_ ?_
      · intro k
        have hk : (0 : ℝ) < ((k + 1 : ℝ))⁻¹ := by positivity
        have hmeas_z : MeasurableSet {z : ℝ | ((k + 1 : ℝ))⁻¹ < |z|} :=
          (isOpen_lt continuous_const continuous_abs).measurableSet
        have hphase_meas : Measurable (fun q : E' × ℝ ↦
            Complex.exp (Complex.I * ((s * (Φ₀ q.1 + (σ₀ : ℝ) * q.2) : ℝ) : ℂ))) := by
          have hreal : Continuous (fun q : E' × ℝ ↦ s * (Φ₀ q.1 + (σ₀ : ℝ) * q.2)) :=
            continuous_const.mul
              ((hΦ₀.continuous.comp continuous_fst).add (continuous_const.mul continuous_snd))
          exact (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp hreal))).measurable
        have hint_prod : Integrable (fun q : E' × ℝ ↦
            ({z : ℝ | ((k + 1 : ℝ))⁻¹ < |z|}.indicator (fun z : ℝ ↦
              ((z : ℂ))⁻¹ * (E (q.1, z) *
                Complex.exp (Complex.I *
                  ((s * (Φ₀ q.1 + (σ₀ : ℝ) * z) : ℝ) : ℂ))))) q.2) volume := by
          have hE_int : Integrable (E : E' × ℝ → ℂ) volume := schwartz_integrable_prod E
          have hdom : Integrable (fun q : E' × ℝ ↦ (k + 1 : ℝ) * ‖E q‖) volume :=
            hE_int.norm.const_mul _
          refine hdom.mono' ?_ (ae_of_all _ fun ⟨x', z⟩ ↦ ?_)
          · exact ((Complex.continuous_ofReal.measurable.inv.comp measurable_snd).mul
              ((E.continuous.measurable).mul hphase_meas)).indicator
              (hmeas_z.preimage measurable_snd) |>.aestronglyMeasurable
          · by_cases hz : z ∈ {z : ℝ | ((k + 1 : ℝ))⁻¹ < |z|}
            · rw [indicator_of_mem hz, norm_mul, norm_mul, norm_inv, Complex.norm_real,
                Real.norm_eq_abs,
                show Complex.I * ((s * (Φ₀ x' + (σ₀ : ℝ) * z) : ℝ) : ℂ) =
                  ((s * (Φ₀ x' + (σ₀ : ℝ) * z) : ℝ) : ℂ) * Complex.I by ring,
                Complex.norm_exp_ofReal_mul_I, mul_one]
              have hinv : |z|⁻¹ ≤ (k + 1 : ℝ) := by
                rw [inv_le_comm₀ (lt_trans hk hz) (by positivity)]
                exact hz.le
              exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
            · rw [indicator_of_notMem hz, norm_zero]
              positivity
        rw [Measure.volume_eq_prod] at hint_prod
        refine hint_prod.integral_prod_left.aestronglyMeasurable.restrict.congr
          (ae_of_all _ fun x' ↦ ?_)
        dsimp only
        rw [← integral_indicator hmeas_z]
      · refine ae_of_all _ fun x' ↦ ?_
        let H_exp : ℝ → ℂ := fun z ↦
          Complex.exp (Complex.I * ((s * (Φ₀ x' + (σ₀ : ℝ) * z) : ℝ) : ℂ))
        have htg : H_exp.HasTemperateGrowth := by
          have hlin : Function.HasTemperateGrowth
              (fun z : ℝ ↦ Complex.exp (Complex.I * ((s * (σ₀ : ℝ) * z : ℝ) : ℂ))) :=
            hasTemperateGrowth_cexp_linear (s * (σ₀ : ℝ))
          have heq : H_exp =
              fun z ↦ Complex.exp (Complex.I * ((s * Φ₀ x' : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((s * (σ₀ : ℝ) * z : ℝ) : ℂ)) := by
            ext z
            dsimp only [H_exp]
            rw [show s * (Φ₀ x' + (σ₀ : ℝ) * z) = s * Φ₀ x' + s * (σ₀ : ℝ) * z by ring,
              Complex.ofReal_add, Complex.ofReal_mul, mul_add, Complex.exp_add]
          rw [heq]
          exact (Function.HasTemperateGrowth.const _).mul hlin
        let G_s : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ H_exp (schwartzSlice E x')
        have hGs_eq : (G_s : ℝ → ℂ) = fun z : ℝ ↦
            E (x', z) * Complex.exp (Complex.I * ((s * (Φ₀ x' + (σ₀ : ℝ) * z) : ℝ) : ℂ)) :=
          funext fun z ↦ by
            rw [SchwartzMap.smulLeftCLM_apply_apply htg, schwartzSlice_apply, smul_eq_mul, mul_comm]
        have hlim := tendsto_pvTruncated1D G_s
        have h0_tend : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.congr fun k ↦ one_div ((k : ℝ) + 1)
        have hsub : Tendsto (fun k : ℕ ↦ (((k + 1 : ℝ))⁻¹)) atTop (𝓝[>] (0 : ℝ)) := by
          rw [tendsto_nhdsWithin_iff]
          exact ⟨h0_tend, Eventually.of_forall fun k ↦ inv_pos.mpr (by positivity)⟩
        have hcomp_lim := hlim.comp hsub
        have hcomp_eq : ((fun ε ↦ ∫ z in {z : ℝ | ε < |z|}, ((z : ℂ))⁻¹ * G_s z) ∘
            fun k : ℕ ↦ ((k + 1 : ℝ))⁻¹) =
            fun k : ℕ ↦ ∫ z in {z : ℝ | ((k + 1 : ℝ))⁻¹ < |z|},
              ((z : ℂ))⁻¹ * (E (x', z) *
                Complex.exp (Complex.I * ((s * (Φ₀ x' + (σ₀ : ℝ) * z) : ℝ) : ℂ))) := by
          ext k; dsimp only [Function.comp_apply]; rw [hGs_eq]
        rw [hcomp_eq, hGs_eq] at hcomp_lim
        exact hcomp_lim
    · filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with x' _
      have hb := hpt_bound x' hs
      have hterm : ‖Complex.I * (Real.pi : ℂ) * (σ₀ : ℂ) *
          (E (x', 0) * Complex.exp (Complex.I * ((s * Φ₀ x' : ℝ) : ℂ)))‖ ≤
          Real.pi * schwartzFunctional 0 0 E := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
          show Complex.I * ((s * Φ₀ x' : ℝ) : ℂ) = ((s * Φ₀ x' : ℝ) : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        have hσ_abs : ‖(σ₀ : ℂ)‖ = 1 := by
          rcases hσ₀ with rfl | rfl <;> simp
        rw [hσ_abs, mul_one]
        have hE0 : ‖E (x', 0)‖ ≤ schwartzFunctional 0 0 E := by
          simpa using norm_apply_le_schwartzFunctional E 0 0 (x', 0)
        exact mul_le_mul_of_nonneg_left hE0 Real.pi_pos.le
      have htri : ‖pvIntegral1D (fun z : ℝ ↦
              E (x', z) * Complex.exp (Complex.I * ((s * (Φ₀ x' + (σ₀ : ℝ) * z) : ℝ) : ℂ)))‖ ≤
            ‖pvIntegral1D (fun z : ℝ ↦
              E (x', z) * Complex.exp (Complex.I * ((s * (Φ₀ x' + (σ₀ : ℝ) * z) : ℝ) : ℂ))) -
            Complex.I * (Real.pi : ℂ) * (σ₀ : ℂ) *
              (E (x', 0) * Complex.exp (Complex.I * ((s * Φ₀ x' : ℝ) : ℂ)))‖ +
            ‖Complex.I * (Real.pi : ℂ) * (σ₀ : ℂ) *
              (E (x', 0) * Complex.exp (Complex.I * ((s * Φ₀ x' : ℝ) : ℂ)))‖ := by
        calc ‖pvIntegral1D (fun z : ℝ ↦
                E (x', z) * Complex.exp (Complex.I * ((s * (Φ₀ x' + (σ₀ : ℝ) * z) : ℝ) : ℂ)))‖
            = ‖(pvIntegral1D (fun z : ℝ ↦
                E (x', z) * Complex.exp (Complex.I * ((s * (Φ₀ x' + (σ₀ : ℝ) * z) : ℝ) : ℂ))) -
              Complex.I * (Real.pi : ℂ) * (σ₀ : ℂ) *
                (E (x', 0) * Complex.exp (Complex.I * ((s * Φ₀ x' : ℝ) : ℂ)))) +
              Complex.I * (Real.pi : ℂ) * (σ₀ : ℂ) *
                (E (x', 0) * Complex.exp (Complex.I * ((s * Φ₀ x' : ℝ) : ℂ)))‖ := by
                congr 1; ring
          _ ≤ _ := norm_add_le _ _
      exact htri.trans (add_le_add hb hterm)
  have hint2 : IntegrableOn
      (fun x' : E' ↦ E (x', 0) * Complex.exp (Complex.I * ((s * Φ₀ x' : ℝ) : ℂ)))
      (closedBall (0 : E') R) volume :=
    ((E.continuous.comp (continuous_id.prodMk continuous_const)).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul hΦ₀.continuous))))).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E') R)
  rw [h1, h2, ← integral_const_mul, ← integral_sub hint1 (hint2.const_mul _)]
  refine (norm_setIntegral_le_of_norm_le_const (isCompact_closedBall (0 : E') R).measure_lt_top
    fun x' _ ↦ hpt_bound x' hs).trans ?_
  dsimp only [volR]
  ring_nf
  exact le_rfl

end PVStationaryPhaseHelpers

end Papers.arxiv_2210_17413
