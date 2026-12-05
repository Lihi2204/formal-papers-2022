module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes O. Royset, "Consistent
   approximations in composite optimization", arXiv:2201.05250,
   https://arxiv.org/abs/2201.05250, DOI: https://doi.org/10.1007/s10107-022-01909-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_05250.Optimality

/-!
# Composite Multiplier Optimality, Regularity Equivalence, and Nonsmooth Sharpness

This module completes Proposition 2.1 and constructs the nonsmooth sharpness counterexample of
Johannes O. Royset, *Consistent approximations in composite optimization* (`arXiv:2201.05250`,
Section 2a, lines 140–187):

1. **Necessary multiplier optimality condition**: `exists_zero_mem_compositeOptMap_of_isLocalMin`
   and `isCompositeStationary_of_isLocalMin`, proving via horizon-rescaled contradiction under
   `IsCompositeQualifiedAt` that every local minimizer of `compositeObj X h F` in its effective
   domain satisfies `0 ∈ compositeOptMap X h F (xStar, yStar, zStar)`.
2. **Mordukhovich stationarity equivalence under regularity**:
   `isCompositeStationary_iff_zero_mem_innerLimitingSubdiff`, proving `IsCompositeStationary` iff
   `0 ∈ innerLimitingSubdiff (compositeObj X h F) xStar` when `X` is normally regular at `xStar`
   and each weighted coordinate `x ↦ y_i * f_i(x)` is epi-regular at `xStar` for all
   `y ∈ ∂h(F xStar)`.
3. **Nonsmooth sharpness counterexample**: `sharpnessH`, `sharpnessF`, `sharpnessYStar`, and
   `sharpness_counterexample_compositeOptMap`, demonstrating that without epi-regularity a
   composite-stationary point can fail `0 ∈ innerLimitingSubdiff (compositeObj X h F) 0`.

## Main declarations

- `Papers.arxiv_2201_05250.exists_zero_mem_compositeOptMap_of_isLocalMin`,
  `Papers.arxiv_2201_05250.isCompositeStationary_of_isLocalMin`,
  `Papers.arxiv_2201_05250.isCompositeStationary_iff_zero_mem_innerLimitingSubdiff`.
- `Papers.arxiv_2201_05250.sharpnessH`, `Papers.arxiv_2201_05250.sharpnessF`,
  `Papers.arxiv_2201_05250.sharpnessYStar`,
  `Papers.arxiv_2201_05250.isCompositeProblem_sharpness`,
  `Papers.arxiv_2201_05250.compositeObj_sharpness_apply`,
  `Papers.arxiv_2201_05250.sharpness_counterexample_compositeOptMap`.

## Source correspondence

Read against `Royset_consistency_approx_rev.tex`:

- Section 2 (Proposition 2.1, lines 140–179): `exists_zero_mem_compositeOptMap_of_isLocalMin`,
  `isCompositeStationary_of_isLocalMin`,
  `isCompositeStationary_iff_zero_mem_innerLimitingSubdiff`.
- Section 2 (nonsmooth sharpness counterexample, lines 180–187): `sharpnessH`, `sharpnessF`,
  `sharpnessYStar`, `isCompositeProblem_sharpness`, `compositeObj_sharpness_apply`,
  `sharpness_counterexample_compositeOptMap`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2201_05250

open Filter Set Topology VariationalAnalysis
open scoped NNReal Pointwise InnerProductSpace

/-! ### Necessary Multiplier Condition and Regularity Equivalence -/

section CompositeOptimality

section Helpers

variable {n m : ℕ}

private lemma convex_dom_of_inGamma0 {H : Type*} [AddCommMonoid H] [Module ℝ H]
    [TopologicalSpace H] {h : H → EReal} (hh : InGamma0 h) :
    Convex ℝ {z : H | h z < ⊤} := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  have ht₁ : h z₁ ≠ ⊤ := hz₁.ne; have ht₂ : h z₂ ≠ ⊤ := hz₂.ne
  have he₁ : (z₁, (h z₁).toReal) ∈ {p : H × ℝ | h p.1 ≤ (p.2 : EReal)} :=
    EReal.le_coe_toReal ht₁
  have he₂ : (z₂, (h z₂).toReal) ∈ {p : H × ℝ | h p.1 ≤ (p.2 : EReal)} :=
    EReal.le_coe_toReal ht₂
  have hcomb := hh.convex_epigraph he₁ he₂ ha hb hab
  exact lt_of_le_of_lt hcomb (EReal.coe_lt_top _)

private lemma isCompositeStationary_of_approx_multiplier_seq
    {X : Set (EuclideanSpace ℝ (Fin n))} {h : EuclideanSpace ℝ (Fin m) → EReal}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hp : IsCompositeProblem X h F) {xStar : EuclideanSpace ℝ (Fin n)}
    (hqual : IsCompositeQualifiedAt X h F xStar) (htop : h (F xStar) ≠ ⊤)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {ySeq zSeq : ℕ → EuclideanSpace ℝ (Fin m)}
    {aSeq : ℕ → Fin m → EuclideanSpace ℝ (Fin n)} {bSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx : Tendsto xSeq atTop (𝓝 xStar)) (hz : Tendsto zSeq atTop (𝓝 (F xStar)))
    (hy : ∀ ν, ySeq ν ∈ innerLimitingSubdiff h (zSeq ν))
    (ha : ∀ ν i, aSeq ν i ∈ convexHull ℝ
      (innerLimitingSubdiff (fun w ↦ ((F w).ofLp i : EReal)) (xSeq ν)))
    (hb : ∀ ν, bSeq ν ∈ innerLimitingSubdiff (charIndicator X) (xSeq ν))
    (hw : Tendsto (fun ν ↦ ∑ i, (ySeq ν).ofLp i • aSeq ν i + bSeq ν) atTop (𝓝 0)) :
    IsCompositeStationary X h F xStar := by
  obtain ⟨φ, a, hφ, ha_lim, ha_mem⟩ := exists_subseq_coord_clarke_tendsto hp hx ha
  by_cases h_unbd : Tendsto (fun j ↦ ‖ySeq (φ j)‖) atTop atTop
  · exfalso
    obtain ⟨J, hJ⟩ := eventually_atTop.1 (h_unbd.eventually_gt_atTop 0)
    let idx : ℕ → ℕ := fun k ↦ φ (k + J)
    have hidx_atTop : Tendsto idx atTop atTop :=
      hφ.tendsto_atTop.comp (tendsto_add_atTop_nat J)
    have hy_pos : ∀ k, 0 < ‖ySeq (idx k)‖ := fun k ↦ hJ (k + J) (Nat.le_add_left J k)
    have hy_atTop : Tendsto (fun k ↦ ‖ySeq (idx k)‖) atTop atTop :=
      h_unbd.comp (tendsto_add_atTop_nat J)
    let yHat : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ (‖ySeq (idx k)‖)⁻¹ • ySeq (idx k)
    have hyHat_sph : ∀ k, yHat k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := fun k ↦ by
      simp [yHat, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hy_pos k).le),
        inv_mul_cancel₀ (hy_pos k).ne']
    obtain ⟨yTilde, hyTilde_sph, ψ, hψ, hyHat_lim⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin m)) 1).tendsto_subseq hyHat_sph
    have hyTilde_ne : yTilde ≠ 0 := fun h0 ↦ by simp [h0] at hyTilde_sph
    have hyTilde_dom : yTilde ∈
        innerLimitingSubdiff (charIndicator {z | h z < ⊤}) (F xStar) := by
      rw [innerLimitingSubdiff_charIndicator_eq_convexNormalCone
        (convex_dom_of_inGamma0 hp.inGamma0), mem_convexNormalCone_iff]
      refine ⟨lt_top_iff_ne_top.2 htop, fun z' hz' ↦ ?_⟩
      have htop_z' : h z' ≠ ⊤ := hz'.ne
      let rStar : ℝ := (h (F xStar)).toReal
      have hlsc := hp.inGamma0.lowerSemicontinuous (F xStar) (((rStar - 1 : ℝ) : EReal)) (by
        change _ < h (F xStar)
        conv_rhs => rw [← EReal.coe_toReal htop (hp.inGamma0.ne_bot _)]
        rw [EReal.coe_lt_coe_iff]; linarith)
      have hz_sub : Tendsto (fun k ↦ zSeq (idx (ψ k))) atTop (𝓝 (F xStar)) :=
        (hz.comp hidx_atTop).comp hψ.tendsto_atTop
      have hy_inv0 : Tendsto (fun k ↦ (‖ySeq (idx (ψ k))‖)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (hy_atTop.comp hψ.tendsto_atTop)
      have hev_le : ∀ᶠ k in atTop,
          ⟪yHat (ψ k), z' - zSeq (idx (ψ k))⟫_ℝ ≤
            ((h z').toReal - (rStar - 1)) * (‖ySeq (idx (ψ k))‖)⁻¹ := by
        filter_upwards [hz_sub.eventually hlsc] with k hk_lsc
        have hsub_k := (mem_innerLimitingSubdiff_iff_of_inGamma0 hp.inGamma0).1 (hy (idx (ψ k)))
        have hineq := hsub_k.2 z'
        rw [← EReal.coe_toReal hsub_k.1 (hp.inGamma0.ne_bot _),
          ← EReal.coe_toReal htop_z' (hp.inGamma0.ne_bot z'), ← EReal.coe_add,
          EReal.coe_le_coe_iff] at hineq
        change ((rStar - 1 : ℝ) : EReal) < h (zSeq (idx (ψ k))) at hk_lsc
        rw [← EReal.coe_toReal hsub_k.1 (hp.inGamma0.ne_bot _), EReal.coe_lt_coe_iff] at hk_lsc
        dsimp [yHat]; rw [real_inner_smul_left]
        have h1 : ⟪ySeq (idx (ψ k)), z' - zSeq (idx (ψ k))⟫_ℝ ≤
            (h z').toReal - (rStar - 1) := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (hy_pos (ψ k)).le)
        linarith
      have hlim_in : Tendsto (fun k ↦ ⟪yHat (ψ k), z' - zSeq (idx (ψ k))⟫_ℝ) atTop
          (𝓝 ⟪yTilde, z' - F xStar⟫_ℝ) :=
        hyHat_lim.inner ((tendsto_const_nhds (x := z')).sub hz_sub)
      have hlim_rhs : Tendsto
          (fun k ↦ ((h z').toReal - (rStar - 1)) * (‖ySeq (idx (ψ k))‖)⁻¹) atTop (𝓝 0) := by
        simpa [mul_zero] using hy_inv0.const_mul ((h z').toReal - (rStar - 1))
      exact le_of_tendsto_of_tendsto hlim_in hlim_rhs hev_le
    let bTilde : EuclideanSpace ℝ (Fin n) := -∑ i, yTilde.ofLp i • a i
    have hy_inv0 : Tendsto (fun k ↦ (‖ySeq (idx (ψ k))‖)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (hy_atTop.comp hψ.tendsto_atTop)
    have hsum_lim : Tendsto
        (fun k ↦ ∑ i, (yHat (ψ k)).ofLp i • aSeq (idx (ψ k)) i) atTop
        (𝓝 (∑ i, yTilde.ofLp i • a i)) :=
      tendsto_finsetSum Finset.univ fun i _ ↦
        (((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).tendsto yTilde).comp hyHat_lim).smul
          (((ha_lim i).comp (tendsto_add_atTop_nat J)).comp hψ.tendsto_atTop)
    have hb_scaled_lim : Tendsto
        (fun k ↦ (‖ySeq (idx (ψ k))‖)⁻¹ • bSeq (idx (ψ k))) atTop (𝓝 bTilde) := by
      have hw0 : Tendsto (fun k ↦ (‖ySeq (idx (ψ k))‖)⁻¹ •
          (∑ i, (ySeq (idx (ψ k))).ofLp i • aSeq (idx (ψ k)) i + bSeq (idx (ψ k))))
          atTop (𝓝 0) := by
        simpa [zero_smul] using hy_inv0.smul ((hw.comp hidx_atTop).comp hψ.tendsto_atTop)
      have hsub := hw0.sub hsum_lim
      rw [zero_sub] at hsub
      refine hsub.congr fun k ↦ ?_
      dsimp only [Function.comp_apply, yHat]
      rw [smul_add, Finset.smul_sum]
      have h1 : (∑ x : Fin m, ‖ySeq (idx (ψ k))‖⁻¹ • (ySeq (idx (ψ k))).ofLp x •
          aSeq (idx (ψ k)) x) =
          ∑ x : Fin m, (‖ySeq (idx (ψ k))‖⁻¹ • ySeq (idx (ψ k))).ofLp x •
            aSeq (idx (ψ k)) x :=
        Finset.sum_congr rfl fun i _ ↦ by simp [smul_smul]
      rw [h1, add_sub_cancel_left]
    have hx_sub : Tendsto (fun k ↦ xSeq (idx (ψ k))) atTop (𝓝 xStar) :=
      (hx.comp hidx_atTop).comp hψ.tendsto_atTop
    have hx_mem_k : ∀ k, xSeq (idx (ψ k)) ∈ X := fun k ↦ by
      by_contra hnot
      have hmem_b := hb (idx (ψ k))
      rw [mem_innerLimitingSubdiff_iff,
        limitingSubdiff_eq_empty_of_eq_top (charIndicator_of_notMem hnot)] at hmem_b
      exact hmem_b
    have hxStar_X : xStar ∈ X := hp.isClosed.mem_of_tendsto hx_sub (Eventually.of_forall hx_mem_k)
    have hbTilde_mem : bTilde ∈ innerLimitingSubdiff (charIndicator X) xStar := by
      rw [innerLimitingSubdiff_charIndicator_eq_of_isClosed hp.isClosed]
      have hb_cone : ∀ k, (‖ySeq (idx (ψ k))‖)⁻¹ • bSeq (idx (ψ k)) ∈
          innerLimitingSubdiff (charIndicator X) (xSeq (idx (ψ k))) := fun k ↦ by
        rw [innerLimitingSubdiff_charIndicator_eq_of_isClosed hp.isClosed]
        have hb0 := hb (idx (ψ k))
        rw [innerLimitingSubdiff_charIndicator_eq_of_isClosed hp.isClosed] at hb0
        exact smul_mem_innerLimitingNormalCone (inv_nonneg.2 (hy_pos (ψ k)).le) hb0
      rw [← innerLimitingSubdiff_charIndicator_eq_of_isClosed hp.isClosed,
        mem_innerLimitingSubdiff_iff]
      refine mem_limitingSubdiff_of_tendsto (charIndicator_ne_bot X xStar)
        (by simp [hxStar_X]) (fun k ↦ hb_cone k) hx_sub ?_
        (((innerSL ℝ).continuous.tendsto bTilde).comp hb_scaled_lim)
      simp only [charIndicator_of_mem hxStar_X]
      exact tendsto_const_nhds.congr fun k ↦ by simp [charIndicator_of_mem (hx_mem_k k)]
    exact hyTilde_ne (hqual yTilde hyTilde_dom ⟨a, bTilde, ha_mem, hbTilde_mem, by simp [bTilde]⟩)
  · rw [Filter.tendsto_atTop_atTop] at h_unbd
    push Not at h_unbd
    obtain ⟨R, hR⟩ := h_unbd
    have hfreq : ∃ᶠ j in atTop, ySeq (φ j) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R := by
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨j, hjN, hjlt⟩ := hR N
      exact ⟨j, hjN, by simpa [Metric.mem_closedBall, dist_zero_right] using hjlt.le⟩
    obtain ⟨θ, hθ, hθ_mem⟩ := extraction_of_frequently_atTop hfreq
    obtain ⟨yStar, _, κ, hκ, hy_lim⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).tendsto_subseq hθ_mem
    let idx : ℕ → ℕ := fun k ↦ φ (θ (κ k))
    have hidx_atTop : Tendsto idx atTop atTop :=
      hφ.tendsto_atTop.comp ((hθ.comp hκ).tendsto_atTop)
    have hyStar_mem : yStar ∈ innerLimitingSubdiff h (F xStar) :=
      mem_innerLimitingSubdiff_of_tendsto_inGamma0 hp.inGamma0
        (hz.comp hidx_atTop) hy_lim fun k ↦ hy (idx k)
    let bStar : EuclideanSpace ℝ (Fin n) := -∑ i, yStar.ofLp i • a i
    have hsum_lim : Tendsto (fun k ↦ ∑ i, (ySeq (idx k)).ofLp i • aSeq (idx k) i) atTop
        (𝓝 (∑ i, yStar.ofLp i • a i)) :=
      tendsto_finsetSum Finset.univ fun i _ ↦
        (((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).tendsto yStar).comp hy_lim).smul
          ((ha_lim i).comp (hθ.comp hκ).tendsto_atTop)
    have hb_lim : Tendsto (fun k ↦ bSeq (idx k)) atTop (𝓝 bStar) := by
      have hsub := (hw.comp hidx_atTop).sub hsum_lim
      rw [zero_sub] at hsub
      exact hsub.congr fun k ↦ by dsimp only [Function.comp_apply]; rw [add_sub_cancel_left]
    have hx_mem_k : ∀ k, xSeq (idx k) ∈ X := fun k ↦ by
      by_contra hnot
      have hmem_b := hb (idx k)
      rw [mem_innerLimitingSubdiff_iff,
        limitingSubdiff_eq_empty_of_eq_top (charIndicator_of_notMem hnot)] at hmem_b
      exact hmem_b
    have hxStar_X : xStar ∈ X :=
      hp.isClosed.mem_of_tendsto (hx.comp hidx_atTop) (Eventually.of_forall hx_mem_k)
    have hbStar_mem : bStar ∈ innerLimitingSubdiff (charIndicator X) xStar := by
      rw [mem_innerLimitingSubdiff_iff]
      refine mem_limitingSubdiff_of_tendsto (charIndicator_ne_bot X xStar)
        (by simp [hxStar_X]) (fun k ↦ hb (idx k)) (hx.comp hidx_atTop) ?_
        (((innerSL ℝ).continuous.tendsto bStar).comp hb_lim)
      simp only [charIndicator_of_mem hxStar_X]
      exact tendsto_const_nhds.congr fun k ↦ by simp [charIndicator_of_mem (hx_mem_k k)]
    exact ⟨yStar, F xStar, zero_mem_compositeOptMap_iff.2
      ⟨rfl, hyStar_mem, a, bStar, ha_mem, hbStar_mem, by simp [bStar]⟩⟩

private lemma sum_mem_innerFrechetSubdiff_coe {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (s : Finset ι) {g : ι → H → ℝ} {x : H} {a : ι → H}
    (ha : ∀ i ∈ s, a i ∈ innerFrechetSubdiff (fun y ↦ (g i y : EReal)) x) :
    (∑ i ∈ s, a i) ∈ innerFrechetSubdiff (fun y ↦ ((∑ i ∈ s, g i y : ℝ) : EReal)) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, EReal.coe_zero, mem_innerFrechetSubdiff_iff, map_zero]
    exact zero_mem_frechetSubdiff_of_isLocalMin EReal.zero_ne_bot EReal.zero_ne_top
      (Eventually.of_forall fun _ ↦ le_rfl)
  | insert i t hi ih =>
    have h1 := ha i (Finset.mem_insert_self i t)
    have h2 := ih fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, mem_innerFrechetSubdiff_iff, map_add]
    have h1' : innerSL ℝ (a i) ∈ frechetSubdiff (fun y ↦ (g i y : EReal)) x := h1
    have h2' : innerSL ℝ (∑ j ∈ t, a j) ∈
        frechetSubdiff (fun y ↦ ((∑ j ∈ t, g j y : ℝ) : EReal)) x := h2
    have hadd := add_mem_frechetSubdiff (fun _ ↦ EReal.coe_ne_bot _)
      (fun _ ↦ EReal.coe_ne_bot _) h1' h2'
    convert hadd using 2; ext y; simp [Finset.sum_insert hi, EReal.coe_add]

end Helpers

/-- Necessary multiplier optimality condition for composite minimization: at any local minimizer
`xStar` in the effective domain of `compositeObj X h F` satisfying `IsCompositeProblem X h F` and
`IsCompositeQualifiedAt X h F xStar`, there exist `yStar, zStar` with
`0 ∈ compositeOptMap X h F (xStar, yStar, zStar)`. -/
theorem exists_zero_mem_compositeOptMap_of_isLocalMin {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {h : EuclideanSpace ℝ (Fin m) → EReal}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xStar : EuclideanSpace ℝ (Fin n)} (hp : IsCompositeProblem X h F)
    (hqual : IsCompositeQualifiedAt X h F xStar)
    (hdom : compositeObj X h F xStar < ⊤)
    (hmin : IsLocalMin (compositeObj X h F) xStar) :
    ∃ yStar zStar, 0 ∈ compositeOptMap X h F (xStar, yStar, zStar) := by
  have hdom' : xStar ∈ {x ∈ X | h (F x) < ⊤} := by
    rwa [← setOf_compositeObj_lt_top X F hp.inGamma0.ne_bot]
  obtain ⟨hxStar, hF_lt⟩ := hdom'
  have hloc : ∀ᶠ x in 𝓝 xStar, x ∈ X →
      (((h (F xStar)).toReal + ⟪(0 : EuclideanSpace ℝ (Fin n)), x - xStar⟫_ℝ -
        0 * ‖x - xStar‖ : ℝ) : EReal) ≤ h (F x) := by
    filter_upwards [hmin] with x hx_min hxX
    rw [compositeObj_of_mem hxStar, compositeObj_of_mem hxX] at hx_min
    simpa [EReal.coe_toReal hF_lt.ne (hp.inGamma0.ne_bot (F xStar))] using hx_min
  choose xSeq ySeq zSeq aSeq bSeq hx_mem hx_dist hz_dist _ hy_mem ha_mem hb_mem hw_bd using
    fun ν : ℕ ↦ exists_approx_composite_multiplier hp hxStar hF_lt.ne le_rfl hloc
      (τ := 1 / ((ν : ℝ) + 1)) (by positivity)
  have hinv : Tendsto (fun ν : ℕ ↦ (1 : ℝ) / ((ν : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hx_lim : Tendsto xSeq atTop (𝓝 xStar) :=
    tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun ν ↦ (hx_dist ν).le) hinv)
  have hz_lim : Tendsto zSeq atTop (𝓝 (F xStar)) :=
    tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun ν ↦ (hz_dist ν).le) hinv)
  have hw_lim : Tendsto (fun ν ↦ ∑ i, (ySeq ν).ofLp i • aSeq ν i + bSeq ν) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun ν ↦ by simpa using hw_bd ν) hinv)
  exact isCompositeStationary_of_approx_multiplier_seq hp hqual hF_lt.ne hx_lim hz_lim
    hy_mem ha_mem hb_mem hw_lim

/-- Stationarity corollary of `exists_zero_mem_compositeOptMap_of_isLocalMin`. -/
theorem isCompositeStationary_of_isLocalMin {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {h : EuclideanSpace ℝ (Fin m) → EReal}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xStar : EuclideanSpace ℝ (Fin n)} (hp : IsCompositeProblem X h F)
    (hqual : IsCompositeQualifiedAt X h F xStar)
    (hdom : compositeObj X h F xStar < ⊤)
    (hmin : IsLocalMin (compositeObj X h F) xStar) :
    IsCompositeStationary X h F xStar :=
  exists_zero_mem_compositeOptMap_of_isLocalMin hp hqual hdom hmin

/-- Equivalence between composite multiplier stationarity `IsCompositeStationary X h F xStar` and
Mordukhovich stationarity `0 ∈ innerLimitingSubdiff (compositeObj X h F) xStar` under
`IsCompositeQualifiedAt`, normal regularity of `X` at `xStar`, and coordinatewise epi-regularity of
`x ↦ y_i * f_i(x)` at `xStar` for every `y ∈ ∂h(F xStar)`. -/
theorem isCompositeStationary_iff_zero_mem_innerLimitingSubdiff {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {h : EuclideanSpace ℝ (Fin m) → EReal}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xStar : EuclideanSpace ℝ (Fin n)} (hp : IsCompositeProblem X h F)
    (hqual : IsCompositeQualifiedAt X h F xStar)
    (hregX : IsNormallyRegularAt X xStar)
    (hregF : ∀ y ∈ innerLimitingSubdiff h (F xStar), ∀ i : Fin m,
      IsEpiRegularAt (fun x ↦ ((y.ofLp i * (F x).ofLp i : ℝ) : EReal)) xStar) :
    IsCompositeStationary X h F xStar ↔
      (0 : EuclideanSpace ℝ (Fin n)) ∈ innerLimitingSubdiff (compositeObj X h F) xStar := by
  constructor
  · rintro ⟨yStar, zStar, hmem⟩
    obtain ⟨rfl, hyStar, a, b, ha, hb, hsum0⟩ := zero_mem_compositeOptMap_iff.1 hmem
    obtain ⟨htop_F, hglob_h⟩ :=
      (mem_innerLimitingSubdiff_iff_of_inGamma0 hp.inGamma0).1 hyStar
    let g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ := fun i x ↦ yStar.ofLp i * (F x).ofLp i
    have hg_fr : ∀ i : Fin m, yStar.ofLp i • a i ∈
        innerFrechetSubdiff (fun x ↦ (g i x : EReal)) xStar := fun i ↦ by
      have hf_lip := hp.isLocallyLipschitzAt_coord i xStar
      have hg_lip : IsLocallyLipschitzAt (g i) xStar := by
        have hsmul : g i = yStar.ofLp i • fun x ↦ (F x).ofLp i := rfl
        rw [hsmul]
        obtain ⟨K, hK0, U, hU, hlip⟩ := hf_lip
        exact ⟨|yStar.ofLp i| * K, mul_nonneg (abs_nonneg _) hK0, U, hU, fun u hu v hv ↦ by
          change |yStar.ofLp i * (F u).ofLp i - yStar.ofLp i * (F v).ofLp i| ≤ _
          rw [← mul_sub, abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hlip u hu v hv) (abs_nonneg _)⟩
      have hmem_c : yStar.ofLp i • a i ∈ clarkeGradSubdiff (g i) xStar := by
        change yStar.ofLp i • a i ∈
          clarkeGradSubdiff (yStar.ofLp i • fun x ↦ (F x).ofLp i) xStar
        rw [clarkeGradSubdiff_smul hf_lip,
          clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff hf_lip]
        exact Set.smul_mem_smul_set (ha i)
      rw [clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff hg_lip,
        (hregF yStar hyStar i).innerLimitingSubdiff_eq_innerFrechetSubdiff,
        (convex_innerFrechetSubdiff _ xStar).convexHull_eq] at hmem_c
      exact hmem_c
    have hsum_fr := sum_mem_innerFrechetSubdiff_coe Finset.univ (g := g)
      (a := fun i ↦ yStar.ofLp i • a i) fun i _ ↦ hg_fr i
    have hb_fr : b ∈ innerFrechetSubdiff (charIndicator X) xStar := by
      rw [mem_innerFrechetSubdiff_iff, mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone,
        ← hregX.2, ← mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone hregX.1]
      exact hb
    have h0_minor : (0 : EuclideanSpace ℝ (Fin n)) ∈ innerFrechetSubdiff
        (fun x ↦ charIndicator X x + ((∑ i : Fin m, g i x : ℝ) : EReal)) xStar := by
      rw [← hsum0, add_comm, mem_innerFrechetSubdiff_iff, map_add]
      exact add_mem_frechetSubdiff (charIndicator_ne_bot X) (fun _ ↦ EReal.coe_ne_bot _)
        hb_fr hsum_fr
    refine innerFrechetSubdiff_subset_innerLimitingSubdiff _ xStar ?_
    rw [mem_innerFrechetSubdiff_iff_exists_pos] at h0_minor ⊢
    have hphi_xStar : compositeObj X h F xStar = h (F xStar) := compositeObj_of_mem hregX.1
    refine ⟨hp.compositeObj_ne_bot xStar, hphi_xStar ▸ htop_F, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hball⟩ := h0_minor.2.2 ε hε
    refine ⟨δ, hδ, fun y hy_norm ↦ ?_⟩
    by_cases hyX : y ∈ X
    · have hmin_y := hball y hy_norm
      simp only [charIndicator_of_mem hregX.1, charIndicator_of_mem hyX, zero_add,
        EReal.toReal_coe, inner_zero_left, EReal.coe_le_coe_iff] at hmin_y
      have hin_eq : ⟪yStar, F y - F xStar⟫_ℝ =
          (∑ i : Fin m, g i y) - ∑ i : Fin m, g i xStar := by
        rw [PiLp.inner_apply, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [g]; simp [mul_sub, mul_comm]
      have hconv_y := hglob_h (F y)
      rw [compositeObj_of_mem hyX, hphi_xStar]
      rcases eq_or_ne (h (F y)) ⊤ with hy_top | hy_top
      · rw [hy_top]; exact le_top
      · rw [← EReal.coe_toReal htop_F (hp.inGamma0.ne_bot _),
          ← EReal.coe_toReal hy_top (hp.inGamma0.ne_bot _), ← EReal.coe_add,
          EReal.coe_le_coe_iff] at hconv_y
        rw [← EReal.coe_toReal hy_top (hp.inGamma0.ne_bot _), inner_zero_left, add_zero,
          EReal.coe_le_coe_iff]
        linarith
    · rw [compositeObj_of_notMem_of_ne_bot hyX (hp.inGamma0.ne_bot (F y))]; exact le_top
  · intro h0_lim
    rw [mem_innerLimitingSubdiff_iff_exists_seq] at h0_lim
    rcases h0_lim with ⟨_, htop_phi, uSeq, ξSeq, hξ_fr, hu_lim, hval_lim, hξ_lim⟩
    have hdom_xStar : xStar ∈ {x ∈ X | h (F x) < ⊤} := by
      rw [← setOf_compositeObj_lt_top X F hp.inGamma0.ne_bot]
      exact lt_top_iff_ne_top.2 htop_phi
    have hu_dom : ∀ k, uSeq k ∈ X ∧ h (F (uSeq k)) ≠ ⊤ := fun k ↦ by
      have hk_lt : compositeObj X h F (uSeq k) < ⊤ := lt_top_iff_ne_top.2 (hξ_fr k).2.1
      rw [show compositeObj X h F (uSeq k) < ⊤ ↔ uSeq k ∈ {x | compositeObj X h F x < ⊤} from
        Iff.rfl, setOf_compositeObj_lt_top X F hp.inGamma0.ne_bot] at hk_lt
      exact ⟨hk_lt.1, hk_lt.2.ne⟩
    have hloc_k : ∀ k : ℕ, ∀ᶠ x in 𝓝 (uSeq k), x ∈ X →
        (((h (F (uSeq k))).toReal + ⟪ξSeq k, x - uSeq k⟫_ℝ -
          (1 / ((k : ℝ) + 1)) * ‖x - uSeq k‖ : ℝ) : EReal) ≤ h (F x) := fun k ↦ by
      obtain ⟨δ, hδ, hball⟩ :=
        (mem_innerFrechetSubdiff_iff_exists_pos.1 (hξ_fr k)).2.2 (1 / ((k : ℝ) + 1)) (by positivity)
      filter_upwards [Metric.ball_mem_nhds (uSeq k) hδ] with x hx_b hxX
      have hb := hball x (by simpa [dist_eq_norm] using Metric.mem_ball.1 hx_b)
      rwa [compositeObj_of_mem (hu_dom k).1, compositeObj_of_mem hxX] at hb
    choose xSeq ySeq zSeq aSeq bSeq _ hx_dist hz_dist _ hy_mem ha_mem hb_mem hw_bd using
      fun k : ℕ ↦ exists_approx_composite_multiplier hp (hu_dom k).1 (hu_dom k).2
        (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1)) (hloc_k k)
        (τ := 1 / ((k : ℝ) + 1)) (by positivity)
    have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hx_lim : Tendsto xSeq atTop (𝓝 xStar) := by
      have hd0 : Tendsto (fun k ↦ xSeq k - uSeq k) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.2
          (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hx_dist k).le) hinv)
      simpa using hd0.add hu_lim
    have hz_lim : Tendsto zSeq atTop (𝓝 (F xStar)) := by
      have hd0 : Tendsto (fun k ↦ zSeq k - F (uSeq k)) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.2
          (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hz_dist k).le) hinv)
      simpa using hd0.add ((hp.locallyLipschitz.continuous.tendsto xStar).comp hu_lim)
    have hw_lim : Tendsto (fun k ↦ ∑ i, (ySeq k).ofLp i • aSeq k i + bSeq k) atTop (𝓝 0) := by
      have hd0 : Tendsto (fun k ↦ (∑ i, (ySeq k).ofLp i • aSeq k i + bSeq k) - ξSeq k) atTop
          (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun k ↦ hw_bd k) (by simpa using hinv.add hinv))
      simpa using hd0.add hξ_lim
    exact isCompositeStationary_of_approx_multiplier_seq hp hqual hdom_xStar.2.ne hx_lim hz_lim
      hy_mem ha_mem hb_mem hw_lim

end CompositeOptimality

/-! ### Nonsmooth Sharpness Counterexample -/

section SharpnessWitness

/-- Linear outer function `h(z) = z_0 + z_1` on `EuclideanSpace ℝ (Fin 2)` for the regularity
sharpness counterexample. -/
def sharpnessH (z : EuclideanSpace ℝ (Fin 2)) : EReal :=
  ((z.ofLp 0 + z.ofLp 1 : ℝ) : EReal)

/-- Definitional unfolding of `sharpnessH`. -/
theorem sharpnessH_def (z : EuclideanSpace ℝ (Fin 2)) :
    sharpnessH z = ((z.ofLp 0 + z.ofLp 1 : ℝ) : EReal) := rfl

@[simp, grind =] theorem sharpnessH_apply (z : EuclideanSpace ℝ (Fin 2)) :
    sharpnessH z = ((z.ofLp 0 + z.ofLp 1 : ℝ) : EReal) := rfl

/-- Nonsmooth inner mapping `F(x) = (max (-x_0) (x_0 / 2), min 0 (-x_0))` from
`EuclideanSpace ℝ (Fin 1)` to `EuclideanSpace ℝ (Fin 2)`. -/
def sharpnessF (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![max (-x.ofLp 0) (x.ofLp 0 / 2), min 0 (-x.ofLp 0)]

/-- Definitional unfolding of `sharpnessF`. -/
theorem sharpnessF_def (x : EuclideanSpace ℝ (Fin 1)) :
    sharpnessF x = WithLp.toLp 2 ![max (-x.ofLp 0) (x.ofLp 0 / 2), min 0 (-x.ofLp 0)] := rfl

@[simp, grind =] theorem sharpnessF_ofLp_zero (x : EuclideanSpace ℝ (Fin 1)) :
    (sharpnessF x).ofLp 0 = max (-x.ofLp 0) (x.ofLp 0 / 2) := rfl

@[simp, grind =] theorem sharpnessF_ofLp_one (x : EuclideanSpace ℝ (Fin 1)) :
    (sharpnessF x).ofLp 1 = min 0 (-x.ofLp 0) := rfl

/-- Multiplier vector `yStar = (1, 1)` witnessing composite stationarity at `0`. -/
def sharpnessYStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]

/-- Definitional unfolding of `sharpnessYStar`. -/
theorem sharpnessYStar_def : sharpnessYStar = WithLp.toLp 2 ![1, 1] := rfl

@[simp, grind =] theorem sharpnessYStar_ofLp_zero : sharpnessYStar.ofLp 0 = 1 := rfl

@[simp, grind =] theorem sharpnessYStar_ofLp_one : sharpnessYStar.ofLp 1 = 1 := rfl

/-- `(Set.univ, sharpnessH, sharpnessF)` satisfies the universal composite assumptions
`IsCompositeProblem` and `IsCompositeQualifiedAt` at `0`. -/
theorem isCompositeProblem_sharpness :
    IsCompositeProblem Set.univ sharpnessH sharpnessF ∧
      IsCompositeQualifiedAt Set.univ sharpnessH sharpnessF 0 := by
  refine ⟨⟨Set.univ_nonempty, isClosed_univ, ?_, ?_⟩,
    isCompositeQualifiedAt_of_forall_ne_top (fun _ ↦ EReal.coe_ne_top _) 0⟩
  · refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩, ?_, ?_⟩
    · exact (continuous_coe_real_ereal.comp
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).add
          (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))).lowerSemicontinuous
    · intro ⟨z₁, t₁⟩ h₁ ⟨z₂, t₂⟩ h₂ a b ha hb _
      simp only [mem_ofPred_eq, sharpnessH_apply, EReal.coe_le_coe_iff, Prod.smul_mk,
        Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
      change a * z₁.ofLp 0 + b * z₂.ofLp 0 + (a * z₁.ofLp 1 + b * z₂.ofLp 1) ≤ a * t₁ + b * t₂
      nlinarith
  · refine (LipschitzWith.of_dist_le_mul (K := 2) fun x y ↦ ?_).locallyLipschitz
    simp only [NNReal.coe_ofNat, dist_eq_norm]
    let s := x.ofLp 0; let t := y.ofLp 0
    have hst : |s - t| ≤ ‖x - y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
    have h0 : |max (-s) (s / 2) - max (-t) (t / 2)| ≤ |s - t| := by
      rcases le_total (-s) (s / 2) with hs | hs <;> rcases le_total (-t) (t / 2) with ht | ht
      · rw [max_eq_right hs, max_eq_right ht, abs_le]
        constructor <;> linarith [le_abs_self (s - t), neg_le_abs (s - t)]
      · rw [max_eq_right hs, max_eq_left ht, abs_le]
        constructor <;> linarith [le_abs_self (s - t), neg_le_abs (s - t)]
      · rw [max_eq_left hs, max_eq_right ht, abs_le]
        constructor <;> linarith [le_abs_self (s - t), neg_le_abs (s - t)]
      · rw [max_eq_left hs, max_eq_left ht, abs_le]
        constructor <;> linarith [le_abs_self (s - t), neg_le_abs (s - t)]
    have h1 : |min 0 (-s) - min 0 (-t)| ≤ |s - t| := by
      rcases le_total 0 (-s) with hs | hs <;> rcases le_total 0 (-t) with ht | ht
      · rw [min_eq_left hs, min_eq_left ht, abs_le]
        constructor <;> linarith [le_abs_self (s - t), neg_le_abs (s - t)]
      · rw [min_eq_left hs, min_eq_right ht, abs_le]
        constructor <;> linarith [le_abs_self (s - t), neg_le_abs (s - t)]
      · rw [min_eq_right hs, min_eq_left ht, abs_le]
        constructor <;> linarith [le_abs_self (s - t), neg_le_abs (s - t)]
      · rw [min_eq_right hs, min_eq_right ht, abs_le]
        constructor <;> linarith [le_abs_self (s - t), neg_le_abs (s - t)]
    have H : Real.sqrt (|max (-s) (s / 2) - max (-t) (t / 2)| ^ 2 +
        |min 0 (-s) - min 0 (-t)| ^ 2) ≤ 2 * ‖x - y‖ := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow]
      nlinarith [sq_nonneg |s - t|, norm_nonneg (x - y),
        pow_le_pow_left₀ (abs_nonneg _) h0 2, pow_le_pow_left₀ (abs_nonneg _) h1 2,
        pow_le_pow_left₀ (abs_nonneg _) hst 2]
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simpa only [PiLp.sub_apply, sharpnessF_ofLp_zero, sharpnessF_ofLp_one, Real.norm_eq_abs] using H

/-- Exact composite objective evaluation for the sharpness witness:
`compositeObj Set.univ sharpnessH sharpnessF x = max (-x_0) (-x_0 / 2)`. -/
theorem compositeObj_sharpness_apply (x : EuclideanSpace ℝ (Fin 1)) :
    compositeObj Set.univ sharpnessH sharpnessF x =
      ((max (-x.ofLp 0) (-x.ofLp 0 / 2) : ℝ) : EReal) := by
  simp only [compositeObj_apply, charIndicator_univ, Pi.zero_apply, zero_add, sharpnessH_apply,
    sharpnessF_ofLp_zero, sharpnessF_ofLp_one, EReal.coe_eq_coe_iff]
  set t := x.ofLp 0
  by_cases ht : 0 ≤ t
  · rw [max_eq_right (by linarith), min_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · rw [max_eq_left (by linarith), min_eq_left (by linarith), max_eq_left (by linarith)]; ring

/-- Sharpness of the epi-regularity hypothesis in
`isCompositeStationary_iff_zero_mem_innerLimitingSubdiff`:
`0 ∉ innerLimitingSubdiff (compositeObj Set.univ sharpnessH sharpnessF) 0`, yet
`0 ∈ compositeOptMap Set.univ sharpnessH sharpnessF (0, sharpnessYStar, 0)` (hence `0` is
composite-stationary). -/
theorem sharpness_counterexample_compositeOptMap :
    (0 : EuclideanSpace ℝ (Fin 1)) ∉
      innerLimitingSubdiff (compositeObj Set.univ sharpnessH sharpnessF) 0 ∧
    (0 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) ∈
      compositeOptMap Set.univ sharpnessH sharpnessF (0, sharpnessYStar, 0) ∧
    IsCompositeStationary Set.univ sharpnessH sharpnessF 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hnot_sub : (0 : EuclideanSpace ℝ (Fin 1)) ∉
      innerLimitingSubdiff (compositeObj Set.univ sharpnessH sharpnessF) 0 := by
    intro h0
    rw [mem_innerLimitingSubdiff_iff_exists_seq] at h0
    rcases h0 with ⟨_, _, u, d, hd_mem, _, _, hd_lim⟩
    have hd_le : ∀ n, (d n).ofLp 0 ≤ -1 / 4 := fun n ↦ by
      obtain ⟨δ, hδ, hball⟩ :=
        (mem_innerFrechetSubdiff_iff_exists_pos.1 (hd_mem n)).2.2 (1 / 4) (by norm_num)
      let s : ℝ := δ / 2; have hs : 0 < s := half_pos hδ
      let y : EuclideanSpace ℝ (Fin 1) := u n + s • e₀
      have hyn : ‖y - u n‖ = s := by
        dsimp [y]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le, he₀_norm, mul_one]
      have hin : ⟪d n, y - u n⟫_ℝ = s * (d n).ofLp 0 := by
        dsimp [y]; rw [add_sub_cancel_left, PiLp.inner_apply, Fin.sum_univ_one]
        simp [e₀]
      have hb := hball y (hyn.symm ▸ half_lt_self hδ)
      rw [compositeObj_sharpness_apply (u n), compositeObj_sharpness_apply y, EReal.toReal_coe,
        hyn, hin, EReal.coe_le_coe_iff] at hb
      have hy0 : y.ofLp 0 = (u n).ofLp 0 + s := by simp [y, e₀]
      rw [hy0] at hb
      have hmax_dec : max (-((u n).ofLp 0 + s)) (-((u n).ofLp 0 + s) / 2) ≤
          max (-(u n).ofLp 0) (-(u n).ofLp 0 / 2) - s / 2 :=
        max_le (by linarith [le_max_left (-(u n).ofLp 0) (-(u n).ofLp 0 / 2)])
          (by linarith [le_max_right (-(u n).ofLp 0) (-(u n).ofLp 0 / 2)])
      nlinarith
    have hd0_lim : Tendsto (fun n ↦ (d n).ofLp 0) atTop (𝓝 0) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).tendsto 0).comp hd_lim
    linarith [le_of_tendsto' hd0_lim hd_le]
  have hmem_opt : (0 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 1)) ∈
      compositeOptMap Set.univ sharpnessH sharpnessF (0, sharpnessYStar, 0) := by
    rw [zero_mem_compositeOptMap_iff]
    refine ⟨?_, ?_, fun _ ↦ 0, 0, ?_, ?_, by simp⟩
    · ext i; fin_cases i <;> simp [sharpnessF]
    · rw [mem_innerLimitingSubdiff_iff_of_inGamma0 isCompositeProblem_sharpness.1.inGamma0]
      refine ⟨EReal.coe_ne_top _, fun z ↦ ?_⟩
      rw [sharpnessH_apply, sharpnessH_apply, ← EReal.coe_add, EReal.coe_le_coe_iff, sub_zero,
        PiLp.inner_apply, Fin.sum_univ_two]
      simp [sharpnessYStar]
    · intro i
      fin_cases i
      · have hm1 : (-1 : ℝ) • e₀ ∈ innerLimitingSubdiff
            (fun x' : EuclideanSpace ℝ (Fin 1) ↦ ((sharpnessF x').ofLp 0 : EReal)) 0 := by
          refine innerFrechetSubdiff_subset_innerLimitingSubdiff _ 0 ?_
          rw [mem_innerFrechetSubdiff_iff_exists_pos]
          refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ⟨1, zero_lt_one, fun y _ ↦ ?_⟩⟩
          simp only [sharpnessF_ofLp_zero, PiLp.zero_apply, neg_zero, zero_div, max_self,
            EReal.toReal_coe, zero_add, sub_zero, EReal.coe_le_coe_iff]
          have hin : ⟪(-1 : ℝ) • e₀, y⟫_ℝ = -y.ofLp 0 := by
            rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [e₀]
          rw [hin]
          linarith [le_max_left (-y.ofLp 0) (y.ofLp 0 / 2), mul_nonneg hε.le (norm_nonneg y)]
        have hp2 : (1 / 2 : ℝ) • e₀ ∈ innerLimitingSubdiff
            (fun x' : EuclideanSpace ℝ (Fin 1) ↦ ((sharpnessF x').ofLp 0 : EReal)) 0 := by
          refine innerFrechetSubdiff_subset_innerLimitingSubdiff _ 0 ?_
          rw [mem_innerFrechetSubdiff_iff_exists_pos]
          refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ⟨1, zero_lt_one, fun y _ ↦ ?_⟩⟩
          simp only [sharpnessF_ofLp_zero, PiLp.zero_apply, neg_zero, zero_div, max_self,
            EReal.toReal_coe, zero_add, sub_zero, EReal.coe_le_coe_iff]
          have hin : ⟪(1 / 2 : ℝ) • e₀, y⟫_ℝ = y.ofLp 0 / 2 := by
            rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [e₀]; ring
          rw [hin]
          linarith [le_max_right (-y.ofLp 0) (y.ofLp 0 / 2), mul_nonneg hε.le (norm_nonneg y)]
        have hcomb : (1 / 3 : ℝ) • ((-1 : ℝ) • e₀) + (2 / 3 : ℝ) • ((1 / 2 : ℝ) • e₀) = 0 := by
          rw [smul_smul, smul_smul, ← add_smul]; norm_num
        have hch := (convex_convexHull ℝ _) (subset_convexHull ℝ _ hm1)
          (subset_convexHull ℝ _ hp2) (by norm_num : (0 : ℝ) ≤ 1 / 3)
          (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
        rw [hcomb] at hch
        exact hch
      · refine subset_convexHull ℝ _ ?_
        rw [mem_innerLimitingSubdiff_iff_exists_seq]
        let uNeg : ℕ → EuclideanSpace ℝ (Fin 1) :=
          fun n ↦ (-(1 / ((n : ℝ) + 1))) • e₀
        refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, uNeg, fun _ ↦ 0,
          fun n ↦ ?_, ?_, ?_, tendsto_const_nhds⟩
        · rw [mem_innerFrechetSubdiff_iff_exists_pos]
          have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦
            ⟨1 / ((n : ℝ) + 1), hn_pos, fun y hy ↦ ?_⟩⟩
          have hy_neg : y.ofLp 0 ≤ 0 := by
            have hd : |y.ofLp 0 - (-(1 / ((n : ℝ) + 1)))| < 1 / ((n : ℝ) + 1) := by
              have hle : |y.ofLp 0 - (uNeg n).ofLp 0| ≤ ‖y - uNeg n‖ := by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - uNeg n) 0
              have hu0 : (uNeg n).ofLp 0 = -(1 / ((n : ℝ) + 1)) := by simp [uNeg, e₀]
              rw [← hu0]; exact hle.trans_lt hy
            linarith [(abs_lt.1 hd).2]
          have hu_val : (sharpnessF (uNeg n)).ofLp 1 = 0 := by
            refine min_eq_left ?_
            have hu0 : (uNeg n).ofLp 0 = -(1 / ((n : ℝ) + 1)) := by simp [uNeg, e₀]
            rw [hu0, neg_neg]; positivity
          have hy_val : (sharpnessF y).ofLp 1 = 0 := by
            rw [sharpnessF_ofLp_one]; exact min_eq_left (by linarith)
          change (((((sharpnessF (uNeg n)).ofLp 1 : ℝ) : EReal).toReal +
            ⟪(0 : EuclideanSpace ℝ (Fin 1)), y - uNeg n⟫_ℝ - ε * ‖y - uNeg n‖ : ℝ) : EReal) ≤
            ((sharpnessF y).ofLp 1 : EReal)
          rw [hu_val, hy_val, EReal.toReal_coe, inner_zero_left, zero_add, zero_sub]
          exact EReal.coe_le_coe_iff.2 (by linarith [mul_nonneg hε.le (norm_nonneg (y - uNeg n))])
        · simpa [uNeg, zero_smul] using
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg.smul_const e₀
        · have hval0 : ∀ n, (sharpnessF (uNeg n)).ofLp 1 = 0 := fun n ↦ by
            refine min_eq_left ?_
            have hu0 : (uNeg n).ofLp 0 = -(1 / ((n : ℝ) + 1)) := by simp [uNeg, e₀]
            rw [hu0, neg_neg]; positivity
          simp [hval0]
    · rw [innerLimitingSubdiff_charIndicator_eq_of_isClosed isClosed_univ,
        innerLimitingNormalCone_univ]; exact rfl
  exact ⟨hnot_sub, hmem_opt, ⟨sharpnessYStar, 0, hmem_opt⟩⟩

end SharpnessWitness

end Papers.arxiv_2201_05250
