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

public import Papers.arxiv_2210_17413.ChartAsymptotics

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Pole-Chart Timelike Asymptotics for the Particular Solution

Formalizes the localized stationary-phase asymptotic expansion around the two poles $+w$ and $-w$
on $S^{n-1}$ (`Section 5`, `main.tex:760–947`) of M. N. Demchenko, *Asymptotic properties of
solutions to a certain ultrahyperbolic equation* (`arXiv:2210.17413`).

## Main declarations

- `nearChart_plus_asymp`: asymptotic expansion of `nearChartPrincipalValue` on a chart around
  $+w$, yielding the backward-branch amplitude `asymptoticCoeffMinus m f 0 θ w`.
- `nearChart_minus_asymp`: asymptotic expansion of `nearChartPrincipalValue` on a chart around
  $-w$, yielding the forward-branch amplitude `asymptoticCoeffPlus m f 0 θ w`.

## Source correspondence

- `main.tex` (`arXiv:2210.17413`), lines 760–947.

## Formalization notes

None in the leading-term formulas; see `Papers/arxiv_2210_17413/README.md` under
`## Formalization Notes` for the sign note in the remainder exponent of `Lemma 4`.
-/

public section

namespace Papers.arxiv_2210_17413

open Asymptotics Complex Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace RealInnerProductSpace SchwartzMap

section PoleChartCutoffsAndDecay

private lemma pvIntegral_add_cexp {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    (F₁ F₂ : 𝓢(E' × ℝ, ℂ)) {Φ : E' × ℝ → ℝ} (hΦ : HasPolyDerivativeBound Φ) (s : ℝ) :
    pvIntegral (fun q : E' × ℝ ↦
      (F₁ q + F₂ q) * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ))) =
      pvIntegral (fun q : E' × ℝ ↦ F₁ q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ))) +
      pvIntegral (fun q : E' × ℝ ↦ F₂ q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ))) := by
  have hterm : ∀ (F : 𝓢(E' × ℝ, ℂ)) (q : E' × ℝ),
      (cexpPhaseMulSchwartz hΦ s F : E' × ℝ → ℂ) q =
        F q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ)) := fun F q ↦ by
    change Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ)) * F q = _
    ring
  have heq :
      (fun q : E' × ℝ ↦ (F₁ q + F₂ q) * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ))) =
      ((cexpPhaseMulSchwartz hΦ s F₁ + cexpPhaseMulSchwartz hΦ s F₂ : 𝓢(E' × ℝ, ℂ)) :
        E' × ℝ → ℂ) := by
    ext q
    rw [add_apply, hterm F₁ q, hterm F₂ q]
    ring
  have h1 : (fun q : E' × ℝ ↦ F₁ q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ))) =
      (cexpPhaseMulSchwartz hΦ s F₁ : E' × ℝ → ℂ) := funext fun q ↦ (hterm F₁ q).symm
  have h2 : (fun q : E' × ℝ ↦ F₂ q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ))) =
      (cexpPhaseMulSchwartz hΦ s F₂ : E' × ℝ → ℂ) := funext fun q ↦ (hterm F₂ q).symm
  rw [heq, h1, h2]
  exact pvIntegral_add _ _

private lemma pvIntegral_add_left_zero_snd {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    (x₀ : E') (G : E' × ℝ → ℂ) :
    pvIntegral (fun q : E' × ℝ ↦ G ((x₀, (0 : ℝ)) + q)) = pvIntegral G := by
  have htrunc : ∀ ε : ℝ,
      pvTruncated (fun q : E' × ℝ ↦ G ((x₀, (0 : ℝ)) + q)) ε = pvTruncated G ε := by
    intro ε
    let S : Set (E' × ℝ) := {q : E' × ℝ | ε < |q.2|}
    have hS : MeasurableSet S :=
      (isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).measurableSet
    let f : E' × ℝ → E' × ℝ := fun q ↦ (x₀ + q.1, q.2)
    have hf_eq : ∀ q : E' × ℝ, f q = (x₀, (0 : ℝ)) + q := fun q ↦ by ext <;> simp [f]
    have hmp : MeasurePreserving f volume volume := by
      rw [Measure.volume_eq_prod]
      exact (MeasureTheory.measurePreserving_add_left (volume : Measure E') x₀).prod
        (MeasurePreserving.id volume)
    have hemb : MeasurableEmbedding f :=
      ((Homeomorph.addLeft x₀).toMeasurableEquiv.prodCongr
        (MeasurableEquiv.refl ℝ)).measurableEmbedding
    have hpre : f ⁻¹' S = S := by ext q; simp [S, f]
    rw [pvTruncated_def, pvTruncated_def,
      ← hmp.setIntegral_preimage_emb hemb (fun q : E' × ℝ ↦ ((q.2 : ℂ))⁻¹ * G q) S, hpre]
    refine setIntegral_congr_fun hS fun q _ ↦ ?_
    rw [hf_eq q]
    simp
  rw [pvIntegral_def, pvIntegral_def, funext htrunc]

private lemma isBigO_rpow_of_nat_neg_ge {g : ℝ → ℂ} {N : ℕ} {r : ℝ} (hr : r ≤ (N : ℝ))
    (hg : g =O[atTop] (fun s : ℝ ↦ |s| ^ (-(N : ℝ)))) :
    g =O[atTop] (fun s : ℝ ↦ s ^ (-r)) := by
  refine hg.trans (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs1
  have hs_pos : 0 < s := by linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul,
    abs_of_pos hs_pos]
  exact Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)

private lemma hasTemperateGrowth_ofReal_bump_snd {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {g : ℝ → ℝ} (hg_cd : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) :
    (fun q : E' × ℝ ↦ (g q.2 : ℂ)).HasTemperateGrowth := by
  have htg : g.HasTemperateGrowth := (hg_supp.toSchwartzMap hg_cd).hasTemperateGrowth
  exact Complex.hasTemperateGrowth_ofReal.comp
    (htg.comp (ContinuousLinearMap.snd ℝ E' ℝ).hasTemperateGrowth)

private lemma hasTemperateGrowth_ofReal_bump_fst_fst {d n : ℕ} (u : sphere (0 : TimeVec n) 1)
    {g : SpaceVec d → ℝ} (hg_cd : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) :
    (fun q : WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ ↦
      (g q.1.ofLp.1 : ℂ)).HasTemperateGrowth := by
  let E' := WithLp 2 (SpaceVec d × SphereTangent n u)
  let L : E' →L[ℝ] SpaceVec d × SphereTangent n u :=
    (WithLp.linearEquiv 2 ℝ (SpaceVec d × SphereTangent n u)).toContinuousLinearMap
  let pξ : E' × ℝ →L[ℝ] SpaceVec d :=
    (ContinuousLinearMap.fst ℝ (SpaceVec d) (SphereTangent n u)).comp
      (L.comp (ContinuousLinearMap.fst ℝ E' ℝ))
  have htg : g.HasTemperateGrowth := (hg_supp.toSchwartzMap hg_cd).hasTemperateGrowth
  exact Complex.hasTemperateGrowth_ofReal.comp (htg.comp pξ.hasTemperateGrowth)

private noncomputable def poleYCut {d : ℕ} {θ : SpaceVec d} (hθ : ‖θ‖ < 1) :
    ContDiffBump (0 : ℝ) :=
  ⟨(1 - ‖θ‖) / 32, (1 - ‖θ‖) / 16, by linarith, by linarith⟩

private noncomputable def poleYBoxBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private noncomputable def poleYOutFun {d : ℕ} {θ : SpaceVec d} (hθ : ‖θ‖ < 1) (y : ℝ) : ℝ :=
  if |y| ≤ (1 - ‖θ‖) / 64 then 0 else poleYBoxBump y * (1 - poleYCut hθ y) / y

private lemma contDiff_poleYOutFun {d : ℕ} {θ : SpaceVec d} (hθ : ‖θ‖ < 1) :
    ContDiff ℝ ∞ (poleYOutFun hθ) := by
  let δ_y : ℝ := (1 - ‖θ‖) / 16
  have hδ_pos : 0 < δ_y := by dsimp [δ_y]; linarith
  rw [contDiff_iff_contDiffAt]
  intro y₀
  by_cases hy₀ : |y₀| < δ_y / 2
  · have hev : poleYOutFun hθ =ᶠ[𝓝 y₀] 0 := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hy₀] with y
        (hy : |y| < δ_y / 2)
      have hζ1 : poleYCut hθ y = 1 := (poleYCut hθ).one_of_mem_closedBall (by
        rw [mem_closedBall, Real.dist_eq, sub_zero]
        dsimp [poleYCut, δ_y] at hy ⊢; linarith)
      dsimp only [poleYOutFun, Pi.zero_apply]
      split_ifs <;> simp [hζ1]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · push Not at hy₀
    have hgt : δ_y / 4 < |y₀| := by linarith
    have hev : poleYOutFun hθ =ᶠ[𝓝 y₀]
        fun y ↦ poleYBoxBump y * (1 - poleYCut hθ y) / y := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with y
        (hy : δ_y / 4 < |y|)
      have hnot : ¬ |y| ≤ (1 - ‖θ‖) / 64 := by dsimp [δ_y] at hy; linarith
      dsimp only [poleYOutFun]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    have hy₀_ne : y₀ ≠ 0 := abs_pos.mp (lt_trans (by positivity) hgt)
    have hnum : ContDiff ℝ ∞ (fun y : ℝ ↦ poleYBoxBump y * (1 - poleYCut hθ y)) :=
      poleYBoxBump.contDiff.mul (contDiff_const.sub (poleYCut hθ).contDiff)
    exact (hnum.contDiffAt.div contDiffAt_id hy₀_ne).congr_of_eventuallyEq hev

private lemma hasCompactSupport_poleYOutFun {d : ℕ} {θ : SpaceVec d} (hθ : ‖θ‖ < 1) :
    HasCompactSupport (poleYOutFun hθ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1 / 2) (b := 1 / 2))
    fun y hy ↦ ?_
  by_contra hnot
  have habs : 1 / 2 ≤ |y| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hlo | hhi <;> rw [le_abs] <;> [right; left] <;> linarith
  have hb0 : poleYBoxBump y = 0 := poleYBoxBump.zero_of_le_dist (by
    rw [Real.dist_eq, sub_zero]; simpa [poleYBoxBump] using habs)
  exact hy (by dsimp only [poleYOutFun]; split_ifs <;> simp [hb0])

private noncomputable def poleXiCut {d : ℕ} (m : ℝ) (θ : SpaceVec d)
    (ξ_crit : SpaceVec d) : ContDiffBump (0 : SpaceVec d) :=
  let δ := (1 - ‖θ‖) / 4
  let R := max (‖ξ_crit‖ + 1) (m * (1 - δ) / Real.sqrt (1 - (1 - δ) ^ 2) + 1)
  ⟨R, R + 1, by positivity, by linarith⟩

private lemma fderiv_nearChartPhaseLp_snd_one {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (θ : SpaceVec d) (w u : sphere (0 : TimeVec n) 1)
    {q : WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ}
    (hγ : ‖q.1.ofLp.2‖ ≤ 7 / 8) (hy : |q.2| < 1 / 4) :
    fderiv ℝ (nearChartPhaseLp m θ w u) q
        ((0 : WithLp 2 (SpaceVec d × SphereTangent n u)), 1) =
      ⟪(w : TimeVec n), sphereGraph u q.1.ofLp.2⟫_ℝ * energyFactor m q.1.ofLp.1 := by
  let E' := WithLp 2 (SpaceVec d × SphereTangent n u)
  let Φ : E' × ℝ → ℝ := nearChartPhaseLp m θ w u
  have hΦ := hasPolyDerivativeBound_nearChartPhaseLp hm θ w u
  have hdiff : DifferentiableAt ℝ Φ q :=
    ((hΦ.1.contDiffAt.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt (by decide))
  have hpath : HasDerivAt (fun t : ℝ ↦ (q.1, t)) ((0 : E'), (1 : ℝ)) q.2 :=
    (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
  have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt q.2 hpath
  let c : ℝ := ⟪(w : TimeVec n), sphereGraph u q.1.ofLp.2⟫_ℝ * energyFactor m q.1.ofLp.1
  have hev : (fun t : ℝ ↦ Φ (q.1, t)) =ᶠ[𝓝 q.2]
      fun t : ℝ ↦ ⟪θ, q.1.ofLp.1⟫_ℝ - (1 - t) * c := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hy] with
      t (ht : |t| < 1 / 4)
    dsimp only [Φ, c]
    rw [nearChartPhaseLp_def, sphereGraphGlobal_eq_of_le u hγ,
      radialBridge_eq_one_sub_of_abs_le ht.le]
    ring
  have haff : HasDerivAt (fun t : ℝ ↦ ⟪θ, q.1.ofLp.1⟫_ℝ - (1 - t) * c) c q.2 := by
    simpa using (((hasDerivAt_const q.2 (1 : ℝ)).sub (hasDerivAt_id q.2)).mul_const c).const_sub
      ⟪θ, q.1.ofLp.1⟫_ℝ
  exact hcomp.unique (haff.congr_of_eventuallyEq hev)

private noncomputable def poleYInSchwartz {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) {θ : SpaceVec d} (hθ : ‖θ‖ < 1)
    (u : sphere (0 : TimeVec n) 1) {χ : SphereTangent n u → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_supp : tsupport χ ⊆ ball (0 : SphereTangent n u) (7 / 8)) :
    𝓢(WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ
    (fun q : WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ ↦ (poleYCut hθ q.2 : ℂ))
    (nearChartAmpSchwartz hm f u hχ_cd hχ_supp)

private lemma poleYInSchwartz_apply {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) {θ : SpaceVec d} (hθ : ‖θ‖ < 1)
    (u : sphere (0 : TimeVec n) 1) {χ : SphereTangent n u → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_supp : tsupport χ ⊆ ball (0 : SphereTangent n u) (7 / 8))
    (q : WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ) :
    poleYInSchwartz hm f hθ u hχ_cd hχ_supp q =
      (poleYCut hθ q.2 : ℂ) * nearChartAmpSchwartz hm f u hχ_cd hχ_supp q := by
  dsimp only [poleYInSchwartz]
  rw [SchwartzMap.smulLeftCLM_apply_apply
    (hasTemperateGrowth_ofReal_bump_snd (poleYCut hθ).contDiff (poleYCut hθ).hasCompactSupport),
    smul_eq_mul]

private lemma tsupport_poleYInSchwartz_subset {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) {θ : SpaceVec d} (hθ : ‖θ‖ < 1)
    (u : sphere (0 : TimeVec n) 1) {χ : SphereTangent n u → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_supp : tsupport χ ⊆ ball (0 : SphereTangent n u) (7 / 8)) :
    tsupport (poleYInSchwartz hm f hθ u hχ_cd hχ_supp :
      WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ → ℂ) ⊆
      {q | q.1.ofLp.2 ∈ tsupport χ ∧ |q.2| ≤ (1 - ‖θ‖) / 16} := by
  have hcl : IsClosed {q : WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ |
      q.1.ofLp.2 ∈ tsupport χ ∧ |q.2| ≤ (1 - ‖θ‖) / 16} :=
    (isClosed_closure.preimage (by fun_prop)).inter
      (isClosed_le (continuous_abs.comp continuous_snd) continuous_const)
  refine closure_minimal (fun q hq ↦ ?_) hcl
  rw [Function.mem_support, poleYInSchwartz_apply] at hq
  refine ⟨(tsupport_nearChartAmpSchwartz_subset hm f u hχ_cd hχ_supp
    (subset_tsupport _ fun h0 ↦ hq (by simp [h0]))).1, ?_⟩
  by_contra hnot
  push Not at hnot
  have hζ0 : poleYCut hθ q.2 = 0 := (poleYCut hθ).zero_of_le_dist (by
    rw [Real.dist_eq, sub_zero]; dsimp [poleYCut]; linarith)
  exact hq (by simp [hζ0])

private noncomputable def poleNearSchwartz {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) {θ : SpaceVec d} (hθ : ‖θ‖ < 1)
    (u : sphere (0 : TimeVec n) 1) {χ : SphereTangent n u → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_supp : tsupport χ ⊆ ball (0 : SphereTangent n u) (7 / 8))
    (ξ_crit : SpaceVec d) :
    𝓢(WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ
    (fun q : WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ ↦
      (poleXiCut m θ ξ_crit q.1.ofLp.1 : ℂ))
    (poleYInSchwartz hm f hθ u hχ_cd hχ_supp)

private lemma poleNearSchwartz_apply_yIn {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) {θ : SpaceVec d} (hθ : ‖θ‖ < 1)
    (u : sphere (0 : TimeVec n) 1) {χ : SphereTangent n u → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_supp : tsupport χ ⊆ ball (0 : SphereTangent n u) (7 / 8))
    (ξ_crit : SpaceVec d) (q : WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ) :
    poleNearSchwartz hm f hθ u hχ_cd hχ_supp ξ_crit q =
      (poleXiCut m θ ξ_crit q.1.ofLp.1 : ℂ) *
        poleYInSchwartz hm f hθ u hχ_cd hχ_supp q := by
  dsimp only [poleNearSchwartz]
  rw [SchwartzMap.smulLeftCLM_apply_apply
    (hasTemperateGrowth_ofReal_bump_fst_fst u
      (poleXiCut m θ ξ_crit).contDiff (poleXiCut m θ ξ_crit).hasCompactSupport),
    smul_eq_mul]

private lemma poleNearSchwartz_apply {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) {θ : SpaceVec d} (hθ : ‖θ‖ < 1)
    (u : sphere (0 : TimeVec n) 1) {χ : SphereTangent n u → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_supp : tsupport χ ⊆ ball (0 : SphereTangent n u) (7 / 8))
    (ξ_crit : SpaceVec d) (q : WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ) :
    poleNearSchwartz hm f hθ u hχ_cd hχ_supp ξ_crit q =
      (poleXiCut m θ ξ_crit q.1.ofLp.1 : ℂ) * (poleYCut hθ q.2 : ℂ) *
        nearChartAmpSchwartz hm f u hχ_cd hχ_supp q := by
  rw [poleNearSchwartz_apply_yIn, poleYInSchwartz_apply, mul_assoc]

private lemma tsupport_poleNearSchwartz_subset {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) {θ : SpaceVec d} (hθ : ‖θ‖ < 1)
    (u : sphere (0 : TimeVec n) 1) {χ : SphereTangent n u → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_supp : tsupport χ ⊆ ball (0 : SphereTangent n u) (7 / 8))
    (ξ_crit : SpaceVec d) :
    tsupport (poleNearSchwartz hm f hθ u hχ_cd hχ_supp ξ_crit :
      WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ → ℂ) ⊆
      {q | q.1.ofLp.2 ∈ tsupport χ ∧ |q.2| ≤ (1 - ‖θ‖) / 16} := by
  refine closure_minimal (fun q hq ↦ ?_) ((isClosed_closure.preimage (by fun_prop)).inter
    (isClosed_le (continuous_abs.comp continuous_snd) continuous_const))
  rw [Function.mem_support, poleNearSchwartz_apply_yIn] at hq
  exact tsupport_poleYInSchwartz_subset hm f hθ u hχ_cd hχ_supp
    (subset_tsupport _ fun h0 ↦ hq (by rw [h0, mul_zero]))

private lemma hasCompactSupport_poleNearSchwartz {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) {θ : SpaceVec d} (hθ : ‖θ‖ < 1)
    (u : sphere (0 : TimeVec n) 1) {χ : SphereTangent n u → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_supp : tsupport χ ⊆ ball (0 : SphereTangent n u) (7 / 8))
    (ξ_crit : SpaceVec d) :
    HasCompactSupport (poleNearSchwartz hm f hθ u hχ_cd hχ_supp ξ_crit :
      WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ → ℂ) := by
  let E' := WithLp 2 (SpaceVec d × SphereTangent n u)
  let δ := (1 - ‖θ‖) / 4
  let R := max (‖ξ_crit‖ + 1) (m * (1 - δ) / Real.sqrt (1 - (1 - δ) ^ 2) + 1)
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : E' × ℝ) (R + 2)) fun q hq ↦ ?_
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
  have hsub := tsupport_poleNearSchwartz_subset hm f hθ u hχ_cd hχ_supp ξ_crit
    (subset_tsupport _ hq)
  have hγ_lt : ‖q.1.snd‖ < 7 / 8 := mem_ball_zero_iff.mp (hχ_supp hsub.1)
  have hy_le : |q.2| ≤ (1 - ‖θ‖) / 16 := hsub.2
  have hξ_lt : ‖q.1.fst‖ ≤ R + 1 := by
    by_contra hnot
    push Not at hnot
    have hη0 : poleXiCut m θ ξ_crit q.1.ofLp.1 = 0 :=
      (poleXiCut m θ ξ_crit).zero_of_le_dist (by rw [dist_zero_right]; exact hnot.le)
    rw [Function.mem_support, poleNearSchwartz_apply_yIn] at hq
    rw [hη0] at hq
    simp at hq
  have hR0 : 0 ≤ R := le_trans (by positivity) (le_max_left _ _)
  have hq1_sq : ‖q.1‖ ^ 2 ≤ (R + 2) ^ 2 := by
    have hsq := WithLp.prod_norm_sq_eq_of_L2 q.1
    nlinarith [norm_nonneg q.1.fst, norm_nonneg q.1.snd]
  have hq1_le : ‖q.1‖ ≤ R + 2 := (sq_le_sq₀ (norm_nonneg q.1) (by positivity)).mp hq1_sq
  have hq2_le : ‖q.2‖ ≤ R + 2 := by
    rw [Real.norm_eq_abs]; linarith [norm_nonneg θ]
  exact ⟨hq1_le, hq2_le⟩

private lemma poleNearSchwartz_apply_crit {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) {θ : SpaceVec d} (hθ : ‖θ‖ < 1)
    (u : sphere (0 : TimeVec n) 1) {χ : SphereTangent n u → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_supp : tsupport χ ⊆ ball (0 : SphereTangent n u) (7 / 8))
    (hχ_zero : χ 0 = 1) (ξ_crit : SpaceVec d) :
    poleNearSchwartz hm f hθ u hχ_cd hχ_supp ξ_crit
        (WithLp.toLp 2 (ξ_crit, (0 : SphereTangent n u)), (0 : ℝ)) =
      (1 / 2 : ℂ) * (((‖ξ_crit‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ^ (((n : ℂ) / 2) - 1)) *
        paperFourierTransform f (ξ_crit, energyFactor m ξ_crit • (u : TimeVec n)) := by
  rw [poleNearSchwartz_apply]
  have hη1 : poleXiCut m θ ξ_crit ξ_crit = 1 :=
    (poleXiCut m θ ξ_crit).one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right]
      exact (le_trans (by linarith) (le_max_left _ _)))
  have hζ1 : poleYCut hθ 0 = 1 :=
    (poleYCut hθ).one_of_mem_closedBall (by
      rw [mem_closedBall, dist_self]; exact (poleYCut hθ).rIn_pos.le)
  have hJ1 : chartJacobianCut u χ 0 = 1 := by
    rw [chartJacobianCut_eq_of_le u χ (by norm_num : ‖(0 : SphereTangent n u)‖ ≤ 7 / 8)]
    simp [hχ_zero]
  have hrb1 : radialBridge 0 = 1 := by
    rw [radialBridge_eq_one_sub_of_abs_le (by norm_num)]; norm_num
  have hnf : nearFactor 0 = 1 / 2 := by
    rw [nearFactor_eq_of_lt_one (by norm_num)]
    have hnb : nearBump (1 - 0) = 1 := nearBump.one_of_mem_closedBall (by rw [nearBump_def]; simp)
    rw [hnb]; norm_num
  have hsg : sphereGraphGlobal u 0 = (u : TimeVec n) := by
    rw [sphereGraphGlobal_eq_of_le u (by norm_num), sphereGraph_def]; simp
  rw [nearChartAmpSchwartz_apply hm]
  dsimp only
  rw [hη1, hζ1, hJ1, hrb1, hnf, hsg]
  simp only [Complex.ofReal_one, one_mul, one_pow]
  push_cast
  ring

private lemma nearChart_yOut_decay {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) {θ : SpaceVec d} (hθ : ‖θ‖ < 1)
    (w u : sphere (0 : TimeVec n) 1) {χ : SphereTangent n u → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_supp : tsupport χ ⊆ ball (0 : SphereTangent n u) (7 / 8))
    (hcap : ∀ γ ∈ tsupport χ,
      1 - (1 - ‖θ‖) / 16 ≤ |⟪(w : TimeVec n), (sphereGraphPt u γ : TimeVec n)⟫_ℝ|)
    (N : ℕ) :
    (fun s : ℝ ↦
      pvIntegral (fun q : WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ ↦
        (nearChartAmpSchwartz hm f u hχ_cd hχ_supp -
          poleYInSchwartz hm f hθ u hχ_cd hχ_supp) q *
          Complex.exp (Complex.I * ((s * nearChartPhaseLp m θ w u q : ℝ) : ℂ)))) =O[atTop]
      (fun s : ℝ ↦ |s| ^ (-(N : ℝ))) := by
  let E' := WithLp 2 (SpaceVec d × SphereTangent n u)
  let A := nearChartAmpSchwartz hm f u hχ_cd hχ_supp
  let A_in := poleYInSchwartz hm f hθ u hχ_cd hχ_supp
  let A_out := A - A_in
  let Φ := nearChartPhaseLp m θ w u
  have hΦ := hasPolyDerivativeBound_nearChartPhaseLp hm θ w u
  let G_out : 𝓢(E' × ℝ, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (fun q : E' × ℝ ↦ (poleYOutFun hθ q.2 : ℂ)) A
  have hG_apply : ∀ q : E' × ℝ, G_out q = (poleYOutFun hθ q.2 : ℂ) * A q := fun q ↦ by
    dsimp only [G_out]
    rw [SchwartzMap.smulLeftCLM_apply_apply
      (hasTemperateGrowth_ofReal_bump_snd (contDiff_poleYOutFun hθ)
        (hasCompactSupport_poleYOutFun hθ)),
      smul_eq_mul]
  have hmul_eq : ∀ s : ℝ, ∀ q : E' × ℝ,
      A_out q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ)) =
        (q.2 : ℂ) * cexpPhaseMulSchwartz hΦ s G_out q := by
    intro s q
    change (A q - A_in q) * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ)) =
      (q.2 : ℂ) * (Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ)) * G_out q)
    rw [show A_in q = (poleYCut hθ q.2 : ℂ) * A q from
        poleYInSchwartz_apply hm f hθ u hχ_cd hχ_supp q,
      hG_apply]
    by_cases hAq : A q = 0
    · simp [hAq]
    · have hq_sub := tsupport_nearChartAmpSchwartz_subset hm f u hχ_cd hχ_supp
        (subset_tsupport _ hAq)
      have hy_le : |q.2| ≤ 1 / 8 := hq_sub.2
      have hbox1 : poleYBoxBump q.2 = 1 := poleYBoxBump.one_of_mem_closedBall (by
        rw [mem_closedBall, Real.dist_eq, sub_zero]
        dsimp [poleYBoxBump]; linarith)
      by_cases hy_small : |q.2| ≤ (1 - ‖θ‖) / 64
      · have hζ1 : poleYCut hθ q.2 = 1 := (poleYCut hθ).one_of_mem_closedBall (by
          rw [mem_closedBall, Real.dist_eq, sub_zero]
          dsimp [poleYCut]; linarith [norm_nonneg θ])
        have hout0 : poleYOutFun hθ q.2 = 0 := by dsimp [poleYOutFun]; simp [hy_small]
        simp [hout0, hζ1]
      · have hy_ne : q.2 ≠ 0 := fun h0 ↦ hy_small (by rw [h0, abs_zero]; linarith)
        have hy_nec : (q.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_ne
        have hout : poleYOutFun hθ q.2 = (1 - poleYCut hθ q.2) / q.2 := by
          dsimp [poleYOutFun]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy_small, hbox1, one_mul]
        rw [hout, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
        field_simp [hy_nec]
  have hsupp_G : tsupport (G_out : E' × ℝ → ℂ) ⊆ tsupport (A : E' × ℝ → ℂ) := by
    refine closure_minimal (fun q hq ↦ ?_) isClosed_closure
    rw [Function.mem_support, hG_apply] at hq
    exact subset_tsupport _ fun h0 ↦ hq (by simp [h0])
  have hlb : ∀ q ∈ tsupport (G_out : E' × ℝ → ℂ), (7 / 8 : ℝ) * m ≤ ‖fderiv ℝ Φ q‖ := by
    intro q hq
    have hq_sub := tsupport_nearChartAmpSchwartz_subset hm f u hχ_cd hχ_supp (hsupp_G hq)
    have hγ_lt : ‖q.1.ofLp.2‖ < 7 / 8 := mem_ball_zero_iff.mp (hχ_supp hq_sub.1)
    have hy_lt : |q.2| < 1 / 4 := by linarith [hq_sub.2]
    have hcap_q := hcap q.1.ofLp.2 hq_sub.1
    rw [sphereGraphPt_coe_of_le u (by linarith)] at hcap_q
    have h78 : (7 / 8 : ℝ) ≤ |⟪(w : TimeVec n), sphereGraph u q.1.ofLp.2⟫_ℝ| := by
      linarith [norm_nonneg θ]
    have hm_le : m ≤ energyFactor m q.1.ofLp.1 :=
      Real.le_sqrt hm.le (by positivity) |>.mpr (by nlinarith [sq_nonneg ‖q.1.ofLp.1‖])
    have hfd_val := fderiv_nearChartPhaseLp_snd_one hm θ w u hγ_lt.le hy_lt
    have hv_norm : ‖((0 : E'), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    calc (7 / 8 : ℝ) * m
        ≤ |⟪(w : TimeVec n), sphereGraph u q.1.ofLp.2⟫_ℝ| * energyFactor m q.1.ofLp.1 := by
          gcongr
      _ = ‖fderiv ℝ Φ q ((0 : E'), 1)‖ := by
          rw [hfd_val, Real.norm_eq_abs, abs_mul,
            abs_of_pos (energyFactor_pos hm q.1.ofLp.1)]
      _ ≤ ‖fderiv ℝ Φ q‖ * ‖((0 : E'), (1 : ℝ))‖ := (fderiv ℝ Φ q).le_opNorm _
      _ = ‖fderiv ℝ Φ q‖ := by rw [hv_norm, mul_one]
  have hdec := nonstationaryPhase_schwartz_decay_prod G_out hΦ (by positivity) hlb N
  refine hdec.congr' (Eventually.of_forall fun s ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  have heq_fn : (fun q : E' × ℝ ↦ A_out q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ))) =
      fun q : E' × ℝ ↦ (q.2 : ℂ) * cexpPhaseMulSchwartz hΦ s G_out q := funext (hmul_eq s)
  rw [heq_fn, pvIntegral_snd_mul_schwartz (cexpPhaseMulSchwartz hΦ s G_out)]
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
  change G_out q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ)) =
    Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ)) * G_out q
  ring

private lemma nearChart_xiFar_decay {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) {θ : SpaceVec d} (hθ : ‖θ‖ < 1)
    (w u : sphere (0 : TimeVec n) 1) {χ : SphereTangent n u → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_supp : tsupport χ ⊆ ball (0 : SphereTangent n u) (7 / 8))
    (hcap : ∀ γ ∈ tsupport χ,
      1 - (1 - ‖θ‖) / 16 ≤ |⟪(w : TimeVec n), (sphereGraphPt u γ : TimeVec n)⟫_ℝ|)
    (ξ_crit : SpaceVec d) (N : ℕ) :
    (fun s : ℝ ↦
      pvIntegral (fun q : WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ ↦
        (poleYInSchwartz hm f hθ u hχ_cd hχ_supp -
          poleNearSchwartz hm f hθ u hχ_cd hχ_supp ξ_crit) q *
          Complex.exp (Complex.I * ((s * nearChartPhaseLp m θ w u q : ℝ) : ℂ)))) =O[atTop]
      (fun s : ℝ ↦ |s| ^ (-(N : ℝ))) := by
  let E' := WithLp 2 (SpaceVec d × SphereTangent n u)
  let A_in := poleYInSchwartz hm f hθ u hχ_cd hχ_supp
  let φ_near := poleNearSchwartz hm f hθ u hχ_cd hχ_supp ξ_crit
  let φ_far := A_in - φ_near
  let Φ := nearChartPhaseLp m θ w u
  have hΦ := hasPolyDerivativeBound_nearChartPhaseLp hm θ w u
  let α : ℝ := 1 - ‖θ‖
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hα1 : α ≤ 1 := by dsimp [α]; linarith [norm_nonneg θ]
  let δ : ℝ := α / 4
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have h1δ_pos : 0 < 1 - δ := by dsimp [δ, α]; linarith
  have h1δ_sq : 0 < 1 - (1 - δ) ^ 2 := by dsimp [δ, α]; nlinarith
  let R := max (‖ξ_crit‖ + 1) (m * (1 - δ) / Real.sqrt (1 - (1 - δ) ^ 2) + 1)
  have hfar_apply : ∀ r : E' × ℝ,
      φ_far r = (1 - (poleXiCut m θ ξ_crit r.1.ofLp.1 : ℂ)) * A_in r := fun r ↦ by
    change A_in r - poleNearSchwartz hm f hθ u hχ_cd hχ_supp ξ_crit r = _
    rw [poleNearSchwartz_apply_yIn]
    ring
  have hgrad_lb : ∀ q ∈ tsupport (φ_far : E' × ℝ → ℂ),
      (α / 2) * (1 + ‖q‖) ^ (-((0 : ℕ) : ℝ)) ≤ ‖∇ (fun x' : E' ↦ Φ (x', q.2)) q.1‖ := by
    intro q hq
    simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one]
    have hq_in : q ∈ tsupport (A_in : E' × ℝ → ℂ) := by
      by_contra hnot
      have hev : (φ_far : E' × ℝ → ℂ) =ᶠ[𝓝 q] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with r hr
        have h1 : A_in r = 0 := hr
        change φ_far r = 0
        rw [hfar_apply, h1, mul_zero]
      exact notMem_tsupport_iff_eventuallyEq.mpr hev hq
    have hξ_large : R ≤ ‖q.1.ofLp.1‖ := by
      by_contra hnot
      push Not at hnot
      let L' : E' ≃L[ℝ] SpaceVec d × SphereTangent n u :=
        WithLp.prodContinuousLinearEquiv 2 ℝ (SpaceVec d) (SphereTangent n u)
      have hopen : IsOpen {r : E' × ℝ | ‖r.1.ofLp.1‖ < R} :=
        isOpen_lt
          (continuous_norm.comp (continuous_fst.comp (L'.continuous.comp continuous_fst)))
          continuous_const
      have hev : (φ_far : E' × ℝ → ℂ) =ᶠ[𝓝 q] 0 := by
        filter_upwards [hopen.mem_nhds hnot] with r (hr : ‖r.1.ofLp.1‖ < R)
        have hη1 : poleXiCut m θ ξ_crit r.1.ofLp.1 = 1 :=
          (poleXiCut m θ ξ_crit).one_of_mem_closedBall (by
            rw [mem_closedBall, dist_zero_right]; exact hr.le)
        change φ_far r = 0
        rw [hfar_apply, hη1, Complex.ofReal_one, sub_self, zero_mul]
      exact notMem_tsupport_iff_eventuallyEq.mpr hev hq
    have hq_sub := tsupport_poleYInSchwartz_subset hm f hθ u hχ_cd hχ_supp hq_in
    have hγ_lt : ‖q.1.ofLp.2‖ < 7 / 8 := mem_ball_zero_iff.mp (hχ_supp hq_sub.1)
    have hy_le : |q.2| ≤ α / 16 := hq_sub.2
    have hy_lt : |q.2| < 1 / 4 := by linarith
    have hξ_ratio : 1 - δ ≤ ‖q.1.ofLp.1‖ / energyFactor m q.1.ofLp.1 := by
      have hxi0 : m * (1 - δ) / Real.sqrt (1 - (1 - δ) ^ 2) ≤ ‖q.1.ofLp.1‖ := by
        linarith [le_max_right (‖ξ_crit‖ + 1) (m * (1 - δ) / Real.sqrt (1 - (1 - δ) ^ 2) + 1)]
      have he_pos : 0 < energyFactor m q.1.ofLp.1 := energyFactor_pos hm q.1.ofLp.1
      rw [le_div_iff₀ he_pos]
      have h1 : m * (1 - δ) ≤ ‖q.1.ofLp.1‖ * Real.sqrt (1 - (1 - δ) ^ 2) := by
        rwa [div_le_iff₀ (Real.sqrt_pos.mpr h1δ_sq)] at hxi0
      have h2 : (m * (1 - δ)) ^ 2 ≤ (‖q.1.ofLp.1‖ * Real.sqrt (1 - (1 - δ) ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow, mul_pow, Real.sq_sqrt h1δ_sq.le] at h2
      have hsq_le : ((1 - δ) * energyFactor m q.1.ofLp.1) ^ 2 ≤ ‖q.1.ofLp.1‖ ^ 2 := by
        rw [mul_pow, energyFactor_def, Real.sq_sqrt (by positivity)]; nlinarith
      nlinarith [norm_nonneg q.1.ofLp.1]
    have hcap_q : 1 - α / 16 ≤ |⟪(w : TimeVec n), sphereGraph u q.1.ofLp.2⟫_ℝ| := by
      have h0 := hcap q.1.ofLp.2 hq_sub.1
      rwa [sphereGraphPt_coe_of_le u (by linarith)] at h0
    have hrb_ge : 1 - α / 16 ≤ radialBridge q.2 := by
      rw [radialBridge_eq_one_sub_of_abs_le hy_lt.le]
      linarith [(abs_le.mp hy_le).2]
    let c : ℝ := ⟪(w : TimeVec n), sphereGraph u q.1.ofLp.2⟫_ℝ * radialBridge q.2 *
      (energyFactor m q.1.ofLp.1)⁻¹
    let g : SpaceVec d := θ - c • q.1.ofLp.1
    have hc_norm : ‖θ‖ + α / 2 ≤ ‖c • q.1.ofLp.1‖ := by
      have he_pos : 0 < energyFactor m q.1.ofLp.1 := energyFactor_pos hm q.1.ofLp.1
      rw [norm_smul, Real.norm_eq_abs]
      have hcs : |c| * ‖q.1.ofLp.1‖ = |⟪(w : TimeVec n), sphereGraph u q.1.ofLp.2⟫_ℝ| *
          radialBridge q.2 * (‖q.1.ofLp.1‖ / energyFactor m q.1.ofLp.1) := by
        dsimp only [c]
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ radialBridge q.2),
          abs_of_pos (inv_pos.mpr he_pos), div_eq_mul_inv]
        ring
      have hA1 : 1 - α / 8 ≤ (1 - α / 16) * (1 - α / 16) := by nlinarith
      have hA2 : ‖θ‖ + α / 2 ≤ (1 - α / 8) * (1 - δ) := by dsimp [δ, α]; nlinarith
      have hA3 : (1 - α / 8) * (1 - δ) ≤ (1 - α / 16) * (1 - α / 16) * (1 - δ) :=
        mul_le_mul_of_nonneg_right hA1 h1δ_pos.le
      have hmul : (1 - α / 16) * (1 - α / 16) * (1 - δ) ≤
          |⟪(w : TimeVec n), sphereGraph u q.1.ofLp.2⟫_ℝ| *
            radialBridge q.2 * (‖q.1.ofLp.1‖ / energyFactor m q.1.ofLp.1) := by
        have h12 : (1 - α / 16) * (1 - α / 16) ≤
            |⟪(w : TimeVec n), sphereGraph u q.1.ofLp.2⟫_ℝ| * radialBridge q.2 :=
          mul_le_mul hcap_q hrb_ge (by linarith) (abs_nonneg _)
        exact mul_le_mul h12 hξ_ratio h1δ_pos.le (mul_nonneg (abs_nonneg _) (by linarith))
      linarith
    have hg_lb : α / 2 ≤ ‖g‖ := by
      have htri : ‖c • q.1.ofLp.1‖ - ‖θ‖ ≤ ‖θ - c • q.1.ofLp.1‖ := by
        simpa [norm_sub_rev] using norm_sub_norm_le (c • q.1.ofLp.1) θ
      dsimp only [g]; linarith
    have hg_ne : g ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hg_lb; linarith
    let v_xi : SpaceVec d := ‖g‖⁻¹ • g
    let v_test : E' := WithLp.toLp 2 (v_xi, (0 : SphereTangent n u))
    have hv_norm : ‖v_test‖ = 1 := by
      have hxi_norm : ‖v_xi‖ = 1 := by
        dsimp only [v_xi]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg_ne)]
      have hsq : ‖v_test‖ ^ 2 = 1 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp [v_test, hxi_norm]
      nlinarith [norm_nonneg v_test]
    have hline_fderiv :
        HasDerivAt (fun t : ℝ ↦ Φ (q.1 + t • v_test, q.2)) ‖g‖ 0 := by
      have hslice_eq : (fun t : ℝ ↦ Φ (q.1 + t • v_test, q.2)) =
          fun t : ℝ ↦ ⟪θ, q.1.ofLp.1 + t • v_xi⟫_ℝ -
            (⟪(w : TimeVec n), sphereGraph u q.1.ofLp.2⟫_ℝ * radialBridge q.2) *
              Real.sqrt (‖q.1.ofLp.1 + t • v_xi‖ ^ 2 + m ^ 2) := by
        ext t
        dsimp only [Φ]
        have h1 : (q.1 + t • v_test).ofLp.1 = q.1.ofLp.1 + t • v_xi := rfl
        have h2 : (q.1 + t • v_test).ofLp.2 = q.1.ofLp.2 := by
          change q.1.ofLp.2 + t • (0 : SphereTangent n u) = q.1.ofLp.2
          simp
        rw [nearChartPhaseLp_def, h1, h2, sphereGraphGlobal_eq_of_le u hγ_lt.le, energyFactor_def]
      have hxi_path : HasDerivAt (fun t : ℝ ↦ q.1.ofLp.1 + t • v_xi) v_xi 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v_xi).const_add q.1.ofLp.1
      have h1 := (innerSL ℝ θ).hasFDerivAt.comp_hasDerivAt 0 hxi_path
      have he_pt : HasFDerivAt (fun η : SpaceVec d ↦ Real.sqrt (‖η‖ ^ 2 + m ^ 2))
          ((Real.sqrt (‖q.1.ofLp.1‖ ^ 2 + m ^ 2))⁻¹ • innerSL ℝ q.1.ofLp.1)
          (q.1.ofLp.1 + (0 : ℝ) • v_xi) := by
        simpa using hasFDerivAt_energy hm q.1.ofLp.1
      have h2 := (he_pt.comp_hasDerivAt 0 hxi_path).const_mul
        (⟪(w : TimeVec n), sphereGraph u q.1.ofLp.2⟫_ℝ * radialBridge q.2)
      have hsub := h1.sub h2
      rw [hslice_eq]
      refine hsub.congr_deriv ?_
      simp only [innerSL_apply_apply, smul_apply, smul_eq_mul, ← energyFactor_def]
      have hval : ⟪θ, v_xi⟫_ℝ -
          ⟪(w : TimeVec n), sphereGraph u q.1.ofLp.2⟫_ℝ * radialBridge q.2 *
            ((energyFactor m q.1.ofLp.1)⁻¹ * ⟪q.1.ofLp.1, v_xi⟫_ℝ) = ‖g‖ := by
        calc ⟪θ, v_xi⟫_ℝ -
              ⟪(w : TimeVec n), sphereGraph u q.1.ofLp.2⟫_ℝ * radialBridge q.2 *
                ((energyFactor m q.1.ofLp.1)⁻¹ * ⟪q.1.ofLp.1, v_xi⟫_ℝ)
            = ⟪θ - c • q.1.ofLp.1, v_xi⟫_ℝ := by
              rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real]; dsimp only [c]; ring
          _ = ⟪g, ‖g‖⁻¹ • g⟫_ℝ := rfl
          _ = ‖g‖ := by
              rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
                inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg_ne), one_mul]
      exact hval
    have hcomp_deriv : HasDerivAt (fun t : ℝ ↦ Φ (q.1 + t • v_test, q.2))
        (fderiv ℝ (fun x' : E' ↦ Φ (x', q.2)) q.1 v_test) 0 := by
      have hcd : ContDiff ℝ ∞ (fun x' : E' ↦ Φ (x', q.2)) :=
        hΦ.1.comp (contDiff_id.prodMk contDiff_const)
      have hd : DifferentiableAt ℝ (fun x' : E' ↦ Φ (x', q.2)) q.1 :=
        (hcd.contDiffAt.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt (by decide)
      have hpath : HasDerivAt (fun t : ℝ ↦ q.1 + t • v_test) v_test 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v_test).const_add q.1
      have hd0 : HasFDerivAt (fun x' : E' ↦ Φ (x', q.2))
          (fderiv ℝ (fun x' : E' ↦ Φ (x', q.2)) q.1) (q.1 + (0 : ℝ) • v_test) := by
        simpa using hd.hasFDerivAt
      exact hd0.comp_hasDerivAt 0 hpath
    have hfd_eq : fderiv ℝ (fun x' : E' ↦ Φ (x', q.2)) q.1 v_test = ‖g‖ :=
      hcomp_deriv.unique hline_fderiv
    have hgrad_inner : ‖g‖ = ⟪∇ (fun x' : E' ↦ Φ (x', q.2)) q.1, v_test⟫_ℝ := by
      rw [← hfd_eq, ← toDual_gradient, InnerProductSpace.toDual_apply_apply]
    calc α / 2 ≤ ‖g‖ := hg_lb
      _ = ⟪∇ (fun x' : E' ↦ Φ (x', q.2)) q.1, v_test⟫_ℝ := hgrad_inner
      _ ≤ ‖∇ (fun x' : E' ↦ Φ (x', q.2)) q.1‖ * ‖v_test‖ := real_inner_le_norm _ _
      _ = ‖∇ (fun x' : E' ↦ Φ (x', q.2)) q.1‖ := by rw [hv_norm, mul_one]
  exact transversalNonstationaryPhase_pv_decay φ_far hΦ (by positivity) (M := 0) hgrad_lb N

private lemma nearChartPrincipalValue_sub_poleNear_decay {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) {θ : SpaceVec d} (hθ : ‖θ‖ < 1)
    (w u : sphere (0 : TimeVec n) 1) {χ : SphereTangent n u → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_supp : tsupport χ ⊆ ball (0 : SphereTangent n u) (7 / 8))
    (hcap : ∀ γ ∈ tsupport χ,
      1 - (1 - ‖θ‖) / 16 ≤ |⟪(w : TimeVec n), (sphereGraphPt u γ : TimeVec n)⟫_ℝ|)
    (ξ_crit : SpaceVec d) :
    (fun s : ℝ ↦
      ((2 * Real.pi : ℝ) : ℂ) ^ (-((d + n : ℤ))) *
          (nearChartPrincipalValue hm f θ w u hχ_cd hχ_supp s -
            pvIntegral (fun q : WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ ↦
              poleNearSchwartz hm f hθ u hχ_cd hχ_supp ξ_crit q *
                Complex.exp (Complex.I * ((s * nearChartPhaseLp m θ w u q : ℝ) : ℂ))))) =O[atTop]
      (fun s : ℝ ↦ s ^ (-(((d : ℝ) + (n : ℝ) + 1) / 2))) := by
  let A := nearChartAmpSchwartz hm f u hχ_cd hχ_supp
  let A_in := poleYInSchwartz hm f hθ u hχ_cd hχ_supp
  let φ_near := poleNearSchwartz hm f hθ u hχ_cd hχ_supp ξ_crit
  let Φ := nearChartPhaseLp m θ w u
  have hΦ := hasPolyDerivativeBound_nearChartPhaseLp hm θ w u
  have hnn : (0 : ℝ) ≤ (d : ℝ) + (n : ℝ) + 1 := by positivity
  have h1 := isBigO_rpow_of_nat_neg_ge (r := ((d : ℝ) + (n : ℝ) + 1) / 2)
    (by push_cast; linarith) (nearChart_yOut_decay hm f hθ w u hχ_cd hχ_supp hcap (d + n + 1))
  have h2 := isBigO_rpow_of_nat_neg_ge (r := ((d : ℝ) + (n : ℝ) + 1) / 2)
    (by push_cast; linarith)
    (nearChart_xiFar_decay hm f hθ w u hχ_cd hχ_supp hcap ξ_crit (d + n + 1))
  refine (h1.add h2).const_mul_left (((2 * Real.pi : ℝ) : ℂ) ^ (-((d + n : ℤ)))) |>.congr'
    (Eventually.of_forall fun s ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  congr 1
  have ha : (fun q : WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ ↦
      A q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ))) =
      fun q ↦ (((A - A_in) + (A_in - φ_near)) q + φ_near q) *
        Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ)) := by
    ext q; simp [sub_add_cancel]
  have hb : (fun q : WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ ↦
      ((A - A_in) + (A_in - φ_near)) q *
        Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ))) =
      fun q ↦ ((A - A_in) q + (A_in - φ_near) q) *
        Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ)) := by
    ext q; simp
  have h12 :
      pvIntegral (fun q : WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ ↦
          A q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ))) =
        pvIntegral (fun q : WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ ↦
          (A - A_in) q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ))) +
        pvIntegral (fun q : WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ ↦
          (A_in - φ_near) q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ))) +
        pvIntegral (fun q : WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ ↦
          φ_near q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ))) := by
    rw [ha, pvIntegral_add_cexp ((A - A_in) + (A_in - φ_near)) φ_near hΦ s,
      hb, pvIntegral_add_cexp (A - A_in) (A_in - φ_near) hΦ s]
  rw [nearChartPrincipalValue_def]
  change _ = pvIntegral (fun q ↦ A q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ))) -
    pvIntegral (fun q ↦ φ_near q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ)))
  rw [h12]
  ring

end PoleChartCutoffsAndDecay

section PoleChartStationaryPhase

private def poleNeighborhood {d n : ℕ} (w u : sphere (0 : TimeVec n) 1) :
    Set (WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ) :=
  {q | ‖q.1.ofLp.2‖ < 7 / 8 ∧ |q.2| < 1 / 4 ∧
    1 / 2 < |⟪(w : TimeVec n), sphereGraph u q.1.ofLp.2⟫_ℝ|}

private lemma isOpen_poleNeighborhood {d n : ℕ} (w u : sphere (0 : TimeVec n) 1) :
    IsOpen (poleNeighborhood (d := d) w u) := by
  let E' := WithLp 2 (SpaceVec d × SphereTangent n u)
  let L' : E' ≃L[ℝ] SpaceVec d × SphereTangent n u :=
    WithLp.prodContinuousLinearEquiv 2 ℝ (SpaceVec d) (SphereTangent n u)
  have hpγ : Continuous (fun q : E' × ℝ ↦ q.1.ofLp.2) :=
    continuous_snd.comp (L'.continuous.comp continuous_fst)
  have hsg_cont : Continuous (sphereGraph u) := by
    change Continuous (fun γ : SphereTangent n u ↦
      (γ : TimeVec n) + Real.sqrt (1 - ‖γ‖ ^ 2) • (u : TimeVec n))
    exact (SphereTangent n u).subtypeL.continuous.add
      ((Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2))).smul
        continuous_const)
  have h1 : Continuous (fun q : E' × ℝ ↦ ‖q.1.ofLp.2‖) := continuous_norm.comp hpγ
  have h2 : Continuous (fun q : E' × ℝ ↦ |q.2|) := continuous_abs.comp continuous_snd
  have h3 : Continuous (fun q : E' × ℝ ↦ |⟪(w : TimeVec n), sphereGraph u q.1.ofLp.2⟫_ℝ|) :=
    continuous_abs.comp ((innerSL ℝ (w : TimeVec n)).continuous.comp (hsg_cont.comp hpγ))
  exact (isOpen_lt h1 continuous_const).inter
    ((isOpen_lt h2 continuous_const).inter (isOpen_lt continuous_const h3))

private lemma tsupport_poleNearSchwartz_subset_poleNeighborhood {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) {θ : SpaceVec d} (hθ : ‖θ‖ < 1)
    (w u : sphere (0 : TimeVec n) 1) {χ : SphereTangent n u → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_supp : tsupport χ ⊆ ball (0 : SphereTangent n u) (7 / 8))
    (hcap : ∀ γ ∈ tsupport χ,
      1 - (1 - ‖θ‖) / 16 ≤ |⟪(w : TimeVec n), (sphereGraphPt u γ : TimeVec n)⟫_ℝ|)
    (hcap0 : 1 / 2 < |⟪(w : TimeVec n), (u : TimeVec n)⟫_ℝ|) (ξ_crit : SpaceVec d) :
    tsupport (poleNearSchwartz hm f hθ u hχ_cd hχ_supp ξ_crit :
        WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ → ℂ) ∪
        {(WithLp.toLp 2 (ξ_crit, (0 : SphereTangent n u)), (0 : ℝ))} ⊆
      poleNeighborhood w u := by
  rintro q (hq | hq0)
  · have hsub := tsupport_poleNearSchwartz_subset hm f hθ u hχ_cd hχ_supp ξ_crit hq
    have hγ : ‖q.1.ofLp.2‖ < 7 / 8 := mem_ball_zero_iff.mp (hχ_supp hsub.1)
    have hy : |q.2| < 1 / 4 := by linarith [hsub.2, norm_nonneg θ]
    have hcap_q := hcap q.1.ofLp.2 hsub.1
    rw [sphereGraphPt_coe_of_le u (by linarith)] at hcap_q
    have hhalf : 1 / 2 < |⟪(w : TimeVec n), sphereGraph u q.1.ofLp.2⟫_ℝ| := by
      linarith [norm_nonneg θ]
    exact ⟨hγ, hy, hhalf⟩
  · rw [mem_singleton_iff] at hq0
    subst hq0
    refine ⟨by simp, by simp, ?_⟩
    simpa [sphereGraph_def] using hcap0

private lemma fderiv_nearChartPhaseLp_ne_zero_on_poleNeighborhood {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (θ : SpaceVec d) (w u : sphere (0 : TimeVec n) 1)
    {q : WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ} (hq : q ∈ poleNeighborhood w u) :
    fderiv ℝ (nearChartPhaseLp m θ w u) q ≠ 0 := by
  intro h0
  have hval := fderiv_nearChartPhaseLp_snd_one hm θ w u hq.1.le hq.2.1
  rw [h0, zero_apply] at hval
  have hne1 : ⟪(w : TimeVec n), sphereGraph u q.1.ofLp.2⟫_ℝ ≠ 0 := by
    intro hw0; have := hq.2.2; rw [hw0, abs_zero] at this; linarith
  have hne2 : energyFactor m q.1.ofLp.1 ≠ 0 := (energyFactor_pos hm q.1.ofLp.1).ne'
  exact mul_ne_zero hne1 hne2 hval.symm

private lemma nearChartPhaseLp_slice_zero_eventuallyEq {d n : ℕ} (m : ℝ) (θ : SpaceVec d)
    (w u : sphere (0 : TimeVec n) 1) {x' : WithLp 2 (SpaceVec d × SphereTangent n u)}
    (hx' : ‖x'.ofLp.2‖ < 7 / 8) :
    (fun y' : WithLp 2 (SpaceVec d × SphereTangent n u) ↦
        nearChartPhaseLp m θ w u (y', (0 : ℝ))) =ᶠ[𝓝 x']
      chartPhaseLp m θ w u := by
  let E' := WithLp 2 (SpaceVec d × SphereTangent n u)
  let L' : E' ≃L[ℝ] SpaceVec d × SphereTangent n u :=
    WithLp.prodContinuousLinearEquiv 2 ℝ (SpaceVec d) (SphereTangent n u)
  have hopen : IsOpen {y' : E' | ‖y'.ofLp.2‖ < 7 / 8} :=
    isOpen_lt (continuous_norm.comp (continuous_snd.comp L'.continuous)) continuous_const
  refine Filter.eventually_of_mem (hopen.mem_nhds hx') fun y' (hy' : ‖y'.ofLp.2‖ < 7 / 8) ↦ ?_
  dsimp only
  rw [nearChartPhaseLp_def, chartPhaseLp_def, chartPhase_def,
    sphereGraphGlobal_eq_of_le u hy'.le,
    radialBridge_eq_one_sub_of_abs_le (by norm_num : |(0 : ℝ)| ≤ 1 / 4), energyFactor_def]
  ring

private lemma grad_nearChartPhaseLp_slice_eq_zero_iff {d n : ℕ} {m : ℝ} (hm : 0 < m)
    (θ : SpaceVec d) (w u : sphere (0 : TimeVec n) 1)
    {x' : WithLp 2 (SpaceVec d × SphereTangent n u)} (hx' : ‖x'.ofLp.2‖ < 7 / 8) :
    ∇ (fun y' : WithLp 2 (SpaceVec d × SphereTangent n u) ↦
        nearChartPhaseLp m θ w u (y', (0 : ℝ))) x' = 0 ↔
      fderiv ℝ (chartPhase m θ w u) x'.ofLp = 0 := by
  let E' := WithLp 2 (SpaceVec d × SphereTangent n u)
  let L' : E' ≃L[ℝ] SpaceVec d × SphereTangent n u :=
    WithLp.prodContinuousLinearEquiv 2 ℝ (SpaceVec d) (SphereTangent n u)
  have hfd_slice :
      fderiv ℝ (fun y' : E' ↦ nearChartPhaseLp m θ w u (y', (0 : ℝ))) x' =
        fderiv ℝ (chartPhaseLp m θ w u) x' :=
    (nearChartPhaseLp_slice_zero_eventuallyEq m θ w u hx').fderiv_eq
  let L : E' →L[ℝ] SpaceVec d × SphereTangent n u := L'.toContinuousLinearMap
  have hfd_comp :
      fderiv ℝ (chartPhaseLp m θ w u) x' =
        (fderiv ℝ (chartPhase m θ w u) x'.ofLp).comp L := by
    have hdiff : DifferentiableAt ℝ (chartPhase m θ w u) x'.ofLp :=
      (hasFDerivAt_chartPhase hm θ w u x'.ofLp.1 (by linarith)).differentiableAt
    have heq_comp : chartPhaseLp m θ w u = chartPhase m θ w u ∘ L := by
      ext y; rw [chartPhaseLp_def]; rfl
    rw [heq_comp]
    exact (hdiff.hasFDerivAt.comp x' L.hasFDerivAt).fderiv
  rw [← map_eq_zero_iff (InnerProductSpace.toDual ℝ E')
    (InnerProductSpace.toDual ℝ E').injective, toDual_gradient, hfd_slice, hfd_comp]
  constructor
  · intro h
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have h0 := congrArg (fun T : E' →L[ℝ] ℝ ↦ T (L'.symm v)) h
    simpa [L, L'] using h0
  · intro h
    rw [h]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp

private lemma sndFDeriv_nearChartPhaseLp_slice_zero {d n : ℕ} (m : ℝ) (θ : SpaceVec d)
    (w u : sphere (0 : TimeVec n) 1) (ξ_crit : SpaceVec d) :
    fderiv ℝ (fderiv ℝ (fun y' : WithLp 2 (SpaceVec d × SphereTangent n u) ↦
        nearChartPhaseLp m θ w u (y', (0 : ℝ))))
        (WithLp.toLp 2 (ξ_crit, (0 : SphereTangent n u))) =
      fderiv ℝ (fderiv ℝ (chartPhaseLp m θ w u))
        (WithLp.toLp 2 (ξ_crit, (0 : SphereTangent n u))) := by
  let E' := WithLp 2 (SpaceVec d × SphereTangent n u)
  let L' : E' ≃L[ℝ] SpaceVec d × SphereTangent n u :=
    WithLp.prodContinuousLinearEquiv 2 ℝ (SpaceVec d) (SphereTangent n u)
  let x₀ : E' := WithLp.toLp 2 (ξ_crit, (0 : SphereTangent n u))
  have hopen : IsOpen {y' : E' | ‖y'.ofLp.2‖ < 7 / 8} :=
    isOpen_lt (continuous_norm.comp (continuous_snd.comp L'.continuous)) continuous_const
  have hev : fderiv ℝ (fun y' : E' ↦ nearChartPhaseLp m θ w u (y', (0 : ℝ))) =ᶠ[𝓝 x₀]
      fderiv ℝ (chartPhaseLp m θ w u) := by
    filter_upwards [hopen.mem_nhds (by change ‖(0 : SphereTangent n u)‖ < 7 / 8; norm_num)] with
      y' hy'
    exact (nearChartPhaseLp_slice_zero_eventuallyEq m θ w u hy').fderiv_eq
  exact hev.fderiv_eq

private lemma deriv_nearChartPhaseLp_snd_zero {d n : ℕ} (m : ℝ) (θ : SpaceVec d)
    (w u : sphere (0 : TimeVec n) 1) (ξ_crit : SpaceVec d) :
    deriv (fun t : ℝ ↦
        nearChartPhaseLp m θ w u (WithLp.toLp 2 (ξ_crit, (0 : SphereTangent n u)), t)) 0 =
      deriv (fun t : ℝ ↦ pvChartPhase m θ w u ((ξ_crit, (0 : SphereTangent n u)), t)) 0 := by
  have hev :
      (fun t : ℝ ↦ nearChartPhaseLp m θ w u
        (WithLp.toLp 2 (ξ_crit, (0 : SphereTangent n u)), t)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ pvChartPhase m θ w u ((ξ_crit, (0 : SphereTangent n u)), t)) := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
      (by norm_num : |(0 : ℝ)| < 1 / 4)] with t (ht : |t| < 1 / 4)
    rw [nearChartPhaseLp_eq_pvChartPhaseLp m θ w u (by simp; norm_num) ht.le, pvChartPhaseLp_def]
  exact hev.deriv_eq

private lemma real_leading_factor_eq (d n : ℕ) {m a s : ℝ}
    (hm : 0 < m) (ha : 0 < a) (hs : 0 < s) :
    (2 * Real.pi) ^ (-((d + n : ℤ))) *
      ((2 * Real.pi / s) ^ (((d : ℝ) + (n : ℝ) - 1) / 2) *
        ((a ^ (((d : ℝ) - (n : ℝ) + 3) / 2) / m ^ ((d : ℝ) - (n : ℝ) + 1)) ^ (-1 / 2 : ℝ)) *
        ((1 / 2 : ℝ) * (m ^ 2 / a) ^ (((n : ℝ) / 2) - 1))) =
      s ^ (-(((d : ℝ) + (n : ℝ) - 1) / 2)) *
        ((4 * Real.pi * m)⁻¹ *
          (m / (2 * Real.pi * Real.sqrt a)) ^ (((d : ℝ) + (n : ℝ) - 1) / 2)) := by
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  let e : ℝ := ((d : ℝ) + (n : ℝ) - 1) / 2
  have hpi_z : (2 * Real.pi) ^ (-((d + n : ℤ))) = (2 * Real.pi) ^ (-((d : ℝ) + n)) := by
    rw [← Real.rpow_intCast]; push_cast; rfl
  have hpi_comb : (2 * Real.pi) ^ (-((d : ℝ) + n)) * (2 * Real.pi) ^ e * (1 / 2 : ℝ) =
      (4 * Real.pi)⁻¹ * (2 * Real.pi) ^ (-e) := by
    have h4 : (4 * Real.pi)⁻¹ = (2 * Real.pi) ^ (-1 : ℝ) * (1 / 2 : ℝ) := by
      rw [Real.rpow_neg_one]; field_simp; ring
    have hp : (2 * Real.pi) ^ (-((d : ℝ) + n)) * (2 * Real.pi) ^ e =
        (2 * Real.pi) ^ (-1 : ℝ) * (2 * Real.pi) ^ (-e) := by
      rw [← Real.rpow_add h2pi, ← Real.rpow_add h2pi]; congr 1; dsimp only [e]; ring
    rw [hp, h4]; ring
  have hm_comb : ((m ^ ((d : ℝ) - (n : ℝ) + 1)) ^ (-1 / 2 : ℝ))⁻¹ *
      (m ^ (2 : ℝ)) ^ (((n : ℝ) / 2) - 1) = m⁻¹ * m ^ e := by
    rw [← Real.rpow_mul hm.le, ← Real.rpow_neg hm.le, ← Real.rpow_mul hm.le,
      ← Real.rpow_add hm, ← Real.rpow_neg_one m, ← Real.rpow_add hm]
    congr 1; dsimp only [e]; ring
  have ha_comb : (a ^ (((d : ℝ) - (n : ℝ) + 3) / 2)) ^ (-1 / 2 : ℝ) *
      (a ^ (((n : ℝ) / 2) - 1))⁻¹ = ((a ^ (1 / 2 : ℝ)) ^ e)⁻¹ := by
    rw [← Real.rpow_mul ha.le, ← Real.rpow_neg ha.le, ← Real.rpow_add ha,
      ← Real.rpow_mul ha.le, ← Real.rpow_neg ha.le]
    congr 1; dsimp only [e]; ring
  rw [hpi_z, Real.div_rpow h2pi.le hs.le,
    Real.div_rpow (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hm.le _),
    Real.div_rpow (by positivity) ha.le,
    show m ^ (2 : ℕ) = m ^ (2 : ℝ) from (Real.rpow_natCast m 2).symm,
    Real.div_rpow hm.le (by positivity),
    Real.mul_rpow h2pi.le (Real.sqrt_nonneg a), Real.sqrt_eq_rpow a]
  rw [show (4 * Real.pi * m)⁻¹ = (4 * Real.pi)⁻¹ * m⁻¹ by ring]
  rw [div_eq_mul_inv ((2 * Real.pi) ^ e),
    div_eq_mul_inv ((a ^ (((d : ℝ) - (n : ℝ) + 3) / 2)) ^ (-1 / 2 : ℝ)),
    div_eq_mul_inv ((m ^ (2 : ℝ)) ^ (((n : ℝ) / 2) - 1)),
    div_eq_mul_inv (m ^ (((d : ℝ) + (n : ℝ) - 1) / 2)),
    mul_inv_rev ((2 * Real.pi) ^ _), ← Real.rpow_neg hs.le e, ← Real.rpow_neg h2pi.le]
  rw [show (((d : ℝ) + (n : ℝ) - 1) / 2) = e from rfl]
  calc (2 * Real.pi) ^ (-((d : ℝ) + n)) *
        ((2 * Real.pi) ^ e * s ^ (-e) *
          ((a ^ (((d : ℝ) - n + 3) / 2)) ^ (-1 / 2 : ℝ) *
            ((m ^ ((d : ℝ) - n + 1)) ^ (-1 / 2 : ℝ))⁻¹) *
          ((1 / 2 : ℝ) * ((m ^ (2 : ℝ)) ^ ((n : ℝ) / 2 - 1) * (a ^ ((n : ℝ) / 2 - 1))⁻¹)))
      = s ^ (-e) * ((2 * Real.pi) ^ (-((d : ℝ) + n)) * (2 * Real.pi) ^ e * (1 / 2 : ℝ)) *
          (((m ^ ((d : ℝ) - n + 1)) ^ (-1 / 2 : ℝ))⁻¹ * (m ^ (2 : ℝ)) ^ (((n : ℝ) / 2) - 1)) *
          ((a ^ (((d : ℝ) - n + 3) / 2)) ^ (-1 / 2 : ℝ) * (a ^ (((n : ℝ) / 2) - 1))⁻¹) := by
        ring
    _ = s ^ (-e) * ((4 * Real.pi)⁻¹ * (2 * Real.pi) ^ (-e)) * (m⁻¹ * m ^ e) *
          ((a ^ (1 / 2 : ℝ)) ^ e)⁻¹ := by rw [hpi_comb, hm_comb, ha_comb]
    _ = s ^ (-e) * ((4 * Real.pi)⁻¹ * m⁻¹ *
          (m ^ e * (((a ^ (1 / 2 : ℝ)) ^ e)⁻¹ * (2 * Real.pi) ^ (-e)))) := by ring

private lemma nearChart_pole_asymp_aux {d n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) {θ : SpaceVec d} (hθ : ‖θ‖ < 1)
    (w u : sphere (0 : TimeVec n) 1) {χ : SphereTangent n u → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_supp : tsupport χ ⊆ ball (0 : SphereTangent n u) (7 / 8))
    (hχ_zero : χ 0 = 1)
    (hcap : ∀ γ ∈ tsupport χ,
      1 - (1 - ‖θ‖) / 16 ≤ |⟪(w : TimeVec n), (sphereGraphPt u γ : TimeVec n)⟫_ℝ|)
    (hcap0 : 1 / 2 < |⟪(w : TimeVec n), (u : TimeVec n)⟫_ℝ|)
    (ξ_crit : SpaceVec d)
    (hξ_norm : ‖ξ_crit‖ ^ 2 + m ^ 2 = m ^ 2 / (1 - ‖θ‖ ^ 2))
    (hξ_rad : energyFactor m ξ_crit = m / Real.sqrt (1 - ‖θ‖ ^ 2))
    (hcrit_only : ∀ ξ : SpaceVec d, ∀ γ : SphereTangent n u, ‖γ‖ < 1 →
      (fderiv ℝ (chartPhase m θ w u) (ξ, γ) = 0 ↔ ξ = ξ_crit ∧ γ = 0))
    (hhess_inv : (fderiv ℝ (fderiv ℝ (chartPhaseLp m θ w u))
      (WithLp.toLp 2 (ξ_crit, (0 : SphereTangent n u)))).IsInvertible)
    (hhess_det : |hessianDet (chartPhaseLp m θ w u)
      (WithLp.toLp 2 (ξ_crit, (0 : SphereTangent n u)))| =
      (1 - ‖θ‖ ^ 2) ^ (((d : ℝ) - (n : ℝ) + 3) / 2) / m ^ ((d : ℝ) - (n : ℝ) + 1))
    {Φ₀ : ℝ}
    (hΦ₀ : chartPhase m θ w u (ξ_crit, 0) = Φ₀)
    {sgn_y sig : ℤ}
    (hsgn_y : realSignInt (deriv (fun t : ℝ ↦ pvChartPhase m θ w u ((ξ_crit, 0), t)) 0) = sgn_y)
    (hsig : hessianSignature (chartPhaseLp m θ w u)
      (WithLp.toLp 2 (ξ_crit, (0 : SphereTangent n u))) = sig) :
    (fun s : ℝ ↦
      ((2 * Real.pi : ℝ) : ℂ) ^ (-((d + n : ℤ))) *
          nearChartPrincipalValue hm f θ w u hχ_cd hχ_supp s -
        ((s : ℂ) ^ (-(((d : ℂ) + (n : ℂ) - 1) / 2))) *
          ((Complex.exp (Complex.I * ((Real.pi * (sig : ℝ) / 4 : ℝ) : ℂ)) /
              ((4 * Real.pi * m : ℝ) : ℂ)) *
            (((m / (2 * Real.pi * Real.sqrt (1 - ‖θ‖ ^ 2)) : ℝ) : ℂ) ^
              (((d : ℂ) + (n : ℂ) - 1) / 2)) *
            ((sgn_y : ℂ) * Complex.I * (Real.pi : ℂ) *
              paperFourierTransform f (ξ_crit, (m / Real.sqrt (1 - ‖θ‖ ^ 2)) • (u : TimeVec n))) *
            Complex.exp (Complex.I * ((s * Φ₀ : ℝ) : ℂ)))) =O[atTop]
      (fun s : ℝ ↦ s ^ (-(((d : ℝ) + (n : ℝ) + 1) / 2))) := by
  let E' := WithLp 2 (SpaceVec d × SphereTangent n u)
  let x₀ : E' := WithLp.toLp 2 (ξ_crit, (0 : SphereTangent n u))
  let q₀ : E' × ℝ := (x₀, (0 : ℝ))
  let φ_near := poleNearSchwartz hm f hθ u hχ_cd hχ_supp ξ_crit
  let Φ := nearChartPhaseLp m θ w u
  have hΦ := hasPolyDerivativeBound_nearChartPhaseLp hm θ w u
  have hfinrank : Module.finrank ℝ E' = d + (n - 1) := by
    change Module.finrank ℝ (WithLp 2 (SpaceVec d × SphereTangent n u)) = _
    rw [(WithLp.linearEquiv 2 ℝ (SpaceVec d × SphereTangent n u)).finrank_eq,
      Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin, finrank_sphereTangent u]
  have hfinrank_ccast : (Module.finrank ℝ E' : ℂ) = (d : ℂ) + (n : ℂ) - 1 := by
    rw [hfinrank, Nat.cast_add, Nat.cast_sub hn]; push_cast; ring
  have hfinrank_add2 : ((Module.finrank ℝ E' + 2 : ℕ) : ℝ) = (d : ℝ) + (n : ℝ) + 1 := by
    have : Module.finrank ℝ E' + 2 = d + n + 1 := by rw [hfinrank]; omega
    rw [this]; push_cast; ring
  have hstat := pvStationaryPhase_asymp_at q₀ φ_near
    (hasCompactSupport_poleNearSchwartz hm f hθ u hχ_cd hχ_supp ξ_crit) hΦ
    (isOpen_poleNeighborhood w u)
    (tsupport_poleNearSchwartz_subset_poleNeighborhood
      hm f hθ w u hχ_cd hχ_supp hcap hcap0 ξ_crit)
    (fun q hq ↦ fderiv_nearChartPhaseLp_ne_zero_on_poleNeighborhood hm θ w u hq)
    (fun x' hx' hne hgrad ↦ by
      rw [grad_nearChartPhaseLp_slice_eq_zero_iff hm θ w u hx'.1,
        hcrit_only x'.ofLp.1 x'.ofLp.2 (by linarith [hx'.1])] at hgrad
      exact hne (WithLp.ofLp_injective _ (Prod.ext hgrad.1 hgrad.2)))
    (by
      rw [grad_nearChartPhaseLp_slice_eq_zero_iff hm θ w u
          (by change ‖(0 : SphereTangent n u)‖ < 7 / 8; norm_num),
        hcrit_only ξ_crit 0 (by simp)]
      exact ⟨rfl, rfl⟩)
    (by rw [sndFDeriv_nearChartPhaseLp_slice_zero]; exact hhess_inv)
  have hstat_scaled :=
    ((hstat.const_mul_left (((2 * Real.pi : ℝ) : ℂ) ^ (-((d + n : ℤ))))).congr'
      (Eventually.of_forall fun _ ↦ rfl)
      (Eventually.of_forall fun s ↦ by
        dsimp only; rw [hfinrank_add2]; congr 1; ring)).add
    (nearChartPrincipalValue_sub_poleNear_decay hm f hθ w u hχ_cd hχ_supp hcap ξ_crit)
  have hdet_eq : |hessianDet (fun y' : E' ↦ nearChartPhaseLp m θ w u (y', q₀.2)) q₀.1| =
      (1 - ‖θ‖ ^ 2) ^ (((d : ℝ) - (n : ℝ) + 3) / 2) / m ^ ((d : ℝ) - (n : ℝ) + 1) := by
    change |hessianDet (fun y' : E' ↦ nearChartPhaseLp m θ w u (y', (0 : ℝ))) x₀| = _
    rw [hessianDet_def, hessianOp_congr_sndFDeriv (sndFDeriv_nearChartPhaseLp_slice_zero m θ w u
      ξ_crit), ← hessianDet_def]
    exact hhess_det
  have hsig_eq : hessianSignature (fun y' : E' ↦ nearChartPhaseLp m θ w u (y', q₀.2)) q₀.1 =
      sig := by
    change hessianSignature (fun y' : E' ↦ nearChartPhaseLp m θ w u (y', (0 : ℝ))) x₀ = _
    rw [hessianSignature_congr_sndFDeriv (sndFDeriv_nearChartPhaseLp_slice_zero m θ w u ξ_crit)]
    exact hsig
  have hsgn_eq :
      realSignInt (deriv (fun t : ℝ ↦ nearChartPhaseLp m θ w u (q₀.1, t)) q₀.2) = sgn_y := by
    change realSignInt (deriv (fun t : ℝ ↦ nearChartPhaseLp m θ w u (x₀, t)) 0) = _
    rw [deriv_nearChartPhaseLp_snd_zero]
    exact hsgn_y
  have hΦ₀_eq : nearChartPhaseLp m θ w u q₀ = Φ₀ := by
    change nearChartPhaseLp m θ w u (x₀, (0 : ℝ)) = _
    rw [nearChartPhaseLp_eq_of_le m θ w u
      (by change ‖(0 : SphereTangent n u)‖ ≤ 7 / 8; norm_num)]
    have hrb0 : radialBridge 0 = 1 := by
      rw [radialBridge_eq_one_sub_of_abs_le (by norm_num)]; norm_num
    rw [hrb0, mul_one, ← hΦ₀, chartPhase_def, energyFactor_def]
  have hF₀_eq : φ_near q₀ = (1 / 2 : ℂ) *
      (((m ^ 2 / (1 - ‖θ‖ ^ 2) : ℝ) : ℂ) ^ (((n : ℂ) / 2) - 1)) *
      paperFourierTransform f (ξ_crit, (m / Real.sqrt (1 - ‖θ‖ ^ 2)) • (u : TimeVec n)) := by
    change poleNearSchwartz hm f hθ u hχ_cd hχ_supp ξ_crit
      (WithLp.toLp 2 (ξ_crit, (0 : SphereTangent n u)), (0 : ℝ)) = _
    rw [poleNearSchwartz_apply_crit hm f hθ u hχ_cd hχ_supp hχ_zero ξ_crit, hξ_norm, hξ_rad]
  have ha : 0 < 1 - ‖θ‖ ^ 2 := by nlinarith [norm_nonneg θ]
  refine hstat_scaled.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have hshift :
      pvIntegral (fun q : E' × ℝ ↦
        φ_near (q₀ + q) *
          Complex.exp (Complex.I * ((s * nearChartPhaseLp m θ w u (q₀ + q) : ℝ) : ℂ))) =
      pvIntegral (fun q : E' × ℝ ↦
        φ_near q * Complex.exp (Complex.I * ((s * nearChartPhaseLp m θ w u q : ℝ) : ℂ))) :=
    pvIntegral_add_left_zero_snd x₀
      (fun q : E' × ℝ ↦
        φ_near q * Complex.exp (Complex.I * ((s * nearChartPhaseLp m θ w u q : ℝ) : ℂ)))
  rw [hshift, hsgn_eq, hdet_eq, hsig_eq, hΦ₀_eq, hF₀_eq, hfinrank_ccast]
  have hlead_eq :
      ((2 * Real.pi : ℝ) : ℂ) ^ (-((d + n : ℤ))) *
        (Complex.I * (Real.pi : ℂ) * (sgn_y : ℂ) *
          ((2 * Real.pi / s : ℝ) : ℂ) ^ (((d : ℂ) + (n : ℂ) - 1) / 2) *
          ((((1 - ‖θ‖ ^ 2) ^ (((d : ℝ) - (n : ℝ) + 3) / 2) /
              m ^ ((d : ℝ) - (n : ℝ) + 1)) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((s * Φ₀ + Real.pi * (sig : ℝ) / 4 : ℝ) : ℂ)) *
          ((1 / 2 : ℂ) * (((m ^ 2 / (1 - ‖θ‖ ^ 2) : ℝ) : ℂ) ^ (((n : ℂ) / 2) - 1)) *
            paperFourierTransform f
              (ξ_crit, (m / Real.sqrt (1 - ‖θ‖ ^ 2)) • (u : TimeVec n)))) =
      ((s : ℂ) ^ (-(((d : ℂ) + (n : ℂ) - 1) / 2))) *
        ((Complex.exp (Complex.I * ((Real.pi * (sig : ℝ) / 4 : ℝ) : ℂ)) /
            ((4 * Real.pi * m : ℝ) : ℂ)) *
          (((m / (2 * Real.pi * Real.sqrt (1 - ‖θ‖ ^ 2)) : ℝ) : ℂ) ^
            (((d : ℂ) + (n : ℂ) - 1) / 2)) *
          ((sgn_y : ℂ) * Complex.I * (Real.pi : ℂ) *
            paperFourierTransform f
              (ξ_crit, (m / Real.sqrt (1 - ‖θ‖ ^ 2)) • (u : TimeVec n))) *
          Complex.exp (Complex.I * ((s * Φ₀ : ℝ) : ℂ))) := by
    have h1_c : ((2 * Real.pi : ℝ) : ℂ) ^ (-((d + n : ℤ))) =
        (((2 * Real.pi) ^ (-((d + n : ℤ))) : ℝ) : ℂ) :=
      (Complex.ofReal_zpow (2 * Real.pi) _).symm
    have h2_c : ((2 * Real.pi / s : ℝ) : ℂ) ^ (((d : ℂ) + (n : ℂ) - 1) / 2) =
        (((2 * Real.pi / s) ^ (((d : ℝ) + (n : ℝ) - 1) / 2) : ℝ) : ℂ) := by
      have hexp : (((d : ℂ) + (n : ℂ) - 1) / 2) =
          ((((d : ℝ) + (n : ℝ) - 1) / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hexp, ← Complex.ofReal_cpow (by positivity)]
    have h3_c : (((m ^ 2 / (1 - ‖θ‖ ^ 2) : ℝ) : ℂ) ^ (((n : ℂ) / 2) - 1)) =
        (((m ^ 2 / (1 - ‖θ‖ ^ 2)) ^ (((n : ℝ) / 2) - 1) : ℝ) : ℂ) := by
      have hexp : (((n : ℂ) / 2) - 1) = ((((n : ℝ) / 2) - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hexp, ← Complex.ofReal_cpow (by positivity)]
    have h4_c : ((s : ℂ) ^ (-(((d : ℂ) + (n : ℂ) - 1) / 2))) =
        ((s ^ (-(((d : ℝ) + (n : ℝ) - 1) / 2)) : ℝ) : ℂ) := by
      have hexp : -(((d : ℂ) + (n : ℂ) - 1) / 2) =
          ((-(((d : ℝ) + (n : ℝ) - 1) / 2) : ℝ) : ℂ) := by push_cast; ring
      rw [hexp, ← Complex.ofReal_cpow hs.le]
    have h5_c : (((m / (2 * Real.pi * Real.sqrt (1 - ‖θ‖ ^ 2)) : ℝ) : ℂ) ^
          (((d : ℂ) + (n : ℂ) - 1) / 2)) =
        (((m / (2 * Real.pi * Real.sqrt (1 - ‖θ‖ ^ 2))) ^
          (((d : ℝ) + (n : ℝ) - 1) / 2) : ℝ) : ℂ) := by
      have hexp : (((d : ℂ) + (n : ℂ) - 1) / 2) =
          ((((d : ℝ) + (n : ℝ) - 1) / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hexp, ← Complex.ofReal_cpow (by positivity)]
    have hexp_c : Complex.exp (Complex.I * ((s * Φ₀ + Real.pi * (sig : ℝ) / 4 : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((Real.pi * (sig : ℝ) / 4 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((s * Φ₀ : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hreal := congrArg (fun r : ℝ ↦ (r : ℂ)) (real_leading_factor_eq d n hm ha hs)
    simp only [Complex.ofReal_mul] at hreal
    rw [h1_c, h2_c, h3_c, h4_c, h5_c, hexp_c]
    have hhalf : (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) := by norm_num
    have hdiv4 :
        Complex.exp (Complex.I * ((Real.pi * (sig : ℝ) / 4 : ℝ) : ℂ)) /
            ((4 * Real.pi * m : ℝ) : ℂ) =
          Complex.exp (Complex.I * ((Real.pi * (sig : ℝ) / 4 : ℝ) : ℂ)) *
            (((4 * Real.pi * m)⁻¹ : ℝ) : ℂ) := by
      rw [div_eq_mul_inv, Complex.ofReal_inv]
    calc (((2 * Real.pi) ^ (-((d + n : ℤ))) : ℝ) : ℂ) *
          (Complex.I * (Real.pi : ℂ) * (sgn_y : ℂ) *
            (((2 * Real.pi / s) ^ (((d : ℝ) + (n : ℝ) - 1) / 2) : ℝ) : ℂ) *
            ((((1 - ‖θ‖ ^ 2) ^ (((d : ℝ) - (n : ℝ) + 3) / 2) /
                m ^ ((d : ℝ) - (n : ℝ) + 1)) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((Real.pi * (sig : ℝ) / 4 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((s * Φ₀ : ℝ) : ℂ))) *
            ((1 / 2 : ℂ) * (((m ^ 2 / (1 - ‖θ‖ ^ 2)) ^ (((n : ℝ) / 2) - 1) : ℝ) : ℂ) *
              paperFourierTransform f
                (ξ_crit, (m / Real.sqrt (1 - ‖θ‖ ^ 2)) • (u : TimeVec n))))
        = ((((2 * Real.pi) ^ (-((d + n : ℤ))) : ℝ) : ℂ) *
            ((((2 * Real.pi / s) ^ (((d : ℝ) + (n : ℝ) - 1) / 2) : ℝ) : ℂ) *
              ((((1 - ‖θ‖ ^ 2) ^ (((d : ℝ) - (n : ℝ) + 3) / 2) /
                  m ^ ((d : ℝ) - (n : ℝ) + 1)) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
              (((1 / 2 : ℝ) : ℂ) *
                (((m ^ 2 / (1 - ‖θ‖ ^ 2)) ^ (((n : ℝ) / 2) - 1) : ℝ) : ℂ)))) *
            (Complex.exp (Complex.I * ((Real.pi * (sig : ℝ) / 4 : ℝ) : ℂ)) *
              ((sgn_y : ℂ) * Complex.I * (Real.pi : ℂ) *
                paperFourierTransform f
                  (ξ_crit, (m / Real.sqrt (1 - ‖θ‖ ^ 2)) • (u : TimeVec n))) *
              Complex.exp (Complex.I * ((s * Φ₀ : ℝ) : ℂ))) := by
          rw [hhalf]; ring
      _ = (((s ^ (-(((d : ℝ) + (n : ℝ) - 1) / 2)) : ℝ) : ℂ) *
            ((((4 * Real.pi * m)⁻¹ : ℝ) : ℂ) *
              (((m / (2 * Real.pi * Real.sqrt (1 - ‖θ‖ ^ 2))) ^
                (((d : ℝ) + (n : ℝ) - 1) / 2) : ℝ) : ℂ))) *
            (Complex.exp (Complex.I * ((Real.pi * (sig : ℝ) / 4 : ℝ) : ℂ)) *
              ((sgn_y : ℂ) * Complex.I * (Real.pi : ℂ) *
                paperFourierTransform f
                  (ξ_crit, (m / Real.sqrt (1 - ‖θ‖ ^ 2)) • (u : TimeVec n))) *
              Complex.exp (Complex.I * ((s * Φ₀ : ℝ) : ℂ))) := by
          rw [hreal]
      _ = (((s ^ (-(((d : ℝ) + (n : ℝ) - 1) / 2)) : ℝ) : ℂ)) *
            ((Complex.exp (Complex.I * ((Real.pi * (sig : ℝ) / 4 : ℝ) : ℂ)) /
                ((4 * Real.pi * m : ℝ) : ℂ)) *
              (((m / (2 * Real.pi * Real.sqrt (1 - ‖θ‖ ^ 2))) ^
                (((d : ℝ) + (n : ℝ) - 1) / 2) : ℝ) : ℂ) *
              ((sgn_y : ℂ) * Complex.I * (Real.pi : ℂ) *
                paperFourierTransform f
                  (ξ_crit, (m / Real.sqrt (1 - ‖θ‖ ^ 2)) • (u : TimeVec n))) *
              Complex.exp (Complex.I * ((s * Φ₀ : ℝ) : ℂ))) := by
          rw [hdiv4]; ring
  dsimp only [φ_near]
  rw [← hlead_eq]
  ring

/-- Stationary-phase asymptotic expansion of the local chart integral around the pole $+w$,
contributing the backward-branch amplitude `asymptoticCoeffMinus m f 0 θ w` with oscillatory
phase $e^{-i s m \sqrt{1 - \|\theta\|^2}}$. -/
theorem nearChart_plus_asymp {d n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) {θ : SpaceVec d} (hθ : ‖θ‖ < 1)
    (w : sphere (0 : TimeVec n) 1) {χ : SphereTangent n w → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_supp : tsupport χ ⊆ ball (0 : SphereTangent n w) (7 / 8))
    (hχ_zero : χ 0 = 1)
    (hcap : ∀ γ ∈ tsupport χ,
      1 - (1 - ‖θ‖) / 16 ≤ ⟪(w : TimeVec n), (sphereGraphPt w γ : TimeVec n)⟫_ℝ) :
    (fun s : ℝ ↦
      ((2 * Real.pi : ℝ) : ℂ) ^ (-((d + n : ℤ))) *
          nearChartPrincipalValue hm f θ w w hχ_cd hχ_supp s -
        ((s : ℂ) ^ (-(((d : ℂ) + (n : ℂ) - 1) / 2))) *
          (asymptoticCoeffMinus m f 0 θ w *
            Complex.exp (-Complex.I * ((s * m * Real.sqrt (1 - ‖θ‖ ^ 2) : ℝ) : ℂ)))) =O[atTop]
      (fun s : ℝ ↦ s ^ (-(((d : ℝ) + (n : ℝ) + 1) / 2))) := by
  have ha : 0 < 1 - ‖θ‖ ^ 2 := by nlinarith [norm_nonneg θ]
  have hrad := sqrt_critXiMinus_sq_add_m_sq hm hθ
  have hnorm : ‖critXiMinus m θ‖ ^ 2 + m ^ 2 = m ^ 2 / (1 - ‖θ‖ ^ 2) := by
    have hsq := congrArg (· ^ 2) hrad
    rw [Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt ha.le] at hsq
    exact hsq
  have hhess := hessian_chartPhase_plus hn hm hθ w
  have hsgn := (deriv_pvChartPhase_snd_plus hm hθ w).2
  have haux := nearChart_pole_asymp_aux hn hm f hθ w w hχ_cd hχ_supp hχ_zero
    (fun γ hγ ↦ le_trans (hcap γ hγ) (le_abs_self _))
    (by rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]; norm_num)
    (critXiMinus m θ) hnorm (by rw [energyFactor_def, hrad])
    (fun ξ γ hγ ↦ fderiv_chartPhase_eq_zero_iff_plus hm hθ w ξ hγ)
    hhess.1 hhess.2.1 (chartPhase_crit_plus hm hθ w) hsgn hhess.2.2
  refine haux.congr' (Eventually.of_forall fun s ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  congr 2
  rw [asymptoticCoeffMinus_def]
  have hsig_eq : Complex.I * ((Real.pi * ((((n : ℤ) - 1 - (d : ℤ) : ℤ) : ℝ)) / 4 : ℝ) : ℂ) =
      -Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ) + 1) / 4 : ℝ) : ℂ) := by push_cast; ring
  have hphase_eq : Complex.I * ((s * (-m * Real.sqrt (1 - ‖θ‖ ^ 2)) : ℝ) : ℂ) =
      -Complex.I * ((s * m * Real.sqrt (1 - ‖θ‖ ^ 2) : ℝ) : ℂ) := by push_cast; ring
  have hxi_eq : critXiMinus m θ = (m / Real.sqrt (1 - ‖θ‖ ^ 2)) • θ := critXiMinus_def m θ
  rw [hsig_eq, hphase_eq, hxi_eq]
  simp only [Pi.zero_apply, Int.cast_one, one_mul, zero_add]

/-- Stationary-phase asymptotic expansion of the local chart integral around the pole $-w$,
contributing the forward-branch amplitude `asymptoticCoeffPlus m f 0 θ w` with oscillatory
phase $e^{i s m \sqrt{1 - \|\theta\|^2}}$. -/
theorem nearChart_minus_asymp {d n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m)
    (f : 𝓢(SpacetimeVec d n, ℂ)) {θ : SpaceVec d} (hθ : ‖θ‖ < 1)
    (w : sphere (0 : TimeVec n) 1) {χ : SphereTangent n (-w) → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_supp : tsupport χ ⊆ ball (0 : SphereTangent n (-w)) (7 / 8))
    (hχ_zero : χ 0 = 1)
    (hcap : ∀ γ ∈ tsupport χ,
      1 - (1 - ‖θ‖) / 16 ≤
        ⟪((-w : sphere (0 : TimeVec n) 1) : TimeVec n), (sphereGraphPt (-w) γ : TimeVec n)⟫_ℝ) :
    (fun s : ℝ ↦
      ((2 * Real.pi : ℝ) : ℂ) ^ (-((d + n : ℤ))) *
          nearChartPrincipalValue hm f θ w (-w) hχ_cd hχ_supp s -
        ((s : ℂ) ^ (-(((d : ℂ) + (n : ℂ) - 1) / 2))) *
          (asymptoticCoeffPlus m f 0 θ w *
            Complex.exp (Complex.I * ((s * m * Real.sqrt (1 - ‖θ‖ ^ 2) : ℝ) : ℂ)))) =O[atTop]
      (fun s : ℝ ↦ s ^ (-(((d : ℝ) + (n : ℝ) + 1) / 2))) := by
  have ha : 0 < 1 - ‖θ‖ ^ 2 := by nlinarith [norm_nonneg θ]
  have hrad := sqrt_critXiPlus_sq_add_m_sq hm hθ
  have hnorm : ‖critXiPlus m θ‖ ^ 2 + m ^ 2 = m ^ 2 / (1 - ‖θ‖ ^ 2) := by
    have hsq := congrArg (· ^ 2) hrad
    rw [Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt ha.le] at hsq
    exact hsq
  have hhess := hessian_chartPhase_minus hn hm hθ w
  have hsgn := (deriv_pvChartPhase_snd_minus hm hθ w).2
  have hcap_abs : ∀ γ ∈ tsupport χ,
      1 - (1 - ‖θ‖) / 16 ≤ |⟪(w : TimeVec n), (sphereGraphPt (-w) γ : TimeVec n)⟫_ℝ| := by
    intro γ hγ
    have h0 := hcap γ hγ
    rw [show ((-w : sphere (0 : TimeVec n) 1) : TimeVec n) = -(w : TimeVec n) from rfl,
      inner_neg_left] at h0
    exact le_trans h0 (neg_le_abs _)
  have haux := nearChart_pole_asymp_aux hn hm f hθ w (-w) hχ_cd hχ_supp hχ_zero
    hcap_abs
    (by
      rw [show ((-w : sphere (0 : TimeVec n) 1) : TimeVec n) = -(w : TimeVec n) from rfl,
        inner_neg_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
      norm_num)
    (critXiPlus m θ) hnorm (by rw [energyFactor_def, hrad])
    (fun ξ γ hγ ↦ fderiv_chartPhase_eq_zero_iff_minus hm hθ w ξ hγ)
    hhess.1 hhess.2.1 (chartPhase_crit_minus hm hθ w) hsgn hhess.2.2
  refine haux.congr' (Eventually.of_forall fun s ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  congr 2
  rw [asymptoticCoeffPlus_def]
  have hsig_eq : ((Real.pi * ((((d : ℤ) - (n : ℤ) + 1 : ℤ) : ℝ)) / 4 : ℝ) : ℂ) =
      ((Real.pi * ((d : ℝ) - (n : ℝ) + 1) / 4 : ℝ) : ℂ) := by push_cast; ring
  have hphase_eq : Complex.I * ((s * (m * Real.sqrt (1 - ‖θ‖ ^ 2)) : ℝ) : ℂ) =
      Complex.I * ((s * m * Real.sqrt (1 - ‖θ‖ ^ 2) : ℝ) : ℂ) := by push_cast; ring
  have hxi_eq : critXiPlus m θ = (-m / Real.sqrt (1 - ‖θ‖ ^ 2)) • θ := critXiPlus_def m θ
  have hu_eq : (m / Real.sqrt (1 - ‖θ‖ ^ 2)) • ((-w : sphere (0 : TimeVec n) 1) : TimeVec n) =
      (-m / Real.sqrt (1 - ‖θ‖ ^ 2)) • (w : TimeVec n) := by
    rw [show ((-w : sphere (0 : TimeVec n) 1) : TimeVec n) = -(w : TimeVec n) from rfl,
      smul_neg, ← neg_smul, neg_div]
  rw [hsig_eq, hphase_eq, hxi_eq, hu_eq]
  simp only [Pi.zero_apply, Int.cast_neg, Int.cast_one, neg_mul, one_mul, zero_sub]

end PoleChartStationaryPhase

end Papers.arxiv_2210_17413
