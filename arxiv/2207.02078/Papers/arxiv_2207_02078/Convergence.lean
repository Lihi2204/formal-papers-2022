module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conor McMeel and Panos Parpas,
   "Uncertainty quantification for subgradient descent, with applications to relaxations of
   discrete problems", arXiv:2207.02078 (v1), https://arxiv.org/abs/2207.02078. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_02078.FixedLevelCounterexamples
public import Papers.arxiv_2207_02078.SubmodularMinCut

import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Truncation Remainder and Overall RSG Convergence

Truncation remainder bounds and overall restarted subgradient (RSG) convergence for McMeel and
Parpas (`arXiv:2207.02078v1`, Sections 4.2, 4.3, and Appendix B), together with errata
counterexamples and a joint intended-domain `Lp` witness:

1. **Truncation remainder convergence (`lemma::LinConvRemainder`)**: Lipschitz expected-objective
   gap bounds `expectedObj_truncOpt_sub_le_lipschitz`, `expectedObj_truncOpt_sub_le_lipschitz_univ`,
   `expectedObj_truncOpt_sub_le_infDist`, and iterate error `norm_truncSubgrad_sub_truncOpt_le`
   under a linear local error bound, plus counterexamples `not_linConvRemainder_sq_norm`,
   `not_linConvRemainder_l2_norm`, and `not_linConvRemainder_iterate_rate`.
2. **Overall RSG convergence (`theorem::mainresult`)**: `mainresult_fixed_inner_det`,
   `stronglyMeasurable_rsgFixedLoop`, `mainresult_fixed_inner_stoch_repaired`,
   `mainresult_varying_inner`, and the lifted stochastic counterexample
   `not_mainresult_of_theorem_subgradientfixed_counterexample`.
3. **Joint intended-domain witness**: `exists_joint_nonvacuous_bool_rsg_witness` simultaneously
   verifies every hypothesis of fixed-level and outer RSG convergence on the non-smooth 2D `Lp`
   space over `(Bool, uniformOn univ)`.

## Main declarations

- `Papers.arxiv_2207_02078.expectedObj_truncOpt_sub_le_lipschitz`,
  `Papers.arxiv_2207_02078.expectedObj_truncOpt_sub_le_lipschitz_univ`,
  `Papers.arxiv_2207_02078.expectedObj_truncOpt_sub_le_infDist`,
  `Papers.arxiv_2207_02078.norm_truncSubgrad_sub_truncOpt_le`,
  `Papers.arxiv_2207_02078.not_linConvRemainder_sq_norm`,
  `Papers.arxiv_2207_02078.not_linConvRemainder_l2_norm`,
  `Papers.arxiv_2207_02078.not_linConvRemainder_iterate_rate`
- `Papers.arxiv_2207_02078.mainresult_fixed_inner_det`,
  `Papers.arxiv_2207_02078.stronglyMeasurable_rsgFixedLoop`,
  `Papers.arxiv_2207_02078.mainresult_fixed_inner_stoch_repaired`,
  `Papers.arxiv_2207_02078.mainresult_varying_inner`,
  `Papers.arxiv_2207_02078.not_mainresult_of_theorem_subgradientfixed_counterexample`
- `Papers.arxiv_2207_02078.exists_joint_nonvacuous_bool_rsg_witness`

## Source correspondence

Anchored to `UQSubTex.tex` (`arXiv:2207.02078v1`):
- Section 4.2 (`\label{lemma::LinConvRemainder}`, lines 408–426):
  `expectedObj_truncOpt_sub_le_lipschitz`, `expectedObj_truncOpt_sub_le_lipschitz_univ`,
  `expectedObj_truncOpt_sub_le_infDist`, `norm_truncSubgrad_sub_truncOpt_le`,
  `not_linConvRemainder_sq_norm`, `not_linConvRemainder_l2_norm`,
  `not_linConvRemainder_iterate_rate`.
- Section 4.3 (`\label{theorem::mainresult}`, lines 435–439; Appendix B, lines 820–837):
  `mainresult_fixed_inner_det`, `mainresult_fixed_inner_stoch_repaired`,
  `mainresult_varying_inner`, `not_mainresult_of_theorem_subgradientfixed_counterexample`.

## Formalization Notes

- Section 4.2 (`lemma::LinConvRemainder`, lines 408–426): the printed squared remainder
  `‖f(x*_m) - f(x*)‖_π ≤ L * ‖R_m‖^2` and the `L^2(π)` norm of `f(x*_m) - f(x*)` exceed
  `L * ‖R_m‖^2` (`not_linConvRemainder_sq_norm`) and even `L * ‖R_m‖`
  (`not_linConvRemainder_l2_norm`), while `‖P_m(x*) - x*_m‖` can be arbitrarily large compared
  to `‖R_m‖` without a linear error bound (`not_linConvRemainder_iterate_rate`). The proof
  establishes `0 ≤ E[f(x*_m) - f(x*)] ≤ L * ‖R_m‖` (`expectedObj_truncOpt_sub_le_lipschitz`),
  and `‖P_m(x*) - x*_m‖ ≤ (L / κ) * ‖R_m‖` under a linear error bound and unique minimizer
  (`norm_truncSubgrad_sub_truncOpt_le`).
- Section 4.3 (`theorem::mainresult`, lines 435–439): requires `ε₁ ≤ ε` to combine
  `2 * ε + ε₁` into `3 * ε`, uses `t ≥ 4 * α^2 * G^2 / ρ^2` for deterministic varying
  inner-stage domains (`mainresult_varying_inner`), and in the multi-stage stochastic regime
  scales `t` by `2 * ε₀ / ε` (`mainresult_fixed_inner_stoch_repaired`) because the un-enlarged `t`
  fails (`not_mainresult_of_theorem_subgradientfixed_counterexample`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2207_02078

section TruncationRemainder

variable {Θ E : Type*} [MeasurableSpace Θ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

omit [CompleteSpace E] in
/-- **Lipschitz truncation remainder gap** (`lemma::LinConvRemainder`): when
`truncSubgrad V x* ∈ Ω`, the truncated optimal expected objective satisfies
`0 ≤ expectedObj π f xOptV - expectedObj π f xStar ≤ L * ‖xStar - truncSubgrad V xStar‖`. -/
theorem expectedObj_truncOpt_sub_le_lipschitz {π : Measure Θ} [IsProbabilityMeasure π]
    {f : E → Θ → ℝ} {L : ℝ} {Ω : Set (Lp E 2 π)} (V : Submodule ℝ (Lp E 2 π)) [CompleteSpace V]
    (hlip : IsL2Lipschitz π f L) (hint : ∀ x : Lp E 2 π, Integrable (fun θ ↦ f (x θ) θ) π)
    (hbdd : BddBelow (expectedObj π f '' Ω)) {xStar xOptV : Lp E 2 π}
    (hxStar : xStar ∈ optSet (expectedObj π f) Ω)
    (hxOptV : xOptV ∈ optSet (expectedObj π f) (truncConstraint Ω V))
    (hproj_mem : truncSubgrad V xStar ∈ Ω) :
    0 ≤ expectedObj π f xOptV - expectedObj π f xStar ∧
      expectedObj π f xOptV - expectedObj π f xStar ≤ L * ‖xStar - truncSubgrad V xStar‖ := by
  have hxOpt_ge : expectedObj π f xStar ≤ expectedObj π f xOptV := by
    rw [hxStar.2]
    exact optVal_le_of_mem hbdd hxOptV.1.1
  have hbdd_trunc : BddBelow (expectedObj π f '' truncConstraint Ω V) :=
    hbdd.mono (image_mono fun _ hx ↦ hx.1)
  have hxOpt_le : expectedObj π f xOptV ≤ expectedObj π f (truncSubgrad V xStar) := by
    rw [hxOptV.2]
    exact optVal_le_of_mem hbdd_trunc ⟨hproj_mem, truncSubgrad_mem V xStar⟩
  have hlip_le : expectedObj π f (truncSubgrad V xStar) - expectedObj π f xStar ≤
      L * ‖xStar - truncSubgrad V xStar‖ := by
    calc expectedObj π f (truncSubgrad V xStar) - expectedObj π f xStar
        ≤ |expectedObj π f (truncSubgrad V xStar) - expectedObj π f xStar| := le_abs_self _
      _ ≤ L * ‖truncSubgrad V xStar - xStar‖ :=
          abs_expectedObj_sub_le_of_isL2Lipschitz hlip hint _ _
      _ = L * ‖xStar - truncSubgrad V xStar‖ := by rw [norm_sub_rev]
  exact ⟨sub_nonneg.mpr hxOpt_ge, (sub_le_sub_right hxOpt_le _).trans hlip_le⟩

omit [CompleteSpace E] in
/-- Unconstrained specialization of `expectedObj_truncOpt_sub_le_lipschitz` (`Ω = univ`). -/
theorem expectedObj_truncOpt_sub_le_lipschitz_univ {π : Measure Θ} [IsProbabilityMeasure π]
    {f : E → Θ → ℝ} {L : ℝ} (V : Submodule ℝ (Lp E 2 π)) [CompleteSpace V]
    (hlip : IsL2Lipschitz π f L) (hint : ∀ x : Lp E 2 π, Integrable (fun θ ↦ f (x θ) θ) π)
    (hbdd : BddBelow (expectedObj π f '' (univ : Set (Lp E 2 π)))) {xStar xOptV : Lp E 2 π}
    (hxStar : xStar ∈ optSet (expectedObj π f) univ)
    (hxOptV : xOptV ∈ optSet (expectedObj π f) (V : Set (Lp E 2 π))) :
    0 ≤ expectedObj π f xOptV - expectedObj π f xStar ∧
      expectedObj π f xOptV - expectedObj π f xStar ≤ L * ‖xStar - truncSubgrad V xStar‖ :=
  expectedObj_truncOpt_sub_le_lipschitz V hlip hint hbdd hxStar
    (by simpa only [truncConstraint_def, univ_inter] using hxOptV) (mem_univ _)

omit [CompleteSpace E] in
/-- Constrained truncation remainder bound via `Metric.infDist xStar (truncConstraint Ω V)`. -/
theorem expectedObj_truncOpt_sub_le_infDist {π : Measure Θ} [IsProbabilityMeasure π]
    {f : E → Θ → ℝ} {L : ℝ} {Ω : Set (Lp E 2 π)} (V : Submodule ℝ (Lp E 2 π))
    (hlip : IsL2Lipschitz π f L) (hint : ∀ x : Lp E 2 π, Integrable (fun θ ↦ f (x θ) θ) π)
    (hbdd : BddBelow (expectedObj π f '' Ω)) (hne : (truncConstraint Ω V).Nonempty)
    {xStar xOptV : Lp E 2 π} (hxStar : xStar ∈ optSet (expectedObj π f) Ω)
    (hxOptV : xOptV ∈ optSet (expectedObj π f) (truncConstraint Ω V)) :
    0 ≤ expectedObj π f xOptV - expectedObj π f xStar ∧
      expectedObj π f xOptV - expectedObj π f xStar ≤
        L * Metric.infDist xStar (truncConstraint Ω V) := by
  have hxOpt_ge : expectedObj π f xStar ≤ expectedObj π f xOptV := by
    rw [hxStar.2]
    exact optVal_le_of_mem hbdd hxOptV.1.1
  have hbdd_trunc : BddBelow (expectedObj π f '' truncConstraint Ω V) :=
    hbdd.mono (image_mono fun _ hx ↦ hx.1)
  have hpt : ∀ y ∈ truncConstraint Ω V,
      expectedObj π f xOptV - expectedObj π f xStar ≤ L * dist xStar y := by
    intro y hy
    have h1 : expectedObj π f xOptV ≤ expectedObj π f y := by
      rw [hxOptV.2]
      exact optVal_le_of_mem hbdd_trunc hy
    have h2 : expectedObj π f y - expectedObj π f xStar ≤ L * ‖y - xStar‖ :=
      (le_abs_self _).trans (abs_expectedObj_sub_le_of_isL2Lipschitz hlip hint y xStar)
    simpa [dist_eq_norm, norm_sub_rev] using (sub_le_sub_right h1 _).trans h2
  refine ⟨sub_nonneg.mpr hxOpt_ge, ?_⟩
  rcases eq_or_lt_of_le hlip.1 with hL0 | hL_pos
  · obtain ⟨y₀, hy₀⟩ := hne
    simpa [← hL0] using hpt y₀ hy₀
  · have hdiv : (expectedObj π f xOptV - expectedObj π f xStar) / L ≤
        Metric.infDist xStar (truncConstraint Ω V) :=
      (Metric.le_infDist hne).mpr fun y hy ↦ (div_le_iff₀' hL_pos).mpr (hpt y hy)
    exact (div_le_iff₀' hL_pos).mp hdiv

omit [CompleteSpace E] in
/-- **Iterate rate under linear error bound (`lemma::LinConvRemainder`)**: when `expectedObj π f`
satisfies `HasLocalErrorBound (expectedObj π f) Ω ε (1 / κ) 1` with unique minimizer `xStar` and
`L * ‖xStar - truncSubgrad V xStar‖ ≤ ε`, the projected-optimum discrepancy satisfies
`‖truncSubgrad V xStar - xOptV‖ ≤ (L / κ) * ‖xStar - truncSubgrad V xStar‖`. -/
theorem norm_truncSubgrad_sub_truncOpt_le {π : Measure Θ} [IsProbabilityMeasure π]
    {f : E → Θ → ℝ} {L ε κ : ℝ} {Ω : Set (Lp E 2 π)} (V : Submodule ℝ (Lp E 2 π))
    [CompleteSpace V] (hlip : IsL2Lipschitz π f L)
    (hint : ∀ x : Lp E 2 π, Integrable (fun θ ↦ f (x θ) θ) π)
    (hbdd : BddBelow (expectedObj π f '' Ω)) (hκ : 0 < κ)
    (heb : HasLocalErrorBound (expectedObj π f) Ω ε (1 / κ) 1) {xStar xOptV : Lp E 2 π}
    (hopt_uniq : optSet (expectedObj π f) Ω = {xStar})
    (hxOptV : xOptV ∈ optSet (expectedObj π f) (truncConstraint Ω V))
    (hproj_mem : truncSubgrad V xStar ∈ Ω)
    (hrem_le : L * ‖xStar - truncSubgrad V xStar‖ ≤ ε) :
    ‖truncSubgrad V xStar - xOptV‖ ≤ (L / κ) * ‖xStar - truncSubgrad V xStar‖ := by
  have hxStar : xStar ∈ optSet (expectedObj π f) Ω := by rw [hopt_uniq]; exact mem_singleton xStar
  have hgap := expectedObj_truncOpt_sub_le_lipschitz V hlip hint hbdd hxStar hxOptV hproj_mem
  have hinf_eq : sInf (expectedObj π f '' Ω) = expectedObj π f xStar := by
    rw [← optVal_def, hxStar.2]
  have hbound := heb.2.2.2 xOptV hxOptV.1.1 (by rw [hinf_eq]; exact hgap.2.trans hrem_le)
  have hopt_set_eq : {x ∈ Ω | expectedObj π f x = sInf (expectedObj π f '' Ω)} = {xStar} := by
    simpa only [← optVal_def, ← optSet_def] using hopt_uniq
  rw [hopt_set_eq, Metric.infDist_singleton, dist_eq_norm, hinf_eq, Real.rpow_one] at hbound
  have hproj_eq : truncSubgrad V xOptV = xOptV := truncSubgrad_eq_self_of_mem hxOptV.1.2
  have hdiff_proj : truncSubgrad V xStar - xOptV = truncSubgrad V (xStar - xOptV) := by
    conv_lhs => rw [← hproj_eq]
    simp only [truncSubgrad_eq_starProjection, map_sub]
  calc ‖truncSubgrad V xStar - xOptV‖
      = ‖truncSubgrad V (xStar - xOptV)‖ := by rw [hdiff_proj]
    _ ≤ ‖xStar - xOptV‖ := norm_truncSubgrad_le V (xStar - xOptV)
    _ = ‖xOptV - xStar‖ := norm_sub_rev xStar xOptV
    _ ≤ (1 / κ) * (expectedObj π f xOptV - expectedObj π f xStar) := hbound
    _ ≤ (1 / κ) * (L * ‖xStar - truncSubgrad V xStar‖) :=
        mul_le_mul_of_nonneg_left hgap.2 (by positivity)
    _ = (L / κ) * ‖xStar - truncSubgrad V xStar‖ := by ring

end TruncationRemainder

section TruncationRemainderCounterexamples

private lemma truncSubgrad_span_singleton {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (V : Submodule ℝ H) [CompleteSpace V] (v : H)
    (hV : V = Submodule.span ℝ {v}) (x : H) :
    truncSubgrad V x = (⟪x, v⟫_ℝ / ‖v‖ ^ 2) • v := by
  rw [truncSubgrad_eq_starProjection]
  by_cases hv : v = 0
  · subst hv
    have hbot : V = ⊥ := hV.trans (by simp)
    subst hbot; simp
  · have hmem : ((⟪x, v⟫_ℝ / ‖v‖ ^ 2) • v) ∈ V := by
      rw [hV]; exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton v))
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun w hw ↦ ?_
    rw [hV] at hw
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hu hww ↦ by rw [inner_add_right, hu, hww, add_zero])
      (fun _ _ _ hu ↦ by rw [real_inner_smul_right, hu, mul_zero]) hw
    rintro _ rfl
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)), sub_self]

private lemma eq_everywhere_of_ae_uniformOn_fin {ι : Type*} [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] [Finite ι] {g₁ g₂ : ι → ℝ}
    (hae : g₁ =ᵐ[uniformOn (univ : Set ι)] g₂) (i : ι) : g₁ i = g₂ i := by
  let _ := Fintype.ofFinite ι
  have hpos : 0 < uniformOn (univ : Set ι) {i} := by
    rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]; simp
  by_contra hne
  have hnull : uniformOn (univ : Set ι) {j : ι | g₁ j ≠ g₂ j} = 0 := hae
  exact hpos.ne'
    (nonpos_iff_eq_zero.mp ((measure_mono (singleton_subset_iff.mpr hne)).trans_eq hnull))

private lemma isL2Lipschitz_one_uniformOn {ι : Type*} [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] [Finite ι] (f : ℝ → ι → ℝ)
    (hf : ∀ θ u v, |f u θ - f v θ| ≤ |u - v|) :
    IsL2Lipschitz (uniformOn (univ : Set ι)) f 1 := by
  let _ := Fintype.ofFinite ι
  let π := uniformOn (univ : Set ι)
  have hint : ∀ g : ι → ℝ, Integrable g π := fun g ↦ by
    have h := Finset.integrable_uniformOn_finset (Finset.univ : Finset ι) g
    rwa [Finset.coe_univ] at h
  refine ⟨zero_le_one, fun x₁ x₂ ↦ ⟨(memLp_two_iff_integrable_sq
    Measurable.of_discrete.aestronglyMeasurable).mpr (hint _), ?_⟩⟩
  have hae : (fun θ ↦ (f (x₁ θ) θ - f (x₂ θ) θ) ^ 2) ≤ᵐ[π] fun θ ↦ ‖(x₁ - x₂ : Lp ℝ 2 π) θ‖ ^ 2 :=
    by
      filter_upwards [Lp.coeFn_sub x₁ x₂] with θ hθ
      have h1 : |f (x₁ θ) θ - f (x₂ θ) θ| ≤ |x₁ θ - x₂ θ| := hf θ (x₁ θ) (x₂ θ)
      have hsq : (f (x₁ θ) θ - f (x₂ θ) θ) ^ 2 ≤ (x₁ θ - x₂ θ) ^ 2 := by
        rw [← sq_abs, ← sq_abs (x₁ θ - x₂ θ)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [hθ, Pi.sub_apply]
      simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hnorm_sq : ‖x₁ - x₂‖ ^ 2 = ∫ θ, ‖(x₁ - x₂ : Lp ℝ 2 π) θ‖ ^ 2 ∂π := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun θ ↦ real_inner_self_eq_norm_sq _)
  have hint_rhs : Integrable (fun θ ↦ ‖(x₁ - x₂ : Lp ℝ 2 π) θ‖ ^ 2) π :=
    (L2.integrable_inner (𝕜 := ℝ) (x₁ - x₂) (x₁ - x₂)).congr
      (Eventually.of_forall fun θ ↦ real_inner_self_eq_norm_sq _)
  rw [one_pow, one_mul, hnorm_sq]
  exact integral_mono_ae (hint _) hint_rhs hae

private lemma optVal_expectedObj_eq_zero_of_nonneg {Θ : Type*} [MeasurableSpace Θ]
    {π : Measure Θ} {f : ℝ → Θ → ℝ} {xStar : Lp ℝ 2 π}
    (hnn : ∀ x : Lp ℝ 2 π, 0 ≤ expectedObj π f x) (hxStar : expectedObj π f xStar = 0) :
    optVal (expectedObj π f) univ = 0 :=
  le_antisymm
    (by
      rw [← hxStar]
      exact optVal_le_of_mem ⟨0, forall_mem_image.mpr fun x _ ↦ hnn x⟩ (mem_univ xStar))
    (le_csInf ⟨expectedObj π f xStar, mem_image_of_mem _ (mem_univ xStar)⟩
      (forall_mem_image.mpr fun x _ ↦ hnn x))

private lemma convexOn_abs_sub (c : ℝ) : ConvexOn ℝ univ (fun u : ℝ ↦ |u - c|) :=
  (show (fun u : ℝ ↦ |u - c|) = (norm : ℝ → ℝ) ∘ (fun u : ℝ ↦ u - c) by ext; simp) ▸
    convexOn_univ_norm.comp_affineMap (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ c)

/-- **Counterexample to the squared remainder bound (`lemma::LinConvRemainder`)**: on
`(Bool, fairCoin)` with `f(u, θ) = |u - (if θ then 1/2 else -1/2)|`, `L = 1`, and constant
subspace `V = span {1}`, both `expectedObj π f xOptV - expectedObj π f xStar = 1 / 2` and the
`L²(π)` norm `‖f(xOptV) - f(xStar)‖_π = 1 / 2` strictly exceed `L * ‖R_m‖ ^ 2 = 1 / 4`. -/
theorem not_linConvRemainder_sq_norm :
    ∃ (π : Measure Bool) (_ : IsProbabilityMeasure π) (f : ℝ → Bool → ℝ)
      (V : Submodule ℝ (Lp ℝ 2 π)) (_ : CompleteSpace V) (xStar xOptV : Lp ℝ 2 π),
      IsL2Lipschitz π f 1 ∧ (∀ θ : Bool, ConvexOn ℝ univ (fun u ↦ f u θ)) ∧
      xStar ∈ optSet (expectedObj π f) univ ∧
      xOptV ∈ optSet (expectedObj π f) (V : Set (Lp ℝ 2 π)) ∧
      1 * ‖xStar - truncSubgrad V xStar‖ ^ 2 < expectedObj π f xOptV - expectedObj π f xStar ∧
      1 * ‖xStar - truncSubgrad V xStar‖ ^ 2 <
        Real.sqrt (∫ θ, (f (xOptV θ) θ - f (xStar θ) θ) ^ 2 ∂π) := by
  let π : Measure Bool := uniformOn (univ : Set Bool)
  have hprob : IsProbabilityMeasure π := isProbabilityMeasure_uniformOn finite_univ univ_nonempty
  let c : Bool → ℝ := fun θ ↦ if θ then 1 / 2 else -1 / 2
  let f : ℝ → Bool → ℝ := fun u θ ↦ |u - c θ|
  have hint_eval : ∀ g : Bool → ℝ, ∫ θ, g θ ∂π = (g true + g false) / 2 := fun g ↦ by
    have h := TauCeti.Probability.integral_uniformOn_univ (α := Bool) g
    change ∫ θ, g θ ∂π = (Fintype.card Bool : ℝ)⁻¹ • ∑ x : Bool, g x at h; rw [h]; simp; ring
  let b₀ : Lp ℝ 2 π := Lp.const 2 π (1 : ℝ)
  have hc_mem : MemLp c 2 π := MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
    (Eventually.of_forall fun θ ↦ by cases θ <;> norm_num [c])
  let xStar : Lp ℝ 2 π := hc_mem.toLp c
  let V : Submodule ℝ (Lp ℝ 2 π) := Submodule.span ℝ {b₀}
  have hV_comp : CompleteSpace V := (FiniteDimensional.span_of_finite ℝ
    (Set.finite_singleton b₀)).completeSpace ℝ V
  have hb₀_pt := eq_everywhere_of_ae_uniformOn_fin (Lp.coeFn_const 2 π (1 : ℝ))
  have hxStar_pt := eq_everywhere_of_ae_uniformOn_fin hc_mem.coeFn_toLp
  have h0_pt := eq_everywhere_of_ae_uniformOn_fin (Lp.coeFn_zero ℝ 2 π)
  have hsmul_pt : ∀ (a : ℝ) (x : Lp ℝ 2 π) (θ : Bool), (a • x : Lp ℝ 2 π) θ = a * x θ :=
    fun a x ↦ eq_everywhere_of_ae_uniformOn_fin (Lp.coeFn_smul a x)
  have hnorm_sq : ∀ z : Lp ℝ 2 π, ‖z‖ ^ 2 = ((z true) ^ 2 + (z false) ^ 2) / 2 := fun z ↦ by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, hint_eval]; simp [sq]
  have hlip : IsL2Lipschitz π f 1 := isL2Lipschitz_one_uniformOn f
    fun θ u v ↦ by simpa [f] using abs_abs_sub_abs_le_abs_sub (u - c θ) (v - c θ)
  have hexp : ∀ x : Lp ℝ 2 π, expectedObj π f x = (|x true - 1 / 2| + |x false + 1 / 2|) / 2 :=
    fun x ↦ by rw [expectedObj_def, hint_eval]; simp [f, c]; ring_nf
  have hxStar_zero : expectedObj π f xStar = 0 := by
    rw [hexp xStar, hxStar_pt true, hxStar_pt false]; simp [c]; norm_num
  have hopt_val : optVal (expectedObj π f) univ = 0 :=
    optVal_expectedObj_eq_zero_of_nonneg (fun x ↦ by rw [hexp]; positivity) hxStar_zero
  have hopt_V_val : optVal (expectedObj π f) (V : Set (Lp ℝ 2 π)) = 1 / 2 := by
    have hval0 : expectedObj π f 0 = 1 / 2 := by
      rw [hexp 0, h0_pt true, h0_pt false]; norm_num
    refine le_antisymm ?_ ?_
    · rw [← hval0]
      exact optVal_le_of_mem ⟨0, forall_mem_image.mpr fun _ _ ↦ by rw [hexp]; positivity⟩
        V.zero_mem
    · refine le_csInf ⟨expectedObj π f 0, mem_image_of_mem _ V.zero_mem⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [hexp, hsmul_pt, hsmul_pt, hb₀_pt true, hb₀_pt false]
      simp only [Function.const_apply, mul_one]
      linarith [le_abs_self (r + 1 / 2), neg_le_abs (r - 1 / 2)]
  have hinner0 : ⟪xStar, b₀⟫_ℝ = 0 := by
    rw [L2.inner_def, hint_eval, hxStar_pt true, hxStar_pt false, hb₀_pt true, hb₀_pt false]
    norm_num [c]
  have hproj0 : truncSubgrad V xStar = 0 := by
    rw [truncSubgrad_span_singleton V b₀ rfl xStar, hinner0, zero_div, zero_smul]
  have hR_sq : ‖xStar - truncSubgrad V xStar‖ ^ 2 = 1 / 4 := by
    rw [hproj0, sub_zero, hnorm_sq, hxStar_pt true, hxStar_pt false]; simp [c]; norm_num
  have hl2 : Real.sqrt (∫ θ, (f ((0 : Lp ℝ 2 π) θ) θ - f (xStar θ) θ) ^ 2 ∂π) = 1 / 2 := by
    rw [hint_eval, h0_pt true, h0_pt false, hxStar_pt true, hxStar_pt false]
    dsimp only [Pi.zero_apply]
    have h4 : ((f 0 true - f (c true) true) ^ 2 + (f 0 false - f (c false) false) ^ 2) / 2 =
        (1 / 2 : ℝ) ^ 2 := by norm_num [f, c]
    rw [h4, Real.sqrt_sq (by norm_num)]
  refine ⟨π, hprob, f, V, hV_comp, xStar, 0, hlip, fun θ ↦ convexOn_abs_sub (c θ),
    ⟨mem_univ _, hxStar_zero.trans hopt_val.symm⟩,
    ⟨V.zero_mem, by rw [hexp 0, h0_pt true, h0_pt false, hopt_V_val]; norm_num⟩, ?_, ?_⟩
  · rw [hR_sq, hxStar_zero, sub_zero, hexp 0, h0_pt true, h0_pt false]; norm_num
  · rw [hR_sq, hl2]; norm_num

/-- **Counterexample to the first-power `L²(π)` objective norm (`lemma::LinConvRemainder`)**:
on `(Fin 3, uniformOn univ)` with `xStar = (0, 0, 1)`, `f(u, θ) = |u - xStar θ|`, `L = 1`, and
constant subspace `V = span {1}`, `xOptV = 0` gives
`L * ‖R_m‖ = √2 / 3 < 1 / √3 = ‖f(xOptV) - f(x*)‖_π`. -/
theorem not_linConvRemainder_l2_norm :
    ∃ (π : Measure (Fin 3)) (_ : IsProbabilityMeasure π) (f : ℝ → Fin 3 → ℝ)
      (V : Submodule ℝ (Lp ℝ 2 π)) (_ : CompleteSpace V) (xStar xOptV : Lp ℝ 2 π),
      IsL2Lipschitz π f 1 ∧ (∀ θ : Fin 3, ConvexOn ℝ univ (fun u ↦ f u θ)) ∧
      xStar ∈ optSet (expectedObj π f) univ ∧
      xOptV ∈ optSet (expectedObj π f) (V : Set (Lp ℝ 2 π)) ∧
      1 * ‖xStar - truncSubgrad V xStar‖ <
        Real.sqrt (∫ θ, (f (xOptV θ) θ - f (xStar θ) θ) ^ 2 ∂π) := by
  let π : Measure (Fin 3) := uniformOn (univ : Set (Fin 3))
  have hprob : IsProbabilityMeasure π := isProbabilityMeasure_uniformOn finite_univ univ_nonempty
  let c : Fin 3 → ℝ := fun θ ↦ if θ = 2 then 1 else 0
  let f : ℝ → Fin 3 → ℝ := fun u θ ↦ |u - c θ|
  have hint_eval : ∀ g : Fin 3 → ℝ, ∫ θ, g θ ∂π = (g 0 + g 1 + g 2) / 3 := fun g ↦ by
    have h := TauCeti.Probability.integral_uniformOn_univ (α := Fin 3) g
    change ∫ θ, g θ ∂π = (Fintype.card (Fin 3) : ℝ)⁻¹ • ∑ x : Fin 3, g x at h
    rw [h, Fin.sum_univ_three]; simp; ring
  let b₀ : Lp ℝ 2 π := Lp.const 2 π (1 : ℝ)
  have hc_mem : MemLp c 2 π := MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
    (Eventually.of_forall fun θ ↦ by fin_cases θ <;> norm_num [c])
  let xStar : Lp ℝ 2 π := hc_mem.toLp c
  let V : Submodule ℝ (Lp ℝ 2 π) := Submodule.span ℝ {b₀}
  have hV_comp : CompleteSpace V := (FiniteDimensional.span_of_finite ℝ
    (Set.finite_singleton b₀)).completeSpace ℝ V
  have hb₀_pt := eq_everywhere_of_ae_uniformOn_fin (Lp.coeFn_const 2 π (1 : ℝ))
  have hxStar_pt := eq_everywhere_of_ae_uniformOn_fin hc_mem.coeFn_toLp
  have h0_pt := eq_everywhere_of_ae_uniformOn_fin (Lp.coeFn_zero ℝ 2 π)
  have hsub_pt : ∀ x₁ x₂ : Lp ℝ 2 π, ∀ θ : Fin 3, (x₁ - x₂ : Lp ℝ 2 π) θ = x₁ θ - x₂ θ :=
    fun x₁ x₂ ↦ eq_everywhere_of_ae_uniformOn_fin (Lp.coeFn_sub x₁ x₂)
  have hsmul_pt : ∀ (a : ℝ) (x : Lp ℝ 2 π) (θ : Fin 3), (a • x : Lp ℝ 2 π) θ = a * x θ :=
    fun a x ↦ eq_everywhere_of_ae_uniformOn_fin (Lp.coeFn_smul a x)
  have hnorm_sq : ∀ z : Lp ℝ 2 π, ‖z‖ ^ 2 = ((z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2) / 3 :=
    fun z ↦ by rw [← real_inner_self_eq_norm_sq, L2.inner_def, hint_eval]; simp [sq]
  have hlip : IsL2Lipschitz π f 1 := isL2Lipschitz_one_uniformOn f
    fun θ u v ↦ by simpa [f] using abs_abs_sub_abs_le_abs_sub (u - c θ) (v - c θ)
  have hexp : ∀ x : Lp ℝ 2 π, expectedObj π f x = (|x 0| + |x 1| + |x 2 - 1|) / 3 := fun x ↦ by
    rw [expectedObj_def, hint_eval]; simp [f, c]
  have hxStar_zero : expectedObj π f xStar = 0 := by
    rw [hexp xStar, hxStar_pt 0, hxStar_pt 1, hxStar_pt 2]; simp [c]
  have hopt_val : optVal (expectedObj π f) univ = 0 :=
    optVal_expectedObj_eq_zero_of_nonneg (fun x ↦ by rw [hexp]; positivity) hxStar_zero
  have hopt_V_val : optVal (expectedObj π f) (V : Set (Lp ℝ 2 π)) = 1 / 3 := by
    have hval0 : expectedObj π f 0 = 1 / 3 := by
      rw [hexp 0, h0_pt 0, h0_pt 1, h0_pt 2]; norm_num
    refine le_antisymm ?_ ?_
    · rw [← hval0]
      exact optVal_le_of_mem ⟨0, forall_mem_image.mpr fun _ _ ↦ by rw [hexp]; positivity⟩
        V.zero_mem
    · refine le_csInf ⟨expectedObj π f 0, mem_image_of_mem _ V.zero_mem⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [hexp, hsmul_pt, hsmul_pt, hsmul_pt, hb₀_pt 0, hb₀_pt 1, hb₀_pt 2]
      simp only [Function.const_apply, mul_one]
      linarith [le_abs_self r, neg_le_abs (r - 1), abs_nonneg r]
  have hproj : truncSubgrad V xStar = (1 / 3 : ℝ) • b₀ := by
    rw [truncSubgrad_span_singleton V b₀ rfl xStar]
    have hnorm1 : ‖b₀‖ ^ 2 = 1 := by
      rw [hnorm_sq, hb₀_pt 0, hb₀_pt 1, hb₀_pt 2]; norm_num
    have hinn : ⟪xStar, b₀⟫_ℝ = 1 / 3 := by
      rw [L2.inner_def, hint_eval, hxStar_pt 0, hxStar_pt 1, hxStar_pt 2,
        hb₀_pt 0, hb₀_pt 1, hb₀_pt 2]
      norm_num [c]
    rw [hinn, hnorm1, div_one]
  have hR_sq : (1 * ‖xStar - truncSubgrad V xStar‖) ^ 2 = 2 / 9 := by
    rw [one_mul, hproj, hnorm_sq, hsub_pt, hsub_pt, hsub_pt, hxStar_pt 0, hxStar_pt 1, hxStar_pt 2,
      hsmul_pt, hsmul_pt, hsmul_pt, hb₀_pt 0, hb₀_pt 1, hb₀_pt 2]
    norm_num [c]
  have hl2_sq : ∫ θ, (f ((0 : Lp ℝ 2 π) θ) θ - f (xStar θ) θ) ^ 2 ∂π = 1 / 3 := by
    rw [hint_eval, h0_pt 0, h0_pt 1, h0_pt 2, hxStar_pt 0, hxStar_pt 1, hxStar_pt 2]
    norm_num [f, c]
  refine ⟨π, hprob, f, V, hV_comp, xStar, 0, hlip, fun θ ↦ convexOn_abs_sub (c θ),
    ⟨mem_univ _, hxStar_zero.trans hopt_val.symm⟩,
    ⟨V.zero_mem, by rw [hexp 0, h0_pt 0, h0_pt 1, h0_pt 2, hopt_V_val]; norm_num⟩, ?_⟩
  rw [one_mul]
  refine (sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [Real.sq_sqrt (by rw [hl2_sq]; norm_num), hl2_sq]
  linarith [hR_sq]

/-- **Sharpness counterexample for iterate convergence (`lemma::LinConvRemainder`)**: without a
linear error bound or condition-number bound, `‖truncSubgrad V xStar - xOptV‖` can exceed
`C * ‖xStar - truncSubgrad V xStar‖` for arbitrary `C > 0` even when both `optSet` and the
truncated `optSet` are singletons. -/
theorem not_linConvRemainder_iterate_rate :
    ∀ C > (0 : ℝ), ∃ (π : Measure Bool) (_ : IsProbabilityMeasure π) (f : ℝ → Bool → ℝ)
      (V : Submodule ℝ (Lp ℝ 2 π)) (_ : CompleteSpace V) (xStar xOptV : Lp ℝ 2 π),
      IsL2Lipschitz π f 1 ∧ (∀ θ : Bool, ConvexOn ℝ univ (fun u ↦ f u θ)) ∧
      optSet (expectedObj π f) univ = {xStar} ∧
      optSet (expectedObj π f) (V : Set (Lp ℝ 2 π)) = {xOptV} ∧
      C * ‖xStar - truncSubgrad V xStar‖ < ‖truncSubgrad V xStar - xOptV‖ := by
  intro C hC_pos
  let r : ℝ := 1 / (C + 2)
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hCr_lt : C * r < 1 := by
    dsimp [r]; rw [mul_one_div, div_lt_one (by linarith)]; linarith
  let π : Measure Bool := uniformOn (univ : Set Bool)
  have hprob : IsProbabilityMeasure π := isProbabilityMeasure_uniformOn finite_univ univ_nonempty
  let f : ℝ → Bool → ℝ := fun u θ ↦ if θ then r ^ 2 * |u - 1| else |u|
  have hint_eval : ∀ g : Bool → ℝ, ∫ θ, g θ ∂π = (g true + g false) / 2 := fun g ↦ by
    have h := TauCeti.Probability.integral_uniformOn_univ (α := Bool) g
    change ∫ θ, g θ ∂π = (Fintype.card Bool : ℝ)⁻¹ • ∑ x : Bool, g x at h; rw [h]; simp; ring
  let xStarFun : Bool → ℝ := fun θ ↦ if θ then 1 else 0
  let vFun : Bool → ℝ := fun θ ↦ if θ then 1 else r
  have hxStar_mem : MemLp xStarFun 2 π :=
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (Eventually.of_forall fun θ ↦ by cases θ <;> norm_num [xStarFun])
  have hv_mem : MemLp vFun 2 π :=
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (Eventually.of_forall fun θ ↦ by
        cases θ
        · simp only [vFun, Bool.false_eq_true, ↓reduceIte, Real.norm_eq_abs, abs_of_pos hr_pos]
          exact hr_lt.le
        · norm_num [vFun])
  let xStar : Lp ℝ 2 π := hxStar_mem.toLp xStarFun
  let v : Lp ℝ 2 π := hv_mem.toLp vFun
  let V : Submodule ℝ (Lp ℝ 2 π) := Submodule.span ℝ {v}
  have hV_comp : CompleteSpace V := (FiniteDimensional.span_of_finite ℝ
    (Set.finite_singleton v)).completeSpace ℝ V
  have hb₀_pt := eq_everywhere_of_ae_uniformOn_fin (Lp.coeFn_const 2 π (1 : ℝ))
  have hxStar_pt := eq_everywhere_of_ae_uniformOn_fin hxStar_mem.coeFn_toLp
  have hv_pt := eq_everywhere_of_ae_uniformOn_fin hv_mem.coeFn_toLp
  have h0_pt := eq_everywhere_of_ae_uniformOn_fin (Lp.coeFn_zero ℝ 2 π)
  have hsub_pt : ∀ x₁ x₂ : Lp ℝ 2 π, ∀ θ : Bool, (x₁ - x₂ : Lp ℝ 2 π) θ = x₁ θ - x₂ θ :=
    fun x₁ x₂ ↦ eq_everywhere_of_ae_uniformOn_fin (Lp.coeFn_sub x₁ x₂)
  have hsmul_pt : ∀ (a : ℝ) (x : Lp ℝ 2 π) (θ : Bool), (a • x : Lp ℝ 2 π) θ = a * x θ :=
    fun a x ↦ eq_everywhere_of_ae_uniformOn_fin (Lp.coeFn_smul a x)
  have hnorm_sq : ∀ z : Lp ℝ 2 π, ‖z‖ ^ 2 = ((z true) ^ 2 + (z false) ^ 2) / 2 := fun z ↦ by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, hint_eval]; simp [sq]
  have hlip : IsL2Lipschitz π f 1 := isL2Lipschitz_one_uniformOn f fun θ u v ↦ by
    cases θ
    · simpa [f] using abs_abs_sub_abs_le_abs_sub u v
    · have hr2 : r ^ 2 ≤ 1 := by nlinarith
      simp only [f, ↓reduceIte]
      rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg r)]
      calc r ^ 2 * |(|u - 1| - |v - 1|)|
          ≤ 1 * |u - v| := mul_le_mul hr2
            (by simpa using abs_abs_sub_abs_le_abs_sub (u - 1) (v - 1))
            (abs_nonneg _) zero_le_one
        _ = |u - v| := one_mul _
  have hconv_f : ∀ θ : Bool, ConvexOn ℝ univ (fun u ↦ f u θ) := fun θ ↦ by
    cases θ
    · simpa [f] using convexOn_abs_sub 0
    · simpa [f] using (convexOn_abs_sub 1).smul (sq_nonneg r)
  have hexp : ∀ x : Lp ℝ 2 π, expectedObj π f x = (r ^ 2 * |x true - 1| + |x false|) / 2 :=
    fun x ↦ by rw [expectedObj_def, hint_eval]; simp [f]
  have hxStar_zero : expectedObj π f xStar = 0 := by
    rw [hexp xStar, hxStar_pt true, hxStar_pt false]; simp [xStarFun]
  have hopt_val : optVal (expectedObj π f) univ = 0 :=
    optVal_expectedObj_eq_zero_of_nonneg (fun x ↦ by rw [hexp]; positivity) hxStar_zero
  have hopt_uniq : optSet (expectedObj π f) univ = {xStar} := by
    ext x; simp only [mem_optSet_iff, mem_univ, true_and, hopt_val, mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hxStar_zero⟩
    rw [hexp] at hx
    have h1 : r ^ 2 * |x true - 1| = 0 := by
      linarith [mul_nonneg (sq_nonneg r) (abs_nonneg (x true - 1)), abs_nonneg (x false)]
    have h2 : |x false| = 0 := by
      linarith [mul_nonneg (sq_nonneg r) (abs_nonneg (x true - 1)), abs_nonneg (x false)]
    have hxt : x true = 1 :=
      sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (sq_pos_of_pos hr_pos).ne'))
    have hxf : x false = 0 := abs_eq_zero.mp h2
    have hdiff0 : ‖x - xStar‖ ^ 2 = 0 := by
      rw [hnorm_sq, hsub_pt x xStar true, hsub_pt x xStar false, hxStar_pt true, hxStar_pt false,
        hxt, hxf]; simp [xStarFun]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff0))
  have htri : ∀ c : ℝ, 1 - |c| ≤ |c - 1| := fun c ↦ by
    have h1 : (1 : ℝ) ≤ |c - 1| + |c| := by
      calc (1 : ℝ) = |(1 - c) + c| := by norm_num
        _ ≤ |1 - c| + |c| := abs_add_le _ _
        _ = |c - 1| + |c| := by rw [abs_sub_comm]
    linarith
  have hopt_V_val : optVal (expectedObj π f) (V : Set (Lp ℝ 2 π)) = r ^ 2 / 2 := by
    have hval0 : expectedObj π f 0 = r ^ 2 / 2 := by
      rw [hexp 0, h0_pt true, h0_pt false]; simp
    refine le_antisymm ?_ ?_
    · rw [← hval0]
      exact optVal_le_of_mem ⟨0, forall_mem_image.mpr fun _ _ ↦ by rw [hexp]; positivity⟩
        V.zero_mem
    · refine le_csInf ⟨expectedObj π f 0, mem_image_of_mem _ V.zero_mem⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [hexp, hsmul_pt, hsmul_pt, hv_pt true, hv_pt false]
      simp only [vFun, ↓reduceIte, Bool.false_eq_true, mul_one, abs_mul, abs_of_pos hr_pos]
      have hmul : r ^ 2 * (1 - |c|) ≤ r ^ 2 * |c - 1| :=
        mul_le_mul_of_nonneg_left (htri c) (sq_nonneg r)
      nlinarith [mul_nonneg (mul_pos hr_pos (sub_pos.mpr hr_lt)).le (abs_nonneg c)]
  have hopt_V_uniq : optSet (expectedObj π f) (V : Set (Lp ℝ 2 π)) = {0} := by
    ext y; simp only [mem_optSet_iff, SetLike.mem_coe, hopt_V_val, mem_singleton_iff]
    refine ⟨fun ⟨hyV, hyval⟩ ↦ ?_, fun hy0 ↦ ?_⟩
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hyV
      rw [hexp, hsmul_pt, hsmul_pt, hv_pt true, hv_pt false] at hyval
      simp only [vFun, ↓reduceIte, Bool.false_eq_true, mul_one, abs_mul,
        abs_of_pos hr_pos] at hyval
      have hc0 : c = 0 := abs_eq_zero.mp (by
        nlinarith [mul_le_mul_of_nonneg_left (htri c) (sq_nonneg r),
          mul_pos hr_pos (sub_pos.mpr hr_lt), abs_nonneg c])
      simp [hc0]
    · subst hy0; refine ⟨V.zero_mem, ?_⟩; rw [hexp 0, h0_pt true, h0_pt false]; simp
  have hv_sq : ‖v‖ ^ 2 = (1 + r ^ 2) / 2 := by
    rw [hnorm_sq, hv_pt true, hv_pt false]; simp [vFun]
  have hxv : ⟪xStar, v⟫_ℝ = 1 / 2 := by
    rw [L2.inner_def, hint_eval, hxStar_pt true, hxStar_pt false, hv_pt true, hv_pt false]
    simp [xStarFun, vFun]
  have hproj : truncSubgrad V xStar = ((1 / 2) / ((1 + r ^ 2) / 2)) • v := by
    rw [truncSubgrad_span_singleton V v rfl xStar, hv_sq, hxv]
  let c₀ : ℝ := (1 / 2) / ((1 + r ^ 2) / 2)
  have hc₀_eq : c₀ = 1 / (1 + r ^ 2) := by
    have hden : (1 + r ^ 2 : ℝ) ≠ 0 := by positivity
    dsimp [c₀]; field_simp [hden]
  have hu_sq : ‖truncSubgrad V xStar - 0‖ ^ 2 = 1 / (2 * (1 + r ^ 2)) := by
    rw [sub_zero, hproj]
    change ‖c₀ • v‖ ^ 2 = 1 / (2 * (1 + r ^ 2))
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hc₀_eq, hv_sq]
    have hden : (1 + r ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [hden]
  have hR_sq : ‖xStar - truncSubgrad V xStar‖ ^ 2 = r ^ 2 * ‖truncSubgrad V xStar - 0‖ ^ 2 := by
    rw [hu_sq, hproj]
    change ‖xStar - c₀ • v‖ ^ 2 = r ^ 2 * (1 / (2 * (1 + r ^ 2)))
    rw [hnorm_sq, hsub_pt, hsub_pt, hxStar_pt true, hxStar_pt false, hsmul_pt, hsmul_pt,
      hv_pt true, hv_pt false, hc₀_eq]
    simp only [xStarFun, vFun, ↓reduceIte, Bool.false_eq_true, mul_one, zero_sub,
      even_two, Even.neg_pow]
    have hden : (1 + r ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [hden]; ring
  refine ⟨π, hprob, f, V, hV_comp, xStar, 0, hlip, hconv_f, hopt_uniq, hopt_V_uniq, ?_⟩
  refine (sq_lt_sq₀ (by positivity) (norm_nonneg _)).mp ?_
  rw [mul_pow, hR_sq]
  have hu_pos : 0 < ‖truncSubgrad V xStar - 0‖ ^ 2 := by rw [hu_sq]; positivity
  nlinarith [sq_lt_sq₀ (by positivity) zero_le_one |>.mpr hCr_lt]

end TruncationRemainderCounterexamples

section OuterConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma optVal_mono_subset {F : H → ℝ} {K₁ K₂ : Set H} (hK₁ : K₁.Nonempty)
    (hsub : K₁ ⊆ K₂) (hbdd : BddBelow (F '' K₂)) : optVal F K₂ ≤ optVal F K₁ := by
  obtain ⟨y, hy⟩ := hK₁
  exact le_csInf ⟨F y, mem_image_of_mem F hy⟩ (forall_mem_image.mpr fun z hz ↦
    optVal_le_of_mem hbdd (hsub hz))

/-- **Deterministic overall RSG convergence (`theorem::mainresult`)** with fixed subspace `V i` per
outer loop: if `V` is monotone, `x₀ ∈ truncConstraint Ω (V 0)`, `iStar` achieves truncation gap
`optVal F (truncConstraint Ω (V iStar)) - optVal F Ω ≤ ε₁ ≤ ε`, and `t iStar ≥ α^2 * G^2 / ρ^2`,
then `outerRsgLoop ... x₀ (iStar + 1)` achieves `F x - optVal F Ω ≤ 2 * ε + ε₁ ≤ 3 * ε`. -/
theorem mainresult_fixed_inner_det {Ω : Set H} (hclosed : IsClosed Ω) (hconvΩ : Convex ℝ Ω)
    (V : ℕ → Submodule ℝ H) [∀ i, CompleteSpace (V i)] (hV_mono : Monotone V)
    (hneV : ∀ i, (truncConstraint Ω (V i)).Nonempty) {F : H → ℝ} (hF_cont : Continuous F)
    (hF_conv : ConvexOn ℝ univ F) (hbdd : BddBelow (F '' Ω))
    (hoptV : ∀ i, (optSet F (truncConstraint Ω (V i))).Nonempty)
    {α ε₀ G ε ρ ε₁ : ℝ} (hα : 1 < α) (hε₀ : 0 < ε₀) (hG : 0 < G) (hε : 0 < ε) (hρ : 0 < ρ)
    (hbound : ∀ x ∈ Ω, F x - optVal F Ω ≤ ε₀)
    {gSel : ℕ → H → H} {x₀ : H} {t : ℕ → ℕ} (hx₀ : x₀ ∈ truncConstraint Ω (V 0))
    (hg_sub : ∀ i, ∀ x ∈ truncConstraint Ω (V i),
      gSel i x ∈ subdiffOn F (truncConstraint Ω (V i)) x)
    (hg_norm : ∀ i, ∀ x ∈ truncConstraint Ω (V i), ‖gSel i x‖ ≤ G)
    (iStar : ℕ) (hρ_le : ρ ≤ rhoEps F (truncConstraint Ω (V iStar)) ε)
    (ht : α ^ 2 * G ^ 2 / ρ ^ 2 ≤ (t iStar : ℝ))
    (hε₁_le : optVal F (truncConstraint Ω (V iStar)) - optVal F Ω ≤ ε₁) (hε₁ : ε₁ ≤ ε) :
    let innerLoop := fun i xPrev ↦
      detRsgFixedLoop (truncConstraint Ω (V i)) (hneV i) (isComplete_truncConstraint hclosed)
        (convex_truncConstraint hconvΩ) α ε₀ G (gSel i) xPrev (t i) (rsgStages ε₀ α ε)
    F (outerRsgLoop innerLoop x₀ (iStar + 1)) - optVal F Ω ≤ 2 * ε + ε₁ ∧
      F (outerRsgLoop innerLoop x₀ (iStar + 1)) - optVal F Ω ≤ 3 * ε := by
  intro innerLoop
  have hmem : ∀ i, outerRsgLoop innerLoop x₀ i ∈ truncConstraint Ω (V i) := by
    intro i; induction i with
    | zero => simpa using hx₀
    | succ i ih =>
      rw [outerRsgLoop_succ]
      have h1 := detRsgFixedLoop_mem (hneV i) (isComplete_truncConstraint hclosed)
        (convex_truncConstraint hconvΩ) α ε₀ G (gSel i) ih (t i) (rsgStages ε₀ α ε)
      exact ⟨h1.1, hV_mono (Nat.le_succ i) h1.2⟩
  have hxPrev_mem := hmem iStar
  have hopt_le : optVal F Ω ≤ optVal F (truncConstraint Ω (V iStar)) :=
    optVal_mono_subset (hneV iStar) (fun _ hz ↦ hz.1) hbdd
  have hxPrev_bound : F (outerRsgLoop innerLoop x₀ iStar) -
      optVal F (truncConstraint Ω (V iStar)) ≤ ε₀ := by
    linarith [hbound (outerRsgLoop innerLoop x₀ iStar) hxPrev_mem.1, hopt_le]
  have hdet := subgradient_fixed_level_det (hneV iStar) (isComplete_truncConstraint hclosed)
    (convex_truncConstraint hconvΩ) hF_cont hF_conv (hoptV iStar) hα hε₀ hG hε hρ hρ_le
    hxPrev_mem hxPrev_bound ht (hg_sub iStar) (hg_norm iStar)
  rw [outerRsgLoop_succ]
  exact ⟨by linarith, by linarith⟩

omit [CompleteSpace H] in
/-- Strong `ℱ k 0`-measurability of `rsgFixedLoop ... k` for every `k ≤ K` when `x₀` is
`ℱ 0 0`-strongly measurable, stages link via `ℱ k t ≤ ℱ (k + 1) 0`, and oracle queries are
`ℱ k (s + 1)`-strongly measurable. -/
theorem stronglyMeasurable_rsgFixedLoop {ΩProb : Type*} {mΩ : MeasurableSpace ΩProb}
    (ℱ : ℕ → Filtration ℕ mΩ) {K_dom : Set H} (hne : K_dom.Nonempty) (hcomp : IsComplete K_dom)
    (hconvΩ : Convex ℝ K_dom) (α ε₀ G V : ℝ) {gEst : ℕ → ℕ → H → ΩProb → H}
    {x₀ : ΩProb → H} {t K : ℕ} (hx₀_meas : StronglyMeasurable[ℱ 0 0] x₀)
    (hℱ_link : ∀ k < K, ℱ k t ≤ ℱ (k + 1) 0)
    (hg_meas : ∀ k < K, ∀ s < t, StronglyMeasurable[ℱ k (s + 1)]
      (fun ω ↦ gEst k s (sgTrajectory K_dom hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
        (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω) ω)) :
    ∀ k ≤ K, StronglyMeasurable[ℱ k 0]
      (rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) := by
  intro k hk; induction k with
  | zero => exact hx₀_meas
  | succ k ih =>
    have hk_lt : k < K := hk
    have ih' := ih hk_lt.le
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · have heq : rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ 0 (k + 1) =
          rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ 0 k := by
        ext ω; rw [rsgFixedLoop_succ, sgAvg_zero]
      rw [heq]
      exact ih'.mono (((ℱ k).mono (Nat.zero_le 0)).trans (hℱ_link k hk_lt))
    · let xk := rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k
      let η := rsgStepSize ε₀ α G V k
      let gTrunc : ℕ → H → ΩProb → H := fun s x ω ↦ if s < t then gEst k s x ω else 0
      have htraj_eq : ∀ s ≤ t, sgTrajectory K_dom hne hcomp hconvΩ η gTrunc xk s =
          sgTrajectory K_dom hne hcomp hconvΩ η (gEst k) xk s := by
        intro s hs; induction s with
        | zero => rfl
        | succ s ihs =>
          ext ω; have hlt : s < t := Nat.lt_of_succ_le hs
          simp only [sgTrajectory_succ, congrFun (ihs (Nat.le_of_succ_le hs)) ω, gTrunc, hlt,
            ↓reduceIte]
      have havg_eq : sgAvg K_dom hne hcomp hconvΩ η gTrunc xk t =
          sgAvg K_dom hne hcomp hconvΩ η (gEst k) xk t := by
        ext ω; simp only [sgAvg_pos K_dom hne hcomp hconvΩ η _ xk ht_pos ω]
        congr 1; refine Finset.sum_congr rfl fun s hs ↦ ?_
        exact congrFun (htraj_eq s (Finset.mem_range.mp hs).le) ω
      have hgT_meas : ∀ s, StronglyMeasurable[ℱ k (s + 1)]
          (fun ω ↦ gTrunc s (sgTrajectory K_dom hne hcomp hconvΩ η gTrunc xk s ω) ω) := fun s ↦ by
        by_cases hs : s < t
        · simpa only [gTrunc, hs, ↓reduceIte, htraj_eq s hs.le] using hg_meas k hk_lt s hs
        · have hc : (fun ω ↦ gTrunc s (sgTrajectory K_dom hne hcomp hconvΩ η gTrunc xk s ω) ω) =
              fun _ ↦ (0 : H) := by ext ω; simp [gTrunc, hs]
          rw [hc]; exact stronglyMeasurable_const
      have hm := stronglyMeasurable_sgAvg (ℱ := ℱ k) hne hcomp hconvΩ η ih' hgT_meas t
      rw [show rsgFixedLoop K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t (k + 1) =
          sgAvg K_dom hne hcomp hconvΩ η (gEst k) xk t from
        funext fun ω ↦ rsgFixedLoop_succ K_dom hne hcomp hconvΩ α ε₀ G V gEst x₀ t k ω,
        ← havg_eq]
      exact hm.mono (hℱ_link k hk_lt)

/-- **Repaired stochastic overall RSG convergence (`theorem::mainresult`)** with fixed subspace
`V i` per outer loop under Assumption 1 (`∀ x ∈ Ω, F x - optVal F Ω ≤ ε₀`) and
`t iStar ≥ 2 * α ^ 2 * ε₀ * (G ^ 2 + Vnoise ^ 2) / (ρ ^ 2 * ε)`. -/
theorem mainresult_fixed_inner_stoch_repaired {ΩProb : Type*} {mΩ : MeasurableSpace ΩProb}
    {P : Measure ΩProb} [IsProbabilityMeasure P] (ℱ : ℕ → ℕ → Filtration ℕ mΩ)
    {Ω : Set H} (hclosed : IsClosed Ω) (hconvΩ : Convex ℝ Ω)
    (V : ℕ → Submodule ℝ H) [∀ i, CompleteSpace (V i)] (hV_mono : Monotone V)
    (hneV : ∀ i, (truncConstraint Ω (V i)).Nonempty) {F : H → ℝ} (hF_cont : Continuous F)
    (hF_conv : ConvexOn ℝ univ F) (hbdd : BddBelow (F '' Ω))
    (hoptV : ∀ i, (optSet F (truncConstraint Ω (V i))).Nonempty)
    {α ε₀ G Vnoise ε ρ ε₁ : ℝ} (hα : 1 < α) (hε₀ : 0 < ε₀) (hGV : 0 < G ^ 2 + Vnoise ^ 2)
    (hε : 0 < ε) (hρ : 0 < ρ)
    (hbound : ∀ x ∈ Ω, F x - optVal F Ω ≤ ε₀)
    (gEst : ℕ → ℕ → ℕ → H → ΩProb → H) (x₀ : ΩProb → H) (t : ℕ → ℕ)
    (hx₀_mem : ∀ ω, x₀ ω ∈ truncConstraint Ω (V 0))
    (hx₀_meas : StronglyMeasurable[ℱ 0 0 0] x₀)
    (hℱ_inner : ∀ i, ∀ k < rsgStages ε₀ α ε, ℱ i k (t i) ≤ ℱ i (k + 1) 0)
    (hℱ_outer : ∀ i, ℱ i (rsgStages ε₀ α ε) 0 ≤ ℱ (i + 1) 0 0)
    (iStar : ℕ)
    (hg_meas : ∀ i ≤ iStar, ∀ k < rsgStages ε₀ α ε, ∀ s < t i, StronglyMeasurable[ℱ i k (s + 1)]
      (fun ω ↦ gEst i k s (sgTrajectory (truncConstraint Ω (V i)) (hneV i)
        (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ)
        (rsgStepSize ε₀ α G Vnoise k) (gEst i k)
        (rsgFixedLoop (truncConstraint Ω (V i)) (hneV i) (isComplete_truncConstraint hclosed)
          (convex_truncConstraint hconvΩ) α ε₀ G Vnoise (gEst i)
          (outerRsgLoop (fun j xPrev ↦ rsgFixedLoop (truncConstraint Ω (V j)) (hneV j)
            (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ) α ε₀ G Vnoise
            (gEst j) xPrev (t j) (rsgStages ε₀ α ε)) x₀ i) (t i) k) s ω) ω))
    (hg_L2 : ∀ k < rsgStages ε₀ α ε, ∀ s < t iStar, MemLp
      (fun ω ↦ gEst iStar k s (sgTrajectory (truncConstraint Ω (V iStar)) (hneV iStar)
        (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ)
        (rsgStepSize ε₀ α G Vnoise k) (gEst iStar k)
        (rsgFixedLoop (truncConstraint Ω (V iStar)) (hneV iStar)
          (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ) α ε₀ G Vnoise
          (gEst iStar)
          (outerRsgLoop (fun j xPrev ↦ rsgFixedLoop (truncConstraint Ω (V j)) (hneV j)
            (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ) α ε₀ G Vnoise
            (gEst j) xPrev (t j) (rsgStages ε₀ α ε)) x₀ iStar) (t iStar) k) s ω) ω) 2 P)
    (hg_sub : ∀ k < rsgStages ε₀ α ε, ∀ s < t iStar, ∀ᵐ ω ∂P,
      P[fun ω' ↦ gEst iStar k s (sgTrajectory (truncConstraint Ω (V iStar)) (hneV iStar)
        (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ)
        (rsgStepSize ε₀ α G Vnoise k) (gEst iStar k)
        (rsgFixedLoop (truncConstraint Ω (V iStar)) (hneV iStar)
          (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ) α ε₀ G Vnoise
          (gEst iStar)
          (outerRsgLoop (fun j xPrev ↦ rsgFixedLoop (truncConstraint Ω (V j)) (hneV j)
            (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ) α ε₀ G Vnoise
            (gEst j) xPrev (t j) (rsgStages ε₀ α ε)) x₀ iStar) (t iStar) k) s ω') ω' |
        ℱ iStar k s] ω ∈
        subdiffOn F (truncConstraint Ω (V iStar)) (sgTrajectory (truncConstraint Ω (V iStar))
          (hneV iStar) (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ)
          (rsgStepSize ε₀ α G Vnoise k) (gEst iStar k)
          (rsgFixedLoop (truncConstraint Ω (V iStar)) (hneV iStar)
            (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ) α ε₀ G Vnoise
            (gEst iStar) (outerRsgLoop (fun j xPrev ↦ rsgFixedLoop (truncConstraint Ω (V j))
              (hneV j) (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ) α ε₀ G
              Vnoise (gEst j) xPrev (t j) (rsgStages ε₀ α ε)) x₀ iStar) (t iStar) k) s ω))
    (hg_mom : ∀ k < rsgStages ε₀ α ε, ∀ s < t iStar,
      P[fun ω' ↦ ‖gEst iStar k s (sgTrajectory (truncConstraint Ω (V iStar)) (hneV iStar)
        (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ)
        (rsgStepSize ε₀ α G Vnoise k) (gEst iStar k)
        (rsgFixedLoop (truncConstraint Ω (V iStar)) (hneV iStar)
          (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ) α ε₀ G Vnoise
          (gEst iStar)
          (outerRsgLoop (fun j xPrev ↦ rsgFixedLoop (truncConstraint Ω (V j)) (hneV j)
            (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ) α ε₀ G Vnoise
            (gEst j) xPrev (t j) (rsgStages ε₀ α ε)) x₀ iStar) (t iStar) k) s ω') ω'‖ ^ 2 |
        ℱ iStar k s] ≤ᵐ[P] fun _ ↦ G ^ 2 + Vnoise ^ 2)
    (hρ_le : ρ ≤ rhoEps F (truncConstraint Ω (V iStar)) ε)
    (ht : 2 * α ^ 2 * ε₀ * (G ^ 2 + Vnoise ^ 2) / (ρ ^ 2 * ε) ≤ (t iStar : ℝ))
    (hε₁_le : optVal F (truncConstraint Ω (V iStar)) - optVal F Ω ≤ ε₁) (hε₁ : ε₁ ≤ ε) :
    let innerLoop := fun i xPrev ↦
      rsgFixedLoop (truncConstraint Ω (V i)) (hneV i) (isComplete_truncConstraint hclosed)
        (convex_truncConstraint hconvΩ) α ε₀ G Vnoise (gEst i) xPrev (t i) (rsgStages ε₀ α ε)
    ∫ ω, (F (outerRsgLoop innerLoop x₀ (iStar + 1) ω) - optVal F Ω) ∂P ≤ 2 * ε + ε₁ ∧
      ∫ ω, (F (outerRsgLoop innerLoop x₀ (iStar + 1) ω) - optVal F Ω) ∂P ≤ 3 * ε := by
  intro innerLoop
  have hmem_meas : ∀ i ≤ iStar, (∀ ω, outerRsgLoop innerLoop x₀ i ω ∈ truncConstraint Ω (V i)) ∧
      StronglyMeasurable[ℱ i 0 0] (outerRsgLoop innerLoop x₀ i) := by
    intro i hi; induction i with
    | zero => exact ⟨hx₀_mem, hx₀_meas⟩
    | succ i ih =>
      obtain ⟨ih_mem, ih_meas⟩ := ih (Nat.le_of_succ_le hi)
      refine ⟨fun ω ↦ ?_, ?_⟩
      · rw [outerRsgLoop_succ]
        have h1 := rsgFixedLoop_mem (hneV i) (isComplete_truncConstraint hclosed)
          (convex_truncConstraint hconvΩ) α ε₀ G Vnoise (gEst i) ih_mem (t i)
          (rsgStages ε₀ α ε) ω
        exact ⟨h1.1, hV_mono (Nat.le_succ i) h1.2⟩
      · rw [outerRsgLoop_succ]
        exact (stronglyMeasurable_rsgFixedLoop (ℱ i) (hneV i) (isComplete_truncConstraint hclosed)
          (convex_truncConstraint hconvΩ) α ε₀ G Vnoise ih_meas (hℱ_inner i)
          (hg_meas i (Nat.le_of_succ_le hi)) (rsgStages ε₀ α ε) le_rfl).mono (hℱ_outer i)
  obtain ⟨hxPrev_mem, hxPrev_meas⟩ := hmem_meas iStar le_rfl
  have hbddV : BddBelow (F '' truncConstraint Ω (V iStar)) :=
    hbdd.mono (image_mono fun _ hz ↦ hz.1)
  have hopt_le : optVal F Ω ≤ optVal F (truncConstraint Ω (V iStar)) :=
    optVal_mono_subset (hneV iStar) (fun _ hz ↦ hz.1) hbdd
  have hboundV : ∀ x ∈ truncConstraint Ω (V iStar),
      F x - optVal F (truncConstraint Ω (V iStar)) ≤ ε₀ := fun x hx ↦ by
    linarith [hbound x hx.1, hopt_le]
  have hstoch := subgradient_fixed_level_stoch_repaired (ℱ iStar) (hneV iStar)
    (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ) hF_cont hF_conv hbddV
    (hoptV iStar) hα hε₀ hGV hε hρ hρ_le hboundV hxPrev_mem hxPrev_meas (hℱ_inner iStar) ht
    (hg_meas iStar le_rfl) hg_L2 hg_sub hg_mom
  have hout_mem := rsgFixedLoop_mem (hneV iStar) (isComplete_truncConstraint hclosed)
    (convex_truncConstraint hconvΩ) α ε₀ G Vnoise (gEst iStar) hxPrev_mem (t iStar)
    (rsgStages ε₀ α ε)
  have hmeas_out : StronglyMeasurable[ℱ (iStar + 1) 0 0]
      (outerRsgLoop innerLoop x₀ (iStar + 1)) := by
    rw [outerRsgLoop_succ]
    exact (stronglyMeasurable_rsgFixedLoop (ℱ iStar) (hneV iStar)
      (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ) α ε₀ G Vnoise
      hxPrev_meas (hℱ_inner iStar) (hg_meas iStar le_rfl) (rsgStages ε₀ α ε) le_rfl).mono
      (hℱ_outer iStar)
  have hint_out : Integrable (fun ω ↦ F (outerRsgLoop innerLoop x₀ (iStar + 1) ω) - optVal F Ω)
      P := by
    refine Integrable.of_bound ((hF_cont.comp_stronglyMeasurable (hmeas_out.mono
      ((ℱ (iStar + 1) 0).le 0))).sub stronglyMeasurable_const).aestronglyMeasurable ε₀
      (Eventually.of_forall fun ω ↦ ?_)
    have hm1 : outerRsgLoop innerLoop x₀ (iStar + 1) ω ∈ Ω := by
      rw [outerRsgLoop_succ]; exact (hout_mem ω).1
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (optVal_le_of_mem hbdd hm1))]
    exact hbound _ hm1
  have hle_pt : ∀ ω, F (outerRsgLoop innerLoop x₀ (iStar + 1) ω) - optVal F Ω ≤
      (F (outerRsgLoop innerLoop x₀ (iStar + 1) ω) - optVal F (truncConstraint Ω (V iStar))) +
        ε₁ := fun ω ↦ by linarith
  have hint_shift : Integrable (fun ω ↦
      (F (outerRsgLoop innerLoop x₀ (iStar + 1) ω) - optVal F (truncConstraint Ω (V iStar))) +
        ε₁) P := by
    have heq : (fun ω ↦ (F (outerRsgLoop innerLoop x₀ (iStar + 1) ω) -
        optVal F (truncConstraint Ω (V iStar))) + ε₁) = fun ω ↦
        (F (outerRsgLoop innerLoop x₀ (iStar + 1) ω) - optVal F Ω) +
          (optVal F Ω - optVal F (truncConstraint Ω (V iStar)) + ε₁) := by
      ext ω; ring
    rw [heq]; exact hint_out.add (integrable_const _)
  have hint_V : Integrable (fun ω ↦ F (outerRsgLoop innerLoop x₀ (iStar + 1) ω) -
      optVal F (truncConstraint Ω (V iStar))) P := by
    have heq : (fun ω ↦ F (outerRsgLoop innerLoop x₀ (iStar + 1) ω) -
        optVal F (truncConstraint Ω (V iStar))) = fun ω ↦
        (F (outerRsgLoop innerLoop x₀ (iStar + 1) ω) - optVal F Ω) +
          (optVal F Ω - optVal F (truncConstraint Ω (V iStar))) := by
      ext ω; ring
    rw [heq]; exact hint_out.add (integrable_const _)
  have hstoch' : ∫ ω, (F (outerRsgLoop innerLoop x₀ (iStar + 1) ω) -
      optVal F (truncConstraint Ω (V iStar))) ∂P ≤ 2 * ε := by
    simpa only [outerRsgLoop_succ] using hstoch
  have hmono := integral_mono hint_out hint_shift hle_pt
  rw [integral_add hint_V (integrable_const ε₁), integral_const, probReal_univ, one_smul]
    at hmono
  have hres : ∫ ω, (F (outerRsgLoop innerLoop x₀ (iStar + 1) ω) - optVal F Ω) ∂P ≤ 2 * ε + ε₁ := by
    linarith [hmono, hstoch']
  exact ⟨hres, by linarith⟩

/-- **Deterministic overall RSG convergence with varying basis subspaces per inner stage**
(`theorem::mainresult`): when inner loop `i` sweeps monotonically over `k ↦ V (i * K + k)` with
`t iStar ≥ 4 * α ^ 2 * G ^ 2 / ρ ^ 2`,
`optVal F (truncConstraint Ω (V (iStar * K))) - optVal F Ω ≤ ε₁ ≤ ε`,
and `ρ ≤ rhoEps F (truncConstraint Ω (V (iStar * K + k))) ε`, outer loop `iStar + 1` achieves
`F x - optVal F Ω ≤ 2 * ε + ε₁ ≤ 3 * ε`. -/
theorem mainresult_varying_inner {Ω : Set H} (hclosed : IsClosed Ω) (hconvΩ : Convex ℝ Ω)
    (V : ℕ → Submodule ℝ H) [∀ m, CompleteSpace (V m)] (hV_mono : Monotone V)
    (hneV : ∀ m, (truncConstraint Ω (V m)).Nonempty) {F : H → ℝ} (hF_cont : Continuous F)
    (hF_conv : ConvexOn ℝ univ F) (hbdd : BddBelow (F '' Ω))
    (hoptV : ∀ m, (optSet F (truncConstraint Ω (V m))).Nonempty)
    {α ε₀ G ε ρ ε₁ : ℝ} (hα : 1 < α) (hε₀ : 0 < ε₀) (hG : 0 < G) (hε : 0 < ε) (hρ : 0 < ρ)
    (hε₁ : ε₁ ≤ ε) (hbound : ∀ x ∈ Ω, F x - optVal F Ω ≤ ε₀)
    {gSel : ℕ → ℕ → H → H} {x₀ : H} {t : ℕ → ℕ} (hx₀ : x₀ ∈ truncConstraint Ω (V 0))
    (hg_sub : ∀ i k, ∀ x ∈ truncConstraint Ω (V (i * rsgStages ε₀ α ε + k)),
      gSel i k x ∈ subdiffOn F (truncConstraint Ω (V (i * rsgStages ε₀ α ε + k))) x)
    (hg_norm : ∀ i k, ∀ x ∈ truncConstraint Ω (V (i * rsgStages ε₀ α ε + k)), ‖gSel i k x‖ ≤ G)
    (iStar : ℕ)
    (hρ_le : ∀ k < rsgStages ε₀ α ε,
      ρ ≤ rhoEps F (truncConstraint Ω (V (iStar * rsgStages ε₀ α ε + k))) ε)
    (ht : 4 * α ^ 2 * G ^ 2 / ρ ^ 2 ≤ (t iStar : ℝ))
    (hε₁_le : optVal F (truncConstraint Ω (V (iStar * rsgStages ε₀ α ε))) - optVal F Ω ≤ ε₁) :
    let K := rsgStages ε₀ α ε
    let innerLoop := fun i xPrev ↦
      detRsgSeqLoop (fun k ↦ truncConstraint Ω (V (i * K + k))) (fun k ↦ hneV (i * K + k))
        (fun _ ↦ isComplete_truncConstraint hclosed) (fun _ ↦ convex_truncConstraint hconvΩ)
        α ε₀ G (gSel i) xPrev (t i) K
    F (outerRsgLoop innerLoop x₀ (iStar + 1)) - optVal F Ω ≤ 2 * ε + ε₁ ∧
      F (outerRsgLoop innerLoop x₀ (iStar + 1)) - optVal F Ω ≤ 3 * ε := by
  intro K innerLoop
  have hmem : ∀ i, outerRsgLoop innerLoop x₀ i ∈ truncConstraint Ω (V (i * K)) := by
    intro i; induction i with
    | zero => simpa using hx₀
    | succ i ih =>
      rw [outerRsgLoop_succ]
      have h1 := detRsgSeqLoop_mem (fun k ↦ hneV (i * K + k))
        (fun _ ↦ isComplete_truncConstraint hclosed) (fun _ ↦ convex_truncConstraint hconvΩ)
        (fun k _ hz ↦ ⟨hz.1, hV_mono (Nat.le_succ _) hz.2⟩) α ε₀ G (gSel i)
        (by simpa [Nat.add_zero] using ih) (t i) K
      rwa [show i * K + K = (i + 1) * K by ring] at h1
  have hxPrev_mem := hmem iStar
  have hopt_le0 : optVal F Ω ≤ optVal F (truncConstraint Ω (V (iStar * K))) :=
    optVal_mono_subset (hneV (iStar * K)) (fun _ hz ↦ hz.1) hbdd
  have hε₁_nn : 0 ≤ ε₁ := by linarith [hopt_le0, hε₁_le]
  have hxPrev_bound : F (outerRsgLoop innerLoop x₀ iStar) -
      optVal F (truncConstraint Ω (V (iStar * K))) ≤ ε₀ := by
    linarith [hbound (outerRsgLoop innerLoop x₀ iStar) hxPrev_mem.1, hopt_le0]
  have hgap : ∀ k < K,
      optVal F (truncConstraint Ω (V (iStar * K + k))) -
        optVal F (truncConstraint Ω (V (iStar * K + (k + 1)))) ≤ ε₁ := fun k _ ↦ by
    have h1 : optVal F Ω ≤ optVal F (truncConstraint Ω (V (iStar * K + (k + 1)))) :=
      optVal_mono_subset (hneV _) (fun _ hz ↦ hz.1) hbdd
    have h2 : optVal F (truncConstraint Ω (V (iStar * K + k))) ≤
        optVal F (truncConstraint Ω (V (iStar * K))) :=
      optVal_mono_subset (hneV _) (fun _ hz ↦ ⟨hz.1, hV_mono (Nat.le_add_right _ k) hz.2⟩)
        (hbdd.mono (image_mono fun _ hz ↦ hz.1))
    linarith
  have hseq := det_rsg_seq_loop_stage_le (fun k ↦ hneV (iStar * K + k))
    (fun _ ↦ isComplete_truncConstraint hclosed) (fun _ ↦ convex_truncConstraint hconvΩ)
    (fun k _ hz ↦ ⟨hz.1, hV_mono (Nat.le_succ _) hz.2⟩) hF_cont hF_conv hα hε₀ hG hε hρ hε₁_nn
    hε₁ (fun k _ ↦ hoptV _) (fun k hk ↦ hρ_le k hk) hgap
    (by simpa [Nat.add_zero] using hxPrev_mem) (by simpa [Nat.add_zero] using hxPrev_bound) ht
    (fun k _ ↦ hg_sub iStar k) (fun k _ ↦ hg_norm iStar k) K le_rfl
  rw [outerRsgLoop_succ]
  rcases Nat.eq_zero_or_pos K with hK0 | hK_pos
  · have h0_le : ε₀ ≤ ε := by
      have hs := rsgStageBound_rsgStages_le hε₀ hα hε
      rwa [show rsgStages ε₀ α ε = 0 from hK0, rsgStageBound_zero] at hs
    have hstep0 : outerRsgLoop innerLoop x₀ (iStar + 1) = outerRsgLoop innerLoop x₀ iStar := by
      rw [outerRsgLoop_succ]
      dsimp only [innerLoop]
      simp [hK0]
    have hfin : F (innerLoop iStar (outerRsgLoop innerLoop x₀ iStar)) - optVal F Ω ≤
        2 * ε + ε₁ := by
      have h1 : innerLoop iStar (outerRsgLoop innerLoop x₀ iStar) =
          outerRsgLoop innerLoop x₀ iStar := by dsimp only [innerLoop]; simp [hK0]
      rw [h1]
      linarith [hbound (outerRsgLoop innerLoop x₀ iStar) hxPrev_mem.1]
    exact ⟨hfin, by linarith⟩
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hK_pos.ne'
    have h1 := hseq.1 j hj
    have hj_eq : rsgStages ε₀ α ε = j + 1 := hj
    have hs := rsgStageBound_rsgStages_le hε₀ hα hε
    rw [hj_eq] at hs
    have hopt_le_j : optVal F (truncConstraint Ω (V (iStar * K + j))) ≤
        optVal F (truncConstraint Ω (V (iStar * K))) :=
      optVal_mono_subset (hneV _) (fun _ hz ↦ ⟨hz.1, hV_mono (Nat.le_add_right _ j) hz.2⟩)
        (hbdd.mono (image_mono fun _ hz ↦ hz.1))
    have hfin : F (innerLoop iStar (outerRsgLoop innerLoop x₀ iStar)) - optVal F Ω ≤
        2 * ε + ε₁ := by
      have heq_in : innerLoop iStar (outerRsgLoop innerLoop x₀ iStar) =
          detRsgSeqLoop (fun k ↦ truncConstraint Ω (V (iStar * K + k)))
            (fun k ↦ hneV (iStar * K + k)) (fun _ ↦ isComplete_truncConstraint hclosed)
            (fun _ ↦ convex_truncConstraint hconvΩ) α ε₀ G (gSel iStar)
            (outerRsgLoop innerLoop x₀ iStar) (t iStar) (j + 1) := by
        dsimp only [innerLoop]; rw [hj]
      rw [heq_in]
      linarith
    exact ⟨hfin, by linarith⟩

/-- **Stochastic `theorem::mainresult` counterexample** lifted to `Lp ℝ 2 (uniformOn univ)` over
`Unit`: with the un-enlarged `t = α ^ 2 * (G ^ 2 + V ^ 2) / ρ ^ 2`, `outerRsgLoop` at `iStar = 0`
yields expected optimality gap `> 3 * ε`. -/
theorem not_mainresult_of_theorem_subgradientfixed_counterexample :
    ∃ (ΩProb : Type) (mΩ : MeasurableSpace ΩProb) (P : Measure ΩProb) (_ : IsProbabilityMeasure P)
      (ℱ : ℕ → Filtration ℕ mΩ) (π : Measure Unit) (_ : IsProbabilityMeasure π)
      (Ω : Set (Lp ℝ 2 π)) (hne : Ω.Nonempty) (hcomp : IsComplete Ω) (hconvΩ : Convex ℝ Ω)
      (f : ℝ → Unit → ℝ) (α ε₀ G V ε ρ : ℝ)
      (gEst : ℕ → ℕ → Lp ℝ 2 π → ΩProb → Lp ℝ 2 π) (x₀ : ΩProb → Lp ℝ 2 π) (t : ℕ),
      IsL2Lipschitz π f 1 ∧ (∀ θ : Unit, ConvexOn ℝ univ (fun u ↦ f u θ)) ∧
      BddBelow (expectedObj π f '' Ω) ∧ (optSet (expectedObj π f) Ω).Nonempty ∧
      BddAbove ((fun x ↦ Metric.infDist x (optSet (expectedObj π f) Ω)) ''
        levelSet (expectedObj π f) Ω ε) ∧
      1 < α ∧ 0 < ε₀ ∧ 0 < G ∧ 0 < V ∧ 0 < ε ∧ ρ = rhoEps (expectedObj π f) Ω ε ∧ 0 < ρ ∧
      (∀ x ∈ Ω, expectedObj π f x - optVal (expectedObj π f) Ω ≤ ε₀) ∧
      (∀ ω, x₀ ω ∈ Ω) ∧ (∀ k, StronglyMeasurable[ℱ k 0] x₀) ∧
      (∀ k, ℱ k t ≤ ℱ (k + 1) 0) ∧
      (t : ℝ) = α ^ 2 * (G ^ 2 + V ^ 2) / ρ ^ 2 ∧
      (∀ k < rsgStages ε₀ α ε, ∀ s < t, StronglyMeasurable[ℱ k (s + 1)]
        (fun ω ↦ gEst k s (sgTrajectory Ω hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
          (rsgFixedLoop Ω hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω) ω)) ∧
      (∀ k < rsgStages ε₀ α ε, ∀ s < t, MemLp
        (fun ω ↦ gEst k s (sgTrajectory Ω hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
          (rsgFixedLoop Ω hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω) ω) 2 P) ∧
      (∀ k < rsgStages ε₀ α ε, ∀ s < t, ∀ᵐ ω ∂P,
        P[fun ω' ↦ gEst k s (sgTrajectory Ω hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
          (rsgFixedLoop Ω hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω') ω' | ℱ k s] ω ∈
          subdiffOn (expectedObj π f) Ω (sgTrajectory Ω hne hcomp hconvΩ
            (rsgStepSize ε₀ α G V k) (gEst k)
            (rsgFixedLoop Ω hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω)) ∧
      (∀ k < rsgStages ε₀ α ε, ∀ s < t,
        P[fun ω' ↦ ‖gEst k s (sgTrajectory Ω hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
          (rsgFixedLoop Ω hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω') ω'‖ ^ 2 | ℱ k s] ≤ᵐ[P]
          fun _ ↦ G ^ 2 + V ^ 2) ∧
      3 * ε < ∫ ω, (expectedObj π f (outerRsgLoop (fun _ xPrev ↦
        rsgFixedLoop Ω hne hcomp hconvΩ α ε₀ G V gEst xPrev t (rsgStages ε₀ α ε)) x₀ 1 ω) -
          optVal (expectedObj π f) Ω) ∂P := by
  obtain ⟨ΩProb, mΩ, P, hP, ℱ, K_dom, hneK, hcompK, hconvK, α, ε₀, G, V, ε, ρ, gEst0, x₀0, t,
    hK_eq, hbdd0, hopt0, _, hα, hε₀, hG, hV, hε, hρ_eq, hρ, hbound0, hx₀K, hx₀_meas0, hℱ_link,
    ht_eq, hg_meas0, hg_L20, hg_sub0, hg_mom0, hgt⟩ :=
    not_theorem_subgradientfixed_zero_idx_id
  let πU : Measure Unit := uniformOn (univ : Set Unit)
  have hπU : IsProbabilityMeasure πU := isProbabilityMeasure_uniformOn finite_univ univ_nonempty
  have hint_evalU : ∀ g : Unit → ℝ, ∫ θ, g θ ∂πU = g () := fun g ↦ by
    have h := TauCeti.Probability.integral_uniformOn_univ (α := Unit) g
    change ∫ θ, g θ ∂πU = (Fintype.card Unit : ℝ)⁻¹ • ∑ x : Unit, g x at h
    simpa using h
  have hc_pt : ∀ r : ℝ, (Lp.const 2 πU r : Lp ℝ 2 πU) () = r :=
    fun r ↦ eq_everywhere_of_ae_uniformOn_fin (Lp.coeFn_const 2 πU r) ()
  let cLin : ℝ ≃ₗ[ℝ] Lp ℝ 2 πU :=
    { toFun := Lp.const 2 πU
      invFun := fun x ↦ x ()
      left_inv := hc_pt
      right_inv := fun x ↦ Lp.ext (Filter.Eventually.of_forall fun θ ↦ by
        cases θ; exact hc_pt (x ()))
      map_add' := fun a b ↦ Lp.ext (Filter.Eventually.of_forall fun θ ↦ by
        cases θ
        rw [hc_pt (a + b), eq_everywhere_of_ae_uniformOn_fin (Lp.coeFn_add _ _) (),
          Pi.add_apply, hc_pt a, hc_pt b])
      map_smul' := fun r a ↦ Lp.ext (Filter.Eventually.of_forall fun θ ↦ by
        cases θ
        simp only [RingHom.id_apply]
        rw [hc_pt (r • a), eq_everywhere_of_ae_uniformOn_fin (Lp.coeFn_smul _ _) (),
          Pi.smul_apply, hc_pt a]) }
  let cIso : ℝ ≃ₗᵢ[ℝ] Lp ℝ 2 πU :=
    { cLin with
      norm_map' := fun r ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        change ‖Lp.const 2 πU r‖ ^ 2 = ‖r‖ ^ 2
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, hint_evalU, hc_pt r]
        simp [sq] }
  have hcIso_inv : ∀ x : Lp ℝ 2 πU, cIso (x ()) = x := fun x ↦ cIso.apply_symm_apply x
  have hcIso_eval : ∀ r : ℝ, (cIso r : Lp ℝ 2 πU) () = r := fun r ↦ cIso.symm_apply_apply r
  let f : ℝ → Unit → ℝ := fun u _ ↦ u
  have hf_exp : ∀ x : Lp ℝ 2 πU, expectedObj πU f x = x () := fun x ↦ by
    rw [expectedObj_def, hint_evalU]
  have hlip : IsL2Lipschitz πU f 1 := isL2Lipschitz_one_uniformOn f fun _ _ _ ↦ le_rfl
  let Ω : Set (Lp ℝ 2 πU) := cIso '' K_dom
  have hne : Ω.Nonempty := hneK.image cIso
  have hconvΩ : Convex ℝ Ω := hconvK.linear_image cIso.toLinearMap
  have hcomp : IsComplete Ω := (cIso.isometry.isClosedEmbedding.isClosed_iff_image_isClosed.mp
    hcompK.isClosed).isComplete
  have hcIso_mem_iff : ∀ r, cIso r ∈ Ω ↔ r ∈ K_dom := fun r ↦
    ⟨fun ⟨s, hs, hrs⟩ ↦ cIso.injective hrs ▸ hs, fun hr ↦ ⟨r, hr, rfl⟩⟩
  have hcIso_proj : ∀ z : ℝ,
      GameTheory.hilbertProjection Ω hne hcomp hconvΩ (cIso z) =
        cIso (GameTheory.hilbertProjection K_dom hneK hcompK hconvK z) := fun z ↦ by
    symm; refine (GameTheory.eq_hilbertProjection_iff hne hcomp hconvΩ).mpr
      ⟨⟨_, GameTheory.hilbertProjection_mem K_dom hneK hcompK hconvK z, rfl⟩, fun y hy ↦ ?_⟩
    rcases hy with ⟨r, hr, rfl⟩
    rw [← map_sub, ← map_sub, cIso.inner_map_map]
    exact GameTheory.inner_hilbertProjection_le_zero hneK hcompK hconvK z hr
  have hcIso_subdiff : ∀ x g : ℝ,
      cIso g ∈ subdiffOn (expectedObj πU f) Ω (cIso x) ↔ g ∈ subdiffOn id K_dom x := by
    intro x g
    simp only [mem_subdiffOn_iff, hcIso_mem_iff]
    refine and_congr_right fun _ ↦ ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
    · have h1 := h (cIso y) ⟨y, hy, rfl⟩
      rw [← map_sub, cIso.inner_map_map, hf_exp, hf_exp, hcIso_eval, hcIso_eval] at h1
      exact h1
    · rcases hy with ⟨r, hr, rfl⟩
      rw [← map_sub, cIso.inner_map_map, hf_exp, hf_exp, hcIso_eval, hcIso_eval]
      exact h r hr
  have hopt_val_eq : optVal (expectedObj πU f) Ω = optVal (id : ℝ → ℝ) K_dom := by
    have himg : expectedObj πU f '' Ω = (id : ℝ → ℝ) '' K_dom := by
      ext v; refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩; exact ⟨r, hr, by rw [hf_exp, hcIso_eval]; rfl⟩
      · rintro ⟨r, hr, rfl⟩
        exact ⟨cIso r, ⟨r, hr, rfl⟩, by rw [hf_exp, hcIso_eval]; rfl⟩
    rw [optVal_def, optVal_def, himg]
  have hopt_mem_iff : ∀ r : ℝ,
      cIso r ∈ optSet (expectedObj πU f) Ω ↔ r ∈ optSet (id : ℝ → ℝ) K_dom := fun r ↦ by
    simp only [mem_optSet_iff, hcIso_mem_iff, hopt_val_eq, hf_exp, hcIso_eval, id_eq]
  have hlvl_eq : levelSet (expectedObj πU f) Ω ε = cIso '' levelSet (id : ℝ → ℝ) K_dom ε := by
    ext x; refine ⟨fun hx ↦ ?_, ?_⟩
    · refine ⟨x (), ⟨(hcIso_mem_iff (x ())).mp ?_, ?_⟩, hcIso_inv x⟩
      · rw [hcIso_inv]; exact hx.1
      · simpa [hf_exp, hopt_val_eq] using hx.2
    · rintro ⟨r, ⟨hrK, hreq⟩, rfl⟩
      refine ⟨⟨r, hrK, rfl⟩, ?_⟩
      simpa [hf_exp, hcIso_eval, hopt_val_eq] using hreq
  have hres_eq : ∀ r : ℝ,
      firstOrderResidual (expectedObj πU f) Ω (cIso r) =
        firstOrderResidual (id : ℝ → ℝ) K_dom r := fun r ↦ by
    rw [firstOrderResidual_def, firstOrderResidual_def]; congr 1; ext s
    refine ⟨?_, ?_⟩
    · rintro ⟨g, hg, v, hv, rfl⟩
      rw [mem_subdiff_iff] at hg
      rw [Optimization.mem_normalCone_iff] at hv
      refine ⟨g (), mem_subdiff_iff.mpr fun y ↦ ?_, v (),
        Optimization.mem_normalCone_iff.mpr ⟨(hcIso_mem_iff r).mp hv.1, fun z hz ↦ ?_⟩, ?_⟩
      · have hy := hg (cIso y)
        rw [← hcIso_inv g, ← map_sub, cIso.inner_map_map, hf_exp, hf_exp,
          hcIso_eval, hcIso_eval] at hy
        exact hy
      · have hz' := hv.2 (cIso z) ⟨z, hz, rfl⟩
        rw [← hcIso_inv v, ← map_sub, cIso.inner_map_map] at hz'; exact hz'
      · have hgv : g () + v () = cIso.symm (g + v) := (map_add cIso.symm g v).symm
        rw [hgv, cIso.symm.norm_map]
    · rintro ⟨g, hg, v, hv, rfl⟩
      rw [mem_subdiff_iff] at hg
      rw [Optimization.mem_normalCone_iff] at hv
      refine ⟨cIso g, mem_subdiff_iff.mpr fun y ↦ ?_, cIso v,
        Optimization.mem_normalCone_iff.mpr ⟨(hcIso_mem_iff r).mpr hv.1, fun z hz ↦ ?_⟩, ?_⟩
      · rw [← hcIso_inv y, ← map_sub, cIso.inner_map_map, hf_exp, hf_exp,
          hcIso_eval, hcIso_eval]
        exact hg (y ())
      · rcases hz with ⟨w, hw, rfl⟩; rw [← map_sub, cIso.inner_map_map]; exact hv.2 w hw
      · rw [← map_add, cIso.norm_map]
  have hρ_eqU : ρ = rhoEps (expectedObj πU f) Ω ε := by
    rw [hρ_eq, rhoEps_def, rhoEps_def, hlvl_eq, image_image]
    simp_rw [hres_eq]
  let gEst : ℕ → ℕ → Lp ℝ 2 πU → ΩProb → Lp ℝ 2 πU := fun k s x ω ↦ cIso (gEst0 k s (x ()) ω)
  let x₀ : ΩProb → Lp ℝ 2 πU := fun ω ↦ cIso (x₀0 ω)
  have htraj_comm : ∀ k η xStart s ω,
      sgTrajectory Ω hne hcomp hconvΩ η (gEst k) (fun ω' ↦ cIso (xStart ω')) s ω =
        cIso (sgTrajectory K_dom hneK hcompK hconvK η (gEst0 k) xStart s ω) := by
    intro k η xStart s ω; induction s with
    | zero => rfl
    | succ s ih =>
      simp only [sgTrajectory_succ, sgStep_def, ih, gEst, hcIso_eval, ← map_smul, ← map_sub,
        hcIso_proj]
  have havg_comm : ∀ k η xStart s ω,
      sgAvg Ω hne hcomp hconvΩ η (gEst k) (fun ω' ↦ cIso (xStart ω')) s ω =
        cIso (sgAvg K_dom hneK hcompK hconvK η (gEst0 k) xStart s ω) := by
    intro k η xStart s ω; rw [sgAvg_def, sgAvg_def]
    split_ifs
    · rfl
    · simp only [htraj_comm, ← map_sum, ← map_smul]
  have hloop_comm : ∀ k ω,
      rsgFixedLoop Ω hne hcomp hconvΩ α ε₀ G V gEst x₀ t k ω =
        cIso (rsgFixedLoop K_dom hneK hcompK hconvK α ε₀ G V gEst0 x₀0 t k ω) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro ω
      simp only [rsgFixedLoop_succ]
      have hfun : rsgFixedLoop Ω hne hcomp hconvΩ α ε₀ G V gEst x₀ t k =
          fun ω' ↦ cIso (rsgFixedLoop K_dom hneK hcompK hconvK α ε₀ G V gEst0 x₀0 t k ω') :=
        funext ih
      rw [hfun, havg_comm]
  have hcIso_condExp : ∀ (m : MeasurableSpace ΩProb) (h : ΩProb → ℝ),
      Integrable h P → P[fun ω' ↦ cIso (h ω') | m] =ᵐ[P] fun ω' ↦ cIso (P[h | m] ω') :=
    fun _ h hint ↦ (cIso.toContinuousLinearMap.comp_condExp_comm hint).symm
  have hgEst_eq : ∀ k s ω,
      gEst k s (sgTrajectory Ω hne hcomp hconvΩ (rsgStepSize ε₀ α G V k) (gEst k)
        (rsgFixedLoop Ω hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω) ω =
      cIso (gEst0 k s (sgTrajectory K_dom hneK hcompK hconvK (rsgStepSize ε₀ α G V k)
        (gEst0 k) (rsgFixedLoop K_dom hneK hcompK hconvK α ε₀ G V gEst0 x₀0 t k) s ω) ω) := by
    intro k s ω
    have h1 : rsgFixedLoop Ω hne hcomp hconvΩ α ε₀ G V gEst x₀ t k =
        fun ω' ↦ cIso (rsgFixedLoop K_dom hneK hcompK hconvK α ε₀ G V gEst0 x₀0 t k ω') :=
      funext (hloop_comm k)
    rw [h1, htraj_comm]; dsimp [gEst]; rw [hcIso_eval]
  obtain ⟨r0, hr0⟩ := hopt0
  refine ⟨ΩProb, mΩ, P, hP, ℱ, πU, hπU, Ω, hne, hcomp, hconvΩ, f, α, ε₀, G, V, ε, ρ, gEst, x₀,
    t, hlip, fun _ ↦ convexOn_id convex_univ, ?_, ⟨cIso r0, (hopt_mem_iff r0).mpr hr0⟩, ?_,
    hα, hε₀, hG, hV, hε, hρ_eqU, hρ, fun x hx ↦ ?_, fun ω ↦ ⟨x₀0 ω, hx₀K ω, rfl⟩,
    fun k ↦ cIso.continuous.comp_stronglyMeasurable (hx₀_meas0 k), hℱ_link, ht_eq, ?_, ?_, ?_, ?_,
    ?_⟩
  · refine ⟨optVal (id : ℝ → ℝ) K_dom, ?_⟩; rintro _ ⟨x, hx, rfl⟩
    obtain ⟨r, hr, rfl⟩ := hx; rw [hf_exp, hcIso_eval]
    exact optVal_le_of_mem hbdd0 hr
  · refine ⟨ε₀, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨r, hr, rfl⟩ := hx.1
    refine (Metric.infDist_le_dist_of_mem ((hopt_mem_iff r0).mpr hr0)).trans ?_
    rw [dist_eq_norm, ← map_sub, cIso.norm_map, Real.norm_eq_abs, abs_le]
    rw [hK_eq] at hr
    have hr0' : r0 ∈ Set.Icc (0 : ℝ) ε₀ := hK_eq ▸ hr0.1
    constructor <;> linarith [hr.1, hr.2, hr0'.1, hr0'.2]
  · obtain ⟨r, hr, rfl⟩ := hx; rw [hf_exp, hcIso_eval, hopt_val_eq]; exact hbound0 r hr
  · intro k hk s hs
    simp_rw [hgEst_eq]
    exact cIso.continuous.comp_stronglyMeasurable (hg_meas0 k hk s hs)
  · intro k hk s hs
    simp_rw [hgEst_eq]
    exact cIso.toContinuousLinearMap.comp_memLp' (hg_L20 k hk s hs)
  · intro k hk s hs
    have h1 : rsgFixedLoop Ω hne hcomp hconvΩ α ε₀ G V gEst x₀ t k =
        fun ω' ↦ cIso (rsgFixedLoop K_dom hneK hcompK hconvK α ε₀ G V gEst0 x₀0 t k ω') :=
      funext (hloop_comm k)
    simp_rw [hgEst_eq]
    have hce := hcIso_condExp (ℱ k s) _ ((hg_L20 k hk s hs).integrable one_le_two)
    filter_upwards [hce, hg_sub0 k hk s hs] with ω hceω hsubω
    rw [hceω, h1, htraj_comm, hcIso_subdiff]
    exact hsubω
  · intro k hk s hs
    have hnorm_eq : (fun ω' ↦ ‖gEst k s (sgTrajectory Ω hne hcomp hconvΩ (rsgStepSize ε₀ α G V k)
        (gEst k) (rsgFixedLoop Ω hne hcomp hconvΩ α ε₀ G V gEst x₀ t k) s ω') ω'‖ ^ 2) =
        fun ω' ↦ ‖gEst0 k s (sgTrajectory K_dom hneK hcompK hconvK
          (rsgStepSize ε₀ α G V k) (gEst0 k)
          (rsgFixedLoop K_dom hneK hcompK hconvK α ε₀ G V gEst0 x₀0 t k) s ω') ω'‖ ^ 2 := by
      ext ω'; rw [hgEst_eq, cIso.norm_map]
    rw [hnorm_eq]; exact hg_mom0 k hk s hs
  · rw [outerRsgLoop_succ, outerRsgLoop_zero]
    have hfun : (fun ω ↦ expectedObj πU f (rsgFixedLoop Ω hne hcomp hconvΩ α ε₀ G V gEst x₀ t
        (rsgStages ε₀ α ε) ω) - optVal (expectedObj πU f) Ω) =
        fun ω ↦ (id : ℝ → ℝ) (rsgFixedLoop K_dom hneK hcompK hconvK α ε₀ G V gEst0 x₀0 t
          (rsgStages ε₀ α ε) ω) - optVal (id : ℝ → ℝ) K_dom := by
      ext ω; rw [hloop_comm, hf_exp, hcIso_eval, hopt_val_eq]; rfl
    rw [hfun]; exact hgt

end OuterConvergence

section JointBoolWitness

/-- **Joint intended-domain witness** for `subgradient_fixed_level_det` and
`mainresult_fixed_inner_det` on the non-smooth 2D space `Lp ℝ 2 (uniformOn univ)` over `Bool`:
with `Ω = closedBall 0 2`, `f(u, θ) = |u - (if θ then 1 else -1)|`, `V 0 = span {b₀}`,
`V (i + 1) = span {b₀, b₁}`, `α = 2, ε₀ = 4, G = 1, ε = 1 / 2, ρ = 1 / 2, t = 16`, every
standing and theorem hypothesis holds simultaneously and `outerRsgLoop` achieves optimality gap
at most `1 = 2 * ε`. -/
theorem exists_joint_nonvacuous_bool_rsg_witness :
    ∃ (π : Measure Bool) (_ : IsProbabilityMeasure π) (f : ℝ → Bool → ℝ)
      (Ω : Set (Lp ℝ 2 π)) (hclosed : IsClosed Ω) (hconvΩ : Convex ℝ Ω)
      (V : ℕ → Submodule ℝ (Lp ℝ 2 π)) (_ : ∀ i, CompleteSpace (V i))
      (hneV : ∀ i, (truncConstraint Ω (V i)).Nonempty)
      (gSel : ℕ → Lp ℝ 2 π → Lp ℝ 2 π) (x₀ : Lp ℝ 2 π),
      IsL2Lipschitz π f 1 ∧ (∀ θ : Bool, ConvexOn ℝ univ (fun u ↦ f u θ)) ∧
      (∀ x : Lp ℝ 2 π, Integrable (fun θ ↦ f (x θ) θ) π) ∧
      BddBelow (expectedObj π f '' Ω) ∧
      (∀ i, (optSet (expectedObj π f) (truncConstraint Ω (V i))).Nonempty) ∧
      Monotone V ∧ V 0 ≠ V 1 ∧
      (∀ x ∈ Ω, expectedObj π f x - optVal (expectedObj π f) Ω ≤ 4) ∧
      x₀ ∈ truncConstraint Ω (V 0) ∧
      (∀ i, ∀ x ∈ truncConstraint Ω (V i),
        gSel i x ∈ subdiffOn (expectedObj π f) (truncConstraint Ω (V i)) x) ∧
      (∀ i, ∀ x ∈ truncConstraint Ω (V i), ‖gSel i x‖ ≤ 1) ∧
      1 / 2 ≤ rhoEps (expectedObj π f) (truncConstraint Ω (V 1)) (1 / 2) ∧
      optVal (expectedObj π f) (truncConstraint Ω (V 1)) - optVal (expectedObj π f) Ω ≤ 0 ∧
      (let innerLoop := fun i xPrev ↦
        detRsgFixedLoop (truncConstraint Ω (V i)) (hneV i) (isComplete_truncConstraint hclosed)
          (convex_truncConstraint hconvΩ) 2 4 1 (gSel i) xPrev 16 (rsgStages 4 2 (1 / 2))
      expectedObj π f (outerRsgLoop innerLoop x₀ 2) - optVal (expectedObj π f) Ω ≤ 1) := by
  let π : Measure Bool := uniformOn (univ : Set Bool)
  have hprob : IsProbabilityMeasure π := isProbabilityMeasure_uniformOn finite_univ univ_nonempty
  let c : Bool → ℝ := fun θ ↦ if θ then 1 else -1
  let f : ℝ → Bool → ℝ := fun u θ ↦ |u - c θ|
  have hint_all : ∀ g : Bool → ℝ, Integrable g π := fun g ↦ by
    have h := Finset.integrable_uniformOn_finset (Finset.univ : Finset Bool) g
    rwa [Finset.coe_univ] at h
  have hint_eval : ∀ g : Bool → ℝ, ∫ θ, g θ ∂π = (g true + g false) / 2 := fun g ↦ by
    have h := TauCeti.Probability.integral_uniformOn_univ (α := Bool) g
    change ∫ θ, g θ ∂π = (Fintype.card Bool : ℝ)⁻¹ • ∑ x : Bool, g x at h; rw [h]; simp; ring
  let b₀ : Lp ℝ 2 π := Lp.const 2 π (1 : ℝ)
  have hc_mem : MemLp c 2 π := MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
    (Eventually.of_forall fun θ ↦ by cases θ <;> norm_num [c])
  let b₁ : Lp ℝ 2 π := hc_mem.toLp c
  have hb₀_pt := eq_everywhere_of_ae_uniformOn_fin (Lp.coeFn_const 2 π (1 : ℝ))
  have hb₁_pt := eq_everywhere_of_ae_uniformOn_fin hc_mem.coeFn_toLp
  have h0_pt := eq_everywhere_of_ae_uniformOn_fin (Lp.coeFn_zero ℝ 2 π)
  have hsub_pt : ∀ x₁ x₂ : Lp ℝ 2 π, ∀ θ : Bool, (x₁ - x₂ : Lp ℝ 2 π) θ = x₁ θ - x₂ θ :=
    fun x₁ x₂ ↦ eq_everywhere_of_ae_uniformOn_fin (Lp.coeFn_sub x₁ x₂)
  have hsmul_pt : ∀ (a : ℝ) (x : Lp ℝ 2 π) (θ : Bool), (a • x : Lp ℝ 2 π) θ = a * x θ :=
    fun a x ↦ eq_everywhere_of_ae_uniformOn_fin (Lp.coeFn_smul a x)
  have hnorm_sq : ∀ z : Lp ℝ 2 π, ‖z‖ ^ 2 = ((z true) ^ 2 + (z false) ^ 2) / 2 := fun z ↦ by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, hint_eval]; simp [sq]
  have hb₁_norm : ‖b₁‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
    rw [hnorm_sq, hb₁_pt true, hb₁_pt false]; norm_num [c])
  have hb₀₁ : ⟪b₀, b₁⟫_ℝ = 0 := by
    rw [L2.inner_def, hint_eval, hb₀_pt true, hb₀_pt false, hb₁_pt true, hb₁_pt false]; simp [c]
  have hlip : IsL2Lipschitz π f 1 := isL2Lipschitz_one_uniformOn f
    fun θ u v ↦ by simpa [f] using abs_abs_sub_abs_le_abs_sub (u - c θ) (v - c θ)
  have hconv_f : ∀ θ : Bool, ConvexOn ℝ univ (fun u ↦ f u θ) := fun θ ↦ convexOn_abs_sub (c θ)
  have hint_f : ∀ x : Lp ℝ 2 π, Integrable (fun θ ↦ f (x θ) θ) π := fun _ ↦ hint_all _
  have hexp : ∀ x : Lp ℝ 2 π, expectedObj π f x = (|x true - 1| + |x false + 1|) / 2 :=
    fun x ↦ by rw [expectedObj_def, hint_eval]; simp [f, c, sub_neg_eq_add]
  have hb₁_zero : expectedObj π f b₁ = 0 := by
    rw [hexp b₁, hb₁_pt true, hb₁_pt false]; simp [c]
  let Ω : Set (Lp ℝ 2 π) := Metric.closedBall 0 2
  have hclosed : IsClosed Ω := Metric.isClosed_closedBall
  have hconvΩ : Convex ℝ Ω := convex_closedBall 0 2
  have h0_Ω : (0 : Lp ℝ 2 π) ∈ Ω := Metric.mem_closedBall_self (by norm_num)
  have hb₁_Ω : b₁ ∈ Ω := by
    simp only [Ω, Metric.mem_closedBall, dist_zero_right, hb₁_norm]; norm_num
  let V : ℕ → Submodule ℝ (Lp ℝ 2 π) := fun i ↦
    if i = 0 then Submodule.span ℝ {b₀} else Submodule.span ℝ {b₀, b₁}
  have hV_comp : ∀ i, CompleteSpace (V i) := fun i ↦ by
    by_cases hi : i = 0
    · have hVi : V i = Submodule.span ℝ {b₀} := by simp [V, hi]
      rw [hVi]
      exact (FiniteDimensional.span_of_finite ℝ (Set.finite_singleton b₀)).completeSpace ℝ _
    · have hVi : V i = Submodule.span ℝ {b₀, b₁} := by simp [V, hi]
      rw [hVi]
      exact (FiniteDimensional.span_of_finite ℝ
        ((Set.finite_singleton b₁).insert b₀)).completeSpace ℝ _
  have hV_mono : Monotone V := fun i j hij ↦ by
    dsimp only [V]; split_ifs with hi hj hj
    · exact le_rfl
    · exact Submodule.span_mono (by simp)
    · exfalso; exact hi (Nat.le_zero.mp (hj ▸ hij))
    · exact le_rfl
  have hV_ne : V 0 ≠ V 1 := by
    intro heq
    have hmem : b₁ ∈ V 1 := by
      simp only [V, one_ne_zero, ↓reduceIte]
      exact Submodule.subset_span (by simp)
    rw [← heq] at hmem
    simp only [V, ↓reduceIte] at hmem
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
    have h1 : ⟪b₁, b₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb₁_norm, one_pow]
    have h0 : ⟪b₁, b₁⟫_ℝ = 0 := by
      calc ⟪b₁, b₁⟫_ℝ = ⟪r • b₀, b₁⟫_ℝ := by rw [← hr]
        _ = r * ⟪b₀, b₁⟫_ℝ := real_inner_smul_left _ _ _
        _ = 0 := by rw [hb₀₁, mul_zero]
    linarith
  have hneV : ∀ i, (truncConstraint Ω (V i)).Nonempty := fun i ↦ ⟨0, h0_Ω, (V i).zero_mem⟩
  have hb₁_in_V : ∀ {i : ℕ}, i ≠ 0 → b₁ ∈ truncConstraint Ω (V i) := fun hi ↦
    ⟨hb₁_Ω, by simp only [V, hi, ↓reduceIte]; exact Submodule.subset_span (by simp)⟩
  have hbdd_Ω : BddBelow (expectedObj π f '' Ω) :=
    ⟨0, forall_mem_image.mpr fun x _ ↦ by rw [hexp]; positivity⟩
  have hopt_Ω : optVal (expectedObj π f) Ω = 0 := le_antisymm
    (by rw [← hb₁_zero]; exact optVal_le_of_mem hbdd_Ω hb₁_Ω)
    (le_csInf ⟨expectedObj π f b₁, mem_image_of_mem _ hb₁_Ω⟩
      (forall_mem_image.mpr fun x _ ↦ by rw [hexp]; positivity))
  have hoptV : ∀ i, (optSet (expectedObj π f) (truncConstraint Ω (V i))).Nonempty := by
    intro i; by_cases hi : i = 0
    · refine ⟨0, ⟨h0_Ω, (V i).zero_mem⟩, le_antisymm ?_ ?_⟩
      · refine le_csInf ⟨expectedObj π f 0, mem_image_of_mem _ ⟨h0_Ω, (V i).zero_mem⟩⟩ ?_
        rintro _ ⟨y, ⟨_, hyV⟩, rfl⟩
        simp only [V, hi, ↓reduceIte] at hyV
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hyV
        rw [hexp 0, h0_pt true, h0_pt false, Pi.zero_apply, Pi.zero_apply,
          hexp, hsmul_pt, hsmul_pt, hb₀_pt true, hb₀_pt false,
          Function.const_apply, Function.const_apply, mul_one,
          show (|(0 : ℝ) - 1| + |(0 : ℝ) + 1|) / 2 = 1 by norm_num]
        linarith [neg_le_abs (r - 1), le_abs_self (r + 1)]
      · exact optVal_le_of_mem
          (hbdd_Ω.mono (image_mono fun _ hx ↦ (mem_truncConstraint_iff.mp hx).1))
          ⟨h0_Ω, (V i).zero_mem⟩
    · have hb := hb₁_in_V hi
      refine ⟨b₁, hb, le_antisymm ?_ ?_⟩
      · rw [hb₁_zero]
        exact le_csInf ⟨expectedObj π f b₁, mem_image_of_mem _ hb⟩
          (forall_mem_image.mpr fun x _ ↦ by rw [hexp]; positivity)
      · exact optVal_le_of_mem
          (hbdd_Ω.mono (image_mono fun _ hx ↦ (mem_truncConstraint_iff.mp hx).1)) hb
  have hopt1_eq : optVal (expectedObj π f) (truncConstraint Ω (V 1)) = 0 := by
    have hb := hb₁_in_V one_ne_zero
    refine le_antisymm ?_
      (le_csInf ⟨expectedObj π f b₁, mem_image_of_mem _ hb⟩
        (forall_mem_image.mpr fun x _ ↦ by rw [hexp]; positivity))
    rw [← hb₁_zero]
    exact optVal_le_of_mem
      (hbdd_Ω.mono (image_mono fun _ hx ↦ (mem_truncConstraint_iff.mp hx).1)) hb
  have hbound : ∀ x ∈ Ω, expectedObj π f x - optVal (expectedObj π f) Ω ≤ 4 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hsq : ((x true) ^ 2 + (x false) ^ 2) / 2 ≤ 4 := by
      rw [← hnorm_sq]; nlinarith [norm_nonneg x]
    have hxt_abs : |x true| ≤ 3 :=
      abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (x false)]) (by norm_num))
    have hxf_abs : |x false| ≤ 3 :=
      abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (x true)]) (by norm_num))
    have h1 : |x true - 1| ≤ 4 :=
      abs_le.mpr ⟨by linarith [(abs_le.mp hxt_abs).1], by linarith [(abs_le.mp hxt_abs).2]⟩
    have h2 : |x false + 1| ≤ 4 :=
      abs_le.mpr ⟨by linarith [(abs_le.mp hxf_abs).1], by linarith [(abs_le.mp hxf_abs).2]⟩
    rw [hexp x, hopt_Ω, sub_zero]; linarith
  let gFun : Lp ℝ 2 π → Bool → ℝ := fun x θ ↦
    if x θ < c θ then -1 else if c θ < x θ then 1 else 0
  have hg_mem : ∀ x : Lp ℝ 2 π, MemLp (gFun x) 2 π := fun x ↦
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (Eventually.of_forall fun θ ↦ by dsimp [gFun]; split_ifs <;> norm_num)
  let gSel : ℕ → Lp ℝ 2 π → Lp ℝ 2 π := fun i x ↦ truncSubgrad (V i) ((hg_mem x).toLp (gFun x))
  have hg_norm : ∀ i, ∀ x ∈ truncConstraint Ω (V i), ‖gSel i x‖ ≤ 1 := fun i x _ ↦ by
    refine (norm_truncSubgrad_le (V i) _).trans ?_
    refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [hnorm_sq]
    have hg_pt := eq_everywhere_of_ae_uniformOn_fin (hg_mem x).coeFn_toLp
    have hpt : ∀ θ : Bool, (((hg_mem x).toLp (gFun x) : Lp ℝ 2 π) θ) ^ 2 ≤ 1 := fun θ ↦ by
      rw [hg_pt θ]; dsimp [gFun]; split_ifs <;> norm_num
    linarith [hpt true, hpt false]
  have hg_sub : ∀ i, ∀ x ∈ truncConstraint Ω (V i),
      gSel i x ∈ subdiffOn (expectedObj π f) (truncConstraint Ω (V i)) x := by
    intro i x hx
    rw [mem_subdiffOn_iff]
    refine ⟨hx, fun y hy ↦ ?_⟩
    have hpws : IsPointwiseSubgrad π f x ((hg_mem x).toLp (gFun x)) := fun z ↦ by
      filter_upwards [(hg_mem x).coeFn_toLp] with θ hθ
      rw [hθ]; simp only [RCLike.inner_apply, conj_trivial, f, gFun]
      split_ifs with hlt hgt
      · rw [abs_of_neg (sub_neg.mpr hlt)]; linarith [neg_le_abs (z θ - c θ)]
      · rw [abs_of_pos (sub_pos.mpr hgt)]; linarith [le_abs_self (z θ - c θ)]
      · have heq : x θ = c θ := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        rw [heq, sub_self, abs_zero, mul_zero, sub_zero]; exact abs_nonneg _
    have hglobal := mem_subdiff_expectedObj_of_isPointwiseSubgrad hpws hint_f
    have hinner : ⟪gSel i x, y - x⟫_ℝ = ⟪(hg_mem x).toLp (gFun x), y - x⟫_ℝ :=
      inner_truncSubgrad_eq_of_mem_right (V i) _ ((V i).sub_mem hy.2 hx.2)
    rw [hinner]; exact mem_subdiff_iff.mp hglobal y
  have hρ_le : 1 / 2 ≤ rhoEps (expectedObj π f) (truncConstraint Ω (V 1)) (1 / 2) := by
    let K₁ := truncConstraint Ω (V 1)
    let w₀ : Lp ℝ 2 π := (1 / 2 : ℝ) • b₁
    have hw₀_V : w₀ ∈ V 1 := (V 1).smul_mem (1 / 2) (hb₁_in_V one_ne_zero).2
    have hw₀_Ω : w₀ ∈ Ω := by
      simp only [Ω, Metric.mem_closedBall, dist_zero_right, w₀, norm_smul, Real.norm_eq_abs,
        hb₁_norm]
      norm_num
    have hw₀_lvl : w₀ ∈ levelSet (expectedObj π f) K₁ (1 / 2) := by
      refine ⟨⟨hw₀_Ω, hw₀_V⟩, ?_⟩
      rw [hexp, hopt1_eq, sub_zero, hsmul_pt, hsmul_pt, hb₁_pt true, hb₁_pt false]
      norm_num [c]
    have hbdd_K₁ : BddBelow (expectedObj π f '' K₁) := hbdd_Ω.mono (image_mono fun _ hx ↦ hx.1)
    have hopt_K₁ : (optSet (expectedObj π f) K₁).Nonempty := hoptV 1
    have hclosed_K₁ : IsClosed K₁ := isClosed_truncConstraint hclosed
    have hconv_K₁ : Convex ℝ K₁ := convex_truncConstraint hconvΩ
    have hb₁_opt : b₁ ∈ optSet (expectedObj π f) K₁ :=
      ⟨hb₁_in_V one_ne_zero, hb₁_zero.trans hopt1_eq.symm⟩
    have hbddB : BddAbove ((fun x ↦ Metric.infDist x (optSet (expectedObj π f) K₁)) ''
        levelSet (expectedObj π f) K₁ (1 / 2)) := by
      refine ⟨1, forall_mem_image.mpr fun x ⟨_, hxl⟩ ↦ ?_⟩
      rw [hopt1_eq, sub_zero, hexp] at hxl
      refine (Metric.infDist_le_dist_of_mem hb₁_opt).trans ?_
      rw [dist_eq_norm]
      refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [hnorm_sq, hsub_pt x b₁ true, hsub_pt x b₁ false, hb₁_pt true, hb₁_pt false]
      have hct : c true = 1 := rfl; have hcf : c false = -1 := rfl
      rw [hct, hcf, sub_neg_eq_add, ← sq_abs (x true - 1), ← sq_abs (x false + 1)]
      nlinarith [abs_nonneg (x true - 1), abs_nonneg (x false + 1)]
    have hB_le : BEps (expectedObj π f) K₁ (1 / 2) ≤ 1 := by
      refine csSup_le ⟨_, ⟨w₀, hw₀_lvl, rfl⟩⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      refine (Metric.infDist_le_dist_of_mem hb₁_opt).trans ?_
      rw [dist_eq_norm]
      refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [hnorm_sq, hsub_pt x b₁ true, hsub_pt x b₁ false, hb₁_pt true, hb₁_pt false]
      have hct : c true = 1 := rfl; have hcf : c false = -1 := rfl
      have hxl := hx.2; rw [hopt1_eq, sub_zero, hexp] at hxl
      rw [hct, hcf, sub_neg_eq_add, ← sq_abs (x true - 1), ← sq_abs (x false + 1)]
      nlinarith [abs_nonneg (x true - 1), abs_nonneg (x false + 1)]
    have hB_pos : 0 < BEps (expectedObj π f) K₁ (1 / 2) :=
      BEps_pos_of_nonempty_levelSet hclosed_K₁
        (continuous_expectedObj_of_isL2Lipschitz hlip hint_f) hopt_K₁ ⟨w₀, hw₀_lvl⟩ (by norm_num)
        hbddB
    have hdiv := div_BEps_le_rhoEps hopt_K₁ ⟨w₀, hw₀_lvl⟩ hB_pos hbddB hclosed_K₁
      (continuous_expectedObj_of_isL2Lipschitz hlip hint_f)
      (convexOn_univ_expectedObj (Eventually.of_forall hconv_f) hint_f) hconv_K₁ hbdd_K₁
    have hle : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) / BEps (expectedObj π f) K₁ (1 / 2) :=
      (le_div_iff₀ hB_pos).mpr (by linarith)
    exact hle.trans hdiv
  have hmain := mainresult_fixed_inner_det hclosed hconvΩ V hV_mono hneV
    (continuous_expectedObj_of_isL2Lipschitz hlip hint_f)
    (convexOn_univ_expectedObj (Eventually.of_forall hconv_f) hint_f) hbdd_Ω hoptV
    (α := 2) (ε₀ := 4) (G := 1) (ε := 1 / 2) (ρ := 1 / 2) (ε₁ := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbound
    (x₀ := 0) (t := fun _ ↦ 16) ⟨h0_Ω, (V 0).zero_mem⟩ hg_sub hg_norm 1 hρ_le
    (by norm_num) (by rw [hopt1_eq, hopt_Ω]; norm_num) (by norm_num)
  exact ⟨π, hprob, f, Ω, hclosed, hconvΩ, V, hV_comp, hneV, gSel, 0, hlip, hconv_f, hint_f,
    hbdd_Ω, hoptV, hV_mono, hV_ne, hbound, ⟨h0_Ω, (V 0).zero_mem⟩, hg_sub, hg_norm, hρ_le,
    by rw [hopt1_eq, hopt_Ω]; norm_num, hmain.1.trans (by norm_num)⟩

end JointBoolWitness

end Papers.arxiv_2207_02078

