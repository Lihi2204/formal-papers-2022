module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Ennaji, Quentin Mérigot, Luca Nenna,
   Brendan Pass, "Robust risk management via multi-marginal optimal transport",
   arXiv:2211.07694 (v1), https://arxiv.org/abs/2211.07694. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07694.HigherDimAssets
import PaperLib.Analysis.InnerProductSpace.Kirszbraun
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Higher-Dimensional Assets: Local Lipschitz Submanifold Support Bounds (Proposition 28)

This module formalizes Proposition 28 of Section 5 of Ennaji–Mérigot–Nenna–Pass
(`arXiv:2211.07694v1`) under standard Lean axioms, proving that in a neighborhood of any point
`(α₀, x₁₀, x₂₀) ∈ (0, ∞) × X₁ × X₂` where the mixed Hessian `mixedHessian12 b x₁₀ x₂₀` is
invertible, the support of any optimal augmented plan `π` lies in a Lipschitz submanifold of
dimension at most `n + 1`, and improving the dimension bound to at most `n` whenever the positive
mixed differential condition `IsMixedDiffPos b x₁₀ x₂₀` holds.

## Main declarations

* `Papers.«arxiv-2211.07694».exists_nhds_support_submanifold_dim_succ`: local Lipschitz
  submanifold bound of dimension at most `n + 1` under invertible `mixedHessian12`.
* `Papers.«arxiv-2211.07694».exists_nhds_support_submanifold_dim`: improved local Lipschitz
  submanifold bound of dimension at most `n` under `IsMixedDiffPos`.

## Source correspondence

* Section 5 (`\label{section:hdim}`, Proposition 28, lines 790–795):
  `exists_nhds_support_submanifold_dim_succ`, `exists_nhds_support_submanifold_dim`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2211_07694

open scoped FinCases

/-! ### Proposition 28: Local Lipschitz submanifold bounds on optimal support -/

private lemma minty_quadratic_bound_dim2 {n : ℕ}
    {X₁ X₂ : Set (EuclideanSpace ℝ (Fin n))} (hX₁ : IsCompact X₁) (hX₂ : IsCompact X₂)
    {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α)
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁X₁ : μ₁ X₁ = 1) (hμ₂X₂ : μ₂ X₂ = 1)
    {b : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} (hb : ContDiff ℝ 2 b)
    {π : Measure (∀ i : Fin 3,
      Fin.cases (motive := fun _ ↦ Type) ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) i)}
    (hopt : IsOptimalMultiPlan (augMarginals α ![μ₁, μ₂])
      (effectiveSurplus (fun x ↦ b (x 0, x 1))) π)
    {α₀ : ℝ} {x₁₀ x₂₀ : EuclideanSpace ℝ (Fin n)} (hα₀ : 0 < α₀)
    {e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    (he : e.toContinuousLinearMap = mixedHessian12 b x₁₀ x₂₀)
    (ε : ℝ) (hε : 0 < ε) :
    let E := EuclideanSpace ℝ (Fin n)
    let g₁ : E := gradX1 b x₁₀ x₂₀
    let g₂ : E := gradX2 b x₁₀ x₂₀
    let κ : ℝ := inner ℝ g₂ (e.symm g₁)
    let uMap : ℝ × E × E → E := fun q ↦
      q.2.1 + (α₀⁻¹ * q.1) • (ContinuousLinearMap.adjoint (e.symm.toContinuousLinearMap) g₂)
    let vMap : ℝ × E × E → E := fun q ↦ e q.2.2 + (α₀⁻¹ * q.1) • g₁
    let pPlus : ℝ × E × E → E := fun q ↦ (1 / 2 : ℝ) • (uMap q + vMap q)
    let pMinus : ℝ × E × E → E := fun q ↦ (1 / 2 : ℝ) • (uMap q - vMap q)
    let π_prod : Measure (ℝ × E × E) := π.map (fun z ↦ (z 0, z 1, z 2))
    ∃ U : Set (ℝ × E × E), IsOpen U ∧ (α₀, x₁₀, x₂₀) ∈ U ∧
      ∀ p ∈ π_prod.support ∩ U, ∀ q ∈ π_prod.support ∩ U,
        α₀ * ‖pMinus (q - p)‖ ^ 2 + α₀⁻¹ * κ * (q.1 - p.1) ^ 2 ≤
          α₀ * ‖pPlus (q - p)‖ ^ 2 + ε * ‖q - p‖ ^ 2 := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let Y : Fin 3 → Type := Fin.cases (motive := fun _ ↦ Type) ℝ (fun _ : Fin 2 ↦ E)
  let g₁ : E := gradX1 b x₁₀ x₂₀
  let g₂ : E := gradX2 b x₁₀ x₂₀
  let κ : ℝ := inner ℝ g₂ (e.symm g₁)
  let uMap : ℝ × E × E → E := fun q ↦
    q.2.1 + (α₀⁻¹ * q.1) • (ContinuousLinearMap.adjoint (e.symm.toContinuousLinearMap) g₂)
  let vMap : ℝ × E × E → E := fun q ↦ e q.2.2 + (α₀⁻¹ * q.1) • g₁
  let pPlus : ℝ × E × E → E := fun q ↦ (1 / 2 : ℝ) • (uMap q + vMap q)
  let pMinus : ℝ × E × E → E := fun q ↦ (1 / 2 : ℝ) • (uMap q - vMap q)
  let toProd : (∀ i : Fin 3, Y i) → ℝ × E × E := fun z ↦ (z 0, z 1, z 2)
  let fromProd : ℝ × E × E → ∀ i : Fin 3, Y i :=
    fun p ↦ Fin.cases p.1 (Fin.cases p.2.1 (fun _ ↦ p.2.2))
  let π_prod : Measure (ℝ × E × E) := π.map toProd
  have htoProd_cont : Continuous toProd :=
    (continuous_apply (0 : Fin 3)).prodMk
      ((continuous_apply (1 : Fin 3)).prodMk (continuous_apply (2 : Fin 3)))
  have hfromProd_cont : Continuous fromProd :=
    continuous_pi (Fin.cases continuous_fst
      (Fin.cases (continuous_fst.comp continuous_snd) (fun _ ↦ continuous_snd.comp continuous_snd)))
  have hsupp_from : ∀ p ∈ π_prod.support, fromProd p ∈ π.support := fun p hp ↦ by
    rw [Measure.mem_support_iff_forall]
    intro V hV
    have hpre : toProd ⁻¹' (fromProd ⁻¹' interior V) = interior V := by
      ext z; simp [show fromProd (toProd z) = z by funext i; fin_cases i <;> rfl]
    have hpos := (Measure.mem_support_iff_forall p).mp hp _
      (hfromProd_cont.continuousAt.preimage_mem_nhds (interior_mem_nhds.mpr hV))
    rw [Measure.map_apply htoProd_cont.measurable
      (isOpen_interior.measurableSet.preimage hfromProd_cont.measurable), hpre] at hpos
    exact hpos.trans_le (measure_mono interior_subset)
  let K : ∀ i : Fin 3, Set (Y i) :=
    Fin.cases (motive := fun i ↦ Set (Y i)) (Set.Icc (α 0) (α 1) : Set ℝ)
      (Fin.cases (motive := fun _ ↦ Set E) X₁ (fun _ ↦ X₂))
  have hK : ∀ i : Fin 3, IsCompact (K i) :=
    Fin.cases (motive := fun i ↦ IsCompact (K i))
      (isCompact_Icc : IsCompact (Set.Icc (α 0) (α 1)))
      (Fin.cases (motive := fun j ↦ IsCompact (K j.succ))
        (hX₁ : IsCompact X₁) (fun _ ↦ (hX₂ : IsCompact X₂)))
  let μ : ∀ i : Fin 3, Measure (Y i) := augMarginals α ![μ₁, μ₂]
  have _ : ∀ i : Fin 3, IsProbabilityMeasure (μ i) :=
    Fin.cases (motive := fun i ↦ IsProbabilityMeasure (μ i))
      ((augMarginals_zero α ![μ₁, μ₂]).symm.ndrec (motive := fun ν ↦ IsProbabilityMeasure ν)
        (isProbabilityMeasure_spectralMeasure hα))
      (Fin.cases (motive := fun j ↦ IsProbabilityMeasure (μ j.succ))
        ((augMarginals_succ α ![μ₁, μ₂] 0).symm.ndrec (motive := fun ν ↦ IsProbabilityMeasure ν)
          (‹IsProbabilityMeasure μ₁› : IsProbabilityMeasure (![μ₁, μ₂] 0)))
        (fun j ↦ by
          have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
          exact (augMarginals_succ α ![μ₁, μ₂] 1).symm.ndrec
            (motive := fun ν ↦ IsProbabilityMeasure ν)
            (‹IsProbabilityMeasure μ₂› : IsProbabilityMeasure (![μ₁, μ₂] 1))))
  have hμ0K0 : spectralMeasure α (Set.Icc (α 0) (α 1)) = 1 := by
    rw [spectralMeasure_def,
      Measure.map_apply_of_aemeasurable hα.aemeasurable_restrict_Ioo measurableSet_Icc,
      Measure.restrict_apply' measurableSet_Ioo,
      Set.inter_eq_right.mpr fun m hm ↦ hα.mem_Icc_of_mem_Icc (Set.Ioo_subset_Icc_self hm),
      Real.volume_Ioo]
    norm_num
  have hμK : ∀ i : Fin 3, μ i (K i) = 1 :=
    Fin.cases (motive := fun i ↦ μ i (K i) = 1)
      ((augMarginals_zero α ![μ₁, μ₂]).symm.ndrec (motive := fun ν ↦ ν (K 0) = 1) hμ0K0)
      (Fin.cases (motive := fun j ↦ μ j.succ (K j.succ) = 1)
        ((augMarginals_succ α ![μ₁, μ₂] 0).symm.ndrec
          (motive := fun ν ↦ ν (K (Fin.succ 0)) = 1) hμ₁X₁)
        (fun j ↦ by
          have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
          exact (augMarginals_succ α ![μ₁, μ₂] 1).symm.ndrec
            (motive := fun ν ↦ ν (K (Fin.succ 1)) = 1) hμ₂X₂))
  let s : (∀ i : Fin 3, Y i) → ℝ := effectiveSurplus (fun x : Fin 2 → E ↦ b (x 0, x 1))
  have hs_cont : Continuous s := by
    have hs_eq : s = fun z : ∀ i : Fin 3, Y i ↦
        @HMul.hMul ℝ ℝ ℝ _ (z 0) (b (z 1, z 2)) := funext fun z ↦ effectiveSurplus_apply _ z
    rw [hs_eq]
    exact Continuous.mul (M := ℝ) (continuous_apply (0 : Fin 3))
      (hb.continuous.comp ((continuous_apply (1 : Fin 3)).prodMk (continuous_apply (2 : Fin 3))))
  have hswap : ∀ p ∈ π_prod.support, ∀ q ∈ π_prod.support,
      0 ≤ (p.1 * b (p.2.1, p.2.2) + q.1 * b (q.2.1, q.2.2) -
            q.1 * b (p.2.1, p.2.2) - p.1 * b (q.2.1, q.2.2)) +
          (p.1 * b (p.2.1, p.2.2) + q.1 * b (q.2.1, q.2.2) -
            p.1 * b (q.2.1, p.2.2) - q.1 * b (p.2.1, q.2.2)) +
          (p.1 * b (p.2.1, p.2.2) + q.1 * b (q.2.1, q.2.2) -
            p.1 * b (p.2.1, q.2.2) - q.1 * b (q.2.1, p.2.2)) := fun p hp q hq ↦ by
    have h0 := surplus_add_ge_update_swap_of_mem_support hK hμK hs_cont hopt
      (hsupp_from p hp) (hsupp_from q hq) 0
    have h1 := surplus_add_ge_update_swap_of_mem_support hK hμK hs_cont hopt
      (hsupp_from p hp) (hsupp_from q hq) 1
    have h2 := surplus_add_ge_update_swap_of_mem_support hK hμK hs_cont hopt
      (hsupp_from p hp) (hsupp_from q hq) 2
    dsimp only [s] at h0 h1 h2
    simp only [effectiveSurplus_apply] at h0 h1 h2
    change (q.1 * b (p.2.1, p.2.2) + p.1 * b (q.2.1, q.2.2)) ≤
      p.1 * b (p.2.1, p.2.2) + q.1 * b (q.2.1, q.2.2) at h0
    change (p.1 * b (q.2.1, p.2.2) + q.1 * b (p.2.1, q.2.2)) ≤
      p.1 * b (p.2.1, p.2.2) + q.1 * b (q.2.1, q.2.2) at h1
    change (p.1 * b (p.2.1, q.2.2) + q.1 * b (q.2.1, p.2.2)) ≤
      p.1 * b (p.2.1, p.2.2) + q.1 * b (q.2.1, q.2.2) at h2
    linarith
  let G1 : E × E → E := fun y ↦ gradX1 b y.1 y.2
  let G2 : E × E → E := fun y ↦ gradX2 b y.1 y.2
  have hG1_cont : Continuous G1 := (contDiff_uncurry_gradX1 hb).continuous
  have hG2_cont : Continuous G2 := (contDiff_uncurry_gradX2 hb).continuous
  have hMH_cont : Continuous (fun y : E × E ↦ mixedHessian12 b y.1 y.2) :=
    continuous_uncurry_mixedHessian12 hb
  have hquad_id : ∀ q : ℝ × E × E,
      α₀ * ‖pPlus q‖ ^ 2 - α₀ * ‖pMinus q‖ ^ 2 - α₀⁻¹ * κ * q.1 ^ 2 =
        q.1 * inner ℝ g₁ q.2.1 + q.1 * inner ℝ g₂ q.2.2 + α₀ * inner ℝ (e q.2.2) q.2.1 := by
    intro q
    have hvu : inner ℝ (vMap q) (uMap q) = ‖pPlus q‖ ^ 2 - ‖pMinus q‖ ^ 2 := by
      have hp : ‖pPlus q‖ ^ 2 =
          (1 / 4 : ℝ) * (‖uMap q‖ ^ 2 + 2 * inner ℝ (uMap q) (vMap q) + ‖vMap q‖ ^ 2) := by
        rw [show pPlus q = (1 / 2 : ℝ) • (uMap q + vMap q) from rfl, norm_smul,
          Real.norm_of_nonneg (by norm_num), mul_pow, norm_add_sq_real]; ring
      have hm : ‖pMinus q‖ ^ 2 =
          (1 / 4 : ℝ) * (‖uMap q‖ ^ 2 - 2 * inner ℝ (uMap q) (vMap q) + ‖vMap q‖ ^ 2) := by
        rw [show pMinus q = (1 / 2 : ℝ) • (uMap q - vMap q) from rfl, norm_smul,
          Real.norm_of_nonneg (by norm_num), mul_pow, norm_sub_sq_real]; ring
      rw [hp, hm, real_inner_comm (uMap q) (vMap q)]; ring
    have hadj₁ : inner ℝ (e q.2.2)
        (ContinuousLinearMap.adjoint (e.symm.toContinuousLinearMap) g₂) = inner ℝ g₂ q.2.2 := by
      rw [ContinuousLinearMap.adjoint_inner_right]
      change inner ℝ (e.symm (e q.2.2)) g₂ = _; rw [e.symm_apply_apply, real_inner_comm]
    have hadj₂ : inner ℝ g₁
        (ContinuousLinearMap.adjoint (e.symm.toContinuousLinearMap) g₂) = κ := by
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]; rfl
    have hexp : inner ℝ (vMap q) (uMap q) =
        inner ℝ (e q.2.2) q.2.1 + (α₀⁻¹ * q.1) * inner ℝ g₂ q.2.2 +
          (α₀⁻¹ * q.1) * inner ℝ g₁ q.2.1 + (α₀⁻¹ * q.1) ^ 2 * κ := by
      dsimp only [vMap, uMap]
      rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_right, inner_smul_left,
        inner_smul_left, inner_smul_right, hadj₁, hadj₂, real_inner_comm q.2.1 g₁,
        starRingEnd_apply, star_trivial]
      ring
    have hcomb : α₀ * (‖pPlus q‖ ^ 2 - ‖pMinus q‖ ^ 2) - α₀⁻¹ * κ * q.1 ^ 2 =
        q.1 * inner ℝ g₁ q.2.1 + q.1 * inner ℝ g₂ q.2.2 + α₀ * inner ℝ (e q.2.2) q.2.1 := by
      rw [← hvu, hexp]; have ha0 : α₀ ≠ 0 := hα₀.ne'; field_simp [ha0]; ring
    linarith
  let δ : ℝ := min 1 (ε / (32 + 16 * α₀ + 8 * ‖e.toContinuousLinearMap‖))
  have hδ_pos : 0 < δ :=
    lt_min zero_lt_one (div_pos hε (by linarith [norm_nonneg e.toContinuousLinearMap]))
  have hU_b : ∀ᶠ y in 𝓝 (x₁₀, x₂₀), ‖G1 y - g₁‖ < δ ∧ ‖G2 y - g₂‖ < δ ∧
      ‖mixedHessian12 b y.1 y.2 - mixedHessian12 b x₁₀ x₂₀‖ < δ := by
    have h1 : ∀ᶠ y in 𝓝 (x₁₀, x₂₀), ‖G1 y - g₁‖ < δ := by
      filter_upwards [(hG1_cont.continuousAt.tendsto) (Metric.ball_mem_nhds (G1 (x₁₀, x₂₀)) hδ_pos)]
        with y hy using by simpa [G1, g₁, dist_eq_norm] using hy
    have h2 : ∀ᶠ y in 𝓝 (x₁₀, x₂₀), ‖G2 y - g₂‖ < δ := by
      filter_upwards [(hG2_cont.continuousAt.tendsto) (Metric.ball_mem_nhds (G2 (x₁₀, x₂₀)) hδ_pos)]
        with y hy using by simpa [G2, g₂, dist_eq_norm] using hy
    have h3 : ∀ᶠ y in 𝓝 (x₁₀, x₂₀),
        ‖mixedHessian12 b y.1 y.2 - mixedHessian12 b x₁₀ x₂₀‖ < δ := by
      filter_upwards [(hMH_cont.continuousAt.tendsto)
        (Metric.ball_mem_nhds (mixedHessian12 b x₁₀ x₂₀) hδ_pos)]
        with y hy using by simpa [dist_eq_norm] using hy
    exact h1.and (h2.and h3)
  have hU_a : ∀ᶠ a in 𝓝 α₀, |a - α₀| < δ := by
    filter_upwards [(continuous_id : Continuous (fun a : ℝ ↦ a)).continuousAt.tendsto
      (Metric.ball_mem_nhds α₀ hδ_pos)] with a ha using by simpa [Real.dist_eq] using ha
  obtain ⟨r₁, hr₁, hball_y⟩ := Metric.mem_nhds_iff.mp hU_b
  obtain ⟨r₂, hr₂, hball_a⟩ := Metric.mem_nhds_iff.mp hU_a
  let r : ℝ := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁ hr₂
  let U : Set (ℝ × E × E) := Metric.ball α₀ r ×ˢ (Metric.ball (x₁₀, x₂₀) r)
  refine ⟨U, isOpen_ball.prod isOpen_ball, ⟨mem_ball_self hr_pos, mem_ball_self hr_pos⟩, ?_⟩
  intro p hp q hq
  have hp_a : |p.1 - α₀| < δ := hball_a (ball_subset_ball (min_le_right _ _) hp.2.1)
  have hseg_y : ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
      let y := (p.2.1 + t₁ • (q.2.1 - p.2.1), p.2.2 + t₂ • (q.2.2 - p.2.2))
      ‖G1 y - g₁‖ < δ ∧ ‖G2 y - g₂‖ < δ ∧
        ‖mixedHessian12 b y.1 y.2 - mixedHessian12 b x₁₀ x₂₀‖ < δ := by
    intro t₁ ht₁ t₂ ht₂ y
    have hpy : dist p.2.1 x₁₀ < r ∧ dist p.2.2 x₂₀ < r := by
      simpa [Prod.dist_eq, max_lt_iff] using hp.2.2
    have hqy : dist q.2.1 x₁₀ < r ∧ dist q.2.2 x₂₀ < r := by
      simpa [Prod.dist_eq, max_lt_iff] using hq.2.2
    have hball_seg : ∀ {a₁ a₂ c : E} {t : ℝ}, dist a₁ c < r → dist a₂ c < r →
        t ∈ Set.Icc (0 : ℝ) 1 → dist (a₁ + t • (a₂ - a₁)) c < r := by
      intro a₁ a₂ c t ha₁ ha₂ ht
      have hsub : a₁ + t • (a₂ - a₁) - c = (1 - t) • (a₁ - c) + t • (a₂ - c) := by module
      rw [dist_eq_norm, hsub]
      have htri : ‖(1 - t) • (a₁ - c) + t • (a₂ - c)‖ ≤ (1 - t) * dist a₁ c + t * dist a₂ c := by
        rw [dist_eq_norm, dist_eq_norm]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
        · rw [norm_smul, Real.norm_of_nonneg ht.1]
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · exact htri.trans_lt (by simpa using ha₁)
      · have hle1 : (1 - t) * dist a₁ c ≤ (1 - t) * r :=
          mul_le_mul_of_nonneg_left ha₁.le (sub_nonneg.mpr ht.2)
        have hlt2 : t * dist a₂ c < t * r := mul_lt_mul_of_pos_left ha₂ ht0
        linarith
    exact hball_y (ball_subset_ball (min_le_left _ _) (by
      simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨hball_seg hpy.1 hqy.1 ht₁, hball_seg hpy.2 hqy.2 ht₂⟩))
  let δa : ℝ := q.1 - p.1
  let δx₁ : E := q.2.1 - p.2.1
  let δx₂ : E := q.2.2 - p.2.2
  have hna : |δa| ≤ ‖q - p‖ := by simp [δa, Prod.norm_def]
  have hnx₁ : ‖δx₁‖ ≤ ‖q - p‖ := by simp [δx₁, Prod.norm_def]
  have hnx₂ : ‖δx₂‖ ≤ ‖q - p‖ := by simp [δx₂, Prod.norm_def]
  have hline_conv : ∀ a d : E, Convex ℝ (Set.image (fun t : ℝ ↦ a + t • d) (Set.Icc 0 1)) := by
    intro a d
    have haff : (fun t : ℝ ↦ a + t • d) = (AffineMap.lineMap a (a + d) : ℝ → E) := by
      funext t; rw [AffineMap.lineMap_apply_module]; module
    exact haff ▸ (convex_Icc (0 : ℝ) 1).affine_image _
  have he_g1q : |b (q.2.1, q.2.2) - b (p.2.1, q.2.2) - inner ℝ g₁ δx₁| ≤ δ * ‖δx₁‖ := by
    let φ : E →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ E) g₁
    have hsub : ‖b (q.2.1, q.2.2) - b (p.2.1, q.2.2) - φ δx₁‖ ≤ δ * ‖δx₁‖ := by
      refine (hline_conv p.2.1 δx₁).norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (f := fun y₁ ↦ b (y₁, q.2.2))
        (f' := fun y₁ ↦ (InnerProductSpace.toDual ℝ E) (G1 (y₁, q.2.2)))
        (φ := φ) (fun y₁ _ ↦ (hasFDerivAt_fst_payoff hb y₁ q.2.2).hasFDerivWithinAt)
        (fun y₁ hy₁ ↦ ?_) ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
        ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [δx₁]⟩
      obtain ⟨t, ht, rfl⟩ := hy₁
      rw [← map_sub, LinearIsometryEquiv.norm_map]
      simpa [δx₂] using (hseg_y t ht 1 ⟨zero_le_one, le_rfl⟩).1.le
    simpa [φ, InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs] using hsub
  have hgrad2_at : ∀ z₁ : E, (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖G2 (z₁, p.2.2 + t • δx₂) - g₂‖ < δ) →
      |b (z₁, q.2.2) - b (z₁, p.2.2) - inner ℝ g₂ δx₂| ≤ δ * ‖δx₂‖ := fun z₁ hz₁ ↦ by
    let φ : E →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ E) g₂
    have hsub : ‖b (z₁, q.2.2) - b (z₁, p.2.2) - φ δx₂‖ ≤ δ * ‖δx₂‖ := by
      refine (hline_conv p.2.2 δx₂).norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (f := fun y₂ ↦ b (z₁, y₂)) (f' := fun y₂ ↦ (InnerProductSpace.toDual ℝ E) (G2 (z₁, y₂)))
        (φ := φ) (fun y₂ _ ↦ (hasFDerivAt_snd_payoff hb z₁ y₂).hasFDerivWithinAt)
        (fun y₂ hy₂ ↦ ?_) ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
        ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [δx₂]⟩
      obtain ⟨t, ht, rfl⟩ := hy₂
      rw [← map_sub, LinearIsometryEquiv.norm_map]; exact (hz₁ t ht).le
    simpa [φ, InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs] using hsub
  have he_g2p : |b (p.2.1, q.2.2) - b (p.2.1, p.2.2) - inner ℝ g₂ δx₂| ≤ δ * ‖δx₂‖ :=
    hgrad2_at p.2.1 fun t ht ↦ by simpa using (hseg_y 0 ⟨le_rfl, zero_le_one⟩ t ht).2.1
  have he_g2q : |b (q.2.1, q.2.2) - b (q.2.1, p.2.2) - inner ℝ g₂ δx₂| ≤ δ * ‖δx₂‖ :=
    hgrad2_at q.2.1 fun t ht ↦ by simpa [δx₁] using (hseg_y 1 ⟨zero_le_one, le_rfl⟩ t ht).2.1
  have hrect_b : |b (p.2.1, p.2.2) + b (q.2.1, q.2.2) - b (q.2.1, p.2.2) - b (p.2.1, q.2.2) -
      inner ℝ (e δx₂) δx₁| ≤ δ * ‖δx₁‖ * ‖δx₂‖ := by
    let ψ : ℝ → ℝ := fun t ↦ b (p.2.1 + t • δx₁, q.2.2) - b (p.2.1 + t • δx₁, p.2.2)
    let ψ' : ℝ → ℝ := fun t ↦
      inner ℝ (G1 (p.2.1 + t • δx₁, q.2.2) - G1 (p.2.1 + t • δx₁, p.2.2)) δx₁
    have hψ_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := fun t _ ↦ by
      have hl : HasDerivAt (fun s : ℝ ↦ p.2.1 + s • δx₁) δx₁ t := by
        simpa using ((hasDerivAt_id t).smul_const δx₁).const_add p.2.1
      have h1 : HasDerivAt (fun s ↦ b (p.2.1 + s • δx₁, q.2.2))
          (inner ℝ (G1 (p.2.1 + t • δx₁, q.2.2)) δx₁) t := by
        have hc := ((hasFDerivAt_fst_payoff hb (p.2.1 + t • δx₁) q.2.2).comp_hasDerivAt t hl)
        rw [InnerProductSpace.toDual_apply_apply] at hc; exact hc
      have h2 : HasDerivAt (fun s ↦ b (p.2.1 + s • δx₁, p.2.2))
          (inner ℝ (G1 (p.2.1 + t • δx₁, p.2.2)) δx₁) t := by
        have hc := ((hasFDerivAt_fst_payoff hb (p.2.1 + t • δx₁) p.2.2).comp_hasDerivAt t hl)
        rw [InnerProductSpace.toDual_apply_apply] at hc; exact hc
      exact (h1.sub h2).congr_deriv (by simp [ψ', inner_sub_left])
    have hψ'_cont : Continuous ψ' :=
      ((hG1_cont.comp ((continuous_const.add (continuous_id.smul continuous_const)).prodMk
          continuous_const)).sub
        (hG1_cont.comp ((continuous_const.add (continuous_id.smul continuous_const)).prodMk
          continuous_const))).inner continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_deriv
      (hψ'_cont.intervalIntegrable 0 1)
    have hψ_sub : ψ 1 - ψ 0 =
        b (p.2.1, p.2.2) + b (q.2.1, q.2.2) - b (q.2.1, p.2.2) - b (p.2.1, q.2.2) := by
      dsimp [ψ, δx₁]; simp; ring
    have hint_e : ∫ (_ : ℝ) in (0 : ℝ)..1, inner ℝ (e δx₂) δx₁ = inner ℝ (e δx₂) δx₁ := by simp
    rw [← hψ_sub, ← hftc, ← hint_e, ← intervalIntegral.integral_sub
      (hψ'_cont.intervalIntegrable 0 1) intervalIntegrable_const]
    have hbound : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ‖ψ' t - inner ℝ (e δx₂) δx₁‖ ≤ δ * ‖δx₁‖ * ‖δx₂‖ := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      let x1 := p.2.1 + t • δx₁
      have hdiff_G : ‖G1 (x1, q.2.2) - G1 (x1, p.2.2) - e δx₂‖ ≤ δ * ‖δx₂‖ := by
        refine (hline_conv p.2.2 δx₂).norm_image_sub_le_of_norm_hasFDerivWithin_le'
          (f := fun y₂ ↦ gradX1 b x1 y₂) (f' := fun y₂ ↦ mixedHessian12 b x1 y₂)
          (φ := e.toContinuousLinearMap)
          (fun y₂ _ ↦ (hasFDerivAt_gradX1_snd hb x1 y₂).hasFDerivWithinAt)
          (fun y₂ hy₂ ↦ ?_) ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
          ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [δx₂]⟩
        obtain ⟨s, hs, rfl⟩ := hy₂; rw [he]; exact (hseg_y t ht s hs).2.2.le
      have hinner_eq : ψ' t - inner ℝ (e δx₂) δx₁ =
          inner ℝ (G1 (x1, q.2.2) - G1 (x1, p.2.2) - e δx₂) δx₁ := by
        dsimp [ψ', x1]; rw [← inner_sub_left]
      rw [Real.norm_eq_abs, hinner_eq]
      exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right hdiff_G (norm_nonneg _)).trans_eq (by ring))
    have hni := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun t ↦ ψ' t - inner ℝ (e δx₂) δx₁) (fun t ht ↦
        hbound t (Set.Ioc_subset_Icc_self (by simpa [Set.uIoc_of_le zero_le_one] using ht)))
    simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hni
  have hrect_mul : δ * ‖δx₁‖ * ‖δx₂‖ ≤ δ * ‖q - p‖ ^ 2 := by
    calc δ * ‖δx₁‖ * ‖δx₂‖ ≤ δ * ‖q - p‖ * ‖q - p‖ := by gcongr
      _ = δ * ‖q - p‖ ^ 2 := by ring
  have he_in_le : |inner ℝ (e δx₂) δx₁| ≤ ‖e.toContinuousLinearMap‖ * ‖q - p‖ ^ 2 :=
    (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right (e.toContinuousLinearMap.le_opNorm δx₂) (norm_nonneg _)).trans
        (by nlinarith [hnx₁, hnx₂, norm_nonneg e.toContinuousLinearMap, norm_nonneg δx₁]))
  let R₀ : ℝ := p.1 * b (p.2.1, p.2.2) + q.1 * b (q.2.1, q.2.2) -
    q.1 * b (p.2.1, p.2.2) - p.1 * b (q.2.1, q.2.2)
  let R₁ : ℝ := p.1 * b (p.2.1, p.2.2) + q.1 * b (q.2.1, q.2.2) -
    p.1 * b (q.2.1, p.2.2) - q.1 * b (p.2.1, q.2.2)
  let R₂ : ℝ := p.1 * b (p.2.1, p.2.2) + q.1 * b (q.2.1, q.2.2) -
    p.1 * b (p.2.1, q.2.2) - q.1 * b (q.2.1, p.2.2)
  have hterm0 : R₀ - (δa * inner ℝ g₁ δx₁ + δa * inner ℝ g₂ δx₂) ≤ 2 * δ * ‖q - p‖ ^ 2 := by
    have hsplit : R₀ - (δa * inner ℝ g₁ δx₁ + δa * inner ℝ g₂ δx₂) =
        δa * ((b (q.2.1, q.2.2) - b (p.2.1, q.2.2) - inner ℝ g₁ δx₁) +
          (b (p.2.1, q.2.2) - b (p.2.1, p.2.2) - inner ℝ g₂ δx₂)) := by dsimp [R₀, δa]; ring
    rw [hsplit]; refine (le_abs_self _).trans ?_
    rw [abs_mul]
    calc |δa| * |_| ≤ ‖q - p‖ * (|b (q.2.1, q.2.2) - b (p.2.1, q.2.2) - inner ℝ g₁ δx₁| +
            |b (p.2.1, q.2.2) - b (p.2.1, p.2.2) - inner ℝ g₂ δx₂|) :=
            mul_le_mul hna (abs_add_le _ _) (abs_nonneg _) (norm_nonneg _)
      _ ≤ ‖q - p‖ * (δ * ‖δx₁‖ + δ * ‖δx₂‖) :=
            mul_le_mul_of_nonneg_left (add_le_add he_g1q he_g2p) (norm_nonneg _)
      _ ≤ ‖q - p‖ * (δ * ‖q - p‖ + δ * ‖q - p‖) := by gcongr
      _ = 2 * δ * ‖q - p‖ ^ 2 := by ring
  have hrect_p1 : |p.1 * (b (p.2.1, p.2.2) + b (q.2.1, q.2.2) - b (q.2.1, p.2.2) -
      b (p.2.1, q.2.2)) - α₀ * inner ℝ (e δx₂) δx₁| ≤
      (δ + ‖e.toContinuousLinearMap‖ * δ + α₀ * δ) * ‖q - p‖ ^ 2 := by
    let D := b (p.2.1, p.2.2) + b (q.2.1, q.2.2) - b (q.2.1, p.2.2) - b (p.2.1, q.2.2) -
      inner ℝ (e δx₂) δx₁
    have hsplit : p.1 * (b (p.2.1, p.2.2) + b (q.2.1, q.2.2) - b (q.2.1, p.2.2) -
        b (p.2.1, q.2.2)) - α₀ * inner ℝ (e δx₂) δx₁ =
        (p.1 - α₀) * D + (p.1 - α₀) * inner ℝ (e δx₂) δx₁ + α₀ * D := by dsimp [D]; ring
    rw [hsplit]
    have h1 : |(p.1 - α₀) * D| ≤ δ * ‖q - p‖ ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul (hp_a.le.trans (min_le_left _ _)) (hrect_b.trans hrect_mul)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h2 : |(p.1 - α₀) * inner ℝ (e δx₂) δx₁| ≤
        ‖e.toContinuousLinearMap‖ * δ * ‖q - p‖ ^ 2 := by
      rw [abs_mul]; exact (mul_le_mul hp_a.le he_in_le (abs_nonneg _) hδ_pos.le).trans_eq (by ring)
    have h3 : |α₀ * D| ≤ α₀ * δ * ‖q - p‖ ^ 2 := by
      rw [abs_mul, abs_of_pos hα₀]
      exact (mul_le_mul_of_nonneg_left (hrect_b.trans hrect_mul) hα₀.le).trans_eq (by ring)
    linarith [abs_add_three ((p.1 - α₀) * D) ((p.1 - α₀) * inner ℝ (e δx₂) δx₁) (α₀ * D)]
  have hterm12 : (R₁ + R₂) - (δa * inner ℝ g₁ δx₁ + δa * inner ℝ g₂ δx₂ +
      2 * (α₀ * inner ℝ (e δx₂) δx₁)) ≤
      (4 * δ + 2 * α₀ * δ + 2 * ‖e.toContinuousLinearMap‖ * δ) * ‖q - p‖ ^ 2 := by
    have hsplit : (R₁ + R₂) - (δa * inner ℝ g₁ δx₁ + δa * inner ℝ g₂ δx₂ +
        2 * (α₀ * inner ℝ (e δx₂) δx₁)) =
        δa * (b (q.2.1, q.2.2) - b (p.2.1, q.2.2) - inner ℝ g₁ δx₁) +
        δa * (b (q.2.1, q.2.2) - b (q.2.1, p.2.2) - inner ℝ g₂ δx₂) +
        2 * (p.1 * (b (p.2.1, p.2.2) + b (q.2.1, q.2.2) - b (q.2.1, p.2.2) - b (p.2.1, q.2.2)) -
          α₀ * inner ℝ (e δx₂) δx₁) := by dsimp [R₁, R₂, δa]; ring
    have ha1 : δa * (b (q.2.1, q.2.2) - b (p.2.1, q.2.2) - inner ℝ g₁ δx₁) ≤ δ * ‖q - p‖ ^ 2 :=
      (le_abs_self _).trans <| by
        rw [abs_mul]
        calc |δa| * |_| ≤ ‖q - p‖ * (δ * ‖δx₁‖) :=
                mul_le_mul hna he_g1q (abs_nonneg _) (norm_nonneg _)
          _ ≤ ‖q - p‖ * (δ * ‖q - p‖) := by gcongr
          _ = δ * ‖q - p‖ ^ 2 := by ring
    have ha2 : δa * (b (q.2.1, q.2.2) - b (q.2.1, p.2.2) - inner ℝ g₂ δx₂) ≤ δ * ‖q - p‖ ^ 2 :=
      (le_abs_self _).trans <| by
        rw [abs_mul]
        calc |δa| * |_| ≤ ‖q - p‖ * (δ * ‖δx₂‖) :=
                mul_le_mul hna he_g2q (abs_nonneg _) (norm_nonneg _)
          _ ≤ ‖q - p‖ * (δ * ‖q - p‖) := by gcongr
          _ = δ * ‖q - p‖ ^ 2 := by ring
    linarith [ha1, ha2, (le_abs_self _).trans hrect_p1]
  have hswap_pq : 0 ≤ R₀ + R₁ + R₂ := hswap p hp.1 q hq.1
  have h2Q_lb : -(6 * δ + 2 * α₀ * δ + 2 * ‖e.toContinuousLinearMap‖ * δ) * ‖q - p‖ ^ 2 ≤
      2 * (δa * inner ℝ g₁ δx₁ + δa * inner ℝ g₂ δx₂ + α₀ * inner ℝ (e δx₂) δx₁) := by linarith
  have hcoef : (6 * δ + 2 * α₀ * δ + 2 * ‖e.toContinuousLinearMap‖ * δ) ≤ 2 * ε := by
    have hden : 0 < 32 + 16 * α₀ + 8 * ‖e.toContinuousLinearMap‖ := by
      linarith [norm_nonneg e.toContinuousLinearMap]
    have hnn : 0 ≤ 6 + 2 * α₀ + 2 * ‖e.toContinuousLinearMap‖ := by
      linarith [norm_nonneg e.toContinuousLinearMap]
    have hmul := mul_le_mul_of_nonneg_left (min_le_right 1
      (ε / (32 + 16 * α₀ + 8 * ‖e.toContinuousLinearMap‖))) hnn
    have hdiv : (6 + 2 * α₀ + 2 * ‖e.toContinuousLinearMap‖) /
        (32 + 16 * α₀ + 8 * ‖e.toContinuousLinearMap‖) ≤ 2 := by
      rw [div_le_iff₀ hden]; linarith [norm_nonneg e.toContinuousLinearMap]
    have hle := mul_le_mul_of_nonneg_right hdiv hε.le
    linarith [show (6 + 2 * α₀ + 2 * ‖e.toContinuousLinearMap‖) *
        (ε / (32 + 16 * α₀ + 8 * ‖e.toContinuousLinearMap‖)) =
      ((6 + 2 * α₀ + 2 * ‖e.toContinuousLinearMap‖) /
        (32 + 16 * α₀ + 8 * ‖e.toContinuousLinearMap‖)) * ε by ring]
  have hQ_lb : -ε * ‖q - p‖ ^ 2 ≤
      δa * inner ℝ g₁ δx₁ + δa * inner ℝ g₂ δx₂ + α₀ * inner ℝ (e δx₂) δx₁ := by
    nlinarith [sq_nonneg ‖q - p‖]
  have hqp_id := hquad_id (q - p)
  change α₀ * ‖pMinus (q - p)‖ ^ 2 + α₀⁻¹ * κ * δa ^ 2 ≤
    α₀ * ‖pPlus (q - p)‖ ^ 2 + ε * ‖q - p‖ ^ 2
  change α₀ * ‖pPlus (q - p)‖ ^ 2 - α₀ * ‖pMinus (q - p)‖ ^ 2 - α₀⁻¹ * κ * δa ^ 2 =
    δa * inner ℝ g₁ δx₁ + δa * inner ℝ g₂ δx₂ + α₀ * inner ℝ (e δx₂) δx₁ at hqp_id
  linarith

private def mintyCoordEquiv {n : ℕ} (α₀ : ℝ)
    (g₁ g₂ : EuclideanSpace ℝ (Fin n))
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ]
      ((ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n)) :=
  let adj_g₂ := ContinuousLinearMap.adjoint e.symm.toContinuousLinearMap g₂
  let uMap (q : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    q.2.1 + (α₀⁻¹ * q.1) • adj_g₂
  let vMap (q : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    e q.2.2 + (α₀⁻¹ * q.1) • g₁
  have hu_add (q₁ q₂) : uMap (q₁ + q₂) = uMap q₁ + uMap q₂ := by
    change (q₁.2.1 + q₂.2.1) + (α₀⁻¹ * (q₁.1 + q₂.1)) • adj_g₂ = _
    rw [mul_add]; module
  have hv_add (q₁ q₂) : vMap (q₁ + q₂) = vMap q₁ + vMap q₂ := by
    change e (q₁.2.2 + q₂.2.2) + (α₀⁻¹ * (q₁.1 + q₂.1)) • g₁ = _
    rw [map_add, mul_add]; module
  have hu_smul (c : ℝ) (q) : uMap (c • q) = c • uMap q := by
    change c • q.2.1 + (α₀⁻¹ * (c * q.1)) • adj_g₂ = _
    rw [mul_left_comm α₀⁻¹ c]; module
  have hv_smul (c : ℝ) (q) : vMap (c • q) = c • vMap q := by
    change e (c • q.2.2) + (α₀⁻¹ * (c * q.1)) • g₁ = _
    rw [map_smul, mul_left_comm α₀⁻¹ c]; module
  { toFun := fun q ↦ ((q.1, (1 / 2 : ℝ) • (uMap q + vMap q)), (1 / 2 : ℝ) • (uMap q - vMap q))
    invFun := fun w ↦ (w.1.1, (w.1.2 + w.2) - (α₀⁻¹ * w.1.1) • adj_g₂,
      e.symm ((w.1.2 - w.2) - (α₀⁻¹ * w.1.1) • g₁))
    map_add' := fun q₁ q₂ ↦ Prod.ext
      (Prod.ext rfl (by dsimp; rw [hu_add, hv_add]; module))
      (by dsimp; rw [hu_add, hv_add]; module)
    map_smul' := fun c q ↦ Prod.ext
      (Prod.ext rfl (by dsimp; rw [hu_smul, hv_smul]; module))
      (by dsimp; rw [hu_smul, hv_smul]; module)
    left_inv := fun q ↦ Prod.ext rfl (Prod.ext (by dsimp [uMap, vMap]; module)
      (by
        have h : ((1 / 2 : ℝ) • (uMap q + vMap q) - (1 / 2 : ℝ) • (uMap q - vMap q)) -
            (α₀⁻¹ * q.1) • g₁ = e q.2.2 := by dsimp [uMap, vMap]; module
        dsimp only
        rw [h, e.symm_apply_apply]))
    right_inv := fun w ↦ by
      have hu : ((w.1.2 + w.2) - (α₀⁻¹ * w.1.1) • adj_g₂) + (α₀⁻¹ * w.1.1) • adj_g₂ =
          w.1.2 + w.2 := by module
      have hv : e (e.symm ((w.1.2 - w.2) - (α₀⁻¹ * w.1.1) • g₁)) + (α₀⁻¹ * w.1.1) • g₁ =
          w.1.2 - w.2 := by rw [e.apply_symm_apply]; module
      exact Prod.ext (Prod.ext rfl (by dsimp [uMap, vMap]; rw [hu, hv]; module))
        (by dsimp [uMap, vMap]; rw [hu, hv]; module) }

private lemma isContainedInLipschitzSubmanifold_of_coord_bound {n : ℕ} (d : ℕ)
    {F₁ F₂ : Type}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    (hdim₁ : Module.finrank ℝ F₁ = d) (hdim₂ : Module.finrank ℝ F₂ = 2 * n + 1 - d)
    (L : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ] (F₁ × F₂))
    {C : ℝ} (hC : 0 ≤ C) {S : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hbound : ∀ p ∈ S, ∀ q ∈ S, ‖(L (q - p)).2‖ ^ 2 ≤ C * ‖(L (q - p)).1‖ ^ 2) :
    IsContainedInLipschitzSubmanifoldOfDimAtMost d S := by
  classical
  let e₁ : F₁ ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (LinearEquiv.ofFinrankEq (R := ℝ) F₁ (EuclideanSpace ℝ (Fin d))
      (hdim₁.trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)).symm)).toContinuousLinearEquiv
  let e₂ : F₂ ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * n + 1 - d)) :=
    (LinearEquiv.ofFinrankEq (R := ℝ) F₂ (EuclideanSpace ℝ (Fin (2 * n + 1 - d)))
      (hdim₂.trans (finrank_euclideanSpace_fin (𝕜 := ℝ)
        (n := 2 * n + 1 - d)).symm)).toContinuousLinearEquiv
  let e := L.trans (e₁.prodCongr e₂)
  let Kr : ℝ := ‖e₂.toContinuousLinearMap‖ * Real.sqrt C * ‖e₁.symm.toContinuousLinearMap‖
  let K : ℝ≥0 := ⟨Kr, mul_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg C)) (norm_nonneg _)⟩
  have hstep : ∀ p ∈ S, ∀ q ∈ S, ‖(e q).2 - (e p).2‖ ≤ Kr * ‖(e q).1 - (e p).1‖ := by
    intro p hp q hq
    have hlin : ‖(L (q - p)).2‖ ≤ Real.sqrt C * ‖(L (q - p)).1‖ := by
      have hsq : ‖(L (q - p)).2‖ ^ 2 ≤ (Real.sqrt C * ‖(L (q - p)).1‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hC]; exact hbound p hp q hq
      nlinarith [norm_nonneg (L (q - p)).2,
        mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg (L (q - p)).1)]
    have h2 : (e q).2 - (e p).2 = e₂ ((L (q - p)).2) := by
      change e₂ (L q).2 - e₂ (L p).2 = e₂ ((L (q - p)).2)
      rw [← map_sub, ← Prod.snd_sub, map_sub]
    have h1 : (L (q - p)).1 = e₁.symm ((e q).1 - (e p).1) := by
      have he1 : (e q).1 - (e p).1 = e₁ ((L (q - p)).1) := by
        change e₁ (L q).1 - e₁ (L p).1 = e₁ ((L (q - p)).1)
        rw [← map_sub, ← Prod.fst_sub, map_sub]
      rw [he1, e₁.symm_apply_apply]
    rw [h2]
    calc ‖e₂ ((L (q - p)).2)‖
        ≤ ‖e₂.toContinuousLinearMap‖ * ‖(L (q - p)).2‖ := e₂.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖e₂.toContinuousLinearMap‖ *
            (Real.sqrt C * ‖e₁.symm ((e q).1 - (e p).1)‖) := by
            rw [← h1]; exact mul_le_mul_of_nonneg_left hlin (norm_nonneg _)
      _ ≤ ‖e₂.toContinuousLinearMap‖ *
            (Real.sqrt C * (‖e₁.symm.toContinuousLinearMap‖ * ‖(e q).1 - (e p).1‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (e₁.symm.toContinuousLinearMap.le_opNorm _) (Real.sqrt_nonneg C)) (norm_nonneg _)
      _ = Kr * ‖(e q).1 - (e p).1‖ := by dsimp [Kr]; ring
  let A : Set (EuclideanSpace ℝ (Fin d)) := (fun z ↦ (e z).1) '' S
  let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (2 * n + 1 - d)) :=
    fun y ↦ if h : ∃ p ∈ S, (e p).1 = y then (e h.choose).2 else 0
  have hf_eq : ∀ p ∈ S, f (e p).1 = (e p).2 := fun p hp ↦ by
    have hex : ∃ q ∈ S, (e q).1 = (e p).1 := ⟨p, hp, rfl⟩
    have hf_val : f (e p).1 = (e hex.choose).2 := by
      dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true hex)]
    rw [hf_val]
    have hle := hstep p hp hex.choose hex.choose_spec.1
    rw [hex.choose_spec.2, sub_self, norm_zero, mul_zero] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  have hf_lip : LipschitzOnWith K f A := LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ by
    obtain ⟨p₁, hp₁, rfl⟩ := hy₁; obtain ⟨p₂, hp₂, rfl⟩ := hy₂
    rw [hf_eq p₁ hp₁, hf_eq p₂ hp₂, dist_eq_norm, dist_eq_norm]
    exact hstep p₂ hp₂ p₁ hp₁
  obtain ⟨g, hg_lip, hg_eq⟩ := hf_lip.exists_kirszbraun_extension
  exact isContainedInLipschitzSubmanifoldOfDimAtMost_iff.mpr
    ⟨d, le_rfl, e, K, g, hg_lip, fun p hp ↦ (hf_eq p hp).symm.trans (hg_eq ⟨p, hp, rfl⟩).symm⟩

/-- First part of Proposition 28: at any point `(α₀, x₁₀, x₂₀) ∈ (0, ∞) × X₁ × X₂` where the mixed
Hessian `mixedHessian12 b x₁₀ x₂₀` is invertible, the support of any optimal augmented plan `π`
(viewed in `ℝ × ℝⁿ × ℝⁿ`) is locally contained in a Lipschitz submanifold of dimension at most
`n + 1`. -/
theorem exists_nhds_support_submanifold_dim_succ {n : ℕ}
    {X₁ X₂ : Set (EuclideanSpace ℝ (Fin n))} (hX₁ : IsCompact X₁) (hX₂ : IsCompact X₂)
    {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α)
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁X₁ : μ₁ X₁ = 1) (hμ₂X₂ : μ₂ X₂ = 1)
    {b : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} (hb : ContDiff ℝ 2 b)
    {π : Measure (∀ i : Fin 3,
      Fin.cases (motive := fun _ ↦ Type) ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) i)}
    (hopt : IsOptimalMultiPlan (augMarginals α ![μ₁, μ₂])
      (effectiveSurplus (fun x ↦ b (x 0, x 1))) π)
    {α₀ : ℝ} {x₁₀ x₂₀ : EuclideanSpace ℝ (Fin n)}
    (hpt : (α₀, x₁₀, x₂₀) ∈ Set.Ioi (0 : ℝ) ×ˢ X₁ ×ˢ X₂)
    (hex : ∃ e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      e.toContinuousLinearMap = mixedHessian12 b x₁₀ x₂₀) :
    ∃ U : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      IsOpen U ∧ (α₀, x₁₀, x₂₀) ∈ U ∧
        IsContainedInLipschitzSubmanifoldOfDimAtMost (n + 1)
          ((π.map (fun z ↦ (z 0, z 1, z 2))).support ∩ U) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hα₀ : 0 < α₀ := hpt.1
  obtain ⟨e, he⟩ := hex
  let g₁ : E := gradX1 b x₁₀ x₂₀
  let g₂ : E := gradX2 b x₁₀ x₂₀
  let κ : ℝ := inner ℝ g₂ (e.symm g₁)
  let L₁ : (ℝ × E × E) ≃L[ℝ] ((ℝ × E) × E) := (mintyCoordEquiv α₀ g₁ g₂ e).toContinuousLinearEquiv
  let M : ℝ := ‖L₁.symm.toContinuousLinearMap‖ ^ 2
  let ε : ℝ := α₀ / (2 * (M + 1))
  have hε : 0 < ε := div_pos hα₀ (by dsimp [M]; positivity)
  obtain ⟨U, hU_open, hpt_U, hminty⟩ :=
    minty_quadratic_bound_dim2 hX₁ hX₂ hα hμ₁X₁ hμ₂X₂ hb hopt hα₀ he ε hε
  refine ⟨U, hU_open, hpt_U, ?_⟩
  let C : ℝ := (3 * α₀ / 2 + |α₀⁻¹ * κ|) / (α₀ / 2)
  have hC : 0 ≤ C := div_nonneg (by positivity) (half_pos hα₀).le
  refine isContainedInLipschitzSubmanifold_of_coord_bound (n + 1)
    (by rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]; omega)
    (by rw [finrank_euclideanSpace_fin]; omega) L₁ hC fun p hp q hq ↦ ?_
  let z := q - p
  have hm := hminty p hp q hq
  have hz_le : ‖z‖ ≤ ‖L₁.symm.toContinuousLinearMap‖ * ‖L₁ z‖ := by
    simpa using L₁.symm.toContinuousLinearMap.le_opNorm (L₁ z)
  have hz_sq : ‖z‖ ^ 2 ≤ M * (‖(L₁ z).1‖ ^ 2 + ‖(L₁ z).2‖ ^ 2) := by
    have h1 : ‖z‖ ^ 2 ≤ M * ‖L₁ z‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hz_le 2).trans_eq (mul_pow _ _ 2)
    have h2 : ‖L₁ z‖ ^ 2 ≤ ‖(L₁ z).1‖ ^ 2 + ‖(L₁ z).2‖ ^ 2 := by
      rw [Prod.norm_def]
      rcases max_choice ‖(L₁ z).1‖ ‖(L₁ z).2‖ with h | h <;> rw [h] <;>
        nlinarith [sq_nonneg ‖(L₁ z).1‖, sq_nonneg ‖(L₁ z).2‖]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
  have hεM : ε * M ≤ α₀ / 2 := by
    dsimp [ε]
    have hden : 0 < 2 * (M + 1) := by dsimp [M]; positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]; linarith [hα₀]
  have hεz : ε * ‖z‖ ^ 2 ≤ (α₀ / 2) * (‖(L₁ z).1‖ ^ 2 + ‖(L₁ z).2‖ ^ 2) :=
    (mul_le_mul_of_nonneg_left hz_sq hε.le).trans <| by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hεM (by positivity)
  have hz1_sq : z.1 ^ 2 ≤ ‖(L₁ z).1‖ ^ 2 := by
    have hle : |z.1| ≤ ‖(L₁ z).1‖ := by
      change |z.1| ≤ ‖(z.1, (L₁ z).1.2)‖
      rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
    exact (sq_abs z.1).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hle 2)
  have hpP_sq : ‖(L₁ z).1.2‖ ^ 2 ≤ ‖(L₁ z).1‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by rw [Prod.norm_def]; exact le_max_right _ _) 2
  have hκ_bd : -(α₀⁻¹ * κ * z.1 ^ 2) ≤ |α₀⁻¹ * κ| * ‖(L₁ z).1‖ ^ 2 :=
    (show -(α₀⁻¹ * κ * z.1 ^ 2) = (-(α₀⁻¹ * κ)) * z.1 ^ 2 by ring) ▸
      (mul_le_mul_of_nonneg_right (neg_le_abs (α₀⁻¹ * κ)) (sq_nonneg z.1)).trans
        (mul_le_mul_of_nonneg_left hz1_sq (abs_nonneg _))
  have hm' : α₀ * ‖(L₁ z).2‖ ^ 2 + α₀⁻¹ * κ * z.1 ^ 2 ≤
      α₀ * ‖(L₁ z).1.2‖ ^ 2 + ε * ‖z‖ ^ 2 := hm
  have hhalf : (α₀ / 2) * ‖(L₁ z).2‖ ^ 2 ≤ (3 * α₀ / 2 + |α₀⁻¹ * κ|) * ‖(L₁ z).1‖ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hpP_sq hα₀.le]
  dsimp [C]; rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos hα₀)]; linarith

/-- Second part of Proposition 28: at any point `(α₀, x₁₀, x₂₀) ∈ (0, ∞) × X₁ × X₂` satisfying the
positive mixed differential condition `IsMixedDiffPos b x₁₀ x₂₀`, the support of any optimal
augmented plan `π` (viewed in `ℝ × ℝⁿ × ℝⁿ`) is locally contained in a Lipschitz submanifold of
dimension at most `n`. -/
theorem exists_nhds_support_submanifold_dim {n : ℕ}
    {X₁ X₂ : Set (EuclideanSpace ℝ (Fin n))} (hX₁ : IsCompact X₁) (hX₂ : IsCompact X₂)
    {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α)
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁X₁ : μ₁ X₁ = 1) (hμ₂X₂ : μ₂ X₂ = 1)
    {b : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} (hb : ContDiff ℝ 2 b)
    {π : Measure (∀ i : Fin 3,
      Fin.cases (motive := fun _ ↦ Type) ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) i)}
    (hopt : IsOptimalMultiPlan (augMarginals α ![μ₁, μ₂])
      (effectiveSurplus (fun x ↦ b (x 0, x 1))) π)
    {α₀ : ℝ} {x₁₀ x₂₀ : EuclideanSpace ℝ (Fin n)}
    (hpt : (α₀, x₁₀, x₂₀) ∈ Set.Ioi (0 : ℝ) ×ˢ X₁ ×ˢ X₂)
    (hdiff : IsMixedDiffPos b x₁₀ x₂₀) :
    ∃ U : Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      IsOpen U ∧ (α₀, x₁₀, x₂₀) ∈ U ∧
        IsContainedInLipschitzSubmanifoldOfDimAtMost n
          ((π.map (fun z ↦ (z 0, z 1, z 2))).support ∩ U) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hα₀ : 0 < α₀ := hpt.1
  obtain ⟨e, he, hκ_pos⟩ := isMixedDiffPos_iff.mp hdiff
  let g₁ : E := gradX1 b x₁₀ x₂₀
  let g₂ : E := gradX2 b x₁₀ x₂₀
  let κ : ℝ := inner ℝ g₂ (e.symm g₁)
  let swapEquiv : ((ℝ × E) × E) ≃ₗ[ℝ] (E × (ℝ × E)) :=
    { toFun := fun w ↦ (w.1.2, (w.1.1, w.2))
      invFun := fun u ↦ ((u.2.1, u.1), u.2.2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let L₂ : (ℝ × E × E) ≃L[ℝ] (E × (ℝ × E)) :=
    ((mintyCoordEquiv α₀ g₁ g₂ e).trans swapEquiv).toContinuousLinearEquiv
  let m : ℝ := min α₀ (α₀⁻¹ * κ)
  have hm_pos : 0 < m := lt_min hα₀ (mul_pos (inv_pos.mpr hα₀) hκ_pos)
  let M : ℝ := ‖L₂.symm.toContinuousLinearMap‖ ^ 2
  let ε : ℝ := m / (2 * (M + 1))
  have hε : 0 < ε := div_pos hm_pos (by dsimp [M]; positivity)
  obtain ⟨U, hU_open, hpt_U, hminty⟩ :=
    minty_quadratic_bound_dim2 hX₁ hX₂ hα hμ₁X₁ hμ₂X₂ hb hopt hα₀ he ε hε
  refine ⟨U, hU_open, hpt_U, ?_⟩
  let C : ℝ := (α₀ + m / 2) / (m / 2)
  have hC : 0 ≤ C := div_nonneg (by positivity) (half_pos hm_pos).le
  refine isContainedInLipschitzSubmanifold_of_coord_bound n finrank_euclideanSpace_fin
    (by rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]; omega) L₂ hC
    fun p hp q hq ↦ ?_
  let z := q - p
  have hm_bd := hminty p hp q hq
  have hz_le : ‖z‖ ≤ ‖L₂.symm.toContinuousLinearMap‖ * ‖L₂ z‖ := by
    simpa using L₂.symm.toContinuousLinearMap.le_opNorm (L₂ z)
  have hz_sq : ‖z‖ ^ 2 ≤ M * (‖(L₂ z).1‖ ^ 2 + ‖(L₂ z).2‖ ^ 2) := by
    have h1 : ‖z‖ ^ 2 ≤ M * ‖L₂ z‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hz_le 2).trans_eq (mul_pow _ _ 2)
    have h2 : ‖L₂ z‖ ^ 2 ≤ ‖(L₂ z).1‖ ^ 2 + ‖(L₂ z).2‖ ^ 2 := by
      rw [Prod.norm_def]
      rcases max_choice ‖(L₂ z).1‖ ‖(L₂ z).2‖ with h | h <;> rw [h] <;>
        nlinarith [sq_nonneg ‖(L₂ z).1‖, sq_nonneg ‖(L₂ z).2‖]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
  have hεM : ε * M ≤ m / 2 := by
    dsimp [ε]
    have hden : 0 < 2 * (M + 1) := by dsimp [M]; positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]; linarith [hm_pos]
  have hεz : ε * ‖z‖ ^ 2 ≤ (m / 2) * (‖(L₂ z).1‖ ^ 2 + ‖(L₂ z).2‖ ^ 2) :=
    (mul_le_mul_of_nonneg_left hz_sq hε.le).trans <| by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hεM (by positivity)
  have hL2_snd : ‖(L₂ z).2‖ ^ 2 ≤ z.1 ^ 2 + ‖(L₂ z).2.2‖ ^ 2 := by
    change ‖(z.1, (L₂ z).2.2)‖ ^ 2 ≤ z.1 ^ 2 + ‖(L₂ z).2.2‖ ^ 2
    rw [Prod.norm_def, Real.norm_eq_abs]
    rcases max_choice |z.1| ‖(L₂ z).2.2‖ with h | h <;> rw [h]
    · rw [sq_abs]; nlinarith [sq_nonneg ‖(L₂ z).2.2‖]
    · nlinarith [sq_nonneg z.1]
  have hm_lhs : m * ‖(L₂ z).2‖ ^ 2 ≤ α₀ * ‖(L₂ z).2.2‖ ^ 2 + α₀⁻¹ * κ * z.1 ^ 2 := by
    have h1 : m * ‖(L₂ z).2‖ ^ 2 ≤ m * z.1 ^ 2 + m * ‖(L₂ z).2.2‖ ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left hL2_snd hm_pos.le]
    have h2 : m * z.1 ^ 2 ≤ α₀⁻¹ * κ * z.1 ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right α₀ (α₀⁻¹ * κ)) (sq_nonneg z.1)
    have h3 : m * ‖(L₂ z).2.2‖ ^ 2 ≤ α₀ * ‖(L₂ z).2.2‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left α₀ (α₀⁻¹ * κ)) (sq_nonneg _)
    linarith
  have hm_bd' : α₀ * ‖(L₂ z).2.2‖ ^ 2 + α₀⁻¹ * κ * z.1 ^ 2 ≤
      α₀ * ‖(L₂ z).1‖ ^ 2 + ε * ‖z‖ ^ 2 := hm_bd
  have hhalf : (m / 2) * ‖(L₂ z).2‖ ^ 2 ≤ (α₀ + m / 2) * ‖(L₂ z).1‖ ^ 2 := by linarith
  dsimp [C]; rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos hm_pos)]; linarith

end Papers.arxiv_2211_07694
