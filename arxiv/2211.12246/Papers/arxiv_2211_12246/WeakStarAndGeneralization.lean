module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Wachsmuth, "A topological
   derivative-based algorithm to solve optimal control problems with $L^0(\Omega)$ control
   cost", arXiv:2211.12246 (v7), https://arxiv.org/abs/2211.12246, DOI:
   https://doi.org/10.46298/jnsao-2024-12366. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12246.DirectionSelection
public import Papers.arxiv_2211_12246.NonStronglyConvex

import PaperLib.Analysis.Variational.WeakStarCompactness

/-!
# Weak-$^*$ Limits and Generalized $\eta$-Convergence (`arXiv:2211.12246v7`, §6.4–6.5)

Weak-$^*$ sequential compactness of characteristic-function sequences in $L^\infty(\Omega)$, upgrade
from weak-$^*$ convergence to a characteristic function $\chi_B$ to strong $L^r(\Omega)$
convergence ($1 \le r < \infty$) and global optimality for minimizing sequences, and the abstract
$\eta$-differentiable generalization of Algorithm 1 (Remark 6.8, Eq. (6.9)).

## Main declarations

- `Papers.arxiv_2211_12246.exists_subseq_weakStar_charFun`: weak-$^*$ subsequence extraction in
  $L^\infty(\Omega) = L^1(\Omega)^*$ with limit $0 \le \theta \le 1$ a.e.
- `Papers.arxiv_2211_12246.strong_Lp_and_optimal_of_weakStar_charFun`,
  `Papers.arxiv_2211_12246.optimal_of_weakStar_charFun`,
  `Papers.arxiv_2211_12246.optimal_of_weakStar_charFun_nsc`: strong $L^r(\Omega)$
  ($1 \le r < \infty$) upgrade, global optimality (`IsShapeOptimal`) when a subsequence of a
  minimizing sequence weak-$^*$ converges to a characteristic function $\chi_B$ under `(A1)`–`(A4)`,
  `(A6)` or `(A1)`–`(A3), (A4'), (A6)`, and the unsolvable contrapositive (`top.tex:1438`).
- `Papers.arxiv_2211_12246.IsGeneralAlgTrace`, `Papers.arxiv_2211_12246.rem_conv_assumptions`,
  `Papers.arxiv_2211_12246.exists_generalAlgTrace` (Remark 6.8, Eq. (6.9)):
  Armijo step-size existence, execution-trace existence, and zero-tolerance convergence for
  abstract functionals satisfying $|J(B) - J(A) - \int (\chi_B - \chi_A) G(A)| \le
  \eta(|B \triangle A|)$ with $G(A) \in L^1(\Omega)$ and $\eta(t) / t \to 0$.

## Source correspondence

Corresponds to `top.tex` (`arXiv:2211.12246v7`), Section 6.4–6.5:
- Section 6.4 weak-$^*$ remark (`top.tex:1434–1438`): `exists_subseq_weakStar_charFun`,
  `strong_Lp_and_optimal_of_weakStar_charFun`, `optimal_of_weakStar_charFun`,
  `optimal_of_weakStar_charFun_nsc`
- Remark 6.8, Eq. (6.9) (`top.tex:1444–1461`): `IsGeneralAlgTrace`,
  `rem_conv_assumptions`, `exists_generalAlgTrace`

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal symmDiff InnerProductSpace

namespace Papers.arxiv_2211_12246

section WeakStarAndGeneralization

/-- **Weak-$^*$ sequential compactness of characteristic sequences** (`top.tex:1434`): every
sequence of null-measurable sets `(A k)` on a finite-measure domain `Ω` admits a strictly
increasing subsequence whose characteristic functions converge weak-$^*$ ($\sigma(L^\infty, L^1)$)
to an `AEStronglyMeasurable` function `θ` satisfying `0 ≤ θ ≤ 1` a.e. -/
theorem exists_subseq_weakStar_charFun {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω)
    {A : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hA : ∀ k, NullMeasurableSet (A k) (volume.restrict Ω)) :
    ∃ θ : EuclideanSpace ℝ (Fin d) → ℝ,
      AEStronglyMeasurable θ (volume.restrict Ω) ∧
      (∀ᵐ x ∂(volume.restrict Ω), 0 ≤ θ x ∧ θ x ≤ 1) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ, Integrable ψ (volume.restrict Ω) →
          Tendsto (fun k ↦ ∫ x, charFun (A (φ k)) x * ψ x ∂(volume.restrict Ω))
            atTop (𝓝 (∫ x, θ x * ψ x ∂(volume.restrict Ω))) := by
  let μ_vol := volume.restrict Ω
  let _ : IsFiniteMeasure μ_vol := hΩ.isFiniteMeasure_restrict
  have hv_meas : ∀ k, AEStronglyMeasurable (fun x ↦ charFun (A k) x - (1 / 2 : ℝ)) μ_vol :=
    fun k ↦ (aesm_charFun (hA k)).sub aestronglyMeasurable_const
  have hv_bd : ∀ k, ∀ᵐ x ∂μ_vol, ‖charFun (A k) x - (1 / 2 : ℝ)‖ ≤ (1 / 2 : ℝ) := fun k ↦
    Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]
      have h01 := charFun_nonneg_le_one (A k) x
      constructor <;> linarith
  obtain ⟨v₀, hv₀_meas, hv₀_bd, φ, hφ, -, hws⟩ :=
    TauCeti.exists_subseq_weakStar_of_ae_norm_le hv_meas hv_bd
  let θ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ v₀ x + (1 / 2 : ℝ)
  refine ⟨θ, hv₀_meas.add aestronglyMeasurable_const, ?_, φ, hφ, fun ψ hψ ↦ ?_⟩
  · filter_upwards [hv₀_bd] with x hx
    rw [Real.norm_eq_abs, abs_le] at hx
    dsimp only [θ]; constructor <;> linarith
  · have hlim := hws ψ hψ
    have h12 : Tendsto (fun _ : ℕ ↦ ∫ x, (1 / 2 : ℝ) * ψ x ∂μ_vol) atTop
        (𝓝 (∫ x, (1 / 2 : ℝ) * ψ x ∂μ_vol)) := tendsto_const_nhds
    have hadd := hlim.add h12
    have h_int_k (k : ℕ) :
        Integrable (fun x ↦ (charFun (A (φ k)) x - (1 / 2 : ℝ)) * ψ x) μ_vol := by
      refine (hψ.norm.const_mul (1 / 2 : ℝ)).mono'
        ((hv_meas (φ k)).mul hψ.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have h01 := charFun_nonneg_le_one (A (φ k)) x
      have habs : |charFun (A (φ k)) x - (1 / 2 : ℝ)| ≤ 1 / 2 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      exact mul_le_mul_of_nonneg_right habs (abs_nonneg _)
    have h_int_v0 : Integrable (fun x ↦ v₀ x * ψ x) μ_vol := by
      refine (hψ.norm.const_mul (1 / 2 : ℝ)).mono' (hv₀_meas.mul hψ.aestronglyMeasurable) ?_
      filter_upwards [hv₀_bd] with x hx
      rw [Real.norm_eq_abs] at hx
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    have h_lhs (k : ℕ) :
        (∫ x, ⟪charFun (A (φ k)) x - (1 / 2 : ℝ), ψ x⟫_ℝ ∂μ_vol) +
            ∫ x, (1 / 2 : ℝ) * ψ x ∂μ_vol =
          ∫ x, charFun (A (φ k)) x * ψ x ∂μ_vol := by
      have hcongr : (fun x ↦ ⟪charFun (A (φ k)) x - (1 / 2 : ℝ), ψ x⟫_ℝ) =
          fun x ↦ (charFun (A (φ k)) x - (1 / 2 : ℝ)) * ψ x := by
        ext x; rw [RCLike.inner_apply, conj_trivial, mul_comm]
      rw [hcongr, ← integral_add (h_int_k k) (hψ.const_mul (1 / 2))]
      congr 1; ext x; ring
    have h_rhs : (∫ x, ⟪v₀ x, ψ x⟫_ℝ ∂μ_vol) + ∫ x, (1 / 2 : ℝ) * ψ x ∂μ_vol =
        ∫ x, θ x * ψ x ∂μ_vol := by
      have hcongr : (fun x ↦ ⟪v₀ x, ψ x⟫_ℝ) = fun x ↦ v₀ x * ψ x := by
        ext x; rw [RCLike.inner_apply, conj_trivial, mul_comm]
      rw [hcongr, ← integral_add h_int_v0 (hψ.const_mul (1 / 2))]
      congr 1; ext x; dsimp only [θ]; ring
    rw [h_rhs] at hadd
    exact hadd.congr h_lhs

/-- **Strong $L^r$ upgrade and abstract optimality of weak-$^*$ characteristic limits**
(`top.tex:1436–1438`): if `χ_{A_k} ⇀^* χ_B` in `L^∞(Ω)` (against all `ψ ∈ L^1(Ω)`):
1. `(volume.restrict Ω).real (A_k ∆ B) → 0`;
2. `eLpNorm (fun x ↦ charFun (A_k) x - charFun B x) r (volume.restrict Ω) → 0` for every finite
   `r` with `1 ≤ r < ∞`;
3. if `(A_k)` is a minimizing sequence for `valueFunc` and `valueFuncOnAlg` is lower semicontinuous,
   then `B` is globally shape-optimal (`IsShapeOptimal`). -/
theorem strong_Lp_and_optimal_of_weakStar_charFun {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω)
    {A : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hA : ∀ k, NullMeasurableSet (A k) (volume.restrict Ω))
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : NullMeasurableSet B (volume.restrict Ω))
    (hws : ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ, Integrable ψ (volume.restrict Ω) →
      Tendsto (fun k ↦ ∫ x, charFun (A k) x * ψ x ∂(volume.restrict Ω))
        atTop (𝓝 (∫ x, charFun B x * ψ x ∂(volume.restrict Ω)))) :
    Tendsto (fun k ↦ (volume.restrict Ω).real (A k ∆ B)) atTop (𝓝 0) ∧
      (∀ {r : ℝ≥0∞}, 1 ≤ r → r ≠ ⊤ →
        Tendsto (fun k ↦ (eLpNorm (fun x ↦ charFun (A k) x - charFun B x) r
          (volume.restrict Ω)).toReal) atTop (𝓝 0)) ∧
      (∀ {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
        {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
        {g : ℝ → EReal} {β : EuclideanSpace ℝ (Fin d) → ℝ},
        LowerSemicontinuous (valueFuncOnAlg Ω S yd g β) →
        BddBelow {r : ℝ | ∃ (C : Set (EuclideanSpace ℝ (Fin d)))
          (hC : NullMeasurableSet C (volume.restrict Ω)),
          r = valueFunc Ω S yd g β C hC} →
        Tendsto (fun k ↦ valueFunc Ω S yd g β (A k) (hA k)) atTop
          (𝓝 (sInf {r : ℝ | ∃ (C : Set (EuclideanSpace ℝ (Fin d)))
            (hC : NullMeasurableSet C (volume.restrict Ω)),
            r = valueFunc Ω S yd g β C hC})) →
        IsShapeOptimal Ω S yd g β B hB) := by
  let μ_vol := volume.restrict Ω
  let _ : IsFiniteMeasure μ_vol := hΩ.isFiniteMeasure_restrict
  have h1_int : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) μ_vol :=
    integrable_const (1 : ℝ)
  have hχB_int : Integrable (charFun B) μ_vol := (memLp_charFun hB 1).integrable le_rfl
  have hψ_int : Integrable (fun x ↦ 1 - 2 * charFun B x) μ_vol :=
    h1_int.sub (hχB_int.const_mul 2)
  have hdist_lim : Tendsto (fun k ↦ μ_vol.real (A k ∆ B)) atTop (𝓝 0) := by
    have hlim1 := hws (fun x ↦ 1 - 2 * charFun B x) hψ_int
    have hlim_rhs : ∫ x, charFun B x * (1 - 2 * charFun B x) ∂μ_vol =
        - ∫ x, charFun B x ∂μ_vol := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ B <;> simp [hx]; ring
    have hlim2 := hlim1.add (tendsto_const_nhds (x := ∫ x, charFun B x ∂μ_vol))
    rw [hlim_rhs, neg_add_cancel] at hlim2
    refine hlim2.congr fun k ↦ ?_
    have hprod_int : Integrable (fun x ↦ charFun (A k) x * (1 - 2 * charFun B x)) μ_vol := by
      refine (hψ_int.norm).mono' ((aesm_charFun (hA k)).mul hψ_int.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      have h01 := charFun_nonneg_le_one (A k) x
      rw [abs_of_nonneg h01.1]
      exact mul_le_of_le_one_left (abs_nonneg _) h01.2
    rw [← integral_add hprod_int hχB_int, ← lintegral_abs_charFun_sub_eq μ_vol (hA k) hB]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hxA : x ∈ A k <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]; norm_num
  refine ⟨hdist_lim, ?_, ?_⟩
  · intro r hr1 hrt
    have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
    have hexp_pos : 0 < 1 / r.toReal :=
      div_pos zero_lt_one (ENNReal.toReal_pos hr0 hrt)
    have hpow := hdist_lim.rpow_const (Or.inr hexp_pos.le)
    rw [Real.zero_rpow hexp_pos.ne'] at hpow
    refine hpow.congr fun k ↦ ?_
    exact (toReal_eLpNorm_charFun_sub_eq μ_vol (hA k) hB hr0 hrt).symm
  · intro Y _ _ S yd g β hlsc hbdd hmin_seq
    obtain ⟨B₀, -, hB₀_m, hB₀_ae⟩ := hB.exists_measurable_subset_ae_eq
    have hexA : ∀ k, ∃ A₀ : Set (EuclideanSpace ℝ (Fin d)),
        MeasurableSet A₀ ∧ A₀ =ᵐ[μ_vol] A k := fun k ↦ by
      obtain ⟨A₀, -, hA₀_m, hA₀_ae⟩ := (hA k).exists_measurable_subset_ae_eq
      exact ⟨A₀, hA₀_m, hA₀_ae⟩
    choose A₀ hA₀_m hA₀_ae using hexA
    let a : ℕ → MeasureAlgebra μ_vol := fun k ↦ MeasureAlgebra.mk μ_vol (A₀ k) (hA₀_m k)
    let b : MeasureAlgebra μ_vol := MeasureAlgebra.mk μ_vol B₀ hB₀_m
    have ha_lim : Tendsto a atTop (𝓝 b) := by
      refine tendsto_iff_dist_tendsto_zero.mpr (hdist_lim.congr fun k ↦ ?_)
      dsimp only [a, b]
      rw [MeasureAlgebra.dist_mk_mk, measureReal_def, measureReal_def,
        measure_congr ((hA₀_ae k).symmDiff hB₀_ae)]
    let Jinf : ℝ := sInf {r : ℝ | ∃ (C : Set (EuclideanSpace ℝ (Fin d)))
      (hC : NullMeasurableSet C μ_vol), r = valueFunc Ω S yd g β C hC}
    have hval_b : valueFuncOnAlg Ω S yd g β b ≤ Jinf := by
      by_contra hgt
      push Not at hgt
      let mid : ℝ := (valueFuncOnAlg Ω S yd g β b + Jinf) / 2
      have hmid_lt : mid < valueFuncOnAlg Ω S yd g β b := by dsimp only [mid]; linarith
      have hJinf_lt : Jinf < mid := by dsimp only [mid]; linarith
      have hev1 : ∀ᶠ k in atTop, mid < valueFuncOnAlg Ω S yd g β (a k) :=
        ha_lim.eventually (hlsc b mid hmid_lt)
      have hev2 : ∀ᶠ k in atTop, valueFunc Ω S yd g β (A k) (hA k) < mid :=
        hmin_seq.eventually (Iio_mem_nhds hJinf_lt)
      obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
      have hval_eq : valueFuncOnAlg Ω S yd g β (a k) = valueFunc Ω S yd g β (A k) (hA k) :=
        valueFuncOnAlg_eq_of_ae_eq Ω S yd g β (hA k) (hA₀_m k) (hA₀_ae k)
      linarith
    have hvalB_eq : valueFuncOnAlg Ω S yd g β b = valueFunc Ω S yd g β B hB :=
      valueFuncOnAlg_eq_of_ae_eq Ω S yd g β hB hB₀_m hB₀_ae
    rw [isShapeOptimal_iff]
    intro C hC
    exact (hvalB_eq ▸ hval_b).trans (csInf_le hbdd ⟨C, hC, rfl⟩)

/-- **Weak-$^*$ characteristic limit optimality and unsolvability contrapositive under `(A1)`–`(A4)`
and `(A6)`** (`top.tex:1436–1438`): for any minimizing sequence `(A k)` of `(1.6)`, if a subsequence
`χ_{A (φ k)}` weak-$^*$ converges to `χ_B` in `L^∞(Ω)`, then `χ_{A (φ k)} → χ_B` strongly in every
`L^r(Ω)` (`1 ≤ r < ∞`) and `B` solves `(1.6)`; consequently, if `(1.6)` has no optimal solution, no
subsequence of `(χ_{A k})` weak-$^*$ converges to a characteristic function. -/
theorem optimal_of_weakStar_charFun {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) {μ : ℝ} (hμ : IsStronglyConvexCost g μ)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω))
    {A : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hA : ∀ k, NullMeasurableSet (A k) (volume.restrict Ω))
    (hmin_seq : Tendsto (fun k ↦ valueFunc Ω S yd g β (A k) (hA k)) atTop
      (𝓝 (sInf {r : ℝ | ∃ (C : Set (EuclideanSpace ℝ (Fin d)))
        (hC : NullMeasurableSet C (volume.restrict Ω)), r = valueFunc Ω S yd g β C hC}))) :
    (∀ {φ : ℕ → ℕ}, StrictMono φ →
      ∀ {B : Set (EuclideanSpace ℝ (Fin d))} (hB : NullMeasurableSet B (volume.restrict Ω)),
        (∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ, Integrable ψ (volume.restrict Ω) →
          Tendsto (fun k ↦ ∫ x, charFun (A (φ k)) x * ψ x ∂(volume.restrict Ω))
            atTop (𝓝 (∫ x, charFun B x * ψ x ∂(volume.restrict Ω)))) →
        (∀ {r : ℝ≥0∞}, 1 ≤ r → r ≠ ⊤ →
          Tendsto (fun k ↦ (eLpNorm (fun x ↦ charFun (A (φ k)) x - charFun B x) r
            (volume.restrict Ω)).toReal) atTop (𝓝 0)) ∧
        IsShapeOptimal Ω S yd g β B hB) ∧
    ((∀ (C : Set (EuclideanSpace ℝ (Fin d))) (hC : NullMeasurableSet C (volume.restrict Ω)),
        ¬ IsShapeOptimal Ω S yd g β C hC) →
      ∀ {φ : ℕ → ℕ}, StrictMono φ →
        ∀ {B : Set (EuclideanSpace ℝ (Fin d))}, NullMeasurableSet B (volume.restrict Ω) →
          ¬ ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ, Integrable ψ (volume.restrict Ω) →
            Tendsto (fun k ↦ ∫ x, charFun (A (φ k)) x * ψ x ∂(volume.restrict Ω))
              atTop (𝓝 (∫ x, charFun B x * ψ x ∂(volume.restrict Ω)))) := by
  have hlsc :=
    lowerSemicontinuous_valueFuncOnAlg_of_isStronglyConvexCost hΩ (S := S) (yd := yd) hg hμ hβ
  obtain ⟨-, hbdd, -⟩ := bddBelow_and_iInf_valueFuncOnAlg S yd hg hβ
  refine ⟨fun {φ} hφ {B} hB hws ↦ ?_, fun hno_opt {φ} hφ {B} hB hws ↦ ?_⟩
  · have h := strong_Lp_and_optimal_of_weakStar_charFun hΩ (fun k ↦ hA (φ k)) hB hws
    exact ⟨h.2.1, h.2.2 hlsc hbdd (hmin_seq.comp hφ.tendsto_atTop)⟩
  · have h := strong_Lp_and_optimal_of_weakStar_charFun hΩ (fun k ↦ hA (φ k)) hB hws
    exact hno_opt B hB (h.2.2 hlsc hbdd (hmin_seq.comp hφ.tendsto_atTop))

/-- **Weak-$^*$ characteristic limit optimality and unsolvability contrapositive under
`(A1)`–`(A3)`, `(A4')`, and `(A6)`** (`top.tex:1436–1438`, non-strongly-convex case). -/
theorem optimal_of_weakStar_charFun_nsc {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) (hbdd_dom : HasBoundedDom g)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω))
    {A : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hA : ∀ k, NullMeasurableSet (A k) (volume.restrict Ω))
    (hmin_seq : Tendsto (fun k ↦ valueFunc Ω S yd g β (A k) (hA k)) atTop
      (𝓝 (sInf {r : ℝ | ∃ (C : Set (EuclideanSpace ℝ (Fin d)))
        (hC : NullMeasurableSet C (volume.restrict Ω)), r = valueFunc Ω S yd g β C hC}))) :
    (∀ {φ : ℕ → ℕ}, StrictMono φ →
      ∀ {B : Set (EuclideanSpace ℝ (Fin d))} (hB : NullMeasurableSet B (volume.restrict Ω)),
        (∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ, Integrable ψ (volume.restrict Ω) →
          Tendsto (fun k ↦ ∫ x, charFun (A (φ k)) x * ψ x ∂(volume.restrict Ω))
            atTop (𝓝 (∫ x, charFun B x * ψ x ∂(volume.restrict Ω)))) →
        (∀ {r : ℝ≥0∞}, 1 ≤ r → r ≠ ⊤ →
          Tendsto (fun k ↦ (eLpNorm (fun x ↦ charFun (A (φ k)) x - charFun B x) r
            (volume.restrict Ω)).toReal) atTop (𝓝 0)) ∧
        IsShapeOptimal Ω S yd g β B hB) ∧
    ((∀ (C : Set (EuclideanSpace ℝ (Fin d))) (hC : NullMeasurableSet C (volume.restrict Ω)),
        ¬ IsShapeOptimal Ω S yd g β C hC) →
      ∀ {φ : ℕ → ℕ}, StrictMono φ →
        ∀ {B : Set (EuclideanSpace ℝ (Fin d))}, NullMeasurableSet B (volume.restrict Ω) →
          ¬ ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ, Integrable ψ (volume.restrict Ω) →
            Tendsto (fun k ↦ ∫ x, charFun (A (φ k)) x * ψ x ∂(volume.restrict Ω))
              atTop (𝓝 (∫ x, charFun B x * ψ x ∂(volume.restrict Ω)))) := by
  have hlsc :=
    lowerSemicontinuous_valueFuncOnAlg_of_hasBoundedDom hΩ (S := S) (yd := yd) hg hbdd_dom hβ
  obtain ⟨-, hbdd, -⟩ := bddBelow_and_iInf_valueFuncOnAlg S yd hg hβ
  refine ⟨fun {φ} hφ {B} hB hws ↦ ?_, fun hno_opt {φ} hφ {B} hB hws ↦ ?_⟩
  · have h := strong_Lp_and_optimal_of_weakStar_charFun hΩ (fun k ↦ hA (φ k)) hB hws
    exact ⟨h.2.1, h.2.2 hlsc hbdd (hmin_seq.comp hφ.tendsto_atTop)⟩
  · have h := strong_Lp_and_optimal_of_weakStar_charFun hΩ (fun k ↦ hA (φ k)) hB hws
    exact hno_opt B hB (h.2.2 hlsc hbdd (hmin_seq.comp hφ.tendsto_atTop))

/-- Trace predicate for the generalized abstract functional in
Remark 6.8 (`top.tex:1444–1461`, Eq. (6.9)) with `δ_tol = 0`. -/
structure IsGeneralAlgTrace {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (J : Set (EuclideanSpace ℝ (Fin d)) → ℝ)
    (G : Set (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ)
    (τ σ : ℝ) (A₀ : Set (EuclideanSpace ℝ (Fin d)))
    (A : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (hA : ∀ k, NullMeasurableSet (A k) (volume.restrict Ω))
    (jStep : ℕ → ℕ) (D : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (stop : Option ℕ) : Prop where
  /-- Backtracking factor `τ ∈ (0, 1)`. -/
  hτ : τ ∈ Set.Ioo (0 : ℝ) 1
  /-- Armijo constant `σ ∈ (0, 1)`. -/
  hσ : σ ∈ Set.Ioo (0 : ℝ) 1
  /-- Initial set `A 0 = A₀`. -/
  hinit : A 0 = A₀
  /-- Stopping vs continuation condition for `ρ_k := min (topSign (A k) * G (A k)) 0`. -/
  hstop_cond : match stop with
    | some m =>
        (∀ k < m, 0 < ∫ x, |min (topSign (A k) x * G (A k) x) 0| ∂(volume.restrict Ω)) ∧
        (∫ x, |min (topSign (A m) x * G (A m) x) 0| ∂(volume.restrict Ω) = 0)
    | none =>
        ∀ k, 0 < ∫ x, |min (topSign (A k) x * G (A k) x) 0| ∂(volume.restrict Ω)
  /-- Descent-direction condition `(6.2)` at every active step `k`. -/
  hdesc : ∀ k, (∀ m, stop = some m → k < m) →
    IsDescentDirection (volume.restrict Ω)
      (fun x ↦ min (topSign (A k) x * G (A k) x) 0) (τ ^ jStep k) (D k)
  /-- Armijo descent `(6.5)` at every active step `k`. -/
  harmijo : ∀ k, (∀ m, stop = some m → k < m) →
    J (A k ∆ D k) ≤ J (A k) + σ * ∫ x, |charFun (A k ∆ D k) x - charFun (A k) x| *
      min (topSign (A k) x * G (A k) x) 0 ∂(volume.restrict Ω)
  /-- Backtracking minimality: if `0 < jStep k`, then `τ^(jStep k - 1)` violates Armijo descent
  for some feasible descent set `D'`. -/
  hmin_backtrack : ∀ k, (∀ m, stop = some m → k < m) → 0 < jStep k →
    ∃ D', IsDescentDirection (volume.restrict Ω)
      (fun x ↦ min (topSign (A k) x * G (A k) x) 0) (τ ^ (jStep k - 1)) D' ∧
      J (A k) + σ * ∫ x, |charFun (A k ∆ D') x - charFun (A k) x| *
        min (topSign (A k) x * G (A k) x) 0 ∂(volume.restrict Ω) < J (A k ∆ D')
  /-- Iterate update `A (k + 1) = A k ∆ D k`. -/
  hupdate : ∀ k, (∀ m, stop = some m → k < m) → A (k + 1) = A k ∆ D k

/-- **Generalized $\eta$-differentiability remark (Remark 6.8, Eq. `(6.9)`,
`top.tex:1444–1461`)**:
for any bounded-below set functional `J` satisfying `|J(B) - J(A) - ∫ (χ_B - χ_A) G(A)| ≤
η(|B ∆ A|)` with `G(A) ∈ L¹(Ω)` for all measurable `A` and `η(t) / t → 0` as `t ↘ 0`:
1. whenever `0 < ∫ |ρ_A|` (where `ρ_A := min (σ(A) G(A)) 0`), there exists `t_tilde ∈ (0, 1]` such
   that Armijo descent holds for every `t ∈ (0, t_tilde]` and feasible descent direction `D`;
2. for any execution trace `IsGeneralAlgTrace` with `δ_tol = 0`, either `stop = some m` with
   `ρ_m = 0` a.e., or `stop = none` and `∫ |ρ_k| → 0`. -/
theorem rem_conv_assumptions {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω)
    {J : Set (EuclideanSpace ℝ (Fin d)) → ℝ}
    {G : Set (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : ∀ A, NullMeasurableSet A (volume.restrict Ω) → Integrable (G A) (volume.restrict Ω))
    {η : ℝ → ℝ}
    (hη_lim : Tendsto (fun t : ℝ ↦ η t / t) (𝓝[>] 0) (𝓝 0))
    (hJ_bdd : ∃ L : ℝ, ∀ A, NullMeasurableSet A (volume.restrict Ω) → L ≤ J A)
    (hdiff : ∀ (A B : Set (EuclideanSpace ℝ (Fin d))),
      NullMeasurableSet A (volume.restrict Ω) → NullMeasurableSet B (volume.restrict Ω) →
      |J B - J A - ∫ x, (charFun B x - charFun A x) * G A x ∂(volume.restrict Ω)| ≤
        η ((volume.restrict Ω).real (B ∆ A))) :
    (∀ {σ : ℝ}, σ ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ {A : Set (EuclideanSpace ℝ (Fin d))}, NullMeasurableSet A (volume.restrict Ω) →
        0 < ∫ x, |min (topSign A x * G A x) 0| ∂(volume.restrict Ω) →
        ∃ t_tilde : ℝ, 0 < t_tilde ∧ t_tilde ≤ 1 ∧
          ∀ {t : ℝ}, t ∈ Set.Ioc (0 : ℝ) t_tilde →
            ∀ {D : Set (EuclideanSpace ℝ (Fin d))},
              IsDescentDirection (volume.restrict Ω)
                (fun x ↦ min (topSign A x * G A x) 0) t D →
              J (A ∆ D) ≤ J A + σ * ∫ x, |charFun (A ∆ D) x - charFun A x| *
                min (topSign A x * G A x) 0 ∂(volume.restrict Ω)) ∧
    (∀ {τ σ : ℝ} {A₀ : Set (EuclideanSpace ℝ (Fin d))}
      {A : ℕ → Set (EuclideanSpace ℝ (Fin d))}
      {hA : ∀ k, NullMeasurableSet (A k) (volume.restrict Ω)}
      {jStep : ℕ → ℕ} {D : ℕ → Set (EuclideanSpace ℝ (Fin d))} {stop : Option ℕ},
      IsGeneralAlgTrace Ω J G τ σ A₀ A hA jStep D stop →
      Xor
        (∃ m : ℕ, stop = some m ∧
          (fun x ↦ min (topSign (A m) x * G (A m) x) 0) =ᵐ[volume.restrict Ω] 0)
        (stop = none ∧
          Tendsto (fun k ↦ ∫ x, |min (topSign (A k) x * G (A k) x) 0| ∂(volume.restrict Ω))
            atTop (𝓝 0))) := by
  let μ_vol := volume.restrict Ω
  let _ : IsFiniteMeasure μ_vol := hΩ.isFiniteMeasure_restrict
  have hρ_int (A : Set (EuclideanSpace ℝ (Fin d))) (hA : NullMeasurableSet A μ_vol) :
      Integrable (fun x ↦ min (topSign A x * G A x) 0) μ_vol := by
    have hsignG : Integrable (fun x ↦ topSign A x * G A x) μ_vol := by
      refine ((hG A hA).sub (((hG A hA).indicator₀ hA).const_mul 2)).congr
        (Eventually.of_forall fun x ↦ ?_)
      dsimp only [Pi.sub_apply]
      by_cases hxA : x ∈ A
      · rw [indicator_of_mem hxA, topSign_def, charFun_of_mem hxA]; ring
      · rw [indicator_of_notMem hxA, topSign_def, charFun_of_notMem hxA]; ring
    exact hsignG.inf (integrable_zero _ _ _)
  have hmeas_pos {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} {D : Set (EuclideanSpace ℝ (Fin d))}
      (ht : 0 < t) (hρ_pos : 0 < ∫ x, |ρ x| ∂μ_vol) (hD : IsDescentDirection μ_vol ρ t D) :
      0 < μ_vol.real D := by
    have hD_int_pos : 0 < ∫ x in D, |ρ x| ∂μ_vol :=
      (mul_pos ht hρ_pos).trans_le (isDescentDirection_iff.mp hD).2.2.1
    refine lt_of_le_of_ne measureReal_nonneg fun h0 ↦ hD_int_pos.ne' ?_
    have h0' : (μ_vol D).toReal = 0 := by rw [← measureReal_def]; exact h0.symm
    have hμ0 : μ_vol D = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff (μ_vol D)).mp h0' with h | h
      · exact h
      · exact absurd h (measure_ne_top μ_vol D)
    exact setIntegral_measure_zero _ hμ0
  have hreduced (A : Set (EuclideanSpace ℝ (Fin d))) (hA : NullMeasurableSet A μ_vol)
      (D : Set (EuclideanSpace ℝ (Fin d)))
      (hD_sub : D ⊆ descentSupport (fun x ↦ min (topSign A x * G A x) 0))
      (hD_nm : NullMeasurableSet D μ_vol) :
      J (A ∆ D) - J A ≤
        (∫ x, |charFun (A ∆ D) x - charFun A x| *
          min (topSign A x * G A x) 0 ∂μ_vol) + η (μ_vol.real D) := by
    have hsymm : (A ∆ D) ∆ A = D := by ext x; simp only [mem_symmDiff]; tauto
    have h1 := (abs_le.mp (hdiff A (A ∆ D) hA (hA.symmDiff hD_nm))).2
    rw [hsymm] at h1
    have hint_eq : ∫ x, (charFun (A ∆ D) x - charFun A x) * G A x ∂μ_vol =
        ∫ x, |charFun (A ∆ D) x - charFun A x| * min (topSign A x * G A x) 0 ∂μ_vol := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      have habs : |charFun (A ∆ D) x - charFun A x| = charFun D x := by
        rw [abs_charFun_sub, hsymm]
      have hsign := charFun_sub_mul_topSign_eq_abs (A ∆ D) A x
      have hrew : (charFun (A ∆ D) x - charFun A x) * G A x =
          |charFun (A ∆ D) x - charFun A x| * (topSign A x * G A x) := by
        calc (charFun (A ∆ D) x - charFun A x) * G A x
            = (charFun (A ∆ D) x - charFun A x) * ((topSign A x * topSign A x) * G A x) := by
                rw [topSign_mul_self, one_mul]
          _ = ((charFun (A ∆ D) x - charFun A x) * topSign A x) * (topSign A x * G A x) := by ring
          _ = |charFun (A ∆ D) x - charFun A x| * (topSign A x * G A x) := by rw [hsign]
      dsimp only
      rw [hrew, habs]
      by_cases hxD : x ∈ D
      · have hne : min (topSign A x * G A x) 0 ≠ 0 := by
          simpa only [mem_descentSupport_iff] using hD_sub hxD
        have hle : topSign A x * G A x ≤ 0 := by
          by_contra hgt
          push Not at hgt
          exact hne (min_eq_right hgt.le)
        rw [charFun_of_mem hxD, one_mul, one_mul, min_eq_left hle]
      · rw [charFun_of_notMem hxD, zero_mul, zero_mul]
    linarith
  have hη_small : ∀ c : ℝ, 0 < c → ∃ δ > 0, ∀ s : ℝ, 0 < s → s ≤ δ → η s ≤ c * s := by
    intro c hc
    have hev : {t : ℝ | η t / t < c} ∈ 𝓝[>] (0 : ℝ) := hη_lim.eventually (Iio_mem_nhds hc)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
    refine ⟨r / 2, half_pos hr, fun s hs_pos hs_le ↦ ?_⟩
    have hmem : s ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs_pos]; linarith
    exact (div_le_iff₀ hs_pos).mp (hball ⟨hmem, hs_pos⟩).le
  refine ⟨?_, ?_⟩
  · intro σ hσ A hA hρ_pos
    let ρ := fun x ↦ min (topSign A x * G A x) 0
    let R := μ_vol.real (descentSupport ρ)
    let N := ∫ x, |ρ x| ∂μ_vol
    have hR1_pos : 0 < R + 1 := by
      dsimp only [R]; linarith [measureReal_nonneg (μ := μ_vol) (s := descentSupport ρ)]
    have hc_pos : 0 < (1 - σ) * N / (R + 1) :=
      div_pos (mul_pos (by linarith [hσ.2]) hρ_pos) hR1_pos
    obtain ⟨δ, hδ_pos, hδ_le⟩ := hη_small ((1 - σ) * N / (R + 1)) hc_pos
    let t₀ : ℝ := min 1 (δ / (R + 1))
    have ht₀_pos : 0 < t₀ := lt_min zero_lt_one (div_pos hδ_pos hR1_pos)
    refine ⟨t₀, ht₀_pos, min_le_left _ _, fun {t} ht {D} hD ↦ ?_⟩
    obtain ⟨hD_sub, hD_nm, -, hD_meas⟩ := isDescentDirection_iff.mp hD
    have hredD := hreduced A hA D hD_sub hD_nm
    have hchi := (lem_diffchi_rho (Eventually.of_forall fun _ ↦ min_le_right _ _) A hD).2
    have hD_pos : 0 < μ_vol.real D := hmeas_pos ht.1 hρ_pos hD
    have hD_le_δ : μ_vol.real D ≤ δ := by
      have hR_lt : R ≤ R + 1 := by linarith
      have ht_le : t ≤ δ / (R + 1) := ht.2.trans (min_le_right _ _)
      calc μ_vol.real D ≤ t * R := hD_meas
        _ ≤ (δ / (R + 1)) * (R + 1) :=
            mul_le_mul ht_le hR_lt measureReal_nonneg (div_nonneg hδ_pos.le hR1_pos.le)
        _ = δ := div_mul_cancel₀ δ hR1_pos.ne'
    have hη_le : η (μ_vol.real D) ≤ (1 - σ) * N * t := by
      have h1 := hδ_le (μ_vol.real D) hD_pos hD_le_δ
      have hR_le : μ_vol.real D / (R + 1) ≤ t := by
        rw [div_le_iff₀ hR1_pos]
        exact hD_meas.trans (mul_le_mul_of_nonneg_left (by linarith) ht.1.le)
      calc η (μ_vol.real D) ≤ ((1 - σ) * N / (R + 1)) * μ_vol.real D := h1
        _ = (1 - σ) * N * (μ_vol.real D / (R + 1)) := by ring
        _ ≤ (1 - σ) * N * t :=
            mul_le_mul_of_nonneg_left hR_le (mul_nonneg (by linarith [hσ.2]) hρ_pos.le)
    have h1σ : 0 ≤ 1 - σ := by linarith [hσ.2]
    have hstep1 := mul_le_mul_of_nonneg_left hchi h1σ
    linarith
  · intro τ σ A₀ A hA jStep D stop htrace
    cases hstop : stop with
    | some m =>
      rw [hstop] at htrace
      have hzero : ∫ x, |min (topSign (A m) x * G (A m) x) 0| ∂μ_vol = 0 := htrace.hstop_cond.2
      have hae0 : (fun x ↦ |min (topSign (A m) x * G (A m) x) 0|) =ᵐ[μ_vol] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) (hρ_int (A m) (hA m)).abs).mp hzero
      have hρ0 : (fun x ↦ min (topSign (A m) x * G (A m) x) 0) =ᵐ[μ_vol] 0 := by
        filter_upwards [hae0] with x hx
        exact abs_eq_zero.mp hx
      exact Or.inl ⟨⟨m, rfl, hρ0⟩, fun h ↦ by cases h.1⟩
    | none =>
      rw [hstop] at htrace
      have hactive : ∀ k, ∀ m, (none : Option ℕ) = some m → k < m :=
        fun _ _ h ↦ by cases h
      let N : ℕ → ℝ := fun k ↦ ∫ x, |min (topSign (A k) x * G (A k) x) 0| ∂μ_vol
      have hN_nn : ∀ k, 0 ≤ N k := fun k ↦ integral_nonneg fun _ ↦ abs_nonneg _
      have hstep_dec (k : ℕ) : J (A (k + 1)) - J (A k) ≤ - σ * (τ ^ jStep k * N k) := by
        have hdesc := htrace.hdesc k (hactive k)
        have harm := htrace.harmijo k (hactive k)
        have hupd := htrace.hupdate k (hactive k)
        have hchi := (lem_diffchi_rho (Eventually.of_forall fun _ ↦ min_le_right _ _)
          (A k) hdesc).2
        have hmul := mul_le_mul_of_nonneg_left hchi htrace.hσ.1.le
        rw [hupd]
        linarith
      obtain ⟨L, hL⟩ := hJ_bdd
      have hsumm : Summable (fun k ↦ τ ^ jStep k * N k) := by
        refine summable_of_sum_range_le (c := (J (A 0) - L) / σ)
          (fun k ↦ mul_nonneg (pow_nonneg htrace.hτ.1.le _) (hN_nn k)) fun n ↦ ?_
        have htele : ∀ n : ℕ, σ * (∑ k ∈ Finset.range n, τ ^ jStep k * N k) ≤
            J (A 0) - J (A n) := fun n ↦ by
          induction n with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, mul_add]
            linarith [hstep_dec k]
        exact (le_div_iff₀' htrace.hσ.1).mpr (by linarith [htele n, hL (A n) (hA n)])
      have hprod_zero : Tendsto (fun k ↦ τ ^ jStep k * N k) atTop (𝓝 0) :=
        hsumm.tendsto_atTop_zero
      have hN_zero : Tendsto N atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        let MΩ : ℝ := μ_vol.real Set.univ + 1
        have hMΩ_pos : 0 < MΩ := by
          dsimp only [MΩ]; linarith [measureReal_nonneg (μ := μ_vol) (s := Set.univ)]
        have hc_pos : 0 < (1 - σ) * ε / MΩ :=
          div_pos (mul_pos (by linarith [htrace.hσ.2]) hε) hMΩ_pos
        obtain ⟨δ, hδ_pos, hδ_le⟩ := hη_small ((1 - σ) * ε / MΩ) hc_pos
        let t_min : ℝ := min 1 (τ * δ / MΩ)
        have ht_min_pos : 0 < t_min :=
          lt_min zero_lt_one (div_pos (mul_pos htrace.hτ.1 hδ_pos) hMΩ_pos)
        obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hprod_zero) (t_min * ε) (mul_pos ht_min_pos hε)
        refine ⟨K, fun k hk ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hN_nn k)]
        by_contra hge
        push Not at hge
        have hprod_lt : τ ^ jStep k * N k < t_min * ε := by
          have hnn : 0 ≤ τ ^ jStep k * N k := mul_nonneg (pow_nonneg htrace.hτ.1.le _) (hN_nn k)
          have h1 := hK k hk
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h1
        have htk_lt : τ ^ jStep k < t_min := by nlinarith [hge, hε]
        have hj_pos : 0 < jStep k := by
          by_contra hj0
          have hj_eq : jStep k = 0 := Nat.eq_zero_of_not_pos hj0
          rw [hj_eq, pow_zero] at htk_lt
          linarith [min_le_left (1 : ℝ) (τ * δ / MΩ)]
        obtain ⟨D', hD', hfail⟩ := htrace.hmin_backtrack k (hactive k) hj_pos
        obtain ⟨hD'_sub, hD'_nm, -, hD'_meas⟩ := isDescentDirection_iff.mp hD'
        have hredD' := hreduced (A k) (hA k) D' hD'_sub hD'_nm
        have hchi' := (lem_diffchi_rho (Eventually.of_forall fun _ ↦ min_le_right _ _)
          (A k) hD').2
        let t_prev : ℝ := τ ^ (jStep k - 1)
        have ht_prev_pos : 0 < t_prev := pow_pos htrace.hτ.1 _
        have hD'_pos : 0 < μ_vol.real D' := hmeas_pos ht_prev_pos (htrace.hstop_cond k) hD'
        have ht_prev_lt : t_prev < δ / MΩ := by
          have hjk : τ * t_prev = τ ^ jStep k := by
            dsimp only [t_prev]
            rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hj_pos]
          have h1 : τ * t_prev < τ * δ / MΩ := by
            rw [hjk]; exact htk_lt.trans_le (min_le_right _ _)
          have h2 : τ * t_prev < τ * (δ / MΩ) := by linarith [mul_div_assoc τ δ MΩ]
          exact lt_of_mul_lt_mul_left h2 htrace.hτ.1.le
        have hD'_le_δ : μ_vol.real D' ≤ δ := by
          have hR_le : μ_vol.real (descentSupport (fun x ↦ min (topSign (A k) x * G (A k) x) 0)) ≤
              MΩ := (measureReal_mono (subset_univ _)).trans (by dsimp only [MΩ]; linarith)
          calc μ_vol.real D' ≤ t_prev * μ_vol.real
                (descentSupport (fun x ↦ min (topSign (A k) x * G (A k) x) 0)) := hD'_meas
            _ ≤ (δ / MΩ) * MΩ := mul_le_mul ht_prev_lt.le hR_le measureReal_nonneg (by positivity)
            _ = δ := div_mul_cancel₀ δ hMΩ_pos.ne'
        have hη_bound : η (μ_vol.real D') ≤ (1 - σ) * N k * t_prev := by
          have h1 := hδ_le (μ_vol.real D') hD'_pos hD'_le_δ
          have hR_le : μ_vol.real D' / MΩ ≤ t_prev := by
            rw [div_le_iff₀ hMΩ_pos]
            have hR_M : μ_vol.real (descentSupport
                (fun x ↦ min (topSign (A k) x * G (A k) x) 0)) ≤ MΩ :=
              (measureReal_mono (subset_univ _)).trans (by dsimp only [MΩ]; linarith)
            exact hD'_meas.trans (mul_le_mul_of_nonneg_left hR_M ht_prev_pos.le)
          calc η (μ_vol.real D') ≤ ((1 - σ) * ε / MΩ) * μ_vol.real D' := h1
            _ = (1 - σ) * ε * (μ_vol.real D' / MΩ) := by ring
            _ ≤ (1 - σ) * N k * t_prev :=
                mul_le_mul (mul_le_mul_of_nonneg_left hge (by linarith [htrace.hσ.2])) hR_le
                  (div_nonneg measureReal_nonneg hMΩ_pos.le)
                  (mul_nonneg (by linarith [htrace.hσ.2]) (hN_nn k))
        have hstep1 := mul_le_mul_of_nonneg_left hchi' (by linarith [htrace.hσ.2] : 0 ≤ 1 - σ)
        linarith
      exact Or.inr ⟨⟨rfl, hN_zero⟩, fun ⟨_, hm, _⟩ ↦ by cases hm⟩

/-- **Existence of generalized algorithm trace (Remark 6.8, `top.tex:1444–1461`)**: under
`[NeZero d]` and the hypotheses of `rem_conv_assumptions`, for every `τ ∈ (0, 1)`, `σ ∈ (0, 1)`,
and null-measurable initial set `A₀`, there exists a valid execution trace
`IsGeneralAlgTrace Ω J G τ σ A₀ A hA jStep D stop`. -/
theorem exists_generalAlgTrace {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω)
    {J : Set (EuclideanSpace ℝ (Fin d)) → ℝ}
    {G : Set (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : ∀ A, NullMeasurableSet A (volume.restrict Ω) → Integrable (G A) (volume.restrict Ω))
    {η : ℝ → ℝ}
    (hη_lim : Tendsto (fun t : ℝ ↦ η t / t) (𝓝[>] 0) (𝓝 0))
    (hJ_bdd : ∃ L : ℝ, ∀ A, NullMeasurableSet A (volume.restrict Ω) → L ≤ J A)
    (hdiff : ∀ (A B : Set (EuclideanSpace ℝ (Fin d))),
      NullMeasurableSet A (volume.restrict Ω) → NullMeasurableSet B (volume.restrict Ω) →
      |J B - J A - ∫ x, (charFun B x - charFun A x) * G A x ∂(volume.restrict Ω)| ≤
        η ((volume.restrict Ω).real (B ∆ A)))
    {τ σ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1)
    {A₀ : Set (EuclideanSpace ℝ (Fin d))} (hA₀ : NullMeasurableSet A₀ (volume.restrict Ω)) :
    ∃ (A : ℕ → Set (EuclideanSpace ℝ (Fin d)))
      (hA : ∀ k, NullMeasurableSet (A k) (volume.restrict Ω))
      (jStep : ℕ → ℕ) (D : ℕ → Set (EuclideanSpace ℝ (Fin d))) (stop : Option ℕ),
      IsGeneralAlgTrace Ω J G τ σ A₀ A hA jStep D stop := by
  let μ_vol := volume.restrict Ω
  let _ : IsFiniteMeasure μ_vol := hΩ.isFiniteMeasure_restrict
  let _ : IsAtomless μ_vol := isAtomless_volume_restrict hΩ.nullMeasurable
  let ρ : Set (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun A x ↦ min (topSign A x * G A x) 0
  have hρ_int (A : Set (EuclideanSpace ℝ (Fin d))) (hA : NullMeasurableSet A μ_vol) :
      Integrable (ρ A) μ_vol := by
    have hsignG : Integrable (fun x ↦ topSign A x * G A x) μ_vol := by
      refine ((hG A hA).sub (((hG A hA).indicator₀ hA).const_mul 2)).congr
        (Eventually.of_forall fun x ↦ ?_)
      dsimp only [Pi.sub_apply]
      by_cases hxA : x ∈ A
      · rw [indicator_of_mem hxA, topSign_def, charFun_of_mem hxA]; ring
      · rw [indicator_of_notMem hxA, topSign_def, charFun_of_notMem hxA]; ring
    exact hsignG.inf (integrable_zero _ _ _)
  let SSet := {X : Set (EuclideanSpace ℝ (Fin d)) // NullMeasurableSet X μ_vol}
  have hpow_mem (j : ℕ) : τ ^ j ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨pow_pos hτ.1 j, pow_le_one₀ hτ.1.le hτ.2.le⟩
  let cand (X : SSet) (j : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
    maxDescentSet (hρ_int X.1 X.2) (hpow_mem j)
  have hcand_desc (X : SSet) (j : ℕ) :
      IsDescentDirection μ_vol (ρ X.1) (τ ^ j) (cand X j) :=
    maxDescentSet_isDescent (hρ_int X.1 X.2) (hpow_mem j)
  let armijoOk (A D : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
    J (A ∆ D) ≤ J A + σ * ∫ x, |charFun (A ∆ D) x - charFun A x| * ρ A x ∂μ_vol
  have hex_j (X : SSet) (hpos : 0 < ∫ x, |ρ X.1 x| ∂μ_vol) :
      ∃ j : ℕ, armijoOk X.1 (cand X j) := by
    obtain ⟨t₀, ht₀_pos, -, ht₀⟩ :=
      (rem_conv_assumptions hΩ hG hη_lim hJ_bdd hdiff).1 hσ X.2 hpos
    have hlim : Tendsto (fun j : ℕ ↦ τ ^ j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hτ.1.le hτ.2
    obtain ⟨j, hj⟩ := (hlim.eventually (Iio_mem_nhds ht₀_pos)).exists
    exact ⟨j, ht₀ ⟨pow_pos hτ.1 j, le_of_lt hj⟩ (hcand_desc X j)⟩
  let stepPair (X : SSet) : SSet × ℕ × Set (EuclideanSpace ℝ (Fin d)) :=
    if h : 0 < ∫ x, |ρ X.1 x| ∂μ_vol then
      let j := @Nat.find _ (fun _ ↦ Classical.propDecidable _) (hex_j X h)
      let D := cand X j
      (⟨X.1 ∆ D, X.2.symmDiff (isDescentDirection_iff.mp (hcand_desc X j)).2.1⟩, j, D)
    else (X, 0, ∅)
  let seq : ℕ → SSet := Nat.rec ⟨A₀, hA₀⟩ fun _ X ↦ (stepPair X).1
  let A : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦ (seq k).1
  have hA : ∀ k, NullMeasurableSet (A k) μ_vol := fun k ↦ (seq k).2
  let jStep : ℕ → ℕ := fun k ↦ (stepPair (seq k)).2.1
  let D : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦ (stepPair (seq k)).2.2
  let stop : Option ℕ :=
    @dite _ (∃ k, ∫ x, |ρ (A k) x| ∂μ_vol ≤ 0)
      (Classical.propDecidable _)
      (fun h ↦ some (@Nat.find _ (fun _ ↦ Classical.propDecidable _) h))
      (fun _ ↦ none)
  have hstep_pos : ∀ k, 0 < ∫ x, |ρ (A k) x| ∂μ_vol →
      IsDescentDirection μ_vol (ρ (A k)) (τ ^ jStep k) (D k) ∧
      armijoOk (A k) (D k) ∧
      (0 < jStep k → ∃ D', IsDescentDirection μ_vol (ρ (A k)) (τ ^ (jStep k - 1)) D' ∧
        J (A k) + σ * ∫ x, |charFun (A k ∆ D') x - charFun (A k) x| * ρ (A k) x ∂μ_vol <
          J (A k ∆ D')) ∧
      A (k + 1) = A k ∆ D k := fun k hk_pos ↦ by
    let j₀ := @Nat.find _ (fun _ ↦ Classical.propDecidable _) (hex_j (seq k) hk_pos)
    have hsp : stepPair (seq k) =
        (⟨(seq k).1 ∆ cand (seq k) j₀,
            (seq k).2.symmDiff (isDescentDirection_iff.mp (hcand_desc (seq k) j₀)).2.1⟩,
          j₀, cand (seq k) j₀) := by
      dsimp only [stepPair]
      exact dite_eq_left hk_pos
    have hj_eq : jStep k = j₀ := by dsimp only [jStep]; rw [hsp]
    have hD_eq : D k = cand (seq k) j₀ := by dsimp only [D]; rw [hsp]
    have hA_eq : A (k + 1) = A k ∆ D k := by
      change (stepPair (seq k)).1.1 = (seq k).1 ∆ (stepPair (seq k)).2.2
      rw [hsp]
    have hspec : armijoOk (seq k).1 (cand (seq k) j₀) :=
      @Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) (hex_j (seq k) hk_pos)
    refine ⟨?_, ?_, ?_, hA_eq⟩
    · rw [hj_eq, hD_eq]; exact hcand_desc (seq k) j₀
    · rw [hD_eq]; exact hspec
    · intro hj_pos
      rw [hj_eq] at hj_pos ⊢
      refine ⟨cand (seq k) (j₀ - 1), hcand_desc (seq k) _, ?_⟩
      exact lt_of_not_ge (@Nat.find_min _ (fun _ ↦ Classical.propDecidable _)
        (hex_j (seq k) hk_pos) (j₀ - 1) (Nat.sub_lt hj_pos Nat.one_pos))
  have hactive_pos : ∀ k, (∀ m, stop = some m → k < m) → 0 < ∫ x, |ρ (A k) x| ∂μ_vol := by
    intro k hk
    by_cases hex : ∃ n, ∫ x, |ρ (A n) x| ∂μ_vol ≤ 0
    · let m₀ := @Nat.find _ (fun _ ↦ Classical.propDecidable _) hex
      have hstop_eq : stop = some m₀ := by dsimp only [stop]; exact dite_eq_left hex
      have hlt : k < m₀ := hk m₀ hstop_eq
      exact lt_of_not_ge (@Nat.find_min _ (fun _ ↦ Classical.propDecidable _) hex k hlt)
    · push Not at hex
      exact hex k
  refine ⟨A, hA, jStep, D, stop, ⟨hτ, hσ, rfl, ?_, ?_, ?_, ?_, ?_⟩⟩
  · by_cases hex : ∃ n, ∫ x, |ρ (A n) x| ∂μ_vol ≤ 0
    · let m₀ := @Nat.find _ (fun _ ↦ Classical.propDecidable _) hex
      have hstop_eq : stop = some m₀ := by dsimp only [stop]; exact dite_eq_left hex
      rw [hstop_eq]
      exact ⟨fun k hk ↦ lt_of_not_ge (@Nat.find_min _ (fun _ ↦ Classical.propDecidable _) hex k hk),
        le_antisymm (@Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) hex)
          (integral_nonneg fun _ ↦ abs_nonneg _)⟩
    · have hstop_eq : stop = none := by dsimp only [stop]; exact dite_eq_right hex
      rw [hstop_eq]
      push Not at hex
      exact hex
  · intro k hk
    exact (hstep_pos k (hactive_pos k hk)).1
  · intro k hk
    exact (hstep_pos k (hactive_pos k hk)).2.1
  · intro k hk hj
    exact (hstep_pos k (hactive_pos k hk)).2.2.1 hj
  · intro k hk
    exact (hstep_pos k (hactive_pos k hk)).2.2.2

end WeakStarAndGeneralization

end Papers.arxiv_2211_12246

end
