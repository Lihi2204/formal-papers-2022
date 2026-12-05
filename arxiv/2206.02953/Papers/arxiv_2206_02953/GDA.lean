module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniket Das, Bernhard Schölkopf, Michael
   Muehlebach, "Sampling without Replacement Leads to Faster Rates in Finite-Sum Minimax
   Optimization", arXiv:2206.02953, https://arxiv.org/abs/2206.02953. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02953.Defs
public import Papers.arxiv_2206_02953.Algorithms
public import Papers.arxiv_2206_02953.UsefulLemmas
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Perm

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Convergence Analysis of Full-Batch and Without-Replacement GDA

Linearization-based convergence proofs for full-batch GDA (including the matching 2D quadratic
lower bound) and without-replacement GDA under Random Reshuffling (GDA-RR), Single Shuffling
(GDA-SO), Adversarial Shuffling (GDA-AS), and Incremental Gradient (GDA-IG) on finite-sum
strongly monotone operators in `arXiv:2206.02953`.

## Main declarations

- **Full-batch GDA and optimality lower bound**: `batchGda_step_linearization`,
  `batchGda_convergence`, `batchGda_convergence_succ`, `batchGdaLowerObj`, `batchGdaLowerGradX`,
  `batchGdaLowerGradY`, `batchGdaLowerObj_hasLipschitzGrad`, `batchGdaLowerObj_isSCSC`,
  `batchGda_lower_bound`.
- **Epoch linearization and contraction**: `gda_epoch_linearization`,
  `gda_epoch_contraction_and_residual`.
- **GDA-RR and GDA-SO**: `gda_rr_alpha_convergence`, `gda_so_alpha_convergence`,
  `gda_rr_convergence`, `gda_so_convergence`, `gda_rr_interpolation_convergence`,
  `gda_so_interpolation_convergence`.
- **GDA-AS and GDA-IG**: `gda_as_alpha_convergence`, `gda_as_alpha_sup_convergence`,
  `gda_as_convergence`, `gda_as_sup_convergence`, `gda_ig_convergence`.

## Source correspondence

From `arXiv:2206.02953` (`supplement.tex`, Section ; `neurips_2022.tex`,
Sections 3.2–3.3):

- : `batchGda_step_linearization`,
  `batchGda_convergence`, `batchGda_convergence_succ`, `batchGdaLowerObj`,
  `batchGdaLowerObj_hasLipschitzGrad`, `batchGdaLowerObj_isSCSC`, `batchGda_lower_bound`.
- , :
  `gda_epoch_linearization`, `gda_epoch_contraction_and_residual`, `gda_rr_alpha_convergence`,
  `gda_so_alpha_convergence`, `gda_rr_convergence`, `gda_so_convergence`,
  `gda_rr_interpolation_convergence`, `gda_so_interpolation_convergence`.
- , :
  `gda_as_alpha_convergence`, `gda_as_alpha_sup_convergence`, `gda_as_convergence`,
  `gda_as_sup_convergence`, `gda_ig_convergence`.

## Formalization Notes

- **Erratum 1 (missing log-positivity threshold in tuned GDA step sizes, `arXiv:2206.02953`)**:
  In `supplement.tex`, Theorem  (and `neurips_2022.tex`,
  Theorem ), the tuned step size
  `α = min (μ / (5 n l²)) (2 log (‖ν z₀‖ √n K / μ) / (μ n K))` requires
  `1 < ‖avgOperator ω z₀‖ * √n * K / μ` so that `α > 0`. Similarly, Theorem
   (and ) requires
  `1 < ‖avgOperator ω z₀‖ * K / μ` for GDA-AS and GDA-IG. Both thresholds are explicit in
  `gda_rr_convergence`, `gda_so_convergence`, `gda_as_convergence`, `gda_as_sup_convergence`, and
  `gda_ig_convergence`.
-/

@[expose] public section

open Finset Set
open scoped RealInnerProductSpace NNReal

namespace Papers.arxiv_2206_02953

/-! ### 1. Full-Batch GDA and 2D Quadratic Lower Bound -/

section BatchGda

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- One-step linearization of full-batch GDA: for an
`l`-Lipschitz, `μ`-strongly monotone operator `ν` with root `zStar` and `α ≥ 0`, there exists
`M : E →L[ℝ] E` with `‖M‖ ≤ l`, `⟪v, M v⟫ ≥ μ ‖v‖²`,
`batchGdaStep ν α z - zStar = (I - α M) (z - zStar)`, and
`‖I - α M‖ ≤ √(1 - 2 α μ + α² l²)`. -/
theorem batchGda_step_linearization {l : ℝ≥0} {μ α : ℝ} {ν : E → E} {zStar : E}
    (hν_lip : LipschitzWith l ν) (hν_mon : IsStronglyMonotone μ ν)
    (hroot : ν zStar = 0) (hα : 0 ≤ α) (z : E) :
    ∃ M : E →L[ℝ] E,
      ‖M‖ ≤ l ∧ (∀ v : E, μ * ‖v‖ ^ 2 ≤ ⟪v, M v⟫) ∧
      batchGdaStep ν α z - zStar = (ContinuousLinearMap.id ℝ E - α • M) (z - zStar) ∧
      ‖ContinuousLinearMap.id ℝ E - α • M‖ ≤
        Real.sqrt (1 - 2 * α * μ + α ^ 2 * (l : ℝ) ^ 2) := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · refine ⟨0, by simp, fun v ↦ by simp [Subsingleton.elim v 0], Subsingleton.elim _ _, ?_⟩
    rw [show ContinuousLinearMap.id ℝ E - α • (0 : E →L[ℝ] E) = 0 from
      ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _, norm_zero]
    exact Real.sqrt_nonneg _
  · have havg : avgOperator (fun _ : Fin 1 ↦ ν) = ν := funext fun _ ↦ by simp [avgOperator_apply]
    obtain ⟨Mfin, hM_norm, hM_eq, _, hM_mono⟩ := exists_simultaneous_linearization
      (n := 1) Nat.zero_lt_one (fun _ ↦ hν_lip) (by rwa [havg]) z zStar
    let M : E →L[ℝ] E := Mfin 0
    have hM_mono' : ∀ v : E, μ * ‖v‖ ^ 2 ≤ ⟪v, M v⟫ := by simpa [M] using hM_mono
    have hμl : μ ≤ (l : ℝ) := le_of_isStronglyMonotone_lipschitz hν_mon hν_lip
    have hdisc : 0 ≤ 1 - 2 * α * μ + α ^ 2 * (l : ℝ) ^ 2 := by nlinarith [sq_nonneg (1 - α * l)]
    refine ⟨M, hM_norm 0, hM_mono', ?_, opNorm_id_sub_smul_le (hM_norm 0) hM_mono' hα hdisc⟩
    have hνz : ν z = M (z - zStar) := by simpa [hroot, M] using hM_eq 0
    simp only [batchGdaStep_apply, sub_apply, ContinuousLinearMap.id_apply, smul_apply, hνz]; abel

/-- Last-iterate geometric convergence of full-batch GDA
with step size `α = μ / l²`: `‖z_K - z*‖² ≤ (1 - 1 / κ²) ^ K * ‖z₀ - z*‖²`, where `κ = l / μ`. -/
theorem batchGda_convergence {l : ℝ≥0} {μ : ℝ} {ν : E → E} {zStar : E}
    (hν_lip : LipschitzWith l ν) (hν_mon : IsStronglyMonotone μ ν)
    (hroot : ν zStar = 0) (z₀ : E) (K : ℕ) :
    ‖batchGdaIter ν (μ / (l : ℝ) ^ 2) z₀ K - zStar‖ ^ 2 ≤
      (1 - 1 / ((l : ℝ) / μ) ^ 2) ^ K * ‖z₀ - zStar‖ ^ 2 := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · rw [Subsingleton.elim (batchGdaIter ν (μ / (l : ℝ) ^ 2) z₀ K) zStar,
      Subsingleton.elim z₀ zStar]; simp
  · have hμl : μ ≤ (l : ℝ) := le_of_isStronglyMonotone_lipschitz hν_mon hν_lip
    have hμ_pos : 0 < μ := hν_mon.pos
    have hl_pos : (0 : ℝ) < l := hμ_pos.trans_le hμl
    set α : ℝ := μ / (l : ℝ) ^ 2
    set r : ℝ := 1 - 1 / ((l : ℝ) / μ) ^ 2
    have hr_eq : 1 - 2 * α * μ + α ^ 2 * (l : ℝ) ^ 2 = r := by
      simp only [α, r]; field_simp [hl_pos.ne', hμ_pos.ne']; ring
    have hr0 : 0 ≤ r := by
      rw [show r = 1 - 1 / ((l : ℝ) / μ) ^ 2 from rfl, sub_nonneg,
        div_le_one (sq_pos_of_pos (div_pos hl_pos hμ_pos))]
      nlinarith [(one_le_div hμ_pos).2 hμl]
    induction K with
    | zero => simp
    | succ k ih =>
      obtain ⟨M, _, _, hstep, hnorm⟩ := batchGda_step_linearization hν_lip hν_mon hroot
        (div_nonneg hμ_pos.le (sq_nonneg _)) (batchGdaIter ν α z₀ k)
      rw [hr_eq] at hnorm
      have hns : ‖batchGdaIter ν α z₀ (k + 1) - zStar‖ ≤
          Real.sqrt r * ‖batchGdaIter ν α z₀ k - zStar‖ := by
        rw [show batchGdaIter ν α z₀ (k + 1) - zStar =
            (ContinuousLinearMap.id ℝ E - α • M) (batchGdaIter ν α z₀ k - zStar) by
          simpa [batchGdaIter_succ] using hstep]
        exact ((ContinuousLinearMap.id ℝ E - α • M).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
      have hsq : ‖batchGdaIter ν α z₀ (k + 1) - zStar‖ ^ 2 ≤
          r * ‖batchGdaIter ν α z₀ k - zStar‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) hns 2).trans_eq (by rw [mul_pow, Real.sq_sqrt hr0])
      calc _ ≤ r * (r ^ k * ‖z₀ - zStar‖ ^ 2) := hsq.trans (mul_le_mul_of_nonneg_left ih hr0)
        _ = r ^ (k + 1) * ‖z₀ - zStar‖ ^ 2 := by ring

/-- `K + 1`-indexed corollary of `batchGda_convergence` matching the `z_{K+1}` indexing in
. -/
theorem batchGda_convergence_succ {l : ℝ≥0} {μ : ℝ} {ν : E → E} {zStar : E}
    (hν_lip : LipschitzWith l ν) (hν_mon : IsStronglyMonotone μ ν)
    (hroot : ν zStar = 0) (z₀ : E) (K : ℕ) :
    ‖batchGdaIter ν (μ / (l : ℝ) ^ 2) z₀ (K + 1) - zStar‖ ^ 2 ≤
      (1 - 1 / ((l : ℝ) / μ) ^ 2) ^ K * ‖z₀ - zStar‖ ^ 2 := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · rw [Subsingleton.elim (batchGdaIter ν (μ / (l : ℝ) ^ 2) z₀ (K + 1)) zStar,
      Subsingleton.elim z₀ zStar]; simp
  · have hμl : μ ≤ (l : ℝ) := le_of_isStronglyMonotone_lipschitz hν_mon hν_lip
    have hμ_pos : 0 < μ := hν_mon.pos
    have hl_pos : (0 : ℝ) < l := hμ_pos.trans_le hμl
    set r : ℝ := 1 - 1 / ((l : ℝ) / μ) ^ 2
    have hr0 : 0 ≤ r := by
      rw [show r = 1 - 1 / ((l : ℝ) / μ) ^ 2 from rfl, sub_nonneg,
        div_le_one (sq_pos_of_pos (div_pos hl_pos hμ_pos))]
      nlinarith [(one_le_div hμ_pos).2 hμl]
    have hr1 : r ≤ 1 := by
      dsimp [r]; linarith [show (0 : ℝ) ≤ 1 / ((l : ℝ) / μ) ^ 2 by positivity]
    calc _ ≤ r ^ (K + 1) * ‖z₀ - zStar‖ ^ 2 := batchGda_convergence hν_lip hν_mon hroot z₀ (K + 1)
      _ = r * (r ^ K * ‖z₀ - zStar‖ ^ 2) := by ring
      _ ≤ 1 * (r ^ K * ‖z₀ - zStar‖ ^ 2) := mul_le_mul_of_nonneg_right hr1 (by positivity)
      _ = r ^ K * ‖z₀ - zStar‖ ^ 2 := one_mul _

end BatchGda

section BatchGdaLowerBound

/-- Two-dimensional quadratic minimax objective from :
`f(x, y) = (μ / 2)(x² - y²) + (l - μ) x y`. -/
noncomputable def batchGdaLowerObj (l μ : ℝ) (z : WithLp 2 (ℝ × ℝ)) : ℝ :=
  (μ / 2) * ((WithLp.ofLp z).1 ^ 2 - (WithLp.ofLp z).2 ^ 2) +
    (l - μ) * (WithLp.ofLp z).1 * (WithLp.ofLp z).2

/-- Partial `x`-derivative of `batchGdaLowerObj`: `∂_x f(x, y) = μ x + (l - μ) y`. -/
noncomputable def batchGdaLowerGradX (l μ : ℝ) (z : WithLp 2 (ℝ × ℝ)) : ℝ :=
  μ * (WithLp.ofLp z).1 + (l - μ) * (WithLp.ofLp z).2

/-- Partial `y`-derivative of `batchGdaLowerObj`: `∂_y f(x, y) = (l - μ) x - μ y`. -/
noncomputable def batchGdaLowerGradY (l μ : ℝ) (z : WithLp 2 (ℝ × ℝ)) : ℝ :=
  (l - μ) * (WithLp.ofLp z).1 - μ * (WithLp.ofLp z).2

/-- Evaluation of `batchGdaLowerObj`. -/
@[simp] theorem batchGdaLowerObj_apply (l μ : ℝ) (z : WithLp 2 (ℝ × ℝ)) :
    batchGdaLowerObj l μ z = (μ / 2) * ((WithLp.ofLp z).1 ^ 2 - (WithLp.ofLp z).2 ^ 2) +
      (l - μ) * (WithLp.ofLp z).1 * (WithLp.ofLp z).2 := rfl

/-- Evaluation of `batchGdaLowerGradX`. -/
@[simp] theorem batchGdaLowerGradX_apply (l μ : ℝ) (z : WithLp 2 (ℝ × ℝ)) :
    batchGdaLowerGradX l μ z = μ * (WithLp.ofLp z).1 + (l - μ) * (WithLp.ofLp z).2 := rfl

/-- Evaluation of `batchGdaLowerGradY`. -/
@[simp] theorem batchGdaLowerGradY_apply (l μ : ℝ) (z : WithLp 2 (ℝ × ℝ)) :
    batchGdaLowerGradY l μ z = (l - μ) * (WithLp.ofLp z).1 - μ * (WithLp.ofLp z).2 := rfl

/-- For `0 < μ < l`, `batchGdaLowerObj l μ` is `l`-smooth with partial gradients
`(batchGdaLowerGradX l μ, batchGdaLowerGradY l μ)`. -/
theorem batchGdaLowerObj_hasLipschitzGrad {l μ : ℝ} (hμ : 0 < μ) (hμl : μ < l) :
    TauCeti.HasLipschitzGrad l (batchGdaLowerObj l μ)
      (fun z ↦ WithLp.toLp 2 (batchGdaLowerGradX l μ z, batchGdaLowerGradY l μ z)) := by
  have hl_pos : 0 < l := hμ.trans hμl
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨hl_pos.le, fun z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc; rw [Metric.eventually_nhds_iff]
    refine ⟨c / l, div_pos hc hl_pos, fun h hh ↦ ?_⟩
    rw [dist_zero_right] at hh
    set u := (WithLp.ofLp h).1; set v := (WithLp.ofLp h).2
    have hrem : batchGdaLowerObj l μ (z + h) - batchGdaLowerObj l μ z -
        innerSL ℝ (WithLp.toLp 2 (batchGdaLowerGradX l μ z, batchGdaLowerGradY l μ z)) h =
        (μ / 2) * (u ^ 2 - v ^ 2) + (l - μ) * u * v := by
      simp only [batchGdaLowerObj_apply, batchGdaLowerGradX_apply, batchGdaLowerGradY_apply,
        innerSL_apply_apply, WithLp.prod_inner_apply, WithLp.ofLp_add, Prod.fst_add, Prod.snd_add,
        RCLike.inner_apply, conj_trivial]; ring
    have hnsq : ‖h‖ ^ 2 = u ^ 2 + v ^ 2 := by
      simp only [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]; rfl
    have habs : ‖batchGdaLowerObj l μ (z + h) - batchGdaLowerObj l μ z -
        innerSL ℝ (WithLp.toLp 2 (batchGdaLowerGradX l μ z, batchGdaLowerGradY l μ z)) h‖ ≤
        l * ‖h‖ ^ 2 := by
      rw [hrem, Real.norm_eq_abs, abs_le, hnsq]
      constructor <;> nlinarith [sq_nonneg (u - v), sq_nonneg (u + v)]
    have hlh : l * ‖h‖ ≤ c := by nlinarith [(lt_div_iff₀ hl_pos).1 hh]
    nlinarith [norm_nonneg h]
  · set x₁ := (WithLp.ofLp z₁).1; set y₁ := (WithLp.ofLp z₁).2
    set x₂ := (WithLp.ofLp z₂).1; set y₂ := (WithLp.ofLp z₂).2
    have hsq : ‖WithLp.toLp 2 (batchGdaLowerGradX l μ z₁, batchGdaLowerGradY l μ z₁) -
        WithLp.toLp 2 (batchGdaLowerGradX l μ z₂, batchGdaLowerGradY l μ z₂)‖ ^ 2 ≤
        (l * ‖z₁ - z₂‖) ^ 2 := by
      simp only [WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst,
        WithLp.toLp_snd, batchGdaLowerGradX_apply, batchGdaLowerGradY_apply, Real.norm_eq_abs,
        sq_abs, mul_pow]
      change (μ * x₁ + (l - μ) * y₁ - (μ * x₂ + (l - μ) * y₂)) ^ 2 +
          ((l - μ) * x₁ - μ * y₁ - ((l - μ) * x₂ - μ * y₂)) ^ 2 ≤
        l ^ 2 * ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2)
      rw [show (μ * x₁ + (l - μ) * y₁ - (μ * x₂ + (l - μ) * y₂)) ^ 2 +
          ((l - μ) * x₁ - μ * y₁ - ((l - μ) * x₂ - μ * y₂)) ^ 2 =
          (μ ^ 2 + (l - μ) ^ 2) * ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) by ring]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hl_pos.le (norm_nonneg _))).1 hsq

/-- For `0 < μ`, `batchGdaLowerObj l μ` is `μ`-strongly convex–strongly concave. -/
theorem batchGdaLowerObj_isSCSC {l μ : ℝ} (hμ : 0 < μ) :
    IsSCSC μ (batchGdaLowerObj l μ) := by
  rw [isSCSC_iff]
  refine ⟨hμ, fun y ↦ ⟨convex_univ, fun x₁ _ x₂ _ a b _ _ hab ↦ ?_⟩,
    fun x ↦ ⟨convex_univ, fun y₁ _ y₂ _ a b _ _ hab ↦ ?_⟩⟩ <;>
  · simp only [smul_eq_mul, batchGdaLowerObj_apply, Real.norm_eq_abs, sq_abs]
    have hb : b = 1 - a := by linarith
    subst hb; exact le_of_eq (by ring)

/-- Matching per-step lower bound for full-batch GDA on the 2D quadratic saddle objective: for
any `0 < μ < l`, `α : ℝ`, `z₀`, and `k : ℕ`,
`(1 - 2 / (l / μ)²) * ‖z_k - 0‖² ≤ ‖z_{k+1} - 0‖²`. -/
theorem batchGda_lower_bound {l μ : ℝ} (hμ : 0 < μ) (hμl : μ < l) (α : ℝ)
    (z₀ : WithLp 2 (ℝ × ℝ)) (k : ℕ) :
    let ν := gradOperator (batchGdaLowerGradX l μ) (batchGdaLowerGradY l μ)
    ν 0 = 0 ∧ IsStronglyMonotone μ ν ∧ LipschitzWith ⟨l, (hμ.trans hμl).le⟩ ν ∧
      (1 - 2 / (l / μ) ^ 2) * ‖batchGdaIter ν α z₀ k - 0‖ ^ 2 ≤
        ‖batchGdaIter ν α z₀ (k + 1) - 0‖ ^ 2 := by
  intro ν
  have hl_pos : 0 < l := hμ.trans hμl
  have hsmooth := batchGdaLowerObj_hasLipschitzGrad hμ hμl
  refine ⟨?_, isStronglyMonotone_gradOperator_of_isSCSC hsmooth (batchGdaLowerObj_isSCSC hμ),
    lipschitzWith_iff_norm_sub_le.2 fun z₁ z₂ ↦ by
      rw [norm_gradOperator_sub_eq]; exact hsmooth.lipschitz z₁ z₂, ?_⟩
  · apply (WithLp.equiv 2 (ℝ × ℝ)).injective; ext <;> simp [ν]
  · set z := batchGdaIter ν α z₀ k
    set c : ℝ := μ ^ 2 + (l - μ) ^ 2
    have hc_pos : 0 < c := by positivity
    have hstep_sq : ‖batchGdaStep ν α z‖ ^ 2 = (1 - 2 * α * μ + α ^ 2 * c) * ‖z‖ ^ 2 := by
      simp only [batchGdaStep_apply, gradOperator_apply, ν, c, WithLp.prod_norm_sq_eq_of_L2,
        WithLp.sub_fst, WithLp.sub_snd, WithLp.smul_fst, WithLp.smul_snd, WithLp.toLp_fst,
        WithLp.toLp_snd, smul_eq_mul, batchGdaLowerGradX_apply, batchGdaLowerGradY_apply,
        Real.norm_eq_abs, sq_abs]
      change ((WithLp.ofLp z).1 - α * (μ * (WithLp.ofLp z).1 + (l - μ) * (WithLp.ofLp z).2)) ^ 2 +
          ((WithLp.ofLp z).2 - α * -((l - μ) * (WithLp.ofLp z).1 - μ * (WithLp.ofLp z).2)) ^ 2 =
        (1 - 2 * α * μ + α ^ 2 * (μ ^ 2 + (l - μ) ^ 2)) *
          ((WithLp.ofLp z).1 ^ 2 + (WithLp.ofLp z).2 ^ 2)
      ring
    have hquad : 1 - μ ^ 2 / c ≤ 1 - 2 * α * μ + α ^ 2 * c := by
      have : (1 - 2 * α * μ + α ^ 2 * c) - (1 - μ ^ 2 / c) = (α * c - μ) ^ 2 / c := by
        field_simp [hc_pos.ne']; ring
      linarith [show 0 ≤ (α * c - μ) ^ 2 / c by positivity]
    have hyoung : 1 - 2 / (l / μ) ^ 2 ≤ 1 - μ ^ 2 / c := by
      have : (1 - μ ^ 2 / c) - (1 - 2 / (l / μ) ^ 2) = μ ^ 2 * (l - 2 * μ) ^ 2 / (l ^ 2 * c) := by
        simp only [c]; field_simp [hc_pos.ne', hl_pos.ne', hμ.ne']; ring
      linarith [show 0 ≤ μ ^ 2 * (l - 2 * μ) ^ 2 / (l ^ 2 * c) by positivity]
    rw [sub_zero, sub_zero, show batchGdaIter ν α z₀ (k + 1) = batchGdaStep ν α z from rfl,
      hstep_sq]
    exact mul_le_mul_of_nonneg_right (hyoung.trans hquad) (sq_nonneg _)

end BatchGdaLowerBound

/-! ### 2. Epoch Linearization and Contraction -/

section GdaEpoch

/-- Step-size inequalities implied by `0 < α ≤ μ / (5 n l²)` when `0 < μ ≤ l` and `0 < n`. -/
private theorem gda_small_step_bounds {n : ℕ} (hn : 0 < n) {l : ℝ≥0} {μ α : ℝ}
    (hμ_pos : 0 < μ) (hμl : μ ≤ (l : ℝ)) (hα : 0 < α)
    (hα_le : α ≤ μ / (5 * (n : ℝ) * (l : ℝ) ^ 2)) :
    (n : ℝ) * (α * (l : ℝ)) ≤ 1 / 5 ∧ (n : ℝ) * α * μ ≤ 1 / 5 ∧
      ((n : ℝ) * (α * (l : ℝ))) ^ 2 ≤ (n : ℝ) * α * μ / 5 := by
  have hl_pos : (0 : ℝ) < l := hμ_pos.trans_le hμl
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h5 : 5 * (n : ℝ) * α * (l : ℝ) ^ 2 ≤ μ := by
    linarith [(le_div_iff₀ (show 0 < 5 * (n : ℝ) * (l : ℝ) ^ 2 by positivity)).1 hα_le]
  have hnαl : (n : ℝ) * (α * (l : ℝ)) ≤ 1 / 5 := by
    linarith [le_of_mul_le_mul_right (show 5 * (n : ℝ) * α * (l : ℝ) * (l : ℝ) ≤ 1 * (l : ℝ) by
      linarith) hl_pos]
  exact ⟨hnαl, by linarith [mul_le_mul_of_nonneg_left hμl (show 0 ≤ (n : ℝ) * α by positivity)],
    by nlinarith [mul_le_mul_of_nonneg_left h5 (show 0 ≤ (n : ℝ) * α by positivity)]⟩

/-- Telescoping identity `∑ j < n, x * ((1 + x) ^ (n - 1 - j) - 1) = (1 + x) ^ n - 1 - n * x`. -/
private theorem sum_range_mul_pow_sub_one (x : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, x * ((1 + x) ^ (n - 1 - j) - 1) = (1 + x) ^ n - 1 - (n : ℝ) * x := by
  have h1 : ∑ j ∈ Finset.range n, x * ((1 + x) ^ (n - 1 - j) - 1) =
      (∑ j ∈ Finset.range n, x * (1 + x) ^ (n - 1 - j)) - ∑ _j ∈ Finset.range n, x := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h3 : ∑ j ∈ Finset.range n, x * (1 + x) ^ j = (1 + x) ^ n - 1 := by
    have htel := Finset.sum_range_sub (fun j ↦ (1 + x) ^ j) n
    rw [pow_zero] at htel; rw [← htel]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_succ']; ring
  rw [h1, Finset.sum_range_reflect (fun j ↦ x * (1 + x) ^ j) n, h3, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Exact epoch linearization for without-replacement GDA along an arbitrary permutation `τ`
(Step 1 of  and ). -/
theorem gda_epoch_linearization {n : ℕ} (hn : 0 < n) {l : ℝ≥0} {μ α : ℝ}
    {ω : Fin n → E → E} {zStar : E}
    (hω : ∀ i, LipschitzWith l (ω i)) (hμ : IsStronglyMonotone μ (avgOperator ω))
    (hroot : avgOperator ω zStar = 0) (τ : Equiv.Perm (Fin n)) (z₀ : E) :
    ∃ (M : Fin n → E →L[ℝ] E) (J : ℕ → E →L[ℝ] E),
      (∀ i, ‖M i‖ ≤ l) ∧ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, M i‖ ≤ l ∧
      (∀ v : E, μ * ‖v‖ ^ 2 ≤ ⟪v, ((n : ℝ)⁻¹ • ∑ i : Fin n, M i) v⟫) ∧
      (∀ i, ‖J i‖ ≤ l) ∧
      gdaEpoch ω α τ z₀ - zStar =
        (ContinuousLinearMap.id ℝ E - α • ∑ j ∈ Finset.range n,
            (revProd (fun t ↦ ContinuousLinearMap.id ℝ E + (-α) • J t) (j + 1) n).comp
              (if h : j < n then M (τ ⟨j, h⟩) else 0)) (z₀ - zStar) +
        α ^ 2 • ∑ i ∈ Finset.range (n - 1),
          revProd (fun t ↦ ContinuousLinearMap.id ℝ E + (-α) • J t) (i + 2) n
            (J (i + 1)
              (∑ j ∈ Finset.range (i + 1), if h : j < n then ω (τ ⟨j, h⟩) zStar else 0)) := by
  obtain ⟨M, hM_norm, hM_eq, hM_avg_norm, hM_avg_mono⟩ :=
    exists_simultaneous_linearization hn hω hμ z₀ zStar
  have hexJ : ∀ i : ℕ, ∃ L : E →L[ℝ] E, ‖L‖ ≤ l ∧
      ∀ hi : i < n, ω (τ ⟨i, hi⟩) (gdaInnerIter ω α τ z₀ i) - ω (τ ⟨i, hi⟩) z₀ =
        L (gdaInnerIter ω α τ z₀ i - z₀) := fun i ↦ by
    by_cases hi : i < n
    · obtain ⟨L, hLn, hLeq⟩ :=
        exists_linearization_of_lipschitz (hω (τ ⟨i, hi⟩)) (gdaInnerIter ω α τ z₀ i) z₀
      exact ⟨L, hLn, fun _ ↦ hLeq⟩
    · exact ⟨0, by simp, fun h ↦ absurd h hi⟩
  choose J hJ_norm hJ_eq using hexJ
  let A : ℕ → E →L[ℝ] E := fun t ↦ ContinuousLinearMap.id ℝ E + (-α) • J t
  let M' : ℕ → E →L[ℝ] E := fun j ↦ if h : j < n then M (τ ⟨j, h⟩) else 0
  let b : ℕ → E := fun j ↦ if h : j < n then ω (τ ⟨j, h⟩) zStar else 0
  let Hk : ℕ → E →L[ℝ] E := fun k ↦
    ContinuousLinearMap.id ℝ E - α • ∑ j ∈ Finset.range k, (revProd A (j + 1) k).comp (M' j)
  have hind : ∀ i : ℕ, i ≤ n → gdaInnerIter ω α τ z₀ i - zStar =
      Hk i (z₀ - zStar) - α • ∑ j ∈ Finset.range i, revProd A (j + 1) i (b j) := by
    intro i; induction i with
    | zero => intro _; simp [Hk]
    | succ i ih =>
      intro hi_le
      have hi : i < n := Nat.lt_of_succ_le hi_le
      set zi := gdaInnerIter ω α τ z₀ i
      have hgrad : ω (τ ⟨i, hi⟩) zi = b i + M' i (z₀ - zStar) + J i (zi - z₀) := by
        have h1 : ω (τ ⟨i, hi⟩) z₀ - ω (τ ⟨i, hi⟩) zStar = M' i (z₀ - zStar) := by
          simpa [M', hi] using hM_eq (τ ⟨i, hi⟩)
        rw [show b i = ω (τ ⟨i, hi⟩) zStar by simp [b, hi], ← h1, ← hJ_eq i hi]; abel
      have hstep : gdaInnerIter ω α τ z₀ (i + 1) - zStar =
          A i (zi - zStar) - α • (M' i - J i) (z₀ - zStar) - α • b i := by
        rw [gdaInnerIter_succ_of_lt ω α τ z₀ hi]
        change (zi - α • ω (τ ⟨i, hi⟩) zi) - zStar = _
        rw [hgrad, show zi - z₀ = (zi - zStar) - (z₀ - zStar) by abel, (J i).map_sub]
        simp only [A, add_apply, ContinuousLinearMap.id_apply, smul_apply, sub_apply]; module
      have hcomp_sum : A i (Hk i (z₀ - zStar)) - α • (M' i - J i) (z₀ - zStar) =
          Hk (i + 1) (z₀ - zStar) := by
        simp only [Hk]
        rw [Finset.sum_range_succ, revProd_self, ContinuousLinearMap.id_comp,
          show ∑ j ∈ Finset.range i, (revProd A (j + 1) (i + 1)).comp (M' j) =
              ∑ j ∈ Finset.range i, ((A i).comp (revProd A (j + 1) i)).comp (M' j) from
            Finset.sum_congr rfl fun j hj ↦ by
              rw [revProd_succ_right A (by have := Finset.mem_range.1 hj; omega)]]
        simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply, sum_apply,
          ContinuousLinearMap.comp_apply, map_sub, map_smul, map_sum, A, add_apply]; module
      have hnoise_sum : A i (∑ j ∈ Finset.range i, revProd A (j + 1) i (b j)) + b i =
          ∑ j ∈ Finset.range (i + 1), revProd A (j + 1) (i + 1) (b j) := by
        rw [Finset.sum_range_succ, revProd_self, ContinuousLinearMap.id_apply, map_sum]
        congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [revProd_succ_right A (by have := Finset.mem_range.1 hj; omega),
          ContinuousLinearMap.comp_apply]
      rw [hstep, ih hi.le, map_sub, map_smul]
      calc _ = (A i (Hk i (z₀ - zStar)) - α • (M' i - J i) (z₀ - zStar)) -
            α • (A i (∑ j ∈ Finset.range i, revProd A (j + 1) i (b j)) + b i) := by module
        _ = _ := by rw [hcomp_sum, hnoise_sum]
  have hepoch := hind n le_rfl
  rw [← gdaEpoch_def] at hepoch
  have hb_sum : ∑ j ∈ Finset.range n, b j = 0 := by
    rw [← Fin.sum_univ_eq_sum_range b,
      show (∑ j : Fin n, b j.1) = ∑ j : Fin n, ω (τ j) zStar from
        Finset.sum_congr rfl fun j _ ↦ by simp [b, j.2],
      sum_perm_eq_nsmul_avgOperator hn ω τ zStar, hroot, smul_zero]
  have hsbp := sum_revProd_add_smul_eq J b (-α) n
  rw [hb_sum, zero_add] at hsbp
  refine ⟨M, J, hM_norm, hM_avg_norm, hM_avg_mono, hJ_norm, ?_⟩
  rw [hepoch, hsbp, sub_eq_add_neg, ← neg_smul, smul_smul, show -α * -α = α ^ 2 by ring]

/-- Epoch contraction and residual norm bound for without-replacement GDA along any permutation `τ`
(Steps 1–2 and initial Step 3 of  and
). -/
theorem gda_epoch_contraction_and_residual {n : ℕ} (hn : 0 < n) {l : ℝ≥0} {μ α : ℝ}
    {ω : Fin n → E → E} {zStar : E}
    (hω : ∀ i, LipschitzWith l (ω i)) (hμ : IsStronglyMonotone μ (avgOperator ω))
    (hroot : avgOperator ω zStar = 0) (hμl : μ ≤ (l : ℝ))
    (hα : 0 < α) (hα_le : α ≤ μ / (5 * (n : ℝ) * (l : ℝ) ^ 2))
    (τ : Equiv.Perm (Fin n)) (z₀ : E) :
    ∃ (H : E →L[ℝ] E) (r : E),
      gdaEpoch ω α τ z₀ - zStar = H (z₀ - zStar) + α ^ 2 • r ∧
      ‖H‖ ≤ 1 - (n : ℝ) * α * μ / 2 ∧
      ‖r‖ ≤ (l : ℝ) * Real.exp (1 / 5) * ∑ i ∈ Finset.range (n - 1),
        ‖∑ j ∈ Finset.range (i + 1), if h : j < n then ω (τ ⟨j, h⟩) zStar else 0‖ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨hnαl, hnαμ, hsq_le⟩ := gda_small_step_bounds hn hμ.pos hμl hα hα_le
  obtain ⟨M, J, hM_norm, hM_avg_norm, hM_avg_mono, hJ_norm, hepoch⟩ :=
    gda_epoch_linearization hn hω hμ hroot (α := α) τ z₀
  let A : ℕ → E →L[ℝ] E := fun t ↦ ContinuousLinearMap.id ℝ E + (-α) • J t
  let M' : ℕ → E →L[ℝ] E := fun j ↦ if h : j < n then M (τ ⟨j, h⟩) else 0
  let b : ℕ → E := fun j ↦ if h : j < n then ω (τ ⟨j, h⟩) zStar else 0
  let S : ℕ → E := fun i ↦ ∑ j ∈ Finset.range (i + 1), b j
  let H : E →L[ℝ] E := ContinuousLinearMap.id ℝ E -
    α • ∑ j ∈ Finset.range n, (revProd A (j + 1) n).comp (M' j)
  let r : E := ∑ i ∈ Finset.range (n - 1), revProd A (i + 2) n (J (i + 1) (S i))
  refine ⟨H, r, hepoch, ?_, ?_⟩
  · let Mavg : E →L[ℝ] E := (n : ℝ)⁻¹ • ∑ i : Fin n, M i
    let H₀ : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - ((n : ℝ) * α) • Mavg
    have hM'_sum : ∑ j ∈ Finset.range n, M' j = (n : ℝ) • Mavg := by
      rw [← Fin.sum_univ_eq_sum_range M',
        show ∑ j : Fin n, M' j.1 = ∑ j : Fin n, M (τ j) from
          Finset.sum_congr rfl fun j _ ↦ by simp [M', j.2],
        Equiv.sum_comp τ M]
      simp [Mavg, smul_smul, mul_inv_cancel₀ hn_pos.ne']
    have hH_decomp : H - H₀ = (-α) • ∑ j ∈ Finset.range n,
        ((revProd A (j + 1) n - ContinuousLinearMap.id ℝ E).comp (M' j)) := by
      rw [show H₀ = ContinuousLinearMap.id ℝ E - α • ∑ j ∈ Finset.range n, M' j by
        rw [hM'_sum, smul_smul, mul_comm α (n : ℝ)]]
      simp only [H]
      rw [show (ContinuousLinearMap.id ℝ E -
            α • ∑ j ∈ Finset.range n, (revProd A (j + 1) n).comp (M' j)) -
          (ContinuousLinearMap.id ℝ E - α • ∑ j ∈ Finset.range n, M' j) =
          (-α) • (∑ j ∈ Finset.range n, (revProd A (j + 1) n).comp (M' j) -
            ∑ j ∈ Finset.range n, M' j) by module, ← Finset.sum_sub_distrib]
      congr 1
    have hH₀_norm : ‖H₀‖ ≤ 1 - 9 * (n : ℝ) * α * μ / 10 := by
      have hdisc : 0 ≤ 1 - 2 * ((n : ℝ) * α) * μ + ((n : ℝ) * α) ^ 2 * (l : ℝ) ^ 2 := by
        nlinarith [sq_nonneg ((n : ℝ) * α * (l : ℝ))]
      have h2 : 1 - 2 * ((n : ℝ) * α) * μ + ((n : ℝ) * α) ^ 2 * (l : ℝ) ^ 2 ≤
          (1 - 9 * (n : ℝ) * α * μ / 10) ^ 2 := by
        rw [show ((n : ℝ) * α) ^ 2 * (l : ℝ) ^ 2 = ((n : ℝ) * (α * (l : ℝ))) ^ 2 by ring]
        nlinarith [sq_nonneg ((n : ℝ) * α * μ)]
      exact (opNorm_id_sub_smul_le hM_avg_norm hM_avg_mono (by positivity) hdisc).trans <|
        (Real.sqrt_le_sqrt h2).trans <| by rw [Real.sqrt_sq (by linarith)]
    have hdiff_norm : ‖H - H₀‖ ≤ (n : ℝ) * α * μ / 4 := by
      rw [hH_decomp, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hα]
      have hsum_le : ‖∑ j ∈ Finset.range n,
          ((revProd A (j + 1) n - ContinuousLinearMap.id ℝ E).comp (M' j))‖ ≤
          ∑ j ∈ Finset.range n, ((1 + α * (l : ℝ)) ^ (n - 1 - j) - 1) * (l : ℝ) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
        have hj_lt : j < n := Finset.mem_range.1 hj
        have hpert := revProd_add_smul_sub_id_norm_le (c := -α) (A := J) l.coe_nonneg
          (a := j + 1) (b := n) (fun t _ _ ↦ hJ_norm t)
        rw [abs_neg, abs_of_pos hα, show n - (j + 1) = n - 1 - j by omega] at hpert
        have hM'j : ‖M' j‖ ≤ l := by simpa [M', hj_lt] using hM_norm (τ ⟨j, hj_lt⟩)
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hpert hM'j
          (norm_nonneg _) (sub_nonneg.2 (one_le_pow₀ (by nlinarith [hα, l.coe_nonneg]))))
      calc _ ≤ α * ∑ j ∈ Finset.range n, ((1 + α * (l : ℝ)) ^ (n - 1 - j) - 1) * (l : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_le hα.le
        _ = ∑ j ∈ Finset.range n, (α * (l : ℝ)) * ((1 + α * (l : ℝ)) ^ (n - 1 - j) - 1) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (1 + α * (l : ℝ)) ^ n - 1 - (n : ℝ) * (α * (l : ℝ)) :=
            sum_range_mul_pow_sub_one (α * (l : ℝ)) n
        _ ≤ (5 / 4 : ℝ) * ((n : ℝ) * (α * (l : ℝ))) ^ 2 :=
            pow_one_add_sub_one_sub_mul_le (by positivity) hnαl
        _ ≤ (n : ℝ) * α * μ / 4 := by linarith
    linarith [show ‖H‖ ≤ ‖H₀‖ + ‖H - H₀‖ by simpa using norm_add_le H₀ (H - H₀),
      mul_nonneg (mul_nonneg hn_pos.le hα.le) hμ.pos.le]
  · have hA_norm : ∀ t : ℕ, ‖A t‖ ≤ 1 + α * (l : ℝ) := fun t ↦ (norm_add_le _ _).trans <| by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hα]
      exact add_le_add ContinuousLinearMap.norm_id_le
        (mul_le_mul_of_nonneg_left (hJ_norm t) hα.le)
    have h1 : 1 + α * (l : ℝ) ≤ Real.exp (α * (l : ℝ)) := by
      linarith [Real.add_one_le_exp (α * (l : ℝ))]
    have hpow_exp : (1 + α * (l : ℝ)) ^ n ≤ Real.exp (1 / 5) :=
      (pow_le_pow_left₀ (by positivity) h1 n).trans
        (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 hnαl)
    calc ‖r‖ ≤ ∑ i ∈ Finset.range (n - 1), ‖revProd A (i + 2) n (J (i + 1) (S i))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range (n - 1), (l : ℝ) * Real.exp (1 / 5) * ‖S i‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hrev : ‖revProd A (i + 2) n‖ ≤ Real.exp (1 / 5) :=
            (revProd_norm_le_pow fun t _ _ ↦ hA_norm t).trans <|
              (pow_le_pow_right₀ (by nlinarith [hα, l.coe_nonneg]) (Nat.sub_le n (i + 2))).trans
                hpow_exp
          calc _ ≤ ‖revProd A (i + 2) n‖ * (‖J (i + 1)‖ * ‖S i‖) :=
                ((revProd A (i + 2) n).le_opNorm _).trans
                  (mul_le_mul_of_nonneg_left ((J (i + 1)).le_opNorm _) (norm_nonneg _))
            _ ≤ Real.exp (1 / 5) * ((l : ℝ) * ‖S i‖) := by gcongr; exact hJ_norm (i + 1)
            _ = _ := by ring
      _ = _ := by rw [Finset.mul_sum]

end GdaEpoch

/-! ### 3. Shared Unrolling, Residual, and Step-Size Tuning Helpers -/

section SharedNormed

/-- Numerical bound `exp (2 / 5) ≤ 3 / 2`. -/
private theorem exp_two_fifths_le_three_halves : Real.exp (2 / 5 : ℝ) ≤ 3 / 2 := by
  have h := Real.exp_bound (x := (2 / 5 : ℝ)) (n := 3) (by norm_num) (by omega)
  rw [abs_le] at h
  have hsum : ∑ m ∈ Finset.range 3, (2 / 5 : ℝ) ^ m / (m.factorial : ℝ) = 37 / 25 := by
    simp [Finset.sum_range_succ]; norm_num
  have hrem : |(2 / 5 : ℝ)| ^ 3 * ((3 : ℕ).succ / ((3 : ℕ).factorial * (3 : ℕ))) = 16 / 1125 := by
    norm_num [Nat.factorial]
  rw [hsum, hrem] at h; linarith [h.2]

/-- Geometric series bound for `(1 - n α μ / 2) ^ (2 (K - 1 - k))` under `n α μ ≤ 1 / 5`. -/
private theorem gda_geom_sum_le {n K : ℕ} (hn : 0 < n) {μ α : ℝ}
    (hμ_pos : 0 < μ) (hα : 0 < α) (hnαμ : (n : ℝ) * α * μ ≤ 1 / 5) :
    ∑ k : Fin K, (1 - (n : ℝ) * α * μ / 2) ^ (2 * (K - 1 - k.1)) ≤ 2 / ((n : ℝ) * α * μ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hx_pos : 0 < (n : ℝ) * α * μ := by positivity
  let ρ : ℝ := 1 - (n : ℝ) * α * μ / 2
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have hq1 : ρ ^ 2 < 1 := by nlinarith
  have h1q : 0 < 1 - ρ ^ 2 := sub_pos.2 hq1
  have hgeom : ∀ m : ℕ, ∑ k : Fin m, (ρ ^ 2) ^ (m - 1 - k.1) ≤ 1 / (1 - ρ ^ 2) := fun m ↦ by
    induction m with
    | zero => simp [hq1.le]
    | succ m ih =>
      rw [Fin.sum_univ_castSucc, show ∑ k : Fin m, (ρ ^ 2) ^ (m + 1 - 1 - k.castSucc.1) =
          ρ ^ 2 * ∑ k : Fin m, (ρ ^ 2) ^ (m - 1 - k.1) by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Fin.val_castSucc, show m + 1 - 1 - k.1 = (m - 1 - k.1) + 1 by omega, pow_succ']]
      simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero]
      have hid : ρ ^ 2 * (1 / (1 - ρ ^ 2)) + 1 = 1 / (1 - ρ ^ 2) := by field_simp [h1q.ne']; ring
      linarith [mul_le_mul_of_nonneg_left ih (sq_nonneg ρ)]
  rw [show ∑ k : Fin K, ρ ^ (2 * (K - 1 - k.1)) = ∑ k : Fin K, (ρ ^ 2) ^ (K - 1 - k.1) from
    Finset.sum_congr rfl fun _ _ ↦ by rw [pow_mul]]
  have hden : (n : ℝ) * α * μ / 2 ≤ 1 - ρ ^ 2 := by
    have : 1 - ρ ^ 2 = ((n : ℝ) * α * μ / 2) * (2 - (n : ℝ) * α * μ / 2) := by dsimp [ρ]; ring
    nlinarith
  calc _ ≤ 1 / (1 - ρ ^ 2) := hgeom K
    _ ≤ 1 / ((n : ℝ) * α * μ / 2) := one_div_le_one_div_of_le (by positivity) hden
    _ = 2 / ((n : ℝ) * α * μ) := by field_simp [hx_pos.ne']

variable {E : Type*} [NormedAddCommGroup E]

/-- Permutation-only upper bound on the epoch residual norm `‖r‖`. -/
private noncomputable def gdaResidualBound {n : ℕ} (l : ℝ≥0) (ω : Fin n → E → E) (zStar : E)
    (τ : Equiv.Perm (Fin n)) : ℝ :=
  (l : ℝ) * Real.exp (1 / 5) * ∑ i ∈ Finset.range (n - 1),
    ‖∑ j ∈ Finset.range (i + 1), if h : j < n then ω (τ ⟨j, h⟩) zStar else 0‖

/-- Cauchy–Schwarz bound on `(gdaResidualBound l ω zStar τ)²`. -/
private theorem gdaResidualBound_sq_le_sum {n : ℕ} {l : ℝ≥0} (ω : Fin n → E → E) (zStar : E)
    (τ : Equiv.Perm (Fin n)) :
    (gdaResidualBound l ω zStar τ) ^ 2 ≤
      (l : ℝ) ^ 2 * Real.exp (2 / 5) * ((n - 1 : ℕ) : ℝ) * ∑ i ∈ Finset.range (n - 1),
        ‖∑ j ∈ Finset.range (i + 1), if h : j < n then ω (τ ⟨j, h⟩) zStar else 0‖ ^ 2 := by
  unfold gdaResidualBound
  rw [mul_pow, mul_pow, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (1 / 5 : ℝ) = 2 / 5 by norm_num]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range (n - 1))
    (f := fun i ↦ ‖∑ j ∈ Finset.range (i + 1), if h : j < n then ω (τ ⟨j, h⟩) zStar else 0‖)
  rw [Finset.card_range] at hcs
  calc _ ≤ (l : ℝ) ^ 2 * Real.exp (2 / 5) * (((n - 1 : ℕ) : ℝ) * ∑ i ∈ Finset.range (n - 1),
          ‖∑ j ∈ Finset.range (i + 1), if h : j < n then ω (τ ⟨j, h⟩) zStar else 0‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = _ := by ring

/-- Pointwise squared residual bound for GDA-AS (`supplement.tex:518-524`):
`gdaResidualBound(τ)² ≤ (3 / 4) l² n⁴ σ_*²` for every permutation `τ`. -/
private theorem gdaResidualBound_sq_le_as {n : ℕ} (hn : 0 < n) {l : ℝ≥0}
    (ω : Fin n → E → E) (zStar : E) (τ : Equiv.Perm (Fin n)) :
    (gdaResidualBound l ω zStar τ) ^ 2 ≤
      (3 / 4 : ℝ) * (l : ℝ) ^ 2 * (n : ℝ) ^ 4 * gradVarianceAt ω zStar := by
  let b : ℕ → E := fun j ↦ if h : j < n then ω (τ ⟨j, h⟩) zStar else 0
  have hsum_id : ∀ m : ℕ, ∑ i ∈ Finset.range m, ((i + 1 : ℕ) : ℝ) =
      (m : ℝ) * ((m : ℝ) + 1) / 2 := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hfull : ∑ j ∈ Finset.range n, ‖b j‖ ^ 2 = (n : ℝ) * gradVarianceAt ω zStar := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ ‖b j‖ ^ 2),
      show ∑ j : Fin n, ‖b j.1‖ ^ 2 = ∑ j : Fin n, ‖ω (τ j) zStar‖ ^ 2 from
        Finset.sum_congr rfl fun j _ ↦ by simp [b, j.2],
      Equiv.sum_comp τ (fun j ↦ ‖ω j zStar‖ ^ 2), gradVarianceAt_def, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn.ne'), one_mul]
  have hinner : ∀ i ∈ Finset.range (n - 1),
      ‖∑ j ∈ Finset.range (i + 1), b j‖ ^ 2 ≤
        ((i + 1 : ℕ) : ℝ) * ((n : ℝ) * gradVarianceAt ω zStar) := fun i hi ↦ by
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range (i + 1)) (f := fun j ↦ ‖b j‖)
    rw [Finset.card_range] at hcs
    have hsub : ∑ j ∈ Finset.range (i + 1), ‖b j‖ ^ 2 ≤ (n : ℝ) * gradVarianceAt ω zStar := by
      rw [← hfull]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by have := Finset.mem_range.1 hi; omega)) fun _ _ _ ↦ sq_nonneg _
    exact ((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans hcs).trans
      (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _))
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  have hvar := gradVarianceAt_nonneg ω zStar
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsum_le : ∑ i ∈ Finset.range (n - 1), ‖∑ j ∈ Finset.range (i + 1), b j‖ ^ 2 ≤
      (((n : ℝ) - 1) * (n : ℝ) / 2) * ((n : ℝ) * gradVarianceAt ω zStar) :=
    (Finset.sum_le_sum hinner).trans_eq <| by
      rw [← Finset.sum_mul, hsum_id (n - 1), hcast]; ring
  have hpoly : ((n : ℝ) - 1) ^ 2 * (n : ℝ) ^ 2 / 2 ≤ (n : ℝ) ^ 4 / 2 := by nlinarith
  calc _ ≤ (l : ℝ) ^ 2 * Real.exp (2 / 5) * ((n - 1 : ℕ) : ℝ) *
          ((((n : ℝ) - 1) * (n : ℝ) / 2) * ((n : ℝ) * gradVarianceAt ω zStar)) :=
        (gdaResidualBound_sq_le_sum ω zStar τ).trans
          (mul_le_mul_of_nonneg_left hsum_le (by positivity))
    _ = (l : ℝ) ^ 2 * (Real.exp (2 / 5) * (((n : ℝ) - 1) ^ 2 * (n : ℝ) ^ 2 / 2)) *
          gradVarianceAt ω zStar := by rw [hcast]; ring
    _ ≤ (l : ℝ) ^ 2 * ((3 / 2 : ℝ) * ((n : ℝ) ^ 4 / 2)) * gradVarianceAt ω zStar := by
        gcongr; exact exp_two_fifths_le_three_halves
    _ = _ := by ring

end SharedNormed

section SharedInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Expected squared residual bound for GDA-RR and GDA-SO (Step 3 of
): `E_τ[gdaResidualBound(τ)²] ≤ l² n³ σ_*² / 4`. -/
private theorem unifExpect_gdaResidualBound_sq_le {n : ℕ} (hn : 0 < n) {l : ℝ≥0}
    {ω : Fin n → E → E} {zStar : E} (hroot : avgOperator ω zStar = 0) :
    unifExpect (fun τ : Equiv.Perm (Fin n) ↦ (gdaResidualBound l ω zStar τ) ^ 2) ≤
      (l : ℝ) ^ 2 * (n : ℝ) ^ 3 * gradVarianceAt ω zStar / 4 := by
  have hmean : (n : ℝ)⁻¹ • ∑ k : Fin n, ω k zStar = 0 := by simpa [avgOperator_apply] using hroot
  have hexp_le := unifExpect_mono (fun τ ↦ gdaResidualBound_sq_le_sum (l := l) ω zStar τ)
  rw [unifExpect_const_mul, unifExpect_finset_sum] at hexp_le
  have hwor := sum_range_unifExpect_wor_partial_sum_norm_sq_le hn (fun k ↦ ω k zStar)
  simp only [hmean, sub_zero] at hwor
  rw [show (n : ℝ)⁻¹ * ∑ k : Fin n, ‖ω k zStar‖ ^ 2 = gradVarianceAt ω zStar from rfl] at hwor
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpoly0 : 0 ≤ ((n : ℝ) - 1) * ((n : ℝ) * ((n : ℝ) + 1) / 6) :=
    mul_nonneg (by linarith) (by positivity)
  have hpoly : ((n : ℝ) - 1) * ((n : ℝ) * ((n : ℝ) + 1) / 6) ≤ (n : ℝ) ^ 3 / 6 := by nlinarith
  have hvar := gradVarianceAt_nonneg ω zStar
  calc _ ≤ (l : ℝ) ^ 2 * Real.exp (2 / 5) * ((n - 1 : ℕ) : ℝ) *
          (((n : ℝ) * ((n : ℝ) + 1) / 6) * gradVarianceAt ω zStar) :=
        hexp_le.trans (mul_le_mul_of_nonneg_left hwor (by positivity))
    _ = (l : ℝ) ^ 2 * (Real.exp (2 / 5) * (((n : ℝ) - 1) * ((n : ℝ) * ((n : ℝ) + 1) / 6))) *
          gradVarianceAt ω zStar := by rw [hcast]; ring
    _ ≤ (l : ℝ) ^ 2 * ((3 / 2 : ℝ) * ((n : ℝ) ^ 3 / 6)) * gradVarianceAt ω zStar := by
        gcongr; exact exp_two_fifths_le_three_halves
    _ = _ := by ring

/-- Unified step-size tuning lemma converting an `α`-dependent bound into the final
exponential-plus-polynomial rate for GDA-RR/SO (`m = n, C = 1`) and GDA-AS/IG (`m = 1, C = 3`). -/
private theorem gda_stepsize_tuning {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K) {l : ℝ≥0} {μ m C : ℝ}
    {ω : Fin n → E → E} {zStar : E}
    (hω : ∀ i, LipschitzWith l (ω i)) (hμ : IsStronglyMonotone μ (avgOperator ω))
    (hroot : avgOperator ω zStar = 0) (z₀ : E) (hm : 0 < m) (hC : 0 ≤ C)
    (hlog : 1 < ‖avgOperator ω z₀‖ * Real.sqrt m * (K : ℝ) / μ) {val : ℝ → ℝ}
    (hbound : ∀ α : ℝ, 0 < α → α ≤ μ / (5 * (n : ℝ) * (l : ℝ) ^ 2) →
      val α ≤ 2 * Real.exp (-(n : ℝ) * α * μ * (K : ℝ)) * ‖z₀ - zStar‖ ^ 2 +
        C * (l : ℝ) ^ 2 * gradVarianceAt ω zStar * α ^ 3 * ((n : ℝ) ^ 3 / m) * (K : ℝ) / μ) :
    let arg := ‖avgOperator ω z₀‖ * Real.sqrt m * (K : ℝ) / μ
    let α := min (μ / (5 * (n : ℝ) * (l : ℝ) ^ 2))
      (2 * Real.log arg / (μ * (n : ℝ) * (K : ℝ)))
    0 < α ∧ α ≤ μ / (5 * (n : ℝ) * (l : ℝ) ^ 2) ∧
      val α ≤ 2 * Real.exp (-(K : ℝ) / (5 * ((l : ℝ) / μ) ^ 2)) * ‖z₀ - zStar‖ ^ 2 +
        (2 * μ ^ 2 +
          8 * C * ((l : ℝ) / μ) ^ 2 * gradVarianceAt ω zStar * (Real.log arg) ^ 3) /
          (μ ^ 2 * m * (K : ℝ) ^ 2) := by
  intro arg α
  have hμ_pos : 0 < μ := hμ.pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  have hnorm_pos : 0 < ‖avgOperator ω z₀‖ := by
    by_contra h
    have h0 : ‖avgOperator ω z₀‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    have : arg = 0 := by dsimp only [arg]; rw [h0]; ring
    linarith
  have : Nontrivial E := ⟨⟨avgOperator ω z₀, 0, norm_pos_iff.1 hnorm_pos⟩⟩
  have hl_pos : (0 : ℝ) < l :=
    hμ_pos.trans_le (le_of_isStronglyMonotone_lipschitz hμ (lipschitzWith_avgOperator hn hω))
  have hlog_pos : 0 < Real.log arg := Real.log_pos hlog
  set α₁ : ℝ := μ / (5 * (n : ℝ) * (l : ℝ) ^ 2)
  set α₂ : ℝ := 2 * Real.log arg / (μ * (n : ℝ) * (K : ℝ))
  have hα_pos : 0 < α := lt_min (by positivity) (by positivity)
  have hα_le1 : α ≤ α₁ := min_le_left α₁ α₂
  have hα_le2 : α ≤ α₂ := min_le_right α₁ α₂
  refine ⟨hα_pos, hα_le1, ?_⟩
  have hbase := hbound α hα_pos hα_le1
  have hvar := gradVarianceAt_nonneg ω zStar
  set N := 8 * C * ((l : ℝ) / μ) ^ 2 * gradVarianceAt ω zStar * (Real.log arg) ^ 3
  have hnoise : C * (l : ℝ) ^ 2 * gradVarianceAt ω zStar * α ^ 3 *
        ((n : ℝ) ^ 3 / m) * (K : ℝ) / μ ≤ N / (μ ^ 2 * m * (K : ℝ) ^ 2) := by
    have hle : C * (l : ℝ) ^ 2 * gradVarianceAt ω zStar * α ^ 3 *
          ((n : ℝ) ^ 3 / m) * (K : ℝ) / μ ≤
        C * (l : ℝ) ^ 2 * gradVarianceAt ω zStar * α₂ ^ 3 * ((n : ℝ) ^ 3 / m) * (K : ℝ) / μ := by
      have : α ^ 3 ≤ α₂ ^ 3 := pow_le_pow_left₀ hα_pos.le hα_le2 3; gcongr
    refine hle.trans_eq ?_
    simp only [α₂, N]; field_simp [hμ_pos.ne', hn_pos.ne', hK_pos.ne', hm.ne']; ring
  rw [show (2 * μ ^ 2 + N) / (μ ^ 2 * m * (K : ℝ) ^ 2) =
      2 / (m * (K : ℝ) ^ 2) + N / (μ ^ 2 * m * (K : ℝ) ^ 2) by
    field_simp [hμ_pos.ne', hm.ne', hK_pos.ne']]
  rcases le_total α₁ α₂ with hcase | hcase
  · have hα_eq : α = α₁ := min_eq_left hcase
    rw [show -(n : ℝ) * α * μ * (K : ℝ) = -(K : ℝ) / (5 * ((l : ℝ) / μ) ^ 2) by
      rw [hα_eq]; simp only [α₁]; field_simp [hl_pos.ne', hμ_pos.ne', hn_pos.ne']] at hbase
    linarith [show (0 : ℝ) ≤ 2 / (m * (K : ℝ) ^ 2) by positivity]
  · have hα_eq : α = α₂ := min_eq_right hcase
    have hexp_val : Real.exp (-(n : ℝ) * α * μ * (K : ℝ)) = (arg ^ 2)⁻¹ := by
      rw [show -(n : ℝ) * α * μ * (K : ℝ) = -(2 * Real.log arg) by
        rw [hα_eq]; simp only [α₂]; field_simp [hμ_pos.ne', hn_pos.ne', hK_pos.ne'],
        Real.exp_neg, show (2 : ℝ) * Real.log arg = ((2 : ℕ) : ℝ) * Real.log arg by norm_num,
        Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans hlog)]
    have hsm : μ ^ 2 * ‖z₀ - zStar‖ ^ 2 ≤ ‖avgOperator ω z₀‖ ^ 2 := by
      have h2 := pow_le_pow_left₀ (mul_nonneg hμ_pos.le (norm_nonneg _))
        (hμ.mul_norm_sub_le_norm hroot z₀) 2
      rwa [mul_pow] at h2
    set D := ‖avgOperator ω z₀‖ ^ 2 * m * (K : ℝ) ^ 2
    have hexp_bound : 2 * Real.exp (-(n : ℝ) * α * μ * (K : ℝ)) * ‖z₀ - zStar‖ ^ 2 ≤
        2 / (m * (K : ℝ) ^ 2) := by
      rw [hexp_val, show arg ^ 2 = D / μ ^ 2 by
        simp only [arg, D, div_pow, mul_pow, Real.sq_sqrt hm.le],
        show 2 * (D / μ ^ 2)⁻¹ * ‖z₀ - zStar‖ ^ 2 = 2 * (μ ^ 2 * ‖z₀ - zStar‖ ^ 2) / D by
        simp only [D]; field_simp [hμ_pos.ne', hnorm_pos.ne', hm.ne', hK_pos.ne']]
      calc _ ≤ 2 * ‖avgOperator ω z₀‖ ^ 2 / D :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsm (by norm_num)) (by positivity)
        _ = 2 / (m * (K : ℝ) ^ 2) := by
            simp only [D]; field_simp [hnorm_pos.ne', hm.ne', hK_pos.ne']
    linarith [show (0 : ℝ) ≤ 2 * Real.exp (-(K : ℝ) / (5 * ((l : ℝ) / μ) ^ 2)) *
      ‖z₀ - zStar‖ ^ 2 by positivity]

end SharedInner

section SharedFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pointwise `K`-epoch unrolled squared-error bound for any permutation schedule `τs`. -/
private theorem gdaWorRun_norm_sq_le {n K : ℕ} (hn : 0 < n) {l : ℝ≥0} {μ α : ℝ}
    {ω : Fin n → E → E} {zStar : E}
    (hω : ∀ i, LipschitzWith l (ω i)) (hμ : IsStronglyMonotone μ (avgOperator ω))
    (hroot : avgOperator ω zStar = 0) (hμl : μ ≤ (l : ℝ))
    (hα : 0 < α) (hα_le : α ≤ μ / (5 * (n : ℝ) * (l : ℝ) ^ 2))
    (τs : Fin K → Equiv.Perm (Fin n)) (z₀ : E) :
    ‖gdaWorRun ω α τs z₀ - zStar‖ ^ 2 ≤
      2 * Real.exp (-(n : ℝ) * α * μ * (K : ℝ)) * ‖z₀ - zStar‖ ^ 2 +
        2 * α ^ 4 * (K : ℝ) * ∑ k : Fin K,
          (1 - (n : ℝ) * α * μ / 2) ^ (2 * (K - 1 - k.1)) *
            (gdaResidualBound l ω zStar (τs k)) ^ 2 := by
  obtain ⟨_, hnαμ, _⟩ := gda_small_step_bounds hn hμ.pos hμl hα hα_le
  let ρ : ℝ := 1 - (n : ℝ) * α * μ / 2
  let B : Equiv.Perm (Fin n) → ℝ := gdaResidualBound l ω zStar
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; linarith
  have hlin : ∀ (m : ℕ) (σs : Fin m → Equiv.Perm (Fin n)),
      ‖gdaWorRun ω α σs z₀ - zStar‖ ≤ ρ ^ m * ‖z₀ - zStar‖ +
        α ^ 2 * ∑ k : Fin m, ρ ^ (m - 1 - k.1) * B (σs k) := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro σs; rw [gdaWorRun_succ]
      set zprev := gdaWorRun ω α (fun j ↦ σs j.castSucc) z₀
      obtain ⟨H, r, heq, hH, hr⟩ :=
        gda_epoch_contraction_and_residual hn hω hμ hroot hμl hα hα_le (σs (Fin.last m)) zprev
      change ‖r‖ ≤ B (σs (Fin.last m)) at hr
      have h1 : ‖gdaEpoch ω α (σs (Fin.last m)) zprev - zStar‖ ≤
          ρ * ‖zprev - zStar‖ + α ^ 2 * B (σs (Fin.last m)) := by
        rw [heq]
        calc _ ≤ ‖H‖ * ‖zprev - zStar‖ + α ^ 2 * ‖r‖ := (norm_add_le _ _).trans <| by
              rw [norm_smul, Real.norm_of_nonneg (sq_nonneg α)]
              exact add_le_add (H.le_opNorm _) le_rfl
          _ ≤ _ := by gcongr
      have hsum_eq : ρ * (α ^ 2 * ∑ k : Fin m, ρ ^ (m - 1 - k.1) * B (σs k.castSucc)) +
          α ^ 2 * B (σs (Fin.last m)) =
          α ^ 2 * ∑ k : Fin (m + 1), ρ ^ (m + 1 - 1 - k.1) * B (σs k) := by
        rw [Fin.sum_univ_castSucc, mul_add]
        simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
        congr 1; rw [← mul_assoc, mul_comm ρ (α ^ 2), mul_assoc, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← mul_assoc, Fin.val_castSucc, show m - k.1 = (m - 1 - k.1) + 1 by omega, pow_succ']
      calc _ ≤ ρ * (ρ ^ m * ‖z₀ - zStar‖ + α ^ 2 * ∑ k : Fin m,
              ρ ^ (m - 1 - k.1) * B (σs k.castSucc)) + α ^ 2 * B (σs (Fin.last m)) :=
            h1.trans (by gcongr; exact ih (fun j ↦ σs j.castSucc))
        _ = _ := by rw [mul_add, ← mul_assoc, ← pow_succ', add_assoc, hsum_eq]
  have hsq : ‖gdaWorRun ω α τs z₀ - zStar‖ ^ 2 ≤ 2 * (ρ ^ K * ‖z₀ - zStar‖) ^ 2 +
      2 * (α ^ 2 * ∑ k : Fin K, ρ ^ (K - 1 - k.1) * B (τs k)) ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (hlin K τs) 2
    nlinarith [sq_nonneg (ρ ^ K * ‖z₀ - zStar‖ -
      α ^ 2 * ∑ k : Fin K, ρ ^ (K - 1 - k.1) * B (τs k))]
  have hexp : (ρ ^ K) ^ 2 ≤ Real.exp (-(n : ℝ) * α * μ * (K : ℝ)) := by
    have h1 : ρ ≤ Real.exp (-((n : ℝ) * α * μ / 2)) := by
      dsimp [ρ]; linarith [Real.add_one_le_exp (-((n : ℝ) * α * μ / 2))]
    calc (ρ ^ K) ^ 2 = ρ ^ (2 * K) := by rw [← pow_mul, mul_comm]
      _ ≤ (Real.exp (-((n : ℝ) * α * μ / 2))) ^ (2 * K) := pow_le_pow_left₀ hρ0 h1 (2 * K)
      _ = Real.exp (((2 * K : ℕ) : ℝ) * (-((n : ℝ) * α * μ / 2))) := by rw [← Real.exp_nat_mul]
      _ = _ := by congr 1; push_cast; ring
  have hcs : (∑ k : Fin K, ρ ^ (K - 1 - k.1) * B (τs k)) ^ 2 ≤
      (K : ℝ) * ∑ k : Fin K, ρ ^ (2 * (K - 1 - k.1)) * (B (τs k)) ^ 2 := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin K)))
      (f := fun k : Fin K ↦ ρ ^ (K - 1 - k.1) * B (τs k))
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    refine h1.trans_eq (congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_))
    rw [mul_pow, ← pow_mul, mul_comm (K - 1 - k.1) 2]
  refine hsq.trans (add_le_add ?_ ?_)
  · rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by norm_num)) (sq_nonneg _)
  · calc _ = 2 * α ^ 4 * (∑ k : Fin K, ρ ^ (K - 1 - k.1) * B (τs k)) ^ 2 := by ring
      _ ≤ 2 * α ^ 4 * ((K : ℝ) * ∑ k : Fin K, ρ ^ (2 * (K - 1 - k.1)) * (B (τs k)) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = _ := by ring

/-- Unified unrolled expectation bound for any finite schedule distribution with uniform per-epoch
expected squared residual `≤ B`. -/
private theorem gda_unroll_expect_bound {Ω : Type*} [Finite Ω] [Nonempty Ω]
    {n K : ℕ} (hn : 0 < n) {l : ℝ≥0} {μ α B : ℝ}
    {ω : Fin n → E → E} {zStar : E}
    (hω : ∀ i, LipschitzWith l (ω i)) (hμ : IsStronglyMonotone μ (avgOperator ω))
    (hroot : avgOperator ω zStar = 0) (hα : 0 < α)
    (hα_le : α ≤ μ / (5 * (n : ℝ) * (l : ℝ) ^ 2)) (hB : 0 ≤ B)
    (sched : Ω → Fin K → Equiv.Perm (Fin n)) (z₀ : E)
    (hres : ∀ k : Fin K,
      unifExpect (fun s : Ω ↦ (gdaResidualBound l ω zStar (sched s k)) ^ 2) ≤ B) :
    unifExpect (fun s : Ω ↦ ‖gdaWorRun ω α (sched s) z₀ - zStar‖ ^ 2) ≤
      2 * Real.exp (-(n : ℝ) * α * μ * (K : ℝ)) * ‖z₀ - zStar‖ ^ 2 +
        4 * α ^ 3 * (K : ℝ) * B / ((n : ℝ) * μ) := by
  have hμ_pos : 0 < μ := hμ.pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · rw [show (fun s : Ω ↦ ‖gdaWorRun ω α (sched s) z₀ - zStar‖ ^ 2) = fun _ ↦ (0 : ℝ) from
      funext fun s ↦ by simp [Subsingleton.elim (gdaWorRun ω α (sched s) z₀) zStar],
      unifExpect_const]
    positivity
  · have hμl : μ ≤ (l : ℝ) :=
      le_of_isStronglyMonotone_lipschitz hμ (lipschitzWith_avgOperator hn hω)
    obtain ⟨_, hnαμ, _⟩ := gda_small_step_bounds hn hμ_pos hμl hα hα_le
    have hexp := unifExpect_mono fun s : Ω ↦
      gdaWorRun_norm_sq_le hn hω hμ hroot hμl hα hα_le (sched s) z₀
    rw [unifExpect_add, unifExpect_const, unifExpect_const_mul, unifExpect_finset_sum] at hexp
    have hsum_le : ∑ k : Fin K, unifExpect (fun s : Ω ↦
          (1 - (n : ℝ) * α * μ / 2) ^ (2 * (K - 1 - k.1)) *
            (gdaResidualBound l ω zStar (sched s k)) ^ 2) ≤ (2 / ((n : ℝ) * α * μ)) * B := by
      calc _ ≤ ∑ k : Fin K, (1 - (n : ℝ) * α * μ / 2) ^ (2 * (K - 1 - k.1)) * B :=
            Finset.sum_le_sum fun k _ ↦ by
              rw [unifExpect_const_mul]
              exact mul_le_mul_of_nonneg_left (hres k) (pow_nonneg (by linarith) _)
        _ = (∑ k : Fin K, (1 - (n : ℝ) * α * μ / 2) ^ (2 * (K - 1 - k.1))) * B :=
            (Finset.sum_mul ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (gda_geom_sum_le (K := K) hn hμ_pos hα hnαμ) hB
    calc _ ≤ 2 * Real.exp (-(n : ℝ) * α * μ * (K : ℝ)) * ‖z₀ - zStar‖ ^ 2 +
            2 * α ^ 4 * (K : ℝ) * ((2 / ((n : ℝ) * α * μ)) * B) :=
          hexp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_le (by positivity)))
      _ = _ := by field_simp [hn_pos.ne', hα.ne', hμ_pos.ne']; ring

end SharedFiniteDim

/-! ### 4. GDA-RR and GDA-SO Convergence Theorems -/

section GdaRrSo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Fixed-step-size expected last-iterate convergence of GDA-RR: for `0 < α ≤ μ / (5 n l²)`,
`E[‖z^K - z*‖²] ≤ 2 exp(-n α μ K) ‖z₀ - z*‖² + l² σ_*² α³ n² K / μ`. -/
theorem gda_rr_alpha_convergence {n K : ℕ} (hn : 0 < n) {l : ℝ≥0} {μ α : ℝ}
    {ω : Fin n → E → E} {zStar : E}
    (hω : ∀ i, LipschitzWith l (ω i)) (hμ : IsStronglyMonotone μ (avgOperator ω))
    (hroot : avgOperator ω zStar = 0)
    (hα : 0 < α) (hα_le : α ≤ μ / (5 * (n : ℝ) * (l : ℝ) ^ 2)) (z₀ : E) :
    unifExpect (fun τs : Fin K → Equiv.Perm (Fin n) ↦ ‖gdaWorRun ω α τs z₀ - zStar‖ ^ 2) ≤
      2 * Real.exp (-(n : ℝ) * α * μ * (K : ℝ)) * ‖z₀ - zStar‖ ^ 2 +
        (l : ℝ) ^ 2 * gradVarianceAt ω zStar * α ^ 3 * (n : ℝ) ^ 2 * (K : ℝ) / μ := by
  have hvar := gradVarianceAt_nonneg ω zStar
  refine (gda_unroll_expect_bound (Ω := Fin K → Equiv.Perm (Fin n)) (K := K) hn hω hμ hroot hα
    hα_le (B := (l : ℝ) ^ 2 * (n : ℝ) ^ 3 * gradVarianceAt ω zStar / 4) (by positivity)
    (fun τs ↦ τs) z₀ (fun k ↦ by
      rw [unifExpect_eval_coord k (fun τ : Equiv.Perm (Fin n) ↦ (gdaResidualBound l ω zStar τ) ^ 2)]
      exact unifExpect_gdaResidualBound_sq_le hn hroot)).trans_eq ?_
  congr 1; field_simp [Nat.cast_ne_zero.2 hn.ne', hμ.pos.ne']

/-- Fixed-step-size expected last-iterate convergence of GDA-SO: for `0 < α ≤ μ / (5 n l²)`,
`E[‖z^K - z*‖²] ≤ 2 exp(-n α μ K) ‖z₀ - z*‖² + l² σ_*² α³ n² K / μ`. -/
theorem gda_so_alpha_convergence {n K : ℕ} (hn : 0 < n) {l : ℝ≥0} {μ α : ℝ}
    {ω : Fin n → E → E} {zStar : E}
    (hω : ∀ i, LipschitzWith l (ω i)) (hμ : IsStronglyMonotone μ (avgOperator ω))
    (hroot : avgOperator ω zStar = 0)
    (hα : 0 < α) (hα_le : α ≤ μ / (5 * (n : ℝ) * (l : ℝ) ^ 2)) (z₀ : E) :
    unifExpect (fun τ : Equiv.Perm (Fin n) ↦ ‖gdaSoIter ω α τ z₀ K - zStar‖ ^ 2) ≤
      2 * Real.exp (-(n : ℝ) * α * μ * (K : ℝ)) * ‖z₀ - zStar‖ ^ 2 +
        (l : ℝ) ^ 2 * gradVarianceAt ω zStar * α ^ 3 * (n : ℝ) ^ 2 * (K : ℝ) / μ := by
  have hvar := gradVarianceAt_nonneg ω zStar
  refine (gda_unroll_expect_bound (Ω := Equiv.Perm (Fin n)) (K := K) hn hω hμ hroot hα hα_le
    (B := (l : ℝ) ^ 2 * (n : ℝ) ^ 3 * gradVarianceAt ω zStar / 4) (by positivity)
    (fun τ _ ↦ τ) z₀ (fun _ ↦ unifExpect_gdaResidualBound_sq_le hn hroot)).trans_eq ?_
  congr 1; field_simp [Nat.cast_ne_zero.2 hn.ne', hμ.pos.ne']

/-- Tuned last-iterate convergence rate of GDA-RR, under the explicit log-positivity threshold
`1 < ‖avgOperator ω z₀‖ * √n * K / μ` (Erratum 1). -/
theorem gda_rr_convergence {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K) {l : ℝ≥0} {μ : ℝ}
    {ω : Fin n → E → E} {zStar : E}
    (hω : ∀ i, LipschitzWith l (ω i)) (hμ : IsStronglyMonotone μ (avgOperator ω))
    (hroot : avgOperator ω zStar = 0) (z₀ : E)
    (hlog : 1 < ‖avgOperator ω z₀‖ * Real.sqrt (n : ℝ) * (K : ℝ) / μ) :
    let α := min (μ / (5 * (n : ℝ) * (l : ℝ) ^ 2))
      (2 * Real.log (‖avgOperator ω z₀‖ * Real.sqrt (n : ℝ) * (K : ℝ) / μ) /
        (μ * (n : ℝ) * (K : ℝ)))
    0 < α ∧ α ≤ μ / (5 * (n : ℝ) * (l : ℝ) ^ 2) ∧
      unifExpect (fun τs : Fin K → Equiv.Perm (Fin n) ↦ ‖gdaWorRun ω α τs z₀ - zStar‖ ^ 2) ≤
        2 * Real.exp (-(K : ℝ) / (5 * ((l : ℝ) / μ) ^ 2)) * ‖z₀ - zStar‖ ^ 2 +
          (2 * μ ^ 2 +
            8 * ((l : ℝ) / μ) ^ 2 * gradVarianceAt ω zStar *
              (Real.log (‖avgOperator ω z₀‖ * Real.sqrt (n : ℝ) * (K : ℝ) / μ)) ^ 3) /
            (μ ^ 2 * (n : ℝ) * (K : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  simpa only [one_mul, mul_one] using
    gda_stepsize_tuning hn hK hω hμ hroot z₀ (m := (n : ℝ)) (C := 1) hn_pos zero_le_one hlog
      (val := fun α ↦ unifExpect (fun τs : Fin K → Equiv.Perm (Fin n) ↦
        ‖gdaWorRun ω α τs z₀ - zStar‖ ^ 2))
      (fun α hα hα_le ↦ (gda_rr_alpha_convergence hn hω hμ hroot hα hα_le z₀).trans_eq <| by
        congr 1; field_simp [hn_pos.ne'])

/-- Tuned last-iterate convergence rate of GDA-SO, under the explicit log-positivity threshold
`1 < ‖avgOperator ω z₀‖ * √n * K / μ` (Erratum 1). -/
theorem gda_so_convergence {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K) {l : ℝ≥0} {μ : ℝ}
    {ω : Fin n → E → E} {zStar : E}
    (hω : ∀ i, LipschitzWith l (ω i)) (hμ : IsStronglyMonotone μ (avgOperator ω))
    (hroot : avgOperator ω zStar = 0) (z₀ : E)
    (hlog : 1 < ‖avgOperator ω z₀‖ * Real.sqrt (n : ℝ) * (K : ℝ) / μ) :
    let α := min (μ / (5 * (n : ℝ) * (l : ℝ) ^ 2))
      (2 * Real.log (‖avgOperator ω z₀‖ * Real.sqrt (n : ℝ) * (K : ℝ) / μ) /
        (μ * (n : ℝ) * (K : ℝ)))
    0 < α ∧ α ≤ μ / (5 * (n : ℝ) * (l : ℝ) ^ 2) ∧
      unifExpect (fun τ : Equiv.Perm (Fin n) ↦ ‖gdaSoIter ω α τ z₀ K - zStar‖ ^ 2) ≤
        2 * Real.exp (-(K : ℝ) / (5 * ((l : ℝ) / μ) ^ 2)) * ‖z₀ - zStar‖ ^ 2 +
          (2 * μ ^ 2 +
            8 * ((l : ℝ) / μ) ^ 2 * gradVarianceAt ω zStar *
              (Real.log (‖avgOperator ω z₀‖ * Real.sqrt (n : ℝ) * (K : ℝ) / μ)) ^ 3) /
            (μ ^ 2 * (n : ℝ) * (K : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  simpa only [one_mul, mul_one] using
    gda_stepsize_tuning hn hK hω hμ hroot z₀ (m := (n : ℝ)) (C := 1) hn_pos zero_le_one hlog
      (val := fun α ↦ unifExpect (fun τ : Equiv.Perm (Fin n) ↦
        ‖gdaSoIter ω α τ z₀ K - zStar‖ ^ 2))
      (fun α hα hα_le ↦ (gda_so_alpha_convergence hn hω hμ hroot hα hα_le z₀).trans_eq <| by
        congr 1; field_simp [hn_pos.ne'])

omit [FiniteDimensional ℝ E] in
private theorem gda_interpolation_of_alpha {Ω : Type*} [Finite Ω] [Nonempty Ω]
    {n K : ℕ} (hn : 0 < n) {l : ℝ≥0} {μ : ℝ} {ω : Fin n → E → E} {zStar : E}
    (hω : ∀ i, LipschitzWith l (ω i)) (hμ : IsStronglyMonotone μ (avgOperator ω))
    (hvar : gradVarianceAt ω zStar = 0) (sched : Ω → Fin K → Equiv.Perm (Fin n)) (z₀ : E)
    (halpha : ∀ α : ℝ, 0 < α → α ≤ μ / (5 * (n : ℝ) * (l : ℝ) ^ 2) →
      unifExpect (fun s : Ω ↦ ‖gdaWorRun ω α (sched s) z₀ - zStar‖ ^ 2) ≤
        2 * Real.exp (-(n : ℝ) * α * μ * (K : ℝ)) * ‖z₀ - zStar‖ ^ 2 +
          (l : ℝ) ^ 2 * gradVarianceAt ω zStar * α ^ 3 * (n : ℝ) ^ 2 * (K : ℝ) / μ) :
    unifExpect (fun s : Ω ↦
        ‖gdaWorRun ω (μ / (5 * (n : ℝ) * (l : ℝ) ^ 2)) (sched s) z₀ - zStar‖ ^ 2) ≤
      2 * Real.exp (-(K : ℝ) / (5 * ((l : ℝ) / μ) ^ 2)) * ‖z₀ - zStar‖ ^ 2 := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · rw [show (fun s : Ω ↦
        ‖gdaWorRun ω (μ / (5 * (n : ℝ) * (l : ℝ) ^ 2)) (sched s) z₀ - zStar‖ ^ 2) = fun _ ↦ 0 from
      funext fun s ↦ by simp [Subsingleton.elim (gdaWorRun ω _ (sched s) z₀) zStar],
      unifExpect_const]
    positivity
  · have hμ_pos : 0 < μ := hμ.pos
    have hl_pos : (0 : ℝ) < l :=
      hμ_pos.trans_le (le_of_isStronglyMonotone_lipschitz hμ (lipschitzWith_avgOperator hn hω))
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h := halpha _ (by positivity) le_rfl
    rw [hvar, show -(n : ℝ) * (μ / (5 * (n : ℝ) * (l : ℝ) ^ 2)) * μ * (K : ℝ) =
        -(K : ℝ) / (5 * ((l : ℝ) / μ) ^ 2) by field_simp [hl_pos.ne', hμ_pos.ne', hn_pos.ne']] at h
    simpa using h

/-- Deterministic / interpolation regime (`σ_*² = 0`) linear convergence of GDA-RR with
`α = μ / (5 n l²)`, recovering the exponential rate of full-batch GDA (`supplement.tex:473`). -/
theorem gda_rr_interpolation_convergence {n K : ℕ} (hn : 0 < n) {l : ℝ≥0} {μ : ℝ}
    {ω : Fin n → E → E} {zStar : E}
    (hω : ∀ i, LipschitzWith l (ω i)) (hμ : IsStronglyMonotone μ (avgOperator ω))
    (hroot : avgOperator ω zStar = 0) (hvar : gradVarianceAt ω zStar = 0) (z₀ : E) :
    unifExpect (fun τs : Fin K → Equiv.Perm (Fin n) ↦
        ‖gdaWorRun ω (μ / (5 * (n : ℝ) * (l : ℝ) ^ 2)) τs z₀ - zStar‖ ^ 2) ≤
      2 * Real.exp (-(K : ℝ) / (5 * ((l : ℝ) / μ) ^ 2)) * ‖z₀ - zStar‖ ^ 2 :=
  gda_interpolation_of_alpha (Ω := Fin K → Equiv.Perm (Fin n)) hn hω hμ hvar (fun τs ↦ τs) z₀
    fun _ hα hα_le ↦ gda_rr_alpha_convergence hn hω hμ hroot hα hα_le z₀

/-- Deterministic / interpolation regime (`σ_*² = 0`) linear convergence of GDA-SO with
`α = μ / (5 n l²)`, recovering the exponential rate of full-batch GDA (`supplement.tex:473`). -/
theorem gda_so_interpolation_convergence {n K : ℕ} (hn : 0 < n) {l : ℝ≥0} {μ : ℝ}
    {ω : Fin n → E → E} {zStar : E}
    (hω : ∀ i, LipschitzWith l (ω i)) (hμ : IsStronglyMonotone μ (avgOperator ω))
    (hroot : avgOperator ω zStar = 0) (hvar : gradVarianceAt ω zStar = 0) (z₀ : E) :
    unifExpect (fun τ : Equiv.Perm (Fin n) ↦
        ‖gdaSoIter ω (μ / (5 * (n : ℝ) * (l : ℝ) ^ 2)) τ z₀ K - zStar‖ ^ 2) ≤
      2 * Real.exp (-(K : ℝ) / (5 * ((l : ℝ) / μ) ^ 2)) * ‖z₀ - zStar‖ ^ 2 :=
  gda_interpolation_of_alpha (Ω := Equiv.Perm (Fin n)) (K := K) hn hω hμ hvar (fun τ _ ↦ τ) z₀
    fun _ hα hα_le ↦ gda_so_alpha_convergence hn hω hμ hroot hα hα_le z₀

end GdaRrSo

/-! ### 5. GDA-AS and GDA-IG Convergence Theorems -/

section GdaAsIg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Fixed-step-size deterministic worst-case last-iterate convergence of GDA-AS for any adversarial
permutation schedule `τs : Fin K → Perm (Fin n)`. -/
theorem gda_as_alpha_convergence {n K : ℕ} (hn : 0 < n) {l : ℝ≥0} {μ α : ℝ}
    {ω : Fin n → E → E} {zStar : E}
    (hω : ∀ i, LipschitzWith l (ω i)) (hμ : IsStronglyMonotone μ (avgOperator ω))
    (hroot : avgOperator ω zStar = 0)
    (hα : 0 < α) (hα_le : α ≤ μ / (5 * (n : ℝ) * (l : ℝ) ^ 2))
    (τs : Fin K → Equiv.Perm (Fin n)) (z₀ : E) :
    ‖gdaWorRun ω α τs z₀ - zStar‖ ^ 2 ≤
      2 * Real.exp (-(n : ℝ) * α * μ * (K : ℝ)) * ‖z₀ - zStar‖ ^ 2 +
        3 * (l : ℝ) ^ 2 * gradVarianceAt ω zStar * α ^ 3 * (n : ℝ) ^ 3 * (K : ℝ) / μ := by
  have hvar := gradVarianceAt_nonneg ω zStar
  have h := gda_unroll_expect_bound (Ω := Unit) (K := K) hn hω hμ hroot hα hα_le
    (B := (3 / 4 : ℝ) * (l : ℝ) ^ 2 * (n : ℝ) ^ 4 * gradVarianceAt ω zStar) (by positivity)
    (fun _ ↦ τs) z₀ (fun k ↦ by
      rw [unifExpect_const]; exact gdaResidualBound_sq_le_as hn ω zStar (τs k))
  rw [unifExpect_const] at h
  refine h.trans_eq ?_
  congr 1; field_simp [Nat.cast_ne_zero.2 hn.ne', hμ.pos.ne']

/-- Maximum-over-schedules fixed-step-size convergence of GDA-AS, matching
`\max_{\tau_1,\dots,\tau_K \in S_n}`. -/
theorem gda_as_alpha_sup_convergence {n K : ℕ} (hn : 0 < n) {l : ℝ≥0} {μ α : ℝ}
    {ω : Fin n → E → E} {zStar : E}
    (hω : ∀ i, LipschitzWith l (ω i)) (hμ : IsStronglyMonotone μ (avgOperator ω))
    (hroot : avgOperator ω zStar = 0)
    (hα : 0 < α) (hα_le : α ≤ μ / (5 * (n : ℝ) * (l : ℝ) ^ 2)) (z₀ : E) :
    Finset.univ.sup' Finset.univ_nonempty
        (fun τs : Fin K → Equiv.Perm (Fin n) ↦ ‖gdaWorRun ω α τs z₀ - zStar‖ ^ 2) ≤
      2 * Real.exp (-(n : ℝ) * α * μ * (K : ℝ)) * ‖z₀ - zStar‖ ^ 2 +
        3 * (l : ℝ) ^ 2 * gradVarianceAt ω zStar * α ^ 3 * (n : ℝ) ^ 3 * (K : ℝ) / μ :=
  Finset.sup'_le _ _ fun τs _ ↦ gda_as_alpha_convergence hn hω hμ hroot hα hα_le τs z₀

/-- Tuned pointwise last-iterate convergence rate of GDA-AS, under the explicit log-positivity
threshold
`1 < ‖avgOperator ω z₀‖ * K / μ` (Erratum 1). -/
theorem gda_as_convergence {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K) {l : ℝ≥0} {μ : ℝ}
    {ω : Fin n → E → E} {zStar : E}
    (hω : ∀ i, LipschitzWith l (ω i)) (hμ : IsStronglyMonotone μ (avgOperator ω))
    (hroot : avgOperator ω zStar = 0)
    (τs : Fin K → Equiv.Perm (Fin n)) (z₀ : E)
    (hlog : 1 < ‖avgOperator ω z₀‖ * (K : ℝ) / μ) :
    let α := min (μ / (5 * (n : ℝ) * (l : ℝ) ^ 2))
      (2 * Real.log (‖avgOperator ω z₀‖ * (K : ℝ) / μ) / (μ * (n : ℝ) * (K : ℝ)))
    0 < α ∧ α ≤ μ / (5 * (n : ℝ) * (l : ℝ) ^ 2) ∧
      ‖gdaWorRun ω α τs z₀ - zStar‖ ^ 2 ≤
        2 * Real.exp (-(K : ℝ) / (5 * ((l : ℝ) / μ) ^ 2)) * ‖z₀ - zStar‖ ^ 2 +
          (2 * μ ^ 2 +
            24 * ((l : ℝ) / μ) ^ 2 * gradVarianceAt ω zStar *
              (Real.log (‖avgOperator ω z₀‖ * (K : ℝ) / μ)) ^ 3) /
            (μ ^ 2 * (K : ℝ) ^ 2) := by
  have h := gda_stepsize_tuning hn hK hω hμ hroot z₀ (m := (1 : ℝ)) (C := 3)
    zero_lt_one (by norm_num) (by simpa [Real.sqrt_one] using hlog)
    (val := fun α ↦ ‖gdaWorRun ω α τs z₀ - zStar‖ ^ 2)
    (fun α hα hα_le ↦ by
      simpa only [div_one] using gda_as_alpha_convergence hn hω hμ hroot hα hα_le τs z₀)
  simpa only [Real.sqrt_one, mul_one, show (8 : ℝ) * 3 = 24 by norm_num] using h

/-- Maximum-over-schedules tuned last-iterate convergence rate of GDA-AS, under the explicit
log-positivity threshold `1 < ‖avgOperator ω z₀‖ * K / μ` (Erratum 1). -/
theorem gda_as_sup_convergence {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K) {l : ℝ≥0} {μ : ℝ}
    {ω : Fin n → E → E} {zStar : E}
    (hω : ∀ i, LipschitzWith l (ω i)) (hμ : IsStronglyMonotone μ (avgOperator ω))
    (hroot : avgOperator ω zStar = 0) (z₀ : E)
    (hlog : 1 < ‖avgOperator ω z₀‖ * (K : ℝ) / μ) :
    let α := min (μ / (5 * (n : ℝ) * (l : ℝ) ^ 2))
      (2 * Real.log (‖avgOperator ω z₀‖ * (K : ℝ) / μ) / (μ * (n : ℝ) * (K : ℝ)))
    0 < α ∧ α ≤ μ / (5 * (n : ℝ) * (l : ℝ) ^ 2) ∧
      Finset.univ.sup' Finset.univ_nonempty
          (fun τs : Fin K → Equiv.Perm (Fin n) ↦ ‖gdaWorRun ω α τs z₀ - zStar‖ ^ 2) ≤
        2 * Real.exp (-(K : ℝ) / (5 * ((l : ℝ) / μ) ^ 2)) * ‖z₀ - zStar‖ ^ 2 +
          (2 * μ ^ 2 +
            24 * ((l : ℝ) / μ) ^ 2 * gradVarianceAt ω zStar *
              (Real.log (‖avgOperator ω z₀‖ * (K : ℝ) / μ)) ^ 3) /
            (μ ^ 2 * (K : ℝ) ^ 2) := by
  have h1 := gda_as_convergence hn hK hω hμ hroot (fun _ : Fin K ↦ (1 : Equiv.Perm (Fin n))) z₀ hlog
  exact ⟨h1.1, h1.2.1, Finset.sup'_le _ _ fun τs _ ↦
    (gda_as_convergence hn hK hω hμ hroot τs z₀ hlog).2.2⟩

/-- Tuned last-iterate convergence rate of Incremental Gradient GDA (GDA-IG), obtained by
specializing `gda_as_convergence` to the constant identity permutation schedule `τ_k = id`
(, `neurips_2022.tex:348`). -/
theorem gda_ig_convergence {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K) {l : ℝ≥0} {μ : ℝ}
    {ω : Fin n → E → E} {zStar : E}
    (hω : ∀ i, LipschitzWith l (ω i)) (hμ : IsStronglyMonotone μ (avgOperator ω))
    (hroot : avgOperator ω zStar = 0) (z₀ : E)
    (hlog : 1 < ‖avgOperator ω z₀‖ * (K : ℝ) / μ) :
    let α := min (μ / (5 * (n : ℝ) * (l : ℝ) ^ 2))
      (2 * Real.log (‖avgOperator ω z₀‖ * (K : ℝ) / μ) / (μ * (n : ℝ) * (K : ℝ)))
    0 < α ∧ α ≤ μ / (5 * (n : ℝ) * (l : ℝ) ^ 2) ∧
      ‖gdaWorRun ω α (fun _ : Fin K ↦ (1 : Equiv.Perm (Fin n))) z₀ - zStar‖ ^ 2 ≤
        2 * Real.exp (-(K : ℝ) / (5 * ((l : ℝ) / μ) ^ 2)) * ‖z₀ - zStar‖ ^ 2 +
          (2 * μ ^ 2 +
            24 * ((l : ℝ) / μ) ^ 2 * gradVarianceAt ω zStar *
              (Real.log (‖avgOperator ω z₀‖ * (K : ℝ) / μ)) ^ 3) /
            (μ ^ 2 * (K : ℝ) ^ 2) :=
  gda_as_convergence hn hK hω hμ hroot (fun _ ↦ 1) z₀ hlog

end GdaAsIg

end Papers.arxiv_2206_02953
