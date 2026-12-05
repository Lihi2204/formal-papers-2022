module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Hossein Amani, Simone Bombari,
   Marco Mondelli, Rattana Pukdee, Stefano Rini, "Sharp asymptotics on the compression of
   two-layer neural networks", arXiv:2205.08199 (v1), https://arxiv.org/abs/2205.08199. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_08199.Defs
public import PaperLib.Probability.Moments.OrliczSubgaussianMGF
public import PaperLib.Statistics.HighDimensional.SubgaussianSecondMoment

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure

/-!
# Linear and Quadratic Term Concentration Bounds

Formalizes the concentration bounds for the linear and quadratic Taylor-expansion terms of the
ReLU cross-correlation vector from `arXiv:2205.08199v1` (Section IV), together with the sharp
refutation and repair of the literal universal-constant form of the quadratic-term bound.

## Main declarations

* `weightedAvgWeight`, `weightedAvgWeight_def`, `sSup_abs_avg_inner_eq_norm`,
  `forall_sphere_abs_avg_inner_le_iff`.
* `hasSubgaussianVectorMGF_weightedAvgWeight`, `linear_term_norm_tail`, `linear_term_prob_ge`,
  `linear_term_sSup_prob_ge`: sub-Gaussian MGF bound and Lemma 3 (`lem:linear app`).
* `quadratic_term_prob_ge`, `exists_quadratic_term_prob_ge`,
  `quadratic_term_fixed_sigmaW_prob_ge`, `quadratic_term_deterministic_le`,
  `bddAbove_quadratic_term_image`, `sSup_quadratic_term_le_iff`,
  `quadratic_term_sSup_prob_ge`, `exists_quadratic_term_sSup_prob_ge`,
  `quadratic_term_fixed_sigmaW_sSup_prob_ge`: repaired universal-constant, fixed-$\sigma_W$,
  deterministic, and sphere-supremum forms of Lemma 4 (`lem:sum squared`).
* `not_exists_universal_const_quadratic_term_as_stated`,
  `not_exists_universal_const_quadratic_term_sSup_as_stated`: compiling counterexamples refuting the
  literal universal-constant form of Lemma 4 (`lem:sum squared`) under all standing assumptions
  `(A-w)` and `(A-a)`.

## Source correspondence

From `arxiv_version1.tex` (`arXiv:2205.08199v1`), Section IV:

* Lemma 3 (`lem:linear app`): `sSup_abs_avg_inner_eq_norm`,
  `hasSubgaussianVectorMGF_weightedAvgWeight`, `linear_term_norm_tail`, `linear_term_prob_ge`,
  `linear_term_sSup_prob_ge`.
* Lemma 4 (`lem:sum squared`, `eq:sum squared`): `quadratic_term_prob_ge`,
  `exists_quadratic_term_prob_ge`, `quadratic_term_fixed_sigmaW_prob_ge`,
  `quadratic_term_deterministic_le`, `bddAbove_quadratic_term_image`, `sSup_quadratic_term_le_iff`,
  `quadratic_term_sSup_prob_ge`, `exists_quadratic_term_sSup_prob_ge`,
  `quadratic_term_fixed_sigmaW_sSup_prob_ge`,
  `not_exists_universal_const_quadratic_term_as_stated`,
  `not_exists_universal_const_quadratic_term_sSup_as_stated`.

## Formalization Notes

In `lem:sum squared` (`eq:sum squared`), the printed RHS
`C A (σ_W^2 / d + 1 / N + 1 / √(N d))` omits the `σ_W^2` factor multiplying `1 / N` and
`1 / √(N d)` from Vershynin Remark 5.40 when `C` is required to be a universal numerical constant
independent of `σ_W`; see `not_exists_universal_const_quadratic_term_as_stated`,
`not_exists_universal_const_quadratic_term_sSup_as_stated`, `quadratic_term_prob_ge`,
`quadratic_term_sSup_prob_ge`, `quadratic_term_fixed_sigmaW_prob_ge`, and
`quadratic_term_fixed_sigmaW_sSup_prob_ge`. All results in this module are proved under standard
Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_08199

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace NNReal ENNReal

/-! ### Weighted Average Target Vector and Sphere Supremum Identity -/

section LinearTerm

/-- Weighted average target weight vector `w_avg = N⁻¹ ∑ n, a n • w n`. -/
def weightedAvgWeight {Ω : Type*} {d N : ℕ} (a : Fin N → Ω → ℝ)
    (w : Fin N → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (N : ℝ)⁻¹ • ∑ n : Fin N, a n ω • w n ω

/-- Unapplied definitional expansion of `weightedAvgWeight`. -/
theorem weightedAvgWeight_def {Ω : Type*} {d N : ℕ} (a : Fin N → Ω → ℝ)
    (w : Fin N → Ω → EuclideanSpace ℝ (Fin d)) :
    weightedAvgWeight a w = fun ω ↦ (N : ℝ)⁻¹ • ∑ n : Fin N, a n ω • w n ω := by rfl

/-- Pointwise evaluation of `weightedAvgWeight`. -/
@[simp] theorem weightedAvgWeight_apply {Ω : Type*} {d N : ℕ} (a : Fin N → Ω → ℝ)
    (w : Fin N → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    weightedAvgWeight a w ω = (N : ℝ)⁻¹ • ∑ n : Fin N, a n ω • w n ω := by rfl

private lemma avg_inner_eq_inner_avg {d N : ℕ} (a : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    (N : ℝ)⁻¹ * ∑ n : Fin N, a n * ⟪v, w n⟫_ℝ =
      ⟪v, (N : ℝ)⁻¹ • ∑ n : Fin N, a n • w n⟫_ℝ := by
  rw [inner_smul_right, inner_sum]
  congr 1
  exact Finset.sum_congr rfl fun n _ ↦ by rw [real_inner_smul_right]

/-- Deterministic sphere supremum identity (`lem:linear app`):
`sup_{‖v‖ = 1} |N⁻¹ ∑ n, a n ⟨v, w n⟩| = ‖N⁻¹ ∑ n, a n • w n‖`. -/
theorem sSup_abs_avg_inner_eq_norm {d N : ℕ} (hd : 0 < d) (a : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) :
    sSup ((fun v : EuclideanSpace ℝ (Fin d) ↦ |(N : ℝ)⁻¹ * ∑ n : Fin N, a n * ⟪v, w n⟫_ℝ|) ''
        Metric.sphere 0 1) =
      ‖(N : ℝ)⁻¹ • ∑ n : Fin N, a n • w n‖ := by
  let x : EuclideanSpace ℝ (Fin d) := (N : ℝ)⁻¹ • ∑ n : Fin N, a n • w n
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ |(N : ℝ)⁻¹ * ∑ n : Fin N, a n * ⟪v, w n⟫_ℝ|
  have hf_eq (v : EuclideanSpace ℝ (Fin d)) : f v = |⟪v, x⟫_ℝ| := by
    dsimp only [f, x]; rw [avg_inner_eq_inner_avg]
  have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty :=
    ⟨EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), by simp⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le (hne.image f) ?_
    rintro _ ⟨v, hv, rfl⟩
    change f v ≤ ‖x‖
    rw [hf_eq v]
    have hv1 : ‖v‖ = 1 := by simpa [Metric.mem_sphere] using hv
    calc |⟪v, x⟫_ℝ| ≤ ‖v‖ * ‖x‖ := abs_real_inner_le_norm v x
      _ = ‖x‖ := by rw [hv1, one_mul]
  · have hbdd : BddAbove (f '' Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      refine ⟨‖x‖, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      rw [hf_eq v]
      have hv1 : ‖v‖ = 1 := by simpa [Metric.mem_sphere] using hv
      calc |⟪v, x⟫_ℝ| ≤ ‖v‖ * ‖x‖ := abs_real_inner_le_norm v x
        _ = ‖x‖ := by rw [hv1, one_mul]
    by_cases hx : x = 0
    · obtain ⟨v, hv⟩ := hne
      calc ‖x‖ = 0 := by simp [hx]
        _ ≤ f v := abs_nonneg _
        _ ≤ sSup (f '' Metric.sphere 0 1) := le_csSup hbdd ⟨v, hv, rfl⟩
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let v : EuclideanSpace ℝ (Fin d) := ‖x‖⁻¹ • x
      have hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        simp [v, norm_smul, inv_mul_cancel₀ hxpos.ne']
      have hfv : f v = ‖x‖ := by
        rw [hf_eq v]
        dsimp only [v]
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq,
          show ‖x‖⁻¹ * ‖x‖ ^ 2 = ‖x‖ by field_simp [hxpos.ne'], abs_of_pos hxpos]
      exact hfv ▸ le_csSup hbdd ⟨v, hv, rfl⟩

/-- Pointwise equivalence between uniform sphere bounds on the linear term and a norm bound on
the weighted average vector. -/
theorem forall_sphere_abs_avg_inner_le_iff {d N : ℕ} (a : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 ≤ R) :
    (∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
        |(N : ℝ)⁻¹ * ∑ n : Fin N, a n * ⟪v, w n⟫_ℝ| ≤ R) ↔
      ‖(N : ℝ)⁻¹ • ∑ n : Fin N, a n • w n‖ ≤ R := by
  let x : EuclideanSpace ℝ (Fin d) := (N : ℝ)⁻¹ • ∑ n : Fin N, a n • w n
  constructor
  · intro h
    by_cases hx : x = 0
    · simpa [x, hx] using hR
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let v : EuclideanSpace ℝ (Fin d) := ‖x‖⁻¹ • x
      have hv : ‖v‖ = 1 := by
        simp [v, norm_smul, inv_mul_cancel₀ hxpos.ne']
      have h1 := h v hv
      rw [avg_inner_eq_inner_avg] at h1
      dsimp only [v, x] at h1
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq,
        show ‖x‖⁻¹ * ‖x‖ ^ 2 = ‖x‖ by field_simp [hxpos.ne'], abs_of_pos hxpos] at h1
      exact h1
  · intro h v hv
    rw [avg_inner_eq_inner_avg]
    calc |⟪v, x⟫_ℝ| ≤ ‖v‖ * ‖x‖ := abs_real_inner_le_norm v x
      _ = ‖x‖ := by rw [hv, one_mul]
      _ ≤ R := h

private lemma integral_inner_eq_zero_of_isSubgaussianUnitWeights {Ω : Type*} [MeasurableSpace Ω]
    {d N : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {σW : ℝ}
    {w : Fin N → Ω → EuclideanSpace ℝ (Fin d)} (hw : IsSubgaussianUnitWeights P σW w)
    (n : Fin N) (u : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ⟪u, w n ω⟫_ℝ ∂P = 0 := by
  have hint : Integrable (w n) P :=
    Integrable.of_bound (hw.measurable n).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by rw [hw.norm_eq_one n ω])
  have hcomm := (innerSL ℝ u).integral_comp_comm hint
  simpa [innerSL_apply_apply, hw.integral_eq_zero n] using hcomm

private lemma hasSubgaussianMGF_term_of_isSubgaussian {Ω : Type*} [MeasurableSpace Ω]
    {d N : ℕ} (hd : 0 < d) (hN : 0 < N) {P : Measure Ω} [IsProbabilityMeasure P]
    {σW A μa : ℝ} {w : Fin N → Ω → EuclideanSpace ℝ (Fin d)} {a : Fin N → Ω → ℝ}
    (hw : IsSubgaussianUnitWeights P σW w) (ha : IsBoundedTargetCoeffs P A μa w a)
    (α : EuclideanSpace ℝ (Fin d)) (n : Fin N) :
    HasSubgaussianMGF (fun ω ↦ (N : ℝ)⁻¹ * a n ω * ⟪α, w n ω⟫_ℝ)
      ⟨2 * (‖α‖ * A * σW / ((N : ℝ) * Real.sqrt d)) ^ 2, by positivity⟩ P := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsqdpos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdpos
  have hσW : 0 ≤ σW := hw.sigmaW_nonneg
  have hA : 0 ≤ A := ha.A_nonneg
  have hK : 0 ≤ σW / Real.sqrt d := by positivity
  by_cases hα : α = 0
  · subst hα
    refine ⟨by simp, fun t ↦ ?_⟩
    simp only [mgf, inner_zero_left, mul_zero, Real.exp_zero, integral_const, probReal_univ,
      one_smul, Real.one_le_exp_iff]
    exact div_nonneg (mul_nonneg (Subtype.property _) (sq_nonneg _)) zero_le_two
  · have hαpos : 0 < ‖α‖ := norm_pos_iff.mpr hα
    let u : EuclideanSpace ℝ (Fin d) := ‖α‖⁻¹ • α
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hαpos.ne']
    have hα_inner (x : EuclideanSpace ℝ (Fin d)) : ⟪α, x⟫_ℝ = ‖α‖ * ⟪u, x⟫_ℝ := by
      dsimp only [u]; rw [real_inner_smul_left, mul_inv_cancel_left₀ hαpos.ne']
    have hmeas_u : Measurable (fun ω ↦ ⟪u, w n ω⟫_ℝ) :=
      (continuous_const.inner continuous_id).measurable.comp (hw.measurable n)
    have hmem_u := hw.memOrliczPsi_inner n hu_norm
    have hle_u := hw.psiOrliczNorm_inner_le n hu_norm
    have hmean_u : ∫ ω, ⟪u, w n ω⟫_ℝ ∂P = 0 :=
      integral_inner_eq_zero_of_isSubgaussianUnitWeights hw n u
    have hpair_meas : Measurable (fun ω ↦ (w n ω, a n ω)) :=
      (hw.measurable n).prodMk (ha.measurable n)
    have hjoint : P.map (fun ω ↦ (w n ω, a n ω)) = (P.map (w n)).prod (P.map (a n)) :=
      (indepFun_iff_map_prod_eq_prod_map_map (hw.measurable n).aemeasurable
        (ha.measurable n).aemeasurable).mp (ha.indepFun_pair n)
    have : IsProbabilityMeasure (P.map (w n)) :=
      (Measure.isProbabilityMeasure_map_iff (hw.measurable n).aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (P.map (a n)) :=
      (Measure.isProbabilityMeasure_map_iff (ha.measurable n).aemeasurable).mpr inferInstance
    have hint_all : ∀ t : ℝ,
        Integrable (fun ω ↦ Real.exp (t * ((N : ℝ)⁻¹ * a n ω * ⟪α, w n ω⟫_ℝ))) P := by
      intro t
      let s : ℝ := |t| * (N : ℝ)⁻¹ * A * ‖α‖
      have hs : 0 ≤ s := by positivity
      have hint1 : Integrable (fun ω ↦ Real.exp (s * ⟪u, w n ω⟫_ℝ)) P :=
        integrable_exp_mul_of_memOrliczPsi_two hK hmeas_u.aestronglyMeasurable hmem_u hle_u s
      have hint2 : Integrable (fun ω ↦ Real.exp ((-s) * ⟪u, w n ω⟫_ℝ)) P :=
        integrable_exp_mul_of_memOrliczPsi_two hK hmeas_u.aestronglyMeasurable hmem_u hle_u (-s)
      have hmeas_exp : AEStronglyMeasurable
          (fun ω ↦ Real.exp (t * ((N : ℝ)⁻¹ * a n ω * ⟪α, w n ω⟫_ℝ))) P :=
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul ((measurable_const.mul (ha.measurable n)).mul
            ((continuous_const.inner continuous_id).measurable.comp (hw.measurable n))))
          ).aestronglyMeasurable
      refine (hint1.add hint2).mono' hmeas_exp (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      have habs : |t * ((N : ℝ)⁻¹ * a n ω * ⟪α, w n ω⟫_ℝ)| ≤ s * |⟪u, w n ω⟫_ℝ| := by
        rw [hα_inner, abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_pos (inv_pos.mpr hNpos), abs_of_pos hαpos]
        have h1 : |t| * ((N : ℝ)⁻¹ * |a n ω| * (‖α‖ * |⟪u, w n ω⟫_ℝ|)) ≤
            |t| * ((N : ℝ)⁻¹ * A * (‖α‖ * |⟪u, w n ω⟫_ℝ|)) := by
          gcongr
          exact ha.abs_le n ω
        exact h1.trans_eq (by dsimp only [s]; ring)
      have hle_abs : t * ((N : ℝ)⁻¹ * a n ω * ⟪α, w n ω⟫_ℝ) ≤ s * |⟪u, w n ω⟫_ℝ| :=
        (le_abs_self _).trans habs
      rcases le_or_gt 0 ⟪u, w n ω⟫_ℝ with hnn | hneg
      · rw [abs_of_nonneg hnn] at hle_abs
        exact (Real.exp_le_exp.mpr hle_abs).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
      · rw [abs_of_neg hneg] at hle_abs
        have hle' : t * ((N : ℝ)⁻¹ * a n ω * ⟪α, w n ω⟫_ℝ) ≤ (-s) * ⟪u, w n ω⟫_ℝ := by
          linarith
        exact (Real.exp_le_exp.mpr hle').trans (le_add_of_nonneg_left (Real.exp_pos _).le)
    refine ⟨hint_all, fun t ↦ ?_⟩
    rw [mgf]
    let g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
      fun p ↦ Real.exp (t * ((N : ℝ)⁻¹ * p.2 * ⟪α, p.1⟫_ℝ))
    have hg_cont : Continuous g := by
      dsimp only [g]
      exact Real.continuous_exp.comp
        (continuous_const.mul ((continuous_const.mul continuous_snd).mul
          (continuous_const.inner continuous_fst)))
    have hg_int_map : Integrable g (P.map (fun ω ↦ (w n ω, a n ω))) :=
      (integrable_map_measure hg_cont.aestronglyMeasurable hpair_meas.aemeasurable).mpr (hint_all t)
    have hg_int_prod : Integrable g ((P.map (w n)).prod (P.map (a n))) := by
      rwa [← hjoint]
    have hmap_eq : ∫ ω, Real.exp (t * ((N : ℝ)⁻¹ * a n ω * ⟪α, w n ω⟫_ℝ)) ∂P =
        ∫ p, g p ∂(P.map (fun ω ↦ (w n ω, a n ω))) :=
      (integral_map hpair_meas.aemeasurable hg_cont.aestronglyMeasurable).symm
    rw [hmap_eq, hjoint, integral_prod_symm _ hg_int_prod]
    let B : ℝ := Real.exp ((2 * (‖α‖ * A * σW / ((N : ℝ) * Real.sqrt d)) ^ 2) * t ^ 2 / 2)
    have hinner_le : ∀ᵐ c ∂(P.map (a n)), ∫ x, g (x, c) ∂(P.map (w n)) ≤ B := by
      have hae_le : ∀ᵐ c ∂(P.map (a n)), |c| ≤ A :=
        (ae_map_iff (ha.measurable n).aemeasurable
          (measurableSet_le continuous_abs.measurable measurable_const)).mpr
          (Filter.Eventually.of_forall (ha.abs_le n))
      filter_upwards [hae_le] with c hc
      have hcont_x : Continuous (fun x ↦ g (x, c)) :=
        hg_cont.comp (continuous_id.prodMk continuous_const)
      have hmap_w : ∫ x, g (x, c) ∂(P.map (w n)) =
          ∫ ω, Real.exp ((t * (N : ℝ)⁻¹ * c * ‖α‖) * ⟪u, w n ω⟫_ℝ) ∂P := by
        rw [integral_map (hw.measurable n).aemeasurable hcont_x.aestronglyMeasurable]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        dsimp only [g]
        rw [hα_inner]
        congr 1; ring
      rw [hmap_w]
      refine (integral_exp_mul_le_exp_sq_of_memOrliczPsi_two hK hmeas_u.aestronglyMeasurable
        hmem_u hle_u hmean_u (t * (N : ℝ)⁻¹ * c * ‖α‖)).trans ?_
      dsimp only [B]
      refine Real.exp_le_exp.mpr ?_
      have hc2 : c ^ 2 ≤ A ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg c) hc 2
      have hLHS : (t * (N : ℝ)⁻¹ * c * ‖α‖) ^ 2 * (σW / Real.sqrt d) ^ 2 =
          c ^ 2 * (t ^ 2 * (‖α‖ * σW / ((N : ℝ) * Real.sqrt d)) ^ 2) := by
        field_simp [hNpos.ne', hsqdpos.ne']
      have hRHS : 2 * (‖α‖ * A * σW / ((N : ℝ) * Real.sqrt d)) ^ 2 * t ^ 2 / 2 =
          A ^ 2 * (t ^ 2 * (‖α‖ * σW / ((N : ℝ) * Real.sqrt d)) ^ 2) := by
        field_simp [hNpos.ne', hsqdpos.ne']
      rw [hLHS, hRHS]
      exact mul_le_mul_of_nonneg_right hc2 (by positivity)
    have houter_int : Integrable (fun c ↦ ∫ x, g (x, c) ∂(P.map (w n))) (P.map (a n)) :=
      hg_int_prod.integral_prod_right
    calc ∫ c, (∫ x, g (x, c) ∂(P.map (w n))) ∂(P.map (a n))
        ≤ ∫ _, B ∂(P.map (a n)) := integral_mono_ae houter_int (integrable_const B) hinner_le
      _ = B := by simp

/-- Vector sub-Gaussian MGF bound for the weighted average vector `weightedAvgWeight a w`
(`lem:linear app`). -/
theorem hasSubgaussianVectorMGF_weightedAvgWeight {Ω : Type*} [MeasurableSpace Ω]
    {d N : ℕ} (hd : 0 < d) (hN : 0 < N) {P : Measure Ω} [IsProbabilityMeasure P]
    {σW A μa : ℝ} {w : Fin N → Ω → EuclideanSpace ℝ (Fin d)} {a : Fin N → Ω → ℝ}
    (hw : IsSubgaussianUnitWeights P σW w) (ha : IsBoundedTargetCoeffs P A μa w a) :
    HasSubgaussianVectorMGF (weightedAvgWeight a w) 0
      (Real.sqrt 2 * (A * σW / Real.sqrt ((N : ℝ) * (d : ℝ)))) P := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hσW : 0 ≤ σW := hw.sigmaW_nonneg
  have hA : 0 ≤ A := ha.A_nonneg
  rw [hasSubgaussianVectorMGF_iff_hasSubgaussianMGF]
  refine ⟨by positivity, fun α ↦ ?_⟩
  simp only [sub_zero]
  let Z : Fin N → Ω → ℝ := fun n ω ↦ (N : ℝ)⁻¹ * a n ω * ⟪α, w n ω⟫_ℝ
  have hZ_indep : iIndepFun Z P := by
    have hpair := ha.iIndepFun_pair hw.iIndepFun hw.measurable
    let φ : Fin N → EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
      fun _ p ↦ (N : ℝ)⁻¹ * p.2 * ⟪α, p.1⟫_ℝ
    have hφ_meas (n : Fin N) : Measurable (φ n) :=
      (measurable_const.mul measurable_snd).mul
        ((continuous_const.inner continuous_id).measurable.comp measurable_fst)
    exact hpair.comp φ hφ_meas
  let c : ℝ≥0 := ⟨2 * (‖α‖ * A * σW / ((N : ℝ) * Real.sqrt d)) ^ 2, by positivity⟩
  have hZ_sg (n : Fin N) : HasSubgaussianMGF (Z n) c P :=
    hasSubgaussianMGF_term_of_isSubgaussian hd hN hw ha α n
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hZ_indep (s := Finset.univ)
    (fun n _ ↦ hZ_sg n)
  have hsum_eq : (∑ _n : Fin N, c) =
      ⟨‖α‖ ^ 2 * (Real.sqrt 2 * (A * σW / Real.sqrt ((N : ℝ) * (d : ℝ)))) ^ 2,
        by positivity⟩ := by
    apply NNReal.eq
    rw [NNReal.coe_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change (N : ℝ) * (2 * (‖α‖ * A * σW / ((N : ℝ) * Real.sqrt d)) ^ 2) =
      ‖α‖ ^ 2 * (Real.sqrt 2 * (A * σW / Real.sqrt ((N : ℝ) * (d : ℝ)))) ^ 2
    rw [mul_pow, Real.sq_sqrt zero_le_two, div_pow, div_pow,
      show ((N : ℝ) * Real.sqrt d) ^ 2 = (N : ℝ) ^ 2 * Real.sqrt d ^ 2 by ring,
      Real.sq_sqrt hdpos.le, Real.sq_sqrt (by positivity)]
    field_simp [hNpos.ne', hdpos.ne']
  rw [hsum_eq] at hsum
  refine hsum.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [weightedAvgWeight_apply, Z]
  rw [inner_smul_right, inner_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [real_inner_smul_right]; ring

/-- Norm tail bound for the linear cross-correlation term (`lem:linear app`): for `t ≥ 0`,
`P(‖N⁻¹ ∑ n, a n • w n‖ ≥ t A σW / √N) ≤ 2 exp(-t² / 16)`. -/
theorem linear_term_norm_tail {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ} (hd : 0 < d) (hN : 0 < N)
    {P : Measure Ω} [IsProbabilityMeasure P] {σW A μa t : ℝ} (ht : 0 ≤ t)
    {w : Fin N → Ω → EuclideanSpace ℝ (Fin d)} {a : Fin N → Ω → ℝ}
    (hw : IsSubgaussianUnitWeights P σW w) (ha : IsBoundedTargetCoeffs P A μa w a) :
    P.real {ω | t * A * σW / Real.sqrt N ≤ ‖weightedAvgWeight a w ω‖} ≤
      2 * Real.exp (-t ^ 2 / 16) := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hσ_pos : 0 < A * σW / Real.sqrt ((N : ℝ) * (d : ℝ)) := by
    have hApos := ha.A_pos hN
    have hσWpos := hw.sigmaW_pos hd hN
    positivity
  have hmgf := hasSubgaussianVectorMGF_weightedAvgWeight hd hN hw ha
  have htail := measureReal_norm_ge_le_of_hasSubgaussianVectorMGF
    (by simpa [Fintype.card_fin] using Nat.succ_le_of_lt hd) hσ_pos ht hmgf
  have hthresh : Real.sqrt (Fintype.card (Fin d) : ℝ) * t *
      (A * σW / Real.sqrt ((N : ℝ) * (d : ℝ))) = t * A * σW / Real.sqrt N := by
    rw [Fintype.card_fin, Real.sqrt_mul hNpos.le]
    have hsqd : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hdpos).ne'
    have hsqN : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
    field_simp [hsqd, hsqN]
  simpa only [hthresh] using htail

/-- High-probability uniform sphere bound on the linear term (`lem:linear app`): with probability
at least `1 - 2 exp(-t² / 16)`, `|N⁻¹ ∑ n, a n ⟨v, w n⟩| ≤ t A σW / √N` for all unit vectors `v`. -/
theorem linear_term_prob_ge {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ} (hd : 0 < d) (hN : 0 < N)
    {P : Measure Ω} [IsProbabilityMeasure P] {σW A μa t : ℝ} (ht : 0 ≤ t)
    {w : Fin N → Ω → EuclideanSpace ℝ (Fin d)} {a : Fin N → Ω → ℝ}
    (hw : IsSubgaussianUnitWeights P σW w) (ha : IsBoundedTargetCoeffs P A μa w a) :
    1 - 2 * Real.exp (-t ^ 2 / 16) ≤
      P.real {ω | ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
        |(N : ℝ)⁻¹ * ∑ n : Fin N, a n ω * ⟪v, w n ω⟫_ℝ| ≤ t * A * σW / Real.sqrt N} := by
  let R : ℝ := t * A * σW / Real.sqrt N
  have hR : 0 ≤ R := by
    have hA := ha.A_nonneg
    have hσW := hw.sigmaW_nonneg
    positivity
  let G : Set Ω := {ω | ‖weightedAvgWeight a w ω‖ ≤ R}
  have hsub_compl : Gᶜ ⊆ {ω | R ≤ ‖weightedAvgWeight a w ω‖} := fun ω hω ↦ by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, G, not_le] at hω
    exact hω.le
  have htail : P.real Gᶜ ≤ 2 * Real.exp (-t ^ 2 / 16) :=
    (measureReal_mono hsub_compl).trans (linear_term_norm_tail hd hN ht hw ha)
  have hunion : (1 : ℝ) ≤ P.real G + P.real Gᶜ := by
    have h := measureReal_union_le (μ := P) G Gᶜ
    rwa [Set.union_compl_self, probReal_univ] at h
  have hG_prob : 1 - 2 * Real.exp (-t ^ 2 / 16) ≤ P.real G := by linarith
  have hG_eq : G = {ω | ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
      |(N : ℝ)⁻¹ * ∑ n : Fin N, a n ω * ⟪v, w n ω⟫_ℝ| ≤ R} := by
    ext ω
    simp only [Set.mem_ofPred_eq, G, weightedAvgWeight_apply]
    exact (forall_sphere_abs_avg_inner_le_iff (fun n ↦ a n ω) (fun n ↦ w n ω) hR).symm
  rwa [← hG_eq]

/-- Sphere-supremum high-probability bound on the linear term (`lem:linear app`): with probability
at least `1 - 2 exp(-t² / 16)`, `sup_{v ∈ S^{d-1}} |N⁻¹ ∑ n, a n ⟨v, w n⟩| ≤ t A σW / √N`. -/
theorem linear_term_sSup_prob_ge {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ}
    (hd : 0 < d) (hN : 0 < N) {P : Measure Ω} [IsProbabilityMeasure P] {σW A μa t : ℝ} (ht : 0 ≤ t)
    {w : Fin N → Ω → EuclideanSpace ℝ (Fin d)} {a : Fin N → Ω → ℝ}
    (hw : IsSubgaussianUnitWeights P σW w) (ha : IsBoundedTargetCoeffs P A μa w a) :
    1 - 2 * Real.exp (-t ^ 2 / 16) ≤
      P.real {ω | sSup ((fun v : EuclideanSpace ℝ (Fin d) ↦
          |(N : ℝ)⁻¹ * ∑ n : Fin N, a n ω * ⟪v, w n ω⟫_ℝ|) '' Metric.sphere 0 1) ≤
        t * A * σW / Real.sqrt N} := by
  have hprob := linear_term_prob_ge hd hN ht hw ha
  have hR : 0 ≤ t * A * σW / Real.sqrt N := by
    have hA := ha.A_nonneg
    have hσW := hw.sigmaW_nonneg
    positivity
  refine hprob.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [sSup_abs_avg_inner_eq_norm hd]
  exact (forall_sphere_abs_avg_inner_le_iff (fun n ↦ a n ω) (fun n ↦ w n ω) hR).mp hω

end LinearTerm

/-! ### Controlling the Quadratic Term -/

section QuadraticTerm

/-- Deterministic upper bound on the quadratic term: since `|a n| ≤ A` and `‖w n‖ = 1`,
`N⁻¹ ∑ n, |a n| ⟨v, w n⟩² ≤ A` for every unit vector `v`. -/
theorem quadratic_term_deterministic_le {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ} (hN : 0 < N)
    {P : Measure Ω} {σW A μa : ℝ} {w : Fin N → Ω → EuclideanSpace ℝ (Fin d)} {a : Fin N → Ω → ℝ}
    (hw : IsSubgaussianUnitWeights P σW w) (ha : IsBoundedTargetCoeffs P A μa w a)
    (ω : Ω) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    (N : ℝ)⁻¹ * ∑ n : Fin N, |a n ω| * ⟪v, w n ω⟫_ℝ ^ 2 ≤ A := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hterm (n : Fin N) : |a n ω| * ⟪v, w n ω⟫_ℝ ^ 2 ≤ A := by
    have hinner : |⟪v, w n ω⟫_ℝ| ≤ 1 := by
      calc |⟪v, w n ω⟫_ℝ| ≤ ‖v‖ * ‖w n ω‖ := abs_real_inner_le_norm v (w n ω)
        _ = 1 := by rw [hv, hw.norm_eq_one n ω, mul_one]
    have hsq : ⟪v, w n ω⟫_ℝ ^ 2 ≤ 1 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hinner 2
    calc |a n ω| * ⟪v, w n ω⟫_ℝ ^ 2 ≤ A * 1 :=
          mul_le_mul (ha.abs_le n ω) hsq (sq_nonneg _) ha.A_nonneg
      _ = A := mul_one A
  calc (N : ℝ)⁻¹ * ∑ n : Fin N, |a n ω| * ⟪v, w n ω⟫_ℝ ^ 2
      ≤ (N : ℝ)⁻¹ * ∑ _n : Fin N, A :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hterm n) (inv_nonneg.mpr hNpos.le)
    _ = A := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ hNpos.ne']

/-- Repaired quadratic-term concentration bound (`lem:sum squared`, explicit universal constant
`C = 288`): with probability at least `1 - 2 exp(-d)`,
`N⁻¹ ∑ n, |a n| ⟨v, w n⟩² ≤ 288 A σW² (d⁻¹ + N⁻¹ + (√(N d))⁻¹)` for all unit vectors `v`. -/
theorem quadratic_term_prob_ge {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ} (hd : 0 < d) (hN : 0 < N)
    {P : Measure Ω} [IsProbabilityMeasure P] {σW A μa : ℝ}
    {w : Fin N → Ω → EuclideanSpace ℝ (Fin d)} {a : Fin N → Ω → ℝ}
    (hw : IsSubgaussianUnitWeights P σW w) (ha : IsBoundedTargetCoeffs P A μa w a) :
    1 - 2 * Real.exp (-(d : ℝ)) ≤
      P.real {ω | ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
        (N : ℝ)⁻¹ * ∑ n : Fin N, |a n ω| * ⟪v, w n ω⟫_ℝ ^ 2 ≤
          288 * A * σW ^ 2 * ((d : ℝ)⁻¹ + (N : ℝ)⁻¹ + (Real.sqrt ((N : ℝ) * (d : ℝ)))⁻¹)} := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hK : 0 ≤ σW / Real.sqrt d := div_nonneg hw.sigmaW_nonneg (Real.sqrt_nonneg _)
  have hquad := subgaussian_sampleSecondMoment_quadForm_prob_ge hN hd hK hw.iIndepFun
    (fun n ↦ (hw.measurable n).aestronglyMeasurable)
    (fun n u hu ↦ ⟨hw.memOrliczPsi_inner n hu, hw.psiOrliczNorm_inner_le n hu⟩)
  refine hquad.trans (measureReal_mono (fun ω hω v hv ↦ ?_))
  simp only [Set.mem_ofPred_eq] at hω
  have h1 : (N : ℝ)⁻¹ * ∑ n : Fin N, |a n ω| * ⟪v, w n ω⟫_ℝ ^ 2 ≤
      A * ((N : ℝ)⁻¹ * ∑ n : Fin N, ⟪v, w n ω⟫_ℝ ^ 2) := by
    calc (N : ℝ)⁻¹ * ∑ n : Fin N, |a n ω| * ⟪v, w n ω⟫_ℝ ^ 2
        ≤ (N : ℝ)⁻¹ * ∑ n : Fin N, A * ⟪v, w n ω⟫_ℝ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_right (ha.abs_le n ω) (sq_nonneg _))
            (inv_nonneg.mpr hNpos.le)
      _ = A * ((N : ℝ)⁻¹ * ∑ n : Fin N, ⟪v, w n ω⟫_ℝ ^ 2) := by
          rw [← Finset.mul_sum]; ring
  have h2 := mul_le_mul_of_nonneg_left (hω v hv) ha.A_nonneg
  refine h1.trans (h2.trans_eq ?_)
  have hsqrt_div : Real.sqrt ((d : ℝ) / (N : ℝ)) = Real.sqrt d / Real.sqrt N :=
    Real.sqrt_div hdpos.le N
  have hsqrt_mul : Real.sqrt ((N : ℝ) * (d : ℝ)) = Real.sqrt N * Real.sqrt d :=
    Real.sqrt_mul hNpos.le d
  have hsqN : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
  rw [hsqrt_div, hsqrt_mul, div_pow, Real.sq_sqrt hdpos.le]
  calc A * (288 * (σW ^ 2 / (d : ℝ)) * (1 + Real.sqrt d / Real.sqrt N + (d : ℝ) / (N : ℝ)))
      = 288 * A * σW ^ 2 *
          ((d : ℝ)⁻¹ + (Real.sqrt d / Real.sqrt N) / (d : ℝ) +
            ((d : ℝ) / (N : ℝ)) / (d : ℝ)) := by ring
    _ = 288 * A * σW ^ 2 * ((d : ℝ)⁻¹ + (N : ℝ)⁻¹ + (Real.sqrt N * Real.sqrt d)⁻¹) := by
        congr 1
        have hmid : (Real.sqrt d / Real.sqrt N) / (d : ℝ) = (Real.sqrt N * Real.sqrt d)⁻¹ := by
          have hmul :
              (Real.sqrt d / Real.sqrt N) / (d : ℝ) * (Real.sqrt N * Real.sqrt d) = 1 := by
            calc (Real.sqrt d / Real.sqrt N) / (d : ℝ) * (Real.sqrt N * Real.sqrt d)
                = ((Real.sqrt d * Real.sqrt d) / (d : ℝ)) *
                    (Real.sqrt N / Real.sqrt N) := by ring
              _ = 1 := by
                  rw [Real.mul_self_sqrt hdpos.le, div_self hdpos.ne', div_self hsqN, mul_one]
          exact eq_inv_of_mul_eq_one_left hmul
        have hlast : ((d : ℝ) / (N : ℝ)) / (d : ℝ) = (N : ℝ)⁻¹ := by
          field_simp [hdpos.ne', hNpos.ne']
        rw [hmid, hlast]; ring

/-- Repaired quadratic-term concentration bound (`lem:sum squared`, existential universal constant
`C > 0`). -/
theorem exists_quadratic_term_prob_ge :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ}, 0 < d → 0 < N →
        ∀ {P : Measure Ω} [IsProbabilityMeasure P] {σW A μa : ℝ}
          {w : Fin N → Ω → EuclideanSpace ℝ (Fin d)} {a : Fin N → Ω → ℝ},
          IsSubgaussianUnitWeights P σW w → IsBoundedTargetCoeffs P A μa w a →
          1 - 2 * Real.exp (-(d : ℝ)) ≤
            P.real {ω | ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
              (N : ℝ)⁻¹ * ∑ n : Fin N, |a n ω| * ⟪v, w n ω⟫_ℝ ^ 2 ≤
                C * A * σW ^ 2 *
                  ((d : ℝ)⁻¹ + (N : ℝ)⁻¹ + (Real.sqrt ((N : ℝ) * (d : ℝ)))⁻¹)} := by
  refine ⟨288, by norm_num, ?_⟩
  intro Ω _ d N hd hN P _ σW A μa w a hw ha
  exact quadratic_term_prob_ge hd hN hw ha

private lemma one_le_sq_sigmaW {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ}
    (hd : 0 < d) (hN : 0 < N) {P : Measure Ω} [IsProbabilityMeasure P] {σW : ℝ}
    {w : Fin N → Ω → EuclideanSpace ℝ (Fin d)} (hw : IsSubgaussianUnitWeights P σW w) :
    1 ≤ σW ^ 2 := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let n₀ : Fin N := ⟨0, hN⟩
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i 1
  have he_norm (i : Fin d) : ‖e i‖ = 1 := by simp [e]
  have hint_i (i : Fin d) : Integrable (fun ω ↦ ⟪e i, w n₀ ω⟫_ℝ ^ 2) P := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ ⟪e i, w n₀ ω⟫_ℝ) P :=
      ((continuous_const.inner continuous_id).measurable.comp
        (hw.measurable n₀)).aestronglyMeasurable
    exact (memLp_two_of_memOrliczPsi_two hmeas
      (hw.memOrliczPsi_inner n₀ (he_norm i))).integrable_sq
  have hsum_one (ω : Ω) : ∑ i : Fin d, ⟪e i, w n₀ ω⟫_ℝ ^ 2 = 1 := by
    have h1 := congrArg (· ^ 2) (hw.norm_eq_one n₀ ω)
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [e, EuclideanSpace.inner_single_left, Real.norm_eq_abs, sq_abs] using h1
  have hK : 0 ≤ σW / Real.sqrt d := div_nonneg hw.sigmaW_nonneg (Real.sqrt_nonneg _)
  have hcoord_le (i : Fin d) : ∫ ω, ⟪e i, w n₀ ω⟫_ℝ ^ 2 ∂P ≤ (σW / Real.sqrt d) ^ 2 := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ ⟪e i, w n₀ ω⟫_ℝ) P :=
      ((continuous_const.inner continuous_id).measurable.comp
        (hw.measurable n₀)).aestronglyMeasurable
    exact integral_sq_le_sq_of_memOrliczPsi hK hmeas (hw.memOrliczPsi_inner n₀ (he_norm i))
      (hw.psiOrliczNorm_inner_le n₀ (he_norm i))
  calc (1 : ℝ) = ∫ ω, (1 : ℝ) ∂P := by simp
    _ = ∫ ω, ∑ i : Fin d, ⟪e i, w n₀ ω⟫_ℝ ^ 2 ∂P := by simp_rw [hsum_one]
    _ = ∑ i : Fin d, ∫ ω, ⟪e i, w n₀ ω⟫_ℝ ^ 2 ∂P := integral_finsetSum _ fun i _ ↦ hint_i i
    _ ≤ ∑ _i : Fin d, (σW / Real.sqrt d) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord_le i
    _ = (d : ℝ) * (σW / Real.sqrt d) ^ 2 := by simp
    _ = σW ^ 2 := by rw [div_pow, Real.sq_sqrt hdpos.le]; field_simp [hdpos.ne']

/-- Fixed-`σ_W` corollary (`lem:sum squared`, `eq:sum squared`): with the `σ_W`-dependent constant
`C(σ_W) = 288 σ_W²` (independent of `d`, `N`, `A`, `μ_a`), the printed formula
`C(σ_W) A (σ_W² / d + N⁻¹ + (√(N d))⁻¹)` holds with probability at least `1 - 2 exp(-d)`. -/
theorem quadratic_term_fixed_sigmaW_prob_ge {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ}
    (hd : 0 < d) (hN : 0 < N) {P : Measure Ω} [IsProbabilityMeasure P] {σW A μa : ℝ}
    {w : Fin N → Ω → EuclideanSpace ℝ (Fin d)} {a : Fin N → Ω → ℝ}
    (hw : IsSubgaussianUnitWeights P σW w) (ha : IsBoundedTargetCoeffs P A μa w a) :
    1 - 2 * Real.exp (-(d : ℝ)) ≤
      P.real {ω | ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
        (N : ℝ)⁻¹ * ∑ n : Fin N, |a n ω| * ⟪v, w n ω⟫_ℝ ^ 2 ≤
          (288 * σW ^ 2) * A *
            (σW ^ 2 / (d : ℝ) + (N : ℝ)⁻¹ + (Real.sqrt ((N : ℝ) * (d : ℝ)))⁻¹)} := by
  have h1 := one_le_sq_sigmaW hd hN hw
  refine (quadratic_term_prob_ge hd hN hw ha).trans (measureReal_mono fun ω hω v hv ↦ ?_)
  refine (hω v hv).trans ?_
  have hd_nn : 0 ≤ (d : ℝ)⁻¹ := by positivity
  have hterm : (d : ℝ)⁻¹ ≤ σW ^ 2 / (d : ℝ) := by
    rw [div_eq_mul_inv]
    exact le_mul_of_one_le_left hd_nn h1
  have hsum : (d : ℝ)⁻¹ + (N : ℝ)⁻¹ + (Real.sqrt ((N : ℝ) * (d : ℝ)))⁻¹ ≤
      σW ^ 2 / (d : ℝ) + (N : ℝ)⁻¹ + (Real.sqrt ((N : ℝ) * (d : ℝ)))⁻¹ := by linarith
  have hpref : 0 ≤ 288 * A * σW ^ 2 := by have hA := ha.A_nonneg; positivity
  calc 288 * A * σW ^ 2 * ((d : ℝ)⁻¹ + (N : ℝ)⁻¹ + (Real.sqrt ((N : ℝ) * (d : ℝ)))⁻¹)
      ≤ 288 * A * σW ^ 2 *
          (σW ^ 2 / (d : ℝ) + (N : ℝ)⁻¹ + (Real.sqrt ((N : ℝ) * (d : ℝ)))⁻¹) :=
        mul_le_mul_of_nonneg_left hsum hpref
    _ = (288 * σW ^ 2) * A *
          (σW ^ 2 / (d : ℝ) + (N : ℝ)⁻¹ + (Real.sqrt ((N : ℝ) * (d : ℝ)))⁻¹) := by ring

/-- The image of the quadratic term over the unit sphere is bounded above whenever the weight
vectors have unit norm. -/
theorem bddAbove_quadratic_term_image {d N : ℕ} (a : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) (hw : ∀ n : Fin N, ‖w n‖ = 1) :
    BddAbove ((fun v : EuclideanSpace ℝ (Fin d) ↦
      (N : ℝ)⁻¹ * ∑ n : Fin N, |a n| * ⟪v, w n⟫_ℝ ^ 2) '' Metric.sphere 0 1) := by
  refine ⟨(N : ℝ)⁻¹ * ∑ n : Fin N, |a n|, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have hv1 : ‖v‖ = 1 := by simpa [Metric.mem_sphere] using hv
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg N))
  have hinner : |⟪v, w n⟫_ℝ| ≤ 1 := by
    calc |⟪v, w n⟫_ℝ| ≤ ‖v‖ * ‖w n‖ := abs_real_inner_le_norm v (w n)
      _ = 1 := by rw [hv1, hw n, mul_one]
  have hsq : ⟪v, w n⟫_ℝ ^ 2 ≤ 1 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hinner 2
  calc |a n| * ⟪v, w n⟫_ℝ ^ 2 ≤ |a n| * 1 := mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
    _ = |a n| := mul_one _

/-- Equivalence between bounding the sphere supremum of the quadratic term by `R` and bounding
the quadratic term uniformly over all unit vectors `v`. -/
theorem sSup_quadratic_term_le_iff {d N : ℕ} (hd : 0 < d) (a : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) (hw : ∀ n : Fin N, ‖w n‖ = 1) (R : ℝ) :
    sSup ((fun v : EuclideanSpace ℝ (Fin d) ↦
        (N : ℝ)⁻¹ * ∑ n : Fin N, |a n| * ⟪v, w n⟫_ℝ ^ 2) '' Metric.sphere 0 1) ≤ R ↔
      ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
        (N : ℝ)⁻¹ * ∑ n : Fin N, |a n| * ⟪v, w n⟫_ℝ ^ 2 ≤ R := by
  have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty :=
    ⟨EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), by simp⟩
  rw [csSup_le_iff (bddAbove_quadratic_term_image a w hw) (hne.image _)]
  constructor
  · intro h v hv
    exact h _ ⟨v, by simpa [Metric.mem_sphere] using hv, rfl⟩
  · rintro h _ ⟨v, hv, rfl⟩
    exact h v (by simpa [Metric.mem_sphere] using hv)

/-- Sphere-supremum form of the repaired quadratic-term concentration bound (`lem:sum squared`,
explicit universal constant `C = 288`): with probability at least `1 - 2 exp(-d)`,
`sup_{v ∈ S^{d-1}} N⁻¹ ∑ n, |a n| ⟨v, w n⟩² ≤ 288 A σW² (d⁻¹ + N⁻¹ + (√(N d))⁻¹)`. -/
theorem quadratic_term_sSup_prob_ge {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ}
    (hd : 0 < d) (hN : 0 < N) {P : Measure Ω} [IsProbabilityMeasure P] {σW A μa : ℝ}
    {w : Fin N → Ω → EuclideanSpace ℝ (Fin d)} {a : Fin N → Ω → ℝ}
    (hw : IsSubgaussianUnitWeights P σW w) (ha : IsBoundedTargetCoeffs P A μa w a) :
    1 - 2 * Real.exp (-(d : ℝ)) ≤
      P.real {ω | sSup ((fun v : EuclideanSpace ℝ (Fin d) ↦
          (N : ℝ)⁻¹ * ∑ n : Fin N, |a n ω| * ⟪v, w n ω⟫_ℝ ^ 2) '' Metric.sphere 0 1) ≤
        288 * A * σW ^ 2 * ((d : ℝ)⁻¹ + (N : ℝ)⁻¹ + (Real.sqrt ((N : ℝ) * (d : ℝ)))⁻¹)} := by
  refine (quadratic_term_prob_ge hd hN hw ha).trans (measureReal_mono fun ω hω ↦ ?_)
  exact (sSup_quadratic_term_le_iff hd (fun n ↦ a n ω) (fun n ↦ w n ω)
    (fun n ↦ hw.norm_eq_one n ω) _).mpr hω

/-- Sphere-supremum form of the repaired quadratic-term concentration bound (`lem:sum squared`,
existential universal constant `C > 0`). -/
theorem exists_quadratic_term_sSup_prob_ge :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ}, 0 < d → 0 < N →
        ∀ {P : Measure Ω} [IsProbabilityMeasure P] {σW A μa : ℝ}
          {w : Fin N → Ω → EuclideanSpace ℝ (Fin d)} {a : Fin N → Ω → ℝ},
          IsSubgaussianUnitWeights P σW w → IsBoundedTargetCoeffs P A μa w a →
          1 - 2 * Real.exp (-(d : ℝ)) ≤
            P.real {ω | sSup ((fun v : EuclideanSpace ℝ (Fin d) ↦
                (N : ℝ)⁻¹ * ∑ n : Fin N, |a n ω| * ⟪v, w n ω⟫_ℝ ^ 2) '' Metric.sphere 0 1) ≤
              C * A * σW ^ 2 *
                ((d : ℝ)⁻¹ + (N : ℝ)⁻¹ + (Real.sqrt ((N : ℝ) * (d : ℝ)))⁻¹)} := by
  refine ⟨288, by norm_num, ?_⟩
  intro Ω _ d N hd hN P _ σW A μa w a hw ha
  exact quadratic_term_sSup_prob_ge hd hN hw ha

/-- Sphere-supremum form of the fixed-`σ_W` corollary (`lem:sum squared`, `eq:sum squared`): with
the `σ_W`-dependent constant `C(σ_W) = 288 σ_W²` (independent of `d`, `N`, `A`, `μ_a`),
`sup_{v ∈ S^{d-1}} N⁻¹ ∑ n, |a n| ⟨v, w n⟩² ≤ C(σ_W) A (σ_W² / d + N⁻¹ + (√(N d))⁻¹)` holds with
probability at least `1 - 2 exp(-d)`. -/
theorem quadratic_term_fixed_sigmaW_sSup_prob_ge {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ}
    (hd : 0 < d) (hN : 0 < N) {P : Measure Ω} [IsProbabilityMeasure P] {σW A μa : ℝ}
    {w : Fin N → Ω → EuclideanSpace ℝ (Fin d)} {a : Fin N → Ω → ℝ}
    (hw : IsSubgaussianUnitWeights P σW w) (ha : IsBoundedTargetCoeffs P A μa w a) :
    1 - 2 * Real.exp (-(d : ℝ)) ≤
      P.real {ω | sSup ((fun v : EuclideanSpace ℝ (Fin d) ↦
          (N : ℝ)⁻¹ * ∑ n : Fin N, |a n ω| * ⟪v, w n ω⟫_ℝ ^ 2) '' Metric.sphere 0 1) ≤
        (288 * σW ^ 2) * A *
          (σW ^ 2 / (d : ℝ) + (N : ℝ)⁻¹ + (Real.sqrt ((N : ℝ) * (d : ℝ)))⁻¹)} := by
  refine (quadratic_term_fixed_sigmaW_prob_ge hd hN hw ha).trans (measureReal_mono fun ω hω ↦ ?_)
  exact (sSup_quadratic_term_le_iff hd (fun n ↦ a n ω) (fun n ↦ w n ω)
    (fun n ↦ hw.norm_eq_one n ω) _).mpr hω

/-! #### Counterexample to the Literal Universal-Constant Quadratic-Term Bound -/

private def spikeAxisWeight (d : ℕ) (p : ℝ) (x : Fin d × Bool) : ℝ :=
  if x.1.val = 0 then p / 2 else (1 - p) / (2 * ((d : ℝ) - 1))

private lemma spikeAxisWeight_nonneg {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : Fin d × Bool) : 0 ≤ spikeAxisWeight d p x := by
  dsimp only [spikeAxisWeight]
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  split_ifs <;> positivity

private lemma sum_spikeAxisWeight {d : ℕ} (hd : 2 ≤ d) (p : ℝ) :
    ∑ x : Fin d × Bool, spikeAxisWeight d p x = 1 := by
  have hd0 : 0 < d := by omega
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  rw [Fintype.sum_prod_type]
  have hinner (i : Fin d) : ∑ b : Bool, spikeAxisWeight d p (i, b) =
      if i.val = 0 then p else (1 - p) / ((d : ℝ) - 1) := by
    rw [Fintype.sum_bool]
    dsimp only [spikeAxisWeight]
    split_ifs
    · ring
    · field_simp [hd1]; ring
  simp_rw [hinner]
  let i0 : Fin d := ⟨0, hd0⟩
  have hsplit : ∑ i : Fin d, (if i.val = 0 then p else (1 - p) / ((d : ℝ) - 1)) =
      p + ∑ i ∈ Finset.univ.erase i0, ((1 - p) / ((d : ℝ) - 1)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    simp only [i0, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)
    simp [hne]
  rw [hsplit, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ d),
    Nat.cast_one]
  field_simp [hd1]
  ring

private def spikeAxisLaw (d : ℕ) (p : ℝ) : Measure (Fin d × Bool) :=
  ∑ x : Fin d × Bool, ENNReal.ofReal (spikeAxisWeight d p x) • Measure.dirac x

private lemma spikeAxisLaw_apply (d : ℕ) (p : ℝ) (s : Set (Fin d × Bool)) :
    spikeAxisLaw d p s = ∑ x : Fin d × Bool,
      ENNReal.ofReal (spikeAxisWeight d p x) * s.indicator 1 x := by
  have hsum : ∀ t : Finset (Fin d × Bool),
      (∑ x ∈ t, ENNReal.ofReal (spikeAxisWeight d p x) • Measure.dirac x) s =
        ∑ x ∈ t, ENNReal.ofReal (spikeAxisWeight d p x) * s.indicator 1 x := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih,
        smul_apply, Measure.dirac_apply' _ (MeasurableSet.of_discrete (s := s)),
        smul_eq_mul]
  exact hsum Finset.univ

private lemma isProbabilityMeasure_spikeAxisLaw {d : ℕ} (hd : 2 ≤ d) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : IsProbabilityMeasure (spikeAxisLaw d p) := by
  refine ⟨?_⟩
  rw [spikeAxisLaw_apply]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ spikeAxisWeight_nonneg hd hp0 hp1 x),
    sum_spikeAxisWeight hd p, ENNReal.ofReal_one]

private def spikeAxisVec (d : ℕ) (x : Fin d × Bool) : EuclideanSpace ℝ (Fin d) :=
  (if x.2 then (1 : ℝ) else (-1 : ℝ)) • EuclideanSpace.single x.1 1

private lemma norm_spikeAxisVec (d : ℕ) (x : Fin d × Bool) : ‖spikeAxisVec d x‖ = 1 := by
  dsimp only [spikeAxisVec]
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one]
  cases x.2 <;> norm_num

private lemma integral_spikeAxisLaw {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Fin d × Bool → E) :
    ∫ x, f x ∂(spikeAxisLaw d p) = ∑ x : Fin d × Bool, spikeAxisWeight d p x • f x := by
  have hfin (x : Fin d × Bool) (_hx : x ∈ Finset.univ) :
      Integrable f (ENNReal.ofReal (spikeAxisWeight d p x) • Measure.dirac x) := by
    have : IsFiniteMeasure (ENNReal.ofReal (spikeAxisWeight d p x) • Measure.dirac x) := by
      refine ⟨?_⟩
      simp [smul_eq_mul]
    exact Integrable.of_finite
  simp only [spikeAxisLaw]
  rw [integral_finsetSum_measure hfin]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (spikeAxisWeight_nonneg hd hp0 hp1 x)]

private lemma lintegral_spikeAxisLaw {d : ℕ} (p : ℝ) (f : Fin d × Bool → ℝ≥0∞) :
    ∫⁻ x, f x ∂(spikeAxisLaw d p) =
      ∑ x : Fin d × Bool, ENNReal.ofReal (spikeAxisWeight d p x) * f x := by
  simp only [spikeAxisLaw]
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

private lemma exp_sub_one_le_mul_of_mem_Icc {c t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (t / c ^ 2) - 1 ≤ t * (Real.exp (1 / c ^ 2) - 1) := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 / c ^ 2))
    (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
  simp only [smul_eq_mul, mul_zero, Real.exp_zero, mul_one, zero_add] at h
  rw [show t * (1 / c ^ 2) = t / c ^ 2 by ring] at h
  linarith

private lemma psiOrliczNorm_inner_spikeAxisVec_le {d : ℕ} (hd : 2 ≤ d) {p c : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hd_inv : ((d : ℝ) - 1)⁻¹ ≤ p) (hc : 0 < c)
    (hc_bound : Real.exp (1 / c ^ 2) - 1 ≤ (2 * p)⁻¹) (u : EuclideanSpace ℝ (Fin d))
    (hu : ‖u‖ = 1) :
    MemOrliczPsi 2 (fun x ↦ ⟪u, spikeAxisVec d x⟫_ℝ) (spikeAxisLaw d p) ∧
      psiOrliczNorm 2 (fun x ↦ ⟪u, spikeAxisVec d x⟫_ℝ) (spikeAxisLaw d p) ≤ c := by
  have hd0 : 0 < d := by omega
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have : IsProbabilityMeasure (spikeAxisLaw d p) :=
    isProbabilityMeasure_spikeAxisLaw hd hp0.le hp1
  let cNN : ℝ≥0 := ⟨c, hc.le⟩
  have hlint : ∫⁻ x, ENNReal.ofReal (psiOrlicz 2 (|⟪u, spikeAxisVec d x⟫_ℝ| / c))
      ∂(spikeAxisLaw d p) ≤ 1 := by
    rw [lintegral_spikeAxisLaw]
    have hterm_eq (x : Fin d × Bool) :
        ENNReal.ofReal (spikeAxisWeight d p x) *
          ENNReal.ofReal (psiOrlicz 2 (|⟪u, spikeAxisVec d x⟫_ℝ| / c)) =
        ENNReal.ofReal (spikeAxisWeight d p x * (Real.exp ((u.ofLp x.1) ^ 2 / c ^ 2) - 1)) := by
      rw [← ENNReal.ofReal_mul (spikeAxisWeight_nonneg hd hp0.le hp1 x)]
      congr 2
      rw [psiOrlicz_def]
      congr 2
      have hinner : |⟪u, spikeAxisVec d x⟫_ℝ| = |u.ofLp x.1| := by
        dsimp only [spikeAxisVec]
        rw [real_inner_smul_right, EuclideanSpace.inner_single_right, one_mul, abs_mul]
        cases x.2 <;> simp
      rw [hinner, Real.rpow_two, div_pow, sq_abs]
    simp_rw [hterm_eq]
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦
      mul_nonneg (spikeAxisWeight_nonneg hd hp0.le hp1 x)
        (sub_nonneg.mpr (Real.one_le_exp (by positivity)))]
    refine (ENNReal.ofReal_le_ofReal ?_).trans_eq ENNReal.ofReal_one
    rw [Fintype.sum_prod_type]
    have hbool (i : Fin d) :
        ∑ b : Bool, spikeAxisWeight d p (i, b) * (Real.exp ((u.ofLp i) ^ 2 / c ^ 2) - 1) =
          (if i.val = 0 then p else (1 - p) / ((d : ℝ) - 1)) *
            (Real.exp ((u.ofLp i) ^ 2 / c ^ 2) - 1) := by
      rw [Fintype.sum_bool]
      dsimp only [spikeAxisWeight]
      split_ifs
      · ring
      · field_simp [hd1.ne']; ring
    simp_rw [hbool]
    have hu_sq_sum : ∑ i : Fin d, (u.ofLp i) ^ 2 = 1 := by
      have h1 := congrArg (· ^ 2) hu
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    have hu_sq_le (i : Fin d) : (u.ofLp i) ^ 2 ≤ 1 := by
      rw [← hu_sq_sum]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (u.ofLp j)) (Finset.mem_univ i)
    let i0 : Fin d := ⟨0, hd0⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    simp only [i0, ↓reduceIte]
    have h0_le : p * (Real.exp ((u.ofLp i0) ^ 2 / c ^ 2) - 1) ≤
        p * (Real.exp (1 / c ^ 2) - 1) := by
      refine mul_le_mul_of_nonneg_left ?_ hp0.le
      gcongr
      exact hu_sq_le i0
    have hrest_le : ∑ i ∈ Finset.univ.erase i0,
        (if i.val = 0 then p else (1 - p) / ((d : ℝ) - 1)) *
          (Real.exp ((u.ofLp i) ^ 2 / c ^ 2) - 1) ≤
        ((d : ℝ) - 1)⁻¹ * (Real.exp (1 / c ^ 2) - 1) := by
      have hsum1 : ∑ i ∈ Finset.univ.erase i0,
          (if i.val = 0 then p else (1 - p) / ((d : ℝ) - 1)) *
            (Real.exp ((u.ofLp i) ^ 2 / c ^ 2) - 1) ≤
          ∑ i ∈ Finset.univ.erase i0,
            ((1 - p) / ((d : ℝ) - 1)) * ((u.ofLp i) ^ 2 * (Real.exp (1 / c ^ 2) - 1)) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hne : i.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)
        simp only [hne, ↓reduceIte]
        exact mul_le_mul_of_nonneg_left
          (exp_sub_one_le_mul_of_mem_Icc (sq_nonneg _) (hu_sq_le i))
          (div_nonneg (sub_nonneg.mpr hp1) hd1.le)
      have hsum_u_le : ∑ i ∈ Finset.univ.erase i0, (u.ofLp i) ^ 2 ≤ 1 := by
        rw [← hu_sq_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun j _ _ ↦ sq_nonneg _)
      calc ∑ i ∈ Finset.univ.erase i0,
            (if i.val = 0 then p else (1 - p) / ((d : ℝ) - 1)) *
              (Real.exp ((u.ofLp i) ^ 2 / c ^ 2) - 1)
          ≤ ∑ i ∈ Finset.univ.erase i0,
              ((1 - p) / ((d : ℝ) - 1)) * ((u.ofLp i) ^ 2 * (Real.exp (1 / c ^ 2) - 1)) := hsum1
        _ = ((1 - p) / ((d : ℝ) - 1)) * (Real.exp (1 / c ^ 2) - 1) *
              ∑ i ∈ Finset.univ.erase i0, (u.ofLp i) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ ((1 - p) / ((d : ℝ) - 1)) * (Real.exp (1 / c ^ 2) - 1) * 1 := by
            refine mul_le_mul_of_nonneg_left hsum_u_le ?_
            exact mul_nonneg (div_nonneg (sub_nonneg.mpr hp1) hd1.le)
              (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
        _ ≤ ((d : ℝ) - 1)⁻¹ * (Real.exp (1 / c ^ 2) - 1) := by
            rw [mul_one, div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_right ?_
              (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
            have : (1 - p) * ((d : ℝ) - 1)⁻¹ ≤ 1 * ((d : ℝ) - 1)⁻¹ :=
              mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hd1.le)
            simpa using this
    have hcomb : (p + ((d : ℝ) - 1)⁻¹) * (Real.exp (1 / c ^ 2) - 1) ≤ 1 := by
      calc (p + ((d : ℝ) - 1)⁻¹) * (Real.exp (1 / c ^ 2) - 1)
          ≤ (2 * p) * (2 * p)⁻¹ :=
            mul_le_mul (by linarith) hc_bound
              (sub_nonneg.mpr (Real.one_le_exp (by positivity))) (by positivity)
        _ = 1 := mul_inv_cancel₀ (by positivity)
    linarith
  have he_le : eOrliczPsiNorm 2 (fun x ↦ ⟪u, spikeAxisVec d x⟫_ℝ) (spikeAxisLaw d p) ≤
      (cNN : ℝ≥0∞) :=
    (eOrliczPsiNorm_le_coe_iff zero_lt_two
      (Measurable.of_discrete (f := fun x ↦ ⟪u, spikeAxisVec d x⟫_ℝ)).aestronglyMeasurable
      (show (0 : ℝ≥0) < cNN from hc)).mpr hlint
  refine ⟨?_, ?_⟩
  · rw [memOrliczPsi_iff_lt_top]
    exact he_le.trans_lt ENNReal.coe_lt_top
  · rw [psiOrliczNorm_def]
    exact (ENNReal.toReal_mono ENNReal.coe_ne_top he_le).trans_eq rfl

/-- Refutation of the literal universal-constant quadratic-term bound (`lem:sum squared`,
`eq:sum squared`): no universal constant `C > 0` independent of `(d, N, σ_W)` satisfies
`P(∀ ‖v‖ = 1, N⁻¹ ∑ n, |a n| ⟨v, w n⟩² ≤ C A (σW² / d + N⁻¹ + (√(N d))⁻¹)) ≥ 1 - 2 exp(-d)`
under all standing assumptions `(A-w)` and `(A-a)`. -/
theorem not_exists_universal_const_quadratic_term_as_stated :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {d N : ℕ}, 0 < d → 0 < N →
        ∀ {P : Measure Ω} [IsProbabilityMeasure P] {σW A μa : ℝ}
          {w : Fin N → Ω → EuclideanSpace ℝ (Fin d)} {a : Fin N → Ω → ℝ},
          IsSubgaussianUnitWeights P σW w → IsBoundedTargetCoeffs P A μa w a →
          1 - 2 * Real.exp (-(d : ℝ)) ≤
            P.real {ω | ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
              (N : ℝ)⁻¹ * ∑ n : Fin N, |a n ω| * ⟪v, w n ω⟫_ℝ ^ 2 ≤
                C * A * (σW ^ 2 / (d : ℝ) + (N : ℝ)⁻¹ + (Real.sqrt ((N : ℝ) * (d : ℝ)))⁻¹)} := by
  rintro ⟨C, hC, hclaim⟩
  let N : ℕ := max 1 (Nat.ceil (4 * C))
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hN_ge : 4 * C ≤ (N : ℝ) :=
    (Nat.le_ceil (4 * C)).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (4 * C)))
  have hN_inv : (N : ℝ)⁻¹ ≤ (4 * C)⁻¹ := inv_anti₀ (by positivity) hN_ge
  let p : ℝ := (1 / 2 : ℝ) * Real.exp (-(4 * C + 1))
  have hp_pos : 0 < p := by positivity
  have hp_lt_one : p < 1 := by
    have hexp_lt : Real.exp (-(4 * C + 1)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    dsimp only [p]; linarith
  have hlog_gt : 4 * C + 1 < Real.log (1 + (2 * p)⁻¹) := by
    have h2p : (2 * p)⁻¹ = Real.exp (4 * C + 1) := by
      dsimp only [p]
      rw [show 2 * ((1 / 2 : ℝ) * Real.exp (-(4 * C + 1))) = Real.exp (-(4 * C + 1)) by ring,
        ← Real.exp_neg, neg_neg]
    rw [h2p]
    calc 4 * C + 1 = Real.log (Real.exp (4 * C + 1)) := (Real.log_exp _).symm
      _ < Real.log (1 + Real.exp (4 * C + 1)) := Real.log_lt_log (Real.exp_pos _) (by linarith)
  let c : ℝ := (Real.sqrt (Real.log (1 + (2 * p)⁻¹)))⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hc_sq : c ^ 2 = (Real.log (1 + (2 * p)⁻¹))⁻¹ := by
    dsimp only [c]; rw [inv_pow, Real.sq_sqrt (by linarith)]
  have hc_sq_lt : c ^ 2 < (4 * C)⁻¹ := by
    rw [hc_sq]
    exact inv_strictAnti₀ (by positivity) (by linarith)
  have hc_bound : Real.exp (1 / c ^ 2) - 1 ≤ (2 * p)⁻¹ := by
    rw [one_div, hc_sq, inv_inv, Real.exp_log (by positivity)]
    linarith
  have hpN_pos : 0 < p ^ N := pow_pos hp_pos N
  let d : ℕ := max 2 (max (Nat.ceil p⁻¹ + 1)
    (max (Nat.ceil ((4 * C) ^ 2)) (Nat.ceil (-Real.log (p ^ N / 2)) + 1)))
  have hd_ge2 : 2 ≤ d := le_max_left _ _
  have hd_pos : 0 < d := by omega
  have hd_inv : ((d : ℝ) - 1)⁻¹ ≤ p := by
    have h1 : (Nat.ceil p⁻¹ + 1 : ℕ) ≤ d := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : p⁻¹ ≤ (d : ℝ) - 1 := by
      have h3 : (Nat.ceil p⁻¹ : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast h1
      linarith [Nat.le_ceil p⁻¹]
    exact (inv_anti₀ (inv_pos.mpr hp_pos) h2).trans_eq (inv_inv p)
  have hsqrtNd_inv : (Real.sqrt ((N : ℝ) * (d : ℝ)))⁻¹ ≤ (4 * C)⁻¹ := by
    have h1 : Nat.ceil ((4 * C) ^ 2) ≤ d :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have h2 : (4 * C) ^ 2 ≤ (d : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
    have h3 : (4 * C) ^ 2 ≤ (N : ℝ) * (d : ℝ) := by nlinarith
    have h4 : 4 * C ≤ Real.sqrt ((N : ℝ) * (d : ℝ)) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 * C)]
      exact Real.sqrt_le_sqrt h3
    exact inv_anti₀ (by positivity) h4
  have hexp_lt_pN : 2 * Real.exp (-(d : ℝ)) < p ^ N := by
    have h1 : Nat.ceil (-Real.log (p ^ N / 2)) + 1 ≤ d :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have h2 : -Real.log (p ^ N / 2) < (d : ℝ) := by
      have h3 : (Nat.ceil (-Real.log (p ^ N / 2)) : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast h1
      linarith [Nat.le_ceil (-Real.log (p ^ N / 2))]
    have h3 : Real.exp (-(d : ℝ)) < p ^ N / 2 := by
      rw [← Real.exp_log (show 0 < p ^ N / 2 by positivity)]
      exact Real.exp_lt_exp.mpr (by linarith)
    linarith
  let ν : Measure (Fin d × Bool) := spikeAxisLaw d p
  have : IsProbabilityMeasure ν := isProbabilityMeasure_spikeAxisLaw hd_ge2 hp_pos.le hp_lt_one.le
  let Ω := Fin N → Fin d × Bool
  let P : Measure Ω := Measure.pi (fun _ : Fin N ↦ ν)
  have : IsProbabilityMeasure P := inferInstance
  let σW : ℝ := c * Real.sqrt d
  let w : Fin N → Ω → EuclideanSpace ℝ (Fin d) := fun n ω ↦ spikeAxisVec d (ω n)
  let a : Fin N → Ω → ℝ := fun _ _ ↦ 1
  have hmap_eval (n : Fin N) : P.map (fun ω : Ω ↦ ω n) = ν :=
    (measurePreserving_eval (fun _ : Fin N ↦ ν) n).map_eq
  have hmap_w (n : Fin N) : P.map (w n) = ν.map (spikeAxisVec d) := by
    have hcomp : w n = spikeAxisVec d ∘ (fun ω : Ω ↦ ω n) := rfl
    rw [hcomp, ← Measure.map_map (Measurable.of_discrete (f := spikeAxisVec d))
      (measurable_pi_apply n), hmap_eval n]
  have hw_indep : iIndepFun w P :=
    iIndepFun_pi (μ := fun _ : Fin N ↦ ν) (X := fun _ ↦ spikeAxisVec d)
      (fun _ ↦ (Measurable.of_discrete (f := spikeAxisVec d)).aemeasurable)
  have hw_mean (n : Fin N) : ∫ ω, w n ω ∂P = 0 := by
    have hEq : ∫ ω, w n ω ∂P = ∫ x, spikeAxisVec d x ∂ν := by
      rw [← hmap_eval n, integral_map (measurable_pi_apply n).aemeasurable
        (Measurable.of_discrete (f := spikeAxisVec d)).aestronglyMeasurable]
    rw [hEq]
    dsimp only [ν]
    rw [integral_spikeAxisLaw hd_ge2 hp_pos.le hp_lt_one.le, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Fintype.sum_bool]
    simp only [spikeAxisWeight, spikeAxisVec, Bool.false_eq_true, ↓reduceIte, neg_smul, one_smul,
      smul_neg, add_neg_cancel]
  have hw_dir (n : Fin N) (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) :
      MemOrliczPsi 2 (fun ω ↦ ⟪u, w n ω⟫_ℝ) P ∧
        psiOrliczNorm 2 (fun ω ↦ ⟪u, w n ω⟫_ℝ) P ≤ σW / Real.sqrt d := by
    have hbase := psiOrliczNorm_inner_spikeAxisVec_le hd_ge2 hp_pos hp_lt_one.le hd_inv hc_pos
      hc_bound u hu
    have hσ_eq : σW / Real.sqrt d = c := by
      dsimp only [σW]
      have hsqd : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos)).ne'
      field_simp [hsqd]
    have hnorm_eq : eOrliczPsiNorm 2 (fun ω ↦ ⟪u, w n ω⟫_ℝ) P =
        eOrliczPsiNorm 2 (fun x ↦ ⟪u, spikeAxisVec d x⟫_ℝ) ν := by
      simp only [eOrliczPsiNorm_def]
      refine iInf_congr fun t ↦ iInf_congr fun _ ↦ ?_
      have hle_eq : (∫⁻ ω, ENNReal.ofReal (psiOrlicz 2 (|⟪u, w n ω⟫_ℝ| / (t : ℝ))) ∂P) =
          ∫⁻ x, ENNReal.ofReal (psiOrlicz 2 (|⟪u, spikeAxisVec d x⟫_ℝ| / (t : ℝ))) ∂ν := by
        have hmp := measurePreserving_eval (fun _ : Fin N ↦ ν) n
        exact hmp.lintegral_comp (f := fun x ↦
            ENNReal.ofReal (psiOrlicz 2 (|⟪u, spikeAxisVec d x⟫_ℝ| / (t : ℝ))))
          (Measurable.of_discrete (f := fun x ↦
            ENNReal.ofReal (psiOrlicz 2 (|⟪u, spikeAxisVec d x⟫_ℝ| / (t : ℝ)))))
      rw [hle_eq]
    rw [hσ_eq, memOrliczPsi_iff, psiOrliczNorm_def, hnorm_eq]
    exact ⟨memOrliczPsi_iff.mp hbase.1, hbase.2⟩
  have hw : IsSubgaussianUnitWeights P σW w := by
    rw [isSubgaussianUnitWeights_iff]
    refine ⟨by positivity, hw_indep, fun _ ↦ Measurable.of_discrete,
      fun i j ↦ by rw [hmap_w i, hmap_w j], hw_mean,
      fun n ω ↦ norm_spikeAxisVec d (ω n), hw_dir⟩
  have ha : IsBoundedTargetCoeffs P 1 1 w a := by
    rw [isBoundedTargetCoeffs_iff]
    refine ⟨zero_le_one, one_ne_zero, ?_, ?_, fun _ ↦ measurable_const, fun _ _ ↦ rfl,
      fun _ _ ↦ by simp [a], fun _ ↦ by simp [a]⟩
    · exact iIndepFun_pi (μ := fun _ : Fin N ↦ ν) (X := fun _ _ ↦ (1 : ℝ))
        (fun _ ↦ aemeasurable_const)
    · exact indepFun_const_right (fun ω n ↦ w n ω) (fun _ : Fin N ↦ (1 : ℝ))
  have hbound := hclaim hd_pos hN_pos hw ha
  have hRHS_lt : C * 1 * (σW ^ 2 / (d : ℝ) + (N : ℝ)⁻¹ +
      (Real.sqrt ((N : ℝ) * (d : ℝ)))⁻¹) < 1 := by
    have hσ_sq : σW ^ 2 / (d : ℝ) = c ^ 2 := by
      dsimp only [σW]
      have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd_pos).ne'
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      field_simp [hd_ne]
    rw [hσ_sq, mul_one]
    have hsum_lt : c ^ 2 + (N : ℝ)⁻¹ + (Real.sqrt ((N : ℝ) * (d : ℝ)))⁻¹ <
        3 * (4 * C)⁻¹ := by linarith
    calc C * (c ^ 2 + (N : ℝ)⁻¹ + (Real.sqrt ((N : ℝ) * (d : ℝ)))⁻¹)
        < C * (3 * (4 * C)⁻¹) := mul_lt_mul_of_pos_left hsum_lt hC
      _ = 3 / 4 := by field_simp [hC.ne']
      _ < 1 := by norm_num
  let S0 : Set (Fin d × Bool) := {x | x.1.val = 0}
  let E : Set Ω := Set.univ.pi (fun _ : Fin N ↦ S0)
  have hν_S0 : ν S0 = ENNReal.ofReal p := by
    dsimp only [ν]
    rw [spikeAxisLaw_apply]
    simp only [Set.indicator, Pi.one_apply]
    let i0 : Fin d := ⟨0, hd_pos⟩
    have hsum : ∑ x : Fin d × Bool, ENNReal.ofReal (spikeAxisWeight d p x) *
        (if x ∈ S0 then (1 : ℝ≥0∞) else 0) =
        ENNReal.ofReal (p / 2) + ENNReal.ofReal (p / 2) := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i0]
      · rw [Fintype.sum_bool]
        simp [S0, i0, spikeAxisWeight]
      · intro i _ hi
        have hval : i.val ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
        rw [Fintype.sum_bool]
        simp [S0, hval]
      · intro h; exact absurd (Finset.mem_univ i0) h
    rw [hsum, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have hP_E : P.real E = p ^ N := by
    rw [measureReal_def]
    have hpi : P E = ∏ _n : Fin N, ν S0 := Measure.pi_pi (fun _ : Fin N ↦ ν) (fun _ ↦ S0)
    rw [hpi, hν_S0, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow hp_pos.le, ENNReal.toReal_ofReal hpN_pos.le]
  let G : Set Ω := {ω | ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
      (N : ℝ)⁻¹ * ∑ n : Fin N, |a n ω| * ⟪v, w n ω⟫_ℝ ^ 2 ≤
        C * 1 * (σW ^ 2 / (d : ℝ) + (N : ℝ)⁻¹ + (Real.sqrt ((N : ℝ) * (d : ℝ)))⁻¹)}
  have hdisj : Disjoint G E := by
    rw [Set.disjoint_left]
    intro ω hωG hωE
    let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd_pos⟩ 1
    have he0 : ‖e0‖ = 1 := by simp [e0]
    have hG := hωG e0 he0
    have hterm (n : Fin N) : |a n ω| * ⟪e0, w n ω⟫_ℝ ^ 2 = 1 := by
      have h0 : (ω n).1 = ⟨0, hd_pos⟩ := Fin.ext (hωE n (Set.mem_univ n))
      simp only [a, abs_one, one_mul, w, spikeAxisVec, h0]
      rw [real_inner_smul_right, show ⟪e0, EuclideanSpace.single ⟨0, hd_pos⟩ 1⟫_ℝ = 1 by
        rw [real_inner_self_eq_norm_sq, he0, one_pow], mul_one]
      cases (ω n).2 <;> norm_num
    have hLHS : (N : ℝ)⁻¹ * ∑ n : Fin N, |a n ω| * ⟪e0, w n ω⟫_ℝ ^ 2 = 1 := by
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ (by exact_mod_cast hN_pos.ne' : (N : ℝ) ≠ 0)]
    linarith
  have hG_le : P.real G ≤ 1 - p ^ N := by
    have hsub : G ⊆ Eᶜ := hdisj.subset_compl_right
    have hcompl : P.real Eᶜ = 1 - P.real E := by
      rw [probReal_compl_eq_one_sub (MeasurableSet.of_discrete (s := E))]
    calc P.real G ≤ P.real Eᶜ := measureReal_mono hsub
      _ = 1 - p ^ N := by rw [hcompl, hP_E]
  have hG_ge : 1 - 2 * Real.exp (-(d : ℝ)) ≤ P.real G := hbound
  linarith

/-- Sphere-supremum refutation of the literal universal-constant quadratic-term bound
(`lem:sum squared`, `eq:sum squared`): no universal constant `C > 0` independent of `(d, N, σ_W)`
satisfies
`P(sup_{v ∈ S^{d-1}} N⁻¹ ∑ n, |a n| ⟨v, w n⟩² ≤ C A (σW² / d + N⁻¹ + (√(N d))⁻¹)) ≥ 1 - 2 exp(-d)`
under all standing assumptions `(A-w)` and `(A-a)`. -/
theorem not_exists_universal_const_quadratic_term_sSup_as_stated :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {d N : ℕ}, 0 < d → 0 < N →
        ∀ {P : Measure Ω} [IsProbabilityMeasure P] {σW A μa : ℝ}
          {w : Fin N → Ω → EuclideanSpace ℝ (Fin d)} {a : Fin N → Ω → ℝ},
          IsSubgaussianUnitWeights P σW w → IsBoundedTargetCoeffs P A μa w a →
          1 - 2 * Real.exp (-(d : ℝ)) ≤
            P.real {ω | sSup ((fun v : EuclideanSpace ℝ (Fin d) ↦
                (N : ℝ)⁻¹ * ∑ n : Fin N, |a n ω| * ⟪v, w n ω⟫_ℝ ^ 2) '' Metric.sphere 0 1) ≤
              C * A * (σW ^ 2 / (d : ℝ) + (N : ℝ)⁻¹ + (Real.sqrt ((N : ℝ) * (d : ℝ)))⁻¹)} := by
  rintro ⟨C, hC, hclaim⟩
  refine not_exists_universal_const_quadratic_term_as_stated ⟨C, hC, ?_⟩
  intro Ω _ d N hd hN P _ σW A μa w a hw ha
  refine (hclaim hd hN hw ha).trans (measureReal_mono fun ω hω ↦ ?_)
  exact (sSup_quadratic_term_le_iff hd (fun n ↦ a n ω) (fun n ↦ w n ω)
    (fun n ↦ hw.norm_eq_one n ω) _).mp hω

end QuadraticTerm

end Papers.arxiv_2205_08199

end
