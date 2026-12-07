module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaspard Beugnot, Julien Mairal, Alessandro
   Rudi, "On the Benefits of Large Learning Rates for Kernel Methods", arXiv:2202.13733 (v2),
   https://arxiv.org/abs/2202.13733. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2202_13733.KernelClassification
public import Papers.arxiv_2202_13733.StepSizeBounds
/-!
# Early-Stopping Population Risk Bounds for Large vs. Small Learning Rates
Population risk bounds, target accuracy conditions, the main early-stopping comparison theorem,
Hilbert-norm and RKHS corollaries, and a non-vacuity witness for `arXiv:2202.13733v2`.
## Main declarations
- `sketch_big_lr_bound`, `sketch_small_lr_bound`, `sketch_main_bound`, `TargetAccuracyBound`,
  `targetAccuracyBound_iff`, `targetAccuracyBound_unit_iff`, `cAlpha`, `cAlpha_def`, `cAlpha_self`,
  `cAlpha_denom_ge_half`, `cAlpha_le_three`, `populationLoss_big_lr_le_sharp`,
  `populationLoss_big_lr_le`, `populationLoss_small_lr_ge`, `appendix_main_bound_cAlpha`,
  `empiricalQuadLoss_stoppedEstimator_ge_half`, `benefits_of_large_learning_rates`,
  `benefits_of_large_learning_rates_unit`, `benefits_of_large_learning_rates_stopped`,
  `benefits_of_large_learning_rates_zero_model_error`, `subspaceEigenvalues_of_reducedOp_eq_id`,
  `condNum_of_reducedOp_eq_id`, `populationLoss_id`, `benefit_big_step_subspace_id`,
  `benefit_big_step_hilbert_norm`, `rkhs_excess_risk_big_step_bound`,
  `exists_intended_domain_main_theorem_witness`.
## Source correspondence
- `arXiv:2202.13733v2`, `main.tex` (`\label{thm:informal_intro}`, `\label{asmpt:target}`,
  `\label{eq:asmpt_target_bound}`, `\label{thm:main_body}`, `\label{eq:sketch_proof_big_lr}`,
  `\label{eq:sketch_proof_small_lr}`, `\label{cor:numerical_bound_hilbert_norm}`);
  `sections/new_proof.tex` (`252–357`, `\label{eq:thm_appendix_final_big}`,
  `\label{eq:thm_appendix_final_small}`); `sections/appendix.tex` (`\label{eq:bound_regression}`).

## Formalization notes
1. **Single-mode sketch (`main.tex` lines 409 & 413, `arXiv:2202.13733v2`)**: `sketch_big_lr_bound`
   and `sketch_small_lr_bound` use `α (ς₀ / σ₀)` and `(α / 2) (ς_{n-1} / σ_{n-1})`.
2. **Appendix theorem (`sections/new_proof.tex` Theorem 13 lines 261–357, `arXiv:2202.13733v2`)**:
   `appendix_main_bound_cAlpha` includes `17 (κ_U / κ_T)`, `cAlpha_le_three` gives `c_α ≤ 3`, and
   `populationLoss_big_lr_le_sharp` preserves `34` in `benefits_of_large_learning_rates`. -/
public section
open scoped InnerProductSpace Matrix
namespace Papers.arxiv_2202_13733
open Optimization MeasureTheory
section SketchAndTarget
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {T U : H →L[ℝ]
  H} {H_n : Submodule ℝ H} [FiniteDimensional ℝ H_n] (hT : IsSPD (reducedOp T H_n.subtypeL)) (hU :
  IsSPD (reducedOp U H_n.subtypeL)) {n : ℕ} (hn : Module.finrank ℝ H_n = n) (hn_pos : 0 < n)
private lemma single_mode_quadLoss {θStar θ : H} {c : ℝ} {i : Fin n} (hθ : θ - θStar = c •
    ambientEigenvec T H_n hT hn i) : θ - θStar ∈ H_n ∧ ‖θ - θStar‖ ^ 2 = c ^ 2 ∧ empiricalQuadLoss T
    θStar θ = (1 / 2 : ℝ) * subspaceEigenvalues T H_n hT hn i * c ^ 2  := by
  have hmem := hθ ▸ H_n.smul_mem c (ambientEigenvec_mem T H_n hT hn i)
  refine ⟨hmem, by rw [hθ, norm_smul, norm_ambientEigenvec, mul_one, Real.norm_eq_abs, sq_abs], ?_⟩
  rw [empiricalQuadLoss_eq_sum_eigen T H_n hT hn hmem, Finset.sum_eq_single i]
  · rw [hθ, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, norm_ambientEigenvec]; ring
  · intro j _ hji; rw [hθ, inner_smul_left, conj_trivial, (orthonormal_ambientEigenvec T H_n hT
      hn).2 hji.symm, mul_zero, zero_pow two_ne_zero, mul_zero]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))
/-- Upper population-risk bound when `θ_b - θStar` lies along the leading eigenvector of `T`. -/
theorem sketch_big_lr_bound {θStar θ_b : H} {x α : ℝ} (hθb : θ_b - θStar = x • ambientEigenvec T H_n
    hT hn ⟨0, hn_pos⟩) (hHigh : empiricalQuadLoss T θStar θ_b ≤ α) : populationLoss U θStar θ_b ≤ α
    * (subspaceEigenvalues U H_n hU hn ⟨0, hn_pos⟩ / subspaceEigenvalues T H_n hT hn ⟨0, hn_pos⟩)
    := by
  let σ₀ := subspaceEigenvalues T H_n hT hn ⟨0, hn_pos⟩; let ς₀ := subspaceEigenvalues U H_n hU hn
    ⟨0, hn_pos⟩; obtain ⟨hmem, hnorm, hquad⟩ := single_mode_quadLoss hT hn hθb; have hx : x ^ 2 ≤ 2
    * α / σ₀ := (le_div_iff₀ (subspaceEigenvalues_pos T H_n hT hn _)).mpr (by linarith); have hop :=
    (hnorm ▸ opNormSq_le_first_subspaceEigenvalue U H_n hU hn hn_pos hmem).trans
    (mul_le_mul_of_nonneg_left hx (subspaceEigenvalues_pos U H_n hU hn _).le); rw
    [populationLoss_def]; dsimp only [σ₀, ς₀] at hop ⊢; linarith
    [show ς₀ * (2 * α / σ₀) = 2 * (α * (ς₀ / σ₀)) by ring]
/-- Lower population-risk bound when `θ_s - θStar` lies along the last eigenvector of `T`. -/
theorem sketch_small_lr_bound {θStar θ_s : H} {y α : ℝ} (hθs : θ_s - θStar = y • ambientEigenvec T
    H_n hT hn ⟨n - 1, Nat.sub_lt hn_pos Nat.zero_lt_one⟩) (hLow : α / 2 ≤ empiricalQuadLoss T θStar
    θ_s) : (α / 2) * (subspaceEigenvalues U H_n hU hn ⟨n - 1, Nat.sub_lt hn_pos Nat.zero_lt_one⟩ /
    subspaceEigenvalues T H_n hT hn ⟨n - 1, Nat.sub_lt hn_pos Nat.zero_lt_one⟩) ≤ populationLoss U
    θStar θ_s  := by
  let il : Fin n := ⟨n - 1, Nat.sub_lt hn_pos Nat.zero_lt_one⟩; let σₙ := subspaceEigenvalues T H_n
    hT hn il; let ςₙ := subspaceEigenvalues U H_n hU hn il; obtain ⟨hmem, hnorm, hquad⟩ :=
    single_mode_quadLoss hT hn hθs; have hy : α / σₙ ≤ y ^ 2 := (div_le_iff₀
    (subspaceEigenvalues_pos T H_n hT hn il)).mpr (by dsimp only [σₙ, il]; linarith); have hop :=
    (mul_le_mul_of_nonneg_left hy (subspaceEigenvalues_pos U H_n hU hn il).le).trans (hnorm ▸
    opNormSq_ge_last_subspaceEigenvalue U H_n hU hn hn_pos hmem); rw [populationLoss_def]; dsimp
    only [σₙ, ςₙ, il] at hop ⊢; linarith [show ςₙ * (α / σₙ) = 2 * ((α / 2) * (ςₙ / σₙ)) by ring]
/-- Idealized single-mode bound `R(θ_b) ≤ 2 * (κ_U / κ_T) * R(θ_s)` on `(α / 2, α)` level sets. -/
theorem sketch_main_bound {θStar θ_b θ_s : H} {x y α : ℝ} (hθb : θ_b - θStar = x • ambientEigenvec T
    H_n hT hn ⟨0, hn_pos⟩) (hθs : θ_s - θStar = y • ambientEigenvec T H_n hT hn ⟨n - 1, Nat.sub_lt
    hn_pos Nat.zero_lt_one⟩) (hHigh_b : empiricalQuadLoss T θStar θ_b ≤ α) (hLow_s : α / 2 ≤
    empiricalQuadLoss T θStar θ_s) : populationLoss U θStar θ_b ≤ 2 * (condNum hn_pos
    (subspaceEigenvalues U H_n hU hn) / condNum hn_pos (subspaceEigenvalues T H_n hT hn)) *
    populationLoss U θStar θ_s  := by
  let σ := subspaceEigenvalues T H_n hT hn; let ς := subspaceEigenvalues U H_n hU hn; let i0 : Fin n
    := ⟨0, hn_pos⟩; let il : Fin n := ⟨n - 1, Nat.sub_lt hn_pos Nat.zero_lt_one⟩; have hpT :=
    subspaceEigenvalues_pos T H_n hT hn; have hpU := subspaceEigenvalues_pos U H_n hU hn
  have hid : α * (ς i0 / σ i0) = 2 * (condNum hn_pos ς / condNum hn_pos σ) * ((α / 2) * (ς il / σ
    il)) := by
    rw [condNum_def, condNum_def]; dsimp only [σ, ς, i0, il]; field_simp [(hpT ⟨0, hn_pos⟩).ne',
      (hpT ⟨n - 1, _⟩).ne', (hpU ⟨0, hn_pos⟩).ne', (hpU ⟨n - 1, _⟩).ne']
  have hnn : 0 ≤ 2 * (condNum hn_pos ς / condNum hn_pos σ) := by
    rw [condNum_def, condNum_def]; exact mul_nonneg zero_le_two (div_nonneg (div_pos (hpU _)
      (hpU _)).le (div_pos (hpT _) (hpT _)).le)
  exact (sketch_big_lr_bound hT hU hn hn_pos hθb hHigh_b).trans (hid ▸ mul_le_mul_of_nonneg_left
    (sketch_small_lr_bound hT hU hn hn_pos hθs hLow_s) hnn)
/-- Scale-invariant relative model-error condition `(σ₀ / ς₀) * (R(θStar) / α) ≤ min (1/4) ...`. -/
def TargetAccuracyBound (νStar θStar : H) (α : ℝ) : Prop := (subspaceEigenvalues T H_n hT hn ⟨0,
    hn_pos⟩ / subspaceEigenvalues U H_n hU hn ⟨0, hn_pos⟩) * (populationLoss U νStar θStar / α) ≤
    min (1 / 4 : ℝ) (condNum hn_pos (subspaceEigenvalues T H_n hT hn) / (72 * condNum hn_pos
    (subspaceEigenvalues U H_n hU hn)))
/-- Equivalence unfolding `TargetAccuracyBound`. -/
@[simp, grind =] theorem targetAccuracyBound_iff (νStar θStar : H) (α : ℝ) : TargetAccuracyBound hT
    hU hn hn_pos νStar θStar α ↔ (subspaceEigenvalues T H_n hT hn ⟨0, hn_pos⟩ / subspaceEigenvalues
    U H_n hU hn ⟨0, hn_pos⟩) * (populationLoss U νStar θStar / α) ≤ min (1 / 4 : ℝ) (condNum hn_pos
    (subspaceEigenvalues T H_n hT hn) / (72 * condNum hn_pos (subspaceEigenvalues U H_n hU hn))) :=
    Iff.rfl
/-- Unit-normalized (`σ₀ = 1`, `ς₀ = 1`) form of `TargetAccuracyBound`. -/
theorem targetAccuracyBound_unit_iff (hσ1 : subspaceEigenvalues T H_n hT hn ⟨0, hn_pos⟩ = 1) (hς1 :
    subspaceEigenvalues U H_n hU hn ⟨0, hn_pos⟩ = 1) (νStar θStar : H) (α : ℝ) : TargetAccuracyBound
    hT hU hn hn_pos νStar θStar α ↔ populationLoss U νStar θStar / α ≤ min (1 / 4 : ℝ) (condNum
    hn_pos (subspaceEigenvalues T H_n hT hn) / (72 * condNum hn_pos (subspaceEigenvalues U H_n hU
    hn)))  := by
  rw [targetAccuracyBound_iff, hσ1, hς1, div_one, one_mul]
/-- Model-error inflation factor `c_α` relating large- and small-step population risks. -/
noncomputable def cAlpha (νStar θStar : H) (α : ℝ) : ℝ := let r := populationLoss U νStar θStar / α
    (1 + 2 * (subspaceEigenvalues T H_n hT hn ⟨0, hn_pos⟩ / subspaceEigenvalues U H_n hU hn ⟨0,
    hn_pos⟩) * r) / max 0 (1 - √(18 * (subspaceEigenvalues T H_n hT hn ⟨n - 1, Nat.sub_lt hn_pos
    Nat.zero_lt_one⟩ / subspaceEigenvalues U H_n hU hn ⟨n - 1, Nat.sub_lt hn_pos Nat.zero_lt_one⟩) *
    r))
/-- Definitional unfolding of `cAlpha`. -/
theorem cAlpha_def (νStar θStar : H) (α : ℝ) : cAlpha hT hU hn hn_pos νStar θStar α = (1 + 2 *
    (subspaceEigenvalues T H_n hT hn ⟨0, hn_pos⟩ / subspaceEigenvalues U H_n hU hn ⟨0, hn_pos⟩) *
    (populationLoss U νStar θStar / α)) / max 0 (1 - √(18 * (subspaceEigenvalues T H_n hT hn ⟨n - 1,
    Nat.sub_lt hn_pos Nat.zero_lt_one⟩ / subspaceEigenvalues U H_n hU hn ⟨n - 1, Nat.sub_lt hn_pos
    Nat.zero_lt_one⟩) * (populationLoss U νStar θStar / α)))  := by rfl
/-- Evaluation of `cAlpha` at zero model error (`νStar = θStar`). -/
@[simp] theorem cAlpha_self (θStar : H) (α : ℝ) : cAlpha hT hU hn hn_pos θStar θStar α = 1  := by
  simp [cAlpha_def]
/-- Under `TargetAccuracyBound` and `0 < α`, the denominator of `cAlpha` is at least `1 / 2`. -/
theorem cAlpha_denom_ge_half (hU_pos : U.IsPositive) {νStar θStar : H} {α : ℝ} (hα : 0 < α) (hTarget
    : TargetAccuracyBound hT hU hn hn_pos νStar θStar α) : 1 / 2 ≤ 1 - √(18 * (subspaceEigenvalues T
    H_n hT hn ⟨n - 1, Nat.sub_lt hn_pos Nat.zero_lt_one⟩ / subspaceEigenvalues U H_n hU hn ⟨n - 1,
    Nat.sub_lt hn_pos Nat.zero_lt_one⟩) * (populationLoss U νStar θStar / α))  := by
  let i0 : Fin n := ⟨0, hn_pos⟩; let il : Fin n := ⟨n - 1, Nat.sub_lt hn_pos Nat.zero_lt_one⟩; let σ
    := subspaceEigenvalues T H_n hT hn; let ς := subspaceEigenvalues U H_n hU hn; have hpT :=
    subspaceEigenvalues_pos T H_n hT hn; have hpU := subspaceEigenvalues_pos U H_n hU hn; have hr_nn
    := div_nonneg (populationLoss_nonneg hU_pos νStar θStar) hα.le; let rad := 18 * (σ il / ς il) *
    (populationLoss U νStar θStar / α); have h72 := ((targetAccuracyBound_iff hT hU hn hn_pos νStar
    θStar α).mp hTarget).trans (min_le_right _ _)
  have hm : rad ≤ 1 / 4 := by
    rw [condNum_def, condNum_def] at h72
    have h := mul_le_mul_of_nonneg_left h72 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 18)
      (div_nonneg (div_pos (hpU i0) (hpU il)).le (div_pos (hpT i0) (hpT il)).le))
    dsimp only [rad, σ, ς, i0, il] at h ⊢; refine (le_of_eq_of_le ?_ h).trans_eq ?_
    · field_simp [hα.ne', (hpT ⟨0, hn_pos⟩).ne', (hpT ⟨n - 1, _⟩).ne', (hpU ⟨0, hn_pos⟩).ne', (hpU
        ⟨n - 1, _⟩).ne']
    · field_simp [(hpT ⟨0, hn_pos⟩).ne', (hpT ⟨n - 1, _⟩).ne', (hpU ⟨0, hn_pos⟩).ne', (hpU ⟨n - 1,
        _⟩).ne']; norm_num
  nlinarith [Real.sqrt_nonneg rad, Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 18)
    (div_pos (hpT il) (hpU il)).le) hr_nn)]
/-- Under `TargetAccuracyBound` and `0 < α`, `cAlpha` is at most `3`. -/
theorem cAlpha_le_three (hU_pos : U.IsPositive) {νStar θStar : H} {α : ℝ} (hα : 0 < α) (hTarget :
    TargetAccuracyBound hT hU hn hn_pos νStar θStar α) : cAlpha hT hU hn hn_pos νStar θStar α ≤ 3
    := by
  have hmax := (cAlpha_denom_ge_half hT hU hn hn_pos hU_pos hα hTarget).trans (le_max_right 0 _);
    have hq := ((targetAccuracyBound_iff hT hU hn hn_pos νStar θStar α).mp hTarget).trans
    (min_le_left _ _); rw [cAlpha_def, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hmax)]; linarith
end SketchAndTarget
private lemma le_alpha1_split {n : ℕ} {hn2 : 2 ≤ n} {σ : Fin n → ℝ} {κ η_s η_b : ℝ} {ι : Fin n → ℝ}
    {S α : ℝ} (h : α ≤ alpha1 hn2 σ κ η_s η_b ι S) : α ≤ alpha1Big hn2 σ κ η_b ι S ∧ α ≤ alpha1Small
    hn2 σ κ η_s ι S := ⟨h.trans (alpha1_le_big_and_small hn2 σ κ η_s η_b ι S).1, h.trans
    (alpha1_le_big_and_small hn2 σ κ η_s η_b ι S).2⟩
private lemma mode_residual_le {n : ℕ} {σ ι : Fin n → ℝ} (hpos : ∀ j, 0 < σ j) {η A B K S : ℝ} {i :
    Fin n} {p : Fin n → Prop} [DecidablePred p] (hp : ∀ j, p j ↔ j ≠ i) (hA_eq : attenuation η (σ i)
    = A) (hA_pos : 0 < A) (hA_lt1 : A < 1) (hB_nn : 0 ≤ B) (hB_lt : B < A) (hdom : ∀ j, p j →
    attenuation η (σ j) ≤ B) (hK : 0 < K) (hι : ι i ≠ 0) (hS : S = ∑ j : Fin n, ι j ^ 2) {α : ℝ} (hα
    : α ≤ (1 / 2 : ℝ) * σ i * ι i ^ 2 * Real.exp (-(Real.log (1 / A) / Real.log (A / B)) * Real.log
    ((S / ι i ^ 2) * K))) {t : ℕ} (hHigh : (1 / 2 : ℝ) * ∑ j : Fin n, σ j * gdCoord σ ι η t j ^ 2 ≤
    α) : (1 / 2 : ℝ) * σ i * gdCoord σ ι η t i ^ 2 ≤ α ∧ (∑ j ∈ Finset.univ.filter p, gdCoord σ ι η
    t j ^ 2) / gdCoord σ ι η t i ^ 2 ≤ 1 / K  := by
  have hσi := hpos i; have hι_sq := sq_pos_of_ne_zero hι
  have hmode : (1 / 2 : ℝ) * σ i * gdCoord σ ι η t i ^ 2 ≤ α := by
    linarith [Finset.single_le_sum (fun j _ ↦ mul_nonneg (hpos j).le (sq_nonneg (gdCoord σ ι η t
      j))) (Finset.mem_univ i)]
  refine ⟨hmode, ?_⟩; by_cases hB0 : B = 0
  · have hα0 : α ≤ (1 / 2 : ℝ) * σ i * ι i ^ 2 := (by simpa [hB0] using hα)
    suffices h0 : ∀ j ∈ Finset.univ.filter p, gdCoord σ ι η t j ^ 2 = 0 by
      rw [Finset.sum_eq_zero h0, zero_div]; positivity
    intro j hj; have hjne := (hp j).mp (Finset.mem_filter.mp hj).2; rcases eq_or_ne t 0 with rfl |
      ht
    · have hle : (1 / 2 : ℝ) * ∑ k, σ k * ι k ^ 2 ≤ (1 / 2 : ℝ) * σ i * ι i ^ 2 :=
        (by simpa using hHigh.trans hα0); rw [← Finset.add_sum_erase Finset.univ (fun k ↦ σ k * ι k
        ^ 2) (Finset.mem_univ i)] at hle; have hjle := Finset.single_le_sum (fun k _ ↦ mul_nonneg
        (hpos k).le (sq_nonneg (ι k))) (Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ j⟩); simpa using
        (by nlinarith [hpos j, sq_nonneg (ι j)] : ι j ^ 2 = 0)
    · rw [gdCoord_sq, le_antisymm (hB0 ▸ hdom j ((hp j).mpr hjne)) (attenuation_nonneg _ _),
        zero_pow (by omega), mul_zero]
  · have hB_pos := lt_of_le_of_ne hB_nn (Ne.symm hB0); let E := Real.log ((S / ι i ^ 2) * K); let LA
      := Real.log A; let LB := Real.log (A / B); have hlogA : LA < 0 := Real.log_neg hA_pos hA_lt1;
      have hlogB : 0 < LB := Real.log_pos ((one_lt_div hB_pos).mpr hB_lt)
    have hAE : A ^ (2 * t) ≤ Real.exp (-(Real.log (1 / A) / LB) * E) := by
      have hm := hmode.trans hα; rw [gdCoord_sq, hA_eq] at hm; exact (mul_le_mul_iff_right₀
        (by positivity : 0 < (1 / 2 : ℝ) * σ i * ι i ^ 2)).mp (by linarith)
    have hlog_le : E ≤ Real.log ((A / B) ^ (2 * t)) := by
      have hl := Real.log_le_log (pow_pos hA_pos _) hAE; rw [Real.log_pow, Real.log_exp, one_div,
        Real.log_inv, neg_div, neg_neg, Nat.cast_mul, Nat.cast_ofNat] at hl
      have hm : (-LA) * (E / LB) ≤ (-LA) * (2 * (t : ℝ)) := by
        change 2 * (t : ℝ) * LA ≤ (LA / LB) * E at hl; linarith
          [show (-LA) * (E / LB) = -((LA / LB) * E) by ring]
      rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]; exact (div_le_iff₀ hlogB).mp
        ((mul_le_mul_iff_right₀ (neg_pos.mpr hlogA)).mp hm)
    have hS_pos := hS ▸ hι_sq.trans_le (Finset.single_le_sum (fun j _ ↦ sq_nonneg (ι j))
      (Finset.mem_univ i)); have hpow_ge := (Real.log_le_log_iff (by positivity) (by positivity)).mp
      hlog_le; rw [div_pow, div_mul_eq_mul_div, div_le_div_iff₀ hι_sq (pow_pos hB_pos _)] at hpow_ge
    have hnum : (∑ j ∈ Finset.univ.filter p, gdCoord σ ι η t j ^ 2) ≤ S * B ^ (2 * t) := by
      refine (Finset.sum_le_sum (g := fun j ↦ ι j ^ 2 * B ^ (2 * t)) fun j hj ↦ ?_).trans ?_
      · rw [gdCoord_sq]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (attenuation_nonneg _ _)
          (hdom j (Finset.mem_filter.mp hj).2) _) (sq_nonneg _)
      · rw [← Finset.sum_mul, hS]; exact mul_le_mul_of_nonneg_right
          (Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg (ι j)) (by positivity)
    rw [gdCoord_sq, hA_eq, div_le_div_iff₀ (mul_pos hι_sq (pow_pos hA_pos _)) hK]
    linarith [mul_le_mul_of_nonneg_right hnum hK.le,
      show S * B ^ (2 * t) * K = S * K * B ^ (2 * t) by ring]
private lemma combine_pop_bounds {σ₀ σₙ ς₀ ςₙ Rstar Rb Rs α Cb K : ℝ} (hσ₀ : 0 < σ₀) (hσₙ : 0 < σₙ)
    (hς₀ : 0 < ς₀) (hςₙ : 0 < ςₙ) (hα : 0 < α) (hRstar : 0 ≤ Rstar) (hRs : 0 ≤ Rs) (hCb : 1 ≤ Cb)
    (hK : (10 / 3 : ℝ) * Cb ≤ K) (hDen : 0 < 1 - √(18 * (σₙ / ςₙ) * (Rstar / α))) (hb : Rb ≤ Cb * α
    * (ς₀ / σ₀) + 2 * Rstar) (hs : (3 / 10 : ℝ) * α * (ςₙ / σₙ) * (1 - √(18 * (σₙ / ςₙ) * (Rstar /
    α))) ≤ Rs) : Rb ≤ K * ((ς₀ / ςₙ) / (σ₀ / σₙ)) * ((1 + 2 * (σ₀ / ς₀) * (Rstar / α)) / max 0 (1 -
    √(18 * (σₙ / ςₙ) * (Rstar / α)))) * Rs  := by
  let r := Rstar / α; let num := 1 + 2 * (σ₀ / ς₀) * r; let den := 1 - √(18 * (σₙ / ςₙ) * r); have
    hr := div_nonneg hRstar hα.le; have hden_ne : den ≠ 0 := hDen.ne'
  have hb_num : Cb * α * (ς₀ / σ₀) + 2 * Rstar ≤ Cb * α * (ς₀ / σ₀) * num := by
    have hid : α * (ς₀ / σ₀) * (2 * (σ₀ / ς₀) * r) = 2 * Rstar :=
      (by dsimp only [r]; field_simp [hα.ne', hσ₀.ne', hς₀.ne']); dsimp only [num]; nlinarith
  let pref := ((10 / 3 : ℝ) * Cb) * ((ς₀ / ςₙ) / (σ₀ / σₙ)) * (num / den); have hratio : Cb * α *
    (ς₀ / σ₀) * num = pref * ((3 / 10 : ℝ) * α * (ςₙ / σₙ) * den) :=
    (by dsimp only [pref]; field_simp [hσ₀.ne', hσₙ.ne', hς₀.ne', hςₙ.ne', hden_ne]); have hpref_le
    : pref ≤ K * ((ς₀ / ςₙ) / (σ₀ / σₙ)) * (num / den) := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hK (by positivity)) (div_pos (by dsimp only [num]; positivity)
    hDen).le; rw [max_eq_right hDen.le]; exact (hb.trans (hb_num.trans_eq hratio)).trans
    ((mul_le_mul_of_nonneg_left hs (by dsimp only [pref]; positivity)).trans
    (mul_le_mul_of_nonneg_right hpref_le hRs))
section AppendixAndMainBounds
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {T U : H →L[ℝ]
  H} {H_n : Submodule ℝ H} [FiniteDimensional ℝ H_n]
/-- Lower level-set bound `α / 2 ≤ empiricalQuadLoss` for `stoppedEstimator`. -/
theorem empiricalQuadLoss_stoppedEstimator_ge_half (hT : IsSPD (reducedOp T H_n.subtypeL)) (hInv : ∀
    v ∈ H_n, T v ∈ H_n) {n : ℕ} (hn : Module.finrank ℝ H_n = n) {θStar θ₀ : H} (h₀ : θ₀ - θStar ∈
    H_n) {η α : ℝ} (hInit : α < empiricalQuadLoss T θStar θ₀) (hAtt : ∀ i : Fin n, ⟪θ₀ - θStar,
    ambientEigenvec T H_n hT hn i⟫_ℝ ≠ 0 → 1 / 2 ≤ attenuation η (subspaceEigenvalues T H_n hT hn i)
    ^ 2) (hEx : ∃ t : ℕ, empiricalQuadLoss T θStar (gdIter T θStar η θ₀ t) ≤ α) : α / 2 ≤
    empiricalQuadLoss T θStar (stoppedEstimator T θStar η θ₀ α hEx)  := by
  let t := stoppingTime T θStar η θ₀ α hEx; let σ := subspaceEigenvalues T H_n hT hn; let e :=
    ambientEigenvec T H_n hT hn; have hle := stoppedEstimator_def T θStar η θ₀ α hEx ▸
    empiricalQuadLoss_stoppedEstimator_le T θStar η θ₀ α hEx
  have ht_pos : 0 < t := Nat.pos_of_ne_zero fun ht0 ↦ by
    dsimp only [t] at ht0; rw [ht0, gdIter_zero] at hle; linarith
  have hprev := lt_empiricalQuadLoss_of_lt_stoppingTime hEx (Nat.sub_lt ht_pos Nat.zero_lt_one)
  have hstep : (1 / 2 : ℝ) * empiricalQuadLoss T θStar (gdIter T θStar η θ₀ (t - 1)) ≤
    empiricalQuadLoss T θStar (gdIter T θStar η θ₀ (t - 1 + 1)) := by
    rw [empiricalQuadLoss_gdIter_eq_sum_gdCoord hT hInv hn h₀ η (t - 1),
      empiricalQuadLoss_gdIter_eq_sum_gdCoord hT hInv hn h₀ η (t - 1 + 1), ← mul_assoc, mul_comm (1
      / 2 : ℝ) (1 / 2 : ℝ), mul_assoc, Finset.mul_sum]; refine mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ ?_) (by norm_num)
    by_cases hι : ⟪θ₀ - θStar, e i⟫_ℝ = 0
    · simp [gdCoord_def, e, hι]
    · rw [gdCoord_sq, gdCoord_sq, Nat.mul_add, pow_add, mul_one]; have hc := mul_nonneg
        (subspaceEigenvalues_pos T H_n hT hn i).le (mul_nonneg (sq_nonneg ⟪θ₀ - θStar, e i⟫_ℝ)
        (pow_nonneg (attenuation_nonneg η (σ i)) (2 * (t - 1)))); dsimp only [σ, e] at hc; linarith
        [mul_le_mul_of_nonneg_left (hAtt i hι) hc]
  rw [Nat.sub_add_cancel ht_pos] at hstep; rw [stoppedEstimator_def]; change α / 2 ≤
    empiricalQuadLoss T θStar (gdIter T θStar η θ₀ t); linarith
section ComparisonTheorems
variable (hU_pos : U.IsPositive) (hT : IsSPD (reducedOp T H_n.subtypeL)) (hU : IsSPD (reducedOp U
  H_n.subtypeL)) (hInv : ∀ v ∈ H_n, T v ∈ H_n) {n : ℕ} (hn : Module.finrank ℝ H_n = n) (hn2 : 2 ≤ n)
  (hStrict : StrictAnti (subspaceEigenvalues T H_n hT hn)) {η_s η_b : ℝ} (hStep : StepSizeRange
  (Nat.zero_lt_of_lt hn2) (subspaceEigenvalues T H_n hT hn) η_s η_b)
include hU_pos hInv hStrict hStep
section BigStepBounds
variable (νStar : H) {θStar θ₀ : H} (h₀ : θ₀ - θStar ∈ H_n) (hι0 : ⟪θ₀ - θStar, ambientEigenvec T
  H_n hT hn ⟨0, Nat.zero_lt_of_lt hn2⟩⟫_ℝ ≠ 0) {α : ℝ} (hα_pos : 0 < α) (hα : α ≤ alpha1Big hn2
  (subspaceEigenvalues T H_n hT hn) (condNum (Nat.zero_lt_of_lt hn2) (subspaceEigenvalues U H_n hU
  hn)) η_b (fun j ↦ ⟪θ₀ - θStar, ambientEigenvec T H_n hT hn j⟫_ℝ) (‖θ₀ - θStar‖ ^ 2)) {t_b : ℕ}
  (hHigh : empiricalQuadLoss T θStar (gdIter T θStar η_b θ₀ t_b) ≤ α)
include h₀ hι0 hα_pos hα hHigh
omit hα_pos in
/-- Sharper large-step bound `R(θ_b) ≤ (5 / 2) * α * (ς₀ / σ₀) + 2 * R(θStar)`. -/
theorem populationLoss_big_lr_le_sharp : populationLoss U νStar (gdIter T θStar η_b θ₀ t_b) ≤ (5 / 2
    : ℝ) * α * (subspaceEigenvalues U H_n hU hn ⟨0, Nat.zero_lt_of_lt hn2⟩ / subspaceEigenvalues T
    H_n hT hn ⟨0, Nat.zero_lt_of_lt hn2⟩) + 2 * populationLoss U νStar θStar  := by
  have hn_pos := Nat.zero_lt_of_lt hn2; let i0 : Fin n := ⟨0, hn_pos⟩; let σ := subspaceEigenvalues
    T H_n hT hn; let ς := subspaceEigenvalues U H_n hU hn; let ι : Fin n → ℝ := (fun j ↦ ⟪θ₀ -
    θStar, ambientEigenvec T H_n hT hn j⟫_ℝ); let μ := gdCoord σ ι η_b t_b; let d_b := gdIter T
    θStar η_b θ₀ t_b - θStar; have hpos := subspaceEigenvalues_pos T H_n hT hn; have hκU :=
    condNum_ge_one hn_pos (subspaceEigenvalues_antitone U H_n hU hn) (subspaceEigenvalues_pos U H_n
    hU hn _); have hatt0 := attenuation_big_first_eq hn2 hStrict hpos hStep; have hatt_lt1 :=
    hatt0.1 ▸ (attenuation_lt_one_of_stepSizeRange hn_pos hStrict.antitone hpos hStep i0).2; have
    hs' := (stepSizeRange_iff hn_pos σ η_s η_b).mp hStep; have hηb := (hs'.1.trans (hs'.2.1.trans
    hs'.2.2.1)).le; have hB_nn := (attenuation_nonneg η_b (σ ⟨1, hn2⟩)).trans (barAb_def hn2 σ η_b ▸
    le_max_left _ _); have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2; have hα' := hα;
    rw [alpha1Big_def, hatt0.1] at hα'; have hHigh' := hHigh; rw
    [empiricalQuadLoss_gdIter_eq_sum_gdCoord hT hInv hn h₀ η_b t_b] at hHigh'; obtain ⟨hlead, heps⟩
    := mode_residual_le hpos (p := fun j : Fin n ↦ j.1 ≠ 0) (fun j ↦ ⟨fun h h0 ↦ h (congr_arg
    Fin.val h0), fun h h0 ↦ h (Fin.ext h0)⟩) hatt0.1 hatt0.2 hatt_lt1 hB_nn (hatt0.1 ▸
    barAb_lt_attenuation_first hn2 hStrict hpos hStep) (fun _ hj ↦ attenuation_le_barAb hn2
    hStrict.antitone hηb hj) (by nlinarith) hι0 (norm_sq_eq_sum_ambientEigenvec T H_n hT hn h₀) hα'
    hHigh'; have hd_mem := gdIter_sub_mem_subspace hInv h₀ η_b t_b; have hμ0_ne :=
    gdCoord_big_first_ne_zero hn_pos hStrict.antitone hpos hStep (ι := ι) hι0 t_b; have heps_q :
    epsBigSq hn_pos μ ≤ 1 / 4 := epsBigSq_def hn_pos μ ▸ heps.trans ((one_div_le_one_div
    (by positivity) (by norm_num)).mpr (by nlinarith))
  have hnorm_sq : ‖d_b‖ ^ 2 = μ i0 ^ 2 * (1 + epsBigSq hn_pos μ) := by
    dsimp only [d_b]; rw [norm_sq_eq_sum_ambientEigenvec T H_n hT hn hd_mem]
    simp_rw [inner_gdIter_eq_gdCoord hT hInv hn h₀ η_b t_b]
    exact sum_sq_eq_one_add_epsBigSq hn_pos hμ0_ne
  have h1 : opNormSq U d_b ≤ (5 / 4 : ℝ) * ς i0 * μ i0 ^ 2 := by
    nlinarith [hnorm_sq ▸ opNormSq_le_first_subspaceEigenvalue U H_n hU hn hn_pos hd_mem, mul_nonneg
      (subspaceEigenvalues_pos U H_n hU hn i0).le (sq_nonneg (μ i0))]
  have hμ_le : μ i0 ^ 2 ≤ 2 * α / σ i0 := (le_div_iff₀ (hpos i0)).mpr
    (by dsimp only [σ, ι, μ, i0] at hlead ⊢; linarith); have hop_le : opNormSq U d_b ≤ (5 / 2 : ℝ) *
    α * (ς i0 / σ i0) := (h1.trans (mul_le_mul_of_nonneg_left hμ_le (mul_nonneg (by norm_num)
    (subspaceEigenvalues_pos U H_n hU hn i0).le))).trans_eq (by ring)
  rw [populationLoss_def, populationLoss_def,
    show gdIter T θStar η_b θ₀ t_b - νStar = d_b + (θStar - νStar) by dsimp only [d_b]; abel]
  dsimp only [σ, ς, i0] at hop_le; linarith [opNormSq_add_le_two_mul hU_pos d_b (θStar - νStar)]
/-- Large-step population risk upper bound `R(θ_b) ≤ 5 * α * (ς₀ / σ₀) + 2 * R(θStar)`. -/
theorem populationLoss_big_lr_le : populationLoss U νStar (gdIter T θStar η_b θ₀ t_b) ≤ 5 * α *
    (subspaceEigenvalues U H_n hU hn ⟨0, Nat.zero_lt_of_lt hn2⟩ / subspaceEigenvalues T H_n hT hn
    ⟨0, Nat.zero_lt_of_lt hn2⟩) + 2 * populationLoss U νStar θStar  := by
  linarith [populationLoss_big_lr_le_sharp hU_pos hT hU hInv hn hn2 hStrict hStep νStar h₀ hι0 hα
    hHigh, mul_pos hα_pos (div_pos (subspaceEigenvalues_pos U H_n hU hn ⟨0, Nat.zero_lt_of_lt hn2⟩)
    (subspaceEigenvalues_pos T H_n hT hn ⟨0, Nat.zero_lt_of_lt hn2⟩))]
end BigStepBounds
/-- Small-step population risk lower bound on the `(α / 2, α)` empirical-loss level set. -/
theorem populationLoss_small_lr_ge {νStar θStar θ₀ : H} (h₀ : θ₀ - θStar ∈ H_n) (hιn : ⟪θ₀ - θStar,
    ambientEigenvec T H_n hT hn ⟨n - 1, Nat.sub_one_lt_of_lt hn2⟩⟫_ℝ ≠ 0) {α : ℝ} (hα_pos : 0 < α)
    (hα : α ≤ alpha1Small hn2 (subspaceEigenvalues T H_n hT hn) (condNum (Nat.zero_lt_of_lt hn2)
    (subspaceEigenvalues U H_n hU hn)) η_s (fun j ↦ ⟪θ₀ - θStar, ambientEigenvec T H_n hT hn j⟫_ℝ)
    (‖θ₀ - θStar‖ ^ 2)) {t_s : ℕ} (hLow : α / 2 ≤ empiricalQuadLoss T θStar (gdIter T θStar η_s θ₀
    t_s)) (hHigh : empiricalQuadLoss T θStar (gdIter T θStar η_s θ₀ t_s) ≤ α) : (3 / 10 : ℝ) * α *
    (subspaceEigenvalues U H_n hU hn ⟨n - 1, Nat.sub_one_lt_of_lt hn2⟩ / subspaceEigenvalues T H_n
    hT hn ⟨n - 1, Nat.sub_one_lt_of_lt hn2⟩) * (1 - √(18 * (subspaceEigenvalues T H_n hT hn ⟨n - 1,
    Nat.sub_one_lt_of_lt hn2⟩ / subspaceEigenvalues U H_n hU hn ⟨n - 1, Nat.sub_one_lt_of_lt hn2⟩) *
    (populationLoss U νStar θStar / α))) ≤ populationLoss U νStar (gdIter T θStar η_s θ₀ t_s)  := by
  have hn_pos := Nat.zero_lt_of_lt hn2; let last : Fin n := ⟨n - 1, Nat.sub_one_lt_of_lt hn2⟩; let σ
    := subspaceEigenvalues T H_n hT hn; let ς := subspaceEigenvalues U H_n hU hn; let e :=
    ambientEigenvec T H_n hT hn; let ι : Fin n → ℝ := (fun j ↦ ⟪θ₀ - θStar, e j⟫_ℝ); let d_s :=
    gdIter T θStar η_s θ₀ t_s - θStar; have hpos := subspaceEigenvalues_pos T H_n hT hn; have hσn :=
    hpos last; have hςn := subspaceEigenvalues_pos U H_n hU hn last; let R₀ := populationLoss U
    νStar θStar; let rad := 18 * (σ last / ς last) * (R₀ / α); let fac := 1 - √rad; by_cases hfac :
    fac ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hfac).trans (populationLoss_nonneg hU_pos
      νStar _)
  · push Not at hfac; let M := max (16 * (n : ℝ) * condNum hn_pos ς) (4 * condNum hn_pos σ); have
      hcondT := condNum_ge_one hn_pos hStrict.antitone hσn; have hM_pos : 0 < M := lt_of_lt_of_le
      (by linarith) (le_max_right _ _); have hatt_n := attenuation_small_last_eq hn2 hStrict hpos
      hStep; have hatt_lt1 := hatt_n.1 ▸ (attenuation_lt_one_of_stepSizeRange hn_pos
      hStrict.antitone hpos hStep last).1; have hηs := ((stepSizeRange_iff hn_pos σ η_s η_b).mp
      hStep).1.le; have hB_nn := (attenuation_nonneg η_s (σ ⟨0, hn_pos⟩)).trans (barAs_def hn2 σ η_s
      ▸ le_max_left _ _); have hα' := hα; rw [alpha1Small_def] at hα'; have hLow' := hLow
    have hHigh' := hHigh
    rw [empiricalQuadLoss_gdIter_eq_sum_gdCoord hT hInv hn h₀ η_s t_s] at hLow' hHigh'
    obtain ⟨_, heps⟩ := mode_residual_le hpos (p := fun j : Fin n ↦ j.1 < n - 1)
      (fun j ↦ by simp [Fin.ext_iff]; omega) hatt_n.1 hatt_n.2 hatt_lt1 hB_nn
      (by linarith [hatt_n.1, barAs_lt_attenuation_last hn2 hStrict hpos hStep]) (fun _ hj ↦
      attenuation_le_barAs hn2 hStrict.antitone hηs hj) hM_pos hιn (norm_sq_eq_sum_ambientEigenvec T
      H_n hT hn h₀) hα' hHigh'; have heps_c : epsSmallSq hn_pos (gdCoord σ ι η_s t_s) ≤ 1 / (4 *
      condNum hn_pos σ) := epsSmallSq_def hn_pos _ ▸ heps.trans ((one_div_le_one_div hM_pos
      (by linarith)).mpr (le_max_right _ _)); have hupper :=
      quadLoss_le_mul_one_add_condNum_epsSmallSq hn_pos hStrict.antitone hpos
      (gdCoord_small_last_ne_zero hn_pos hStrict.antitone hpos hStep (ι := ι) hιn t_s)
    have hprod_q : condNum hn_pos σ * epsSmallSq hn_pos (gdCoord σ ι η_s t_s) ≤ 1 / 4 := by
      have hm := mul_le_mul_of_nonneg_left heps_c (by linarith : 0 ≤ 4 * condNum hn_pos σ); rw
        [mul_one_div_cancel (by linarith)] at hm; linarith
    have hlast : (2 / 5 : ℝ) * α ≤ (1 / 2 : ℝ) * σ last * ⟪d_s, e last⟫_ℝ ^ 2 := by
      dsimp only [d_s, e]; rw [inner_gdIter_eq_gdCoord hT hInv hn h₀ η_s t_s last]; nlinarith
        [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hσn.le) (sq_nonneg (gdCoord σ ι η_s
        t_s last))]
    have hd_mem := gdIter_sub_mem_subspace hInv h₀ η_s t_s
    let L := (4 / 5 : ℝ) * α * (ς last / σ last); have hL_pos : 0 < L := by positivity
    have hop_ge : L ≤ opNormSq U d_s := by
      have hsingle : (4 / 5 : ℝ) * α / σ last ≤ ‖d_s‖ ^ 2 := ((div_le_iff₀ hσn).mpr
        (by linarith)).trans (norm_sq_eq_sum_ambientEigenvec T H_n hT hn hd_mem ▸
        Finset.single_le_sum (f := fun i ↦ ⟪d_s, e i⟫_ℝ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ last)); exact
        (show L = ς last * ((4 / 5 : ℝ) * α / σ last) by dsimp only [L]; ring) ▸
        (mul_le_mul_of_nonneg_left hsingle hςn.le).trans (opNormSq_ge_last_subspaceEigenvalue U H_n
        hU hn hn_pos hd_mem)
    let B := √(opNormSq U (νStar - θStar)); have hR_nn := populationLoss_nonneg hU_pos νStar θStar;
      have hrad_nn : 0 ≤ rad := (by dsimp only [rad, R₀]; positivity)
    have h2B_sq : (2 * B) ^ 2 ≤ (√L * √rad) ^ 2 := by
      have hB_sq : B ^ 2 = 2 * R₀ := by
        dsimp only [B, R₀]; rw [Real.sq_sqrt (opNormSq_nonneg hU_pos _), populationLoss_def,
          show νStar - θStar = -(θStar - νStar) by abel, opNormSq_neg]; ring
      have hLrad : L * rad = (72 / 5 : ℝ) * R₀ :=
        (by dsimp only [L, rad, R₀, σ, ς]; field_simp [hα_pos.ne', hσn.ne', hςn.ne']; ring); rw
        [mul_pow, hB_sq, mul_pow, Real.sq_sqrt hL_pos.le, Real.sq_sqrt hrad_nn, hLrad]; linarith
    have h2B_le : 2 * B ≤ √L * √rad := (abs_le_of_sq_le_sq' h2B_sq (by positivity)).2
    have hB_lt : B < √L := by
      linarith [mul_lt_mul_of_pos_left (sub_pos.mp hfac) (Real.sqrt_pos.mpr hL_pos),
        Real.sqrt_nonneg (opNormSq U (νStar - θStar))]
    have hrev := (sub_le_sub_right (Real.sqrt_le_sqrt hop_ge) B).trans
      (show d_s - (νStar - θStar) = gdIter T θStar η_s θ₀ t_s - νStar by dsimp only [d_s]; abel ▸
        sqrt_opNormSq_sub_ge hU_pos d_s (νStar - θStar))
    have hsq := mul_self_le_mul_self (by linarith) hrev; rw [← sq, ← sq, Real.sq_sqrt
      (opNormSq_nonneg hU_pos _), sub_sq, Real.sq_sqrt hL_pos.le] at hsq
    have hmul : 2 * √L * B ≤ L * √rad := by
      linarith [mul_le_mul_of_nonneg_left h2B_le (Real.sqrt_nonneg L),
        show √L * (√L * √rad) = L * √rad by rw [← mul_assoc, ← sq, Real.sq_sqrt hL_pos.le]]
    have hL_half := mul_le_mul_of_nonneg_right (show (3 / 10 : ℝ) * α * (ς last / σ last) ≤
      (1 / 2 : ℝ) * L by dsimp only [L]; nlinarith [mul_pos hα_pos (div_pos hςn hσn)]) hfac.le
    rw [populationLoss_def U νStar (gdIter T θStar η_s θ₀ t_s)]
    dsimp only [fac, rad, R₀] at hL_half hmul ⊢; linarith [sq_nonneg B]
section CombinedBounds
variable {νStar θStar θ₀ : H} (h₀ : θ₀ - θStar ∈ H_n) (hι0 : ⟪θ₀ - θStar, ambientEigenvec T H_n hT
  hn ⟨0, Nat.zero_lt_of_lt hn2⟩⟫_ℝ ≠ 0) (hιn : ⟪θ₀ - θStar, ambientEigenvec T H_n hT hn ⟨n - 1,
  Nat.sub_one_lt_of_lt hn2⟩⟫_ℝ ≠ 0) {α : ℝ} (hα_pos : 0 < α) (hα : α ≤ alpha1 hn2
  (subspaceEigenvalues T H_n hT hn) (condNum (Nat.zero_lt_of_lt hn2) (subspaceEigenvalues U H_n hU
  hn)) η_s η_b (fun j ↦ ⟪θ₀ - θStar, ambientEigenvec T H_n hT hn j⟫_ℝ) (‖θ₀ - θStar‖ ^ 2))
include h₀ hι0 hιn hα_pos hα
section LevelSets
variable {t_s t_b : ℕ} (hLow_s : α / 2 ≤ empiricalQuadLoss T θStar (gdIter T θStar η_s θ₀ t_s))
  (hHigh_s : empiricalQuadLoss T θStar (gdIter T θStar η_s θ₀ t_s) ≤ α) (hHigh_b : empiricalQuadLoss
  T θStar (gdIter T θStar η_b θ₀ t_b) ≤ α)
include hLow_s hHigh_s hHigh_b
omit hι0 hHigh_b in
private lemma level_set_cAlpha_le {Cb K : ℝ} (hCb : 1 ≤ Cb) (hK : (10 / 3 : ℝ) * Cb ≤ K) (hDen : 0 <
    1 - √(18 * (subspaceEigenvalues T H_n hT hn ⟨n - 1, Nat.sub_one_lt_of_lt hn2⟩ /
    subspaceEigenvalues U H_n hU hn ⟨n - 1, Nat.sub_one_lt_of_lt hn2⟩) * (populationLoss U νStar
    θStar / α))) (hb : populationLoss U νStar (gdIter T θStar η_b θ₀ t_b) ≤ Cb * α *
    (subspaceEigenvalues U H_n hU hn ⟨0, Nat.zero_lt_of_lt hn2⟩ / subspaceEigenvalues T H_n hT hn
    ⟨0, Nat.zero_lt_of_lt hn2⟩) + 2 * populationLoss U νStar θStar) : populationLoss U νStar (gdIter
    T θStar η_b θ₀ t_b) ≤ K * (condNum (Nat.zero_lt_of_lt hn2) (subspaceEigenvalues U H_n hU hn) /
    condNum (Nat.zero_lt_of_lt hn2) (subspaceEigenvalues T H_n hT hn)) * cAlpha hT hU hn
    (Nat.zero_lt_of_lt hn2) νStar θStar α * populationLoss U νStar (gdIter T θStar η_s θ₀ t_s)  :=
    by
  rw [condNum_def, condNum_def, cAlpha_def]; exact combine_pop_bounds (subspaceEigenvalues_pos T H_n
    hT hn _) (subspaceEigenvalues_pos T H_n hT hn _) (subspaceEigenvalues_pos U H_n hU hn _)
    (subspaceEigenvalues_pos U H_n hU hn _) hα_pos (populationLoss_nonneg hU_pos νStar θStar)
    (populationLoss_nonneg hU_pos νStar _) hCb hK hDen hb (populationLoss_small_lr_ge hU_pos hT hU
    hInv hn hn2 hStrict hStep h₀ hιn hα_pos (le_alpha1_split hα).2 hLow_s hHigh_s)
/-- Parametric population-risk comparison `R(θ_b) ≤ 17 * (κ_U / κ_T) * cAlpha * R(θ_s)`. -/
theorem appendix_main_bound_cAlpha (hDenom : 0 < 1 - √(18 * (subspaceEigenvalues T H_n hT hn ⟨n - 1,
    Nat.sub_one_lt_of_lt hn2⟩ / subspaceEigenvalues U H_n hU hn ⟨n - 1, Nat.sub_one_lt_of_lt hn2⟩) *
    (populationLoss U νStar θStar / α))) : populationLoss U νStar (gdIter T θStar η_b θ₀ t_b) ≤ 17 *
    (condNum (Nat.zero_lt_of_lt hn2) (subspaceEigenvalues U H_n hU hn) / condNum (Nat.zero_lt_of_lt
    hn2) (subspaceEigenvalues T H_n hT hn)) * cAlpha hT hU hn (Nat.zero_lt_of_lt hn2) νStar θStar α
    * populationLoss U νStar (gdIter T θStar η_s θ₀ t_s) := level_set_cAlpha_le hU_pos hT hU hInv hn
    hn2 hStrict hStep h₀ hιn hα_pos hα hLow_s hHigh_s (by norm_num) (by norm_num) hDenom
    (populationLoss_big_lr_le hU_pos hT hU hInv hn hn2 hStrict hStep νStar h₀ hι0 hα_pos
    (le_alpha1_split hα).1 hHigh_b)
/-- Main early-stopping excess-risk comparison `R(θ_b) - R(νStar) ≤ 34 * (κ_U / κ_T) * ...`. -/
theorem benefits_of_large_learning_rates (hTarget : TargetAccuracyBound hT hU hn (Nat.zero_lt_of_lt
    hn2) νStar θStar α) : populationLoss U νStar (gdIter T θStar η_b θ₀ t_b) - populationLoss U
    νStar νStar ≤ 34 * (condNum (Nat.zero_lt_of_lt hn2) (subspaceEigenvalues U H_n hU hn) / condNum
    (Nat.zero_lt_of_lt hn2) (subspaceEigenvalues T H_n hT hn)) * (populationLoss U νStar (gdIter T
    θStar η_s θ₀ t_s) - populationLoss U νStar νStar)  := by
  have hden := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (cAlpha_denom_ge_half hT hU hn
    (Nat.zero_lt_of_lt hn2) hU_pos hα_pos hTarget); have hc_le := cAlpha_le_three hT hU hn
    (Nat.zero_lt_of_lt hn2) hU_pos hα_pos hTarget; have hcomb := level_set_cAlpha_le hU_pos hT hU
    hInv hn hn2 hStrict hStep h₀ hιn hα_pos hα hLow_s hHigh_s (by norm_num)
    (by norm_num : (10 / 3 : ℝ) * (5 / 2) ≤ 25 / 3) hden (populationLoss_big_lr_le_sharp hU_pos hT
    hU hInv hn hn2 hStrict hStep νStar h₀ hι0 (le_alpha1_split hα).1 hHigh_b)
  have hκ_nn : 0 ≤ condNum (Nat.zero_lt_of_lt hn2) (subspaceEigenvalues U H_n hU hn) / condNum
    (Nat.zero_lt_of_lt hn2) (subspaceEigenvalues T H_n hT hn) := by
    rw [condNum_def, condNum_def]; exact div_nonneg (div_pos (subspaceEigenvalues_pos U H_n hU hn _)
      (subspaceEigenvalues_pos U H_n hU hn _)).le (div_pos (subspaceEigenvalues_pos T H_n hT hn _)
      (subspaceEigenvalues_pos T H_n hT hn _)).le
  rw [populationLoss_self, sub_zero, sub_zero]; have hfac := mul_le_mul_of_nonneg_left hc_le
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 25 / 3) hκ_nn); exact hcomb.trans
    (mul_le_mul_of_nonneg_right (by linarith) (populationLoss_nonneg hU_pos νStar _))
/-- Unit-normalized (`σ₀ = 1`, `ς₀ = 1`) specialization of `benefits_of_large_learning_rates`. -/
theorem benefits_of_large_learning_rates_unit (hσ1 : subspaceEigenvalues T H_n hT hn ⟨0,
    Nat.zero_lt_of_lt hn2⟩ = 1) (hς1 : subspaceEigenvalues U H_n hU hn ⟨0, Nat.zero_lt_of_lt hn2⟩ =
    1) (hTarget : populationLoss U νStar θStar / α ≤ min (1 / 4 : ℝ) (condNum (Nat.zero_lt_of_lt
    hn2) (subspaceEigenvalues T H_n hT hn) / (72 * condNum (Nat.zero_lt_of_lt hn2)
    (subspaceEigenvalues U H_n hU hn)))) : populationLoss U νStar (gdIter T θStar η_b θ₀ t_b) -
    populationLoss U νStar νStar ≤ 34 * (condNum (Nat.zero_lt_of_lt hn2) (subspaceEigenvalues U H_n
    hU hn) / condNum (Nat.zero_lt_of_lt hn2) (subspaceEigenvalues T H_n hT hn)) * (populationLoss U
    νStar (gdIter T θStar η_s θ₀ t_s) - populationLoss U νStar νStar) :=
    benefits_of_large_learning_rates hU_pos hT hU hInv hn hn2 hStrict hStep h₀ hι0 hιn hα_pos hα
    hLow_s hHigh_s hHigh_b ((targetAccuracyBound_unit_iff hT hU hn _ hσ1 hς1 νStar θStar α).mpr
    hTarget)
/-- Zero-model-error corollary (`θStar = νStar`): `R(θ_b) ≤ 17 * (κ_U / κ_T) * R(θ_s)`. -/
theorem benefits_of_large_learning_rates_zero_model_error (hZero : θStar = νStar) : populationLoss U
    νStar (gdIter T θStar η_b θ₀ t_b) ≤ 17 * (condNum (Nat.zero_lt_of_lt hn2) (subspaceEigenvalues U
    H_n hU hn) / condNum (Nat.zero_lt_of_lt hn2) (subspaceEigenvalues T H_n hT hn)) * populationLoss
    U νStar (gdIter T θStar η_s θ₀ t_s)  := by
  subst hZero; simpa using appendix_main_bound_cAlpha (νStar := θStar) hU_pos hT hU hInv hn hn2
    hStrict hStep h₀ hι0 hιn hα_pos hα hLow_s hHigh_s hHigh_b (by simp)
end LevelSets
/-- First-hitting specialization of `benefits_of_large_learning_rates` on `stoppedEstimator`. -/
theorem benefits_of_large_learning_rates_stopped (hInit : α < empiricalQuadLoss T θStar θ₀) (hTarget
    : TargetAccuracyBound hT hU hn (Nat.zero_lt_of_lt hn2) νStar θStar α) (hAtt_s : ∀ i : Fin n, ⟪θ₀
    - θStar, ambientEigenvec T H_n hT hn i⟫_ℝ ≠ 0 → 1 / 2 ≤ attenuation η_s (subspaceEigenvalues T
    H_n hT hn i) ^ 2) (hEx_s : ∃ t : ℕ, empiricalQuadLoss T θStar (gdIter T θStar η_s θ₀ t) ≤ α)
    (hEx_b : ∃ t : ℕ, empiricalQuadLoss T θStar (gdIter T θStar η_b θ₀ t) ≤ α) : populationLoss U
    νStar (stoppedEstimator T θStar η_b θ₀ α hEx_b) - populationLoss U νStar νStar ≤ 34 * (condNum
    (Nat.zero_lt_of_lt hn2) (subspaceEigenvalues U H_n hU hn) / condNum (Nat.zero_lt_of_lt hn2)
    (subspaceEigenvalues T H_n hT hn)) * (populationLoss U νStar (stoppedEstimator T θStar η_s θ₀ α
    hEx_s) - populationLoss U νStar νStar)  := by
  rw [stoppedEstimator_def, stoppedEstimator_def]; exact benefits_of_large_learning_rates hU_pos hT
    hU hInv hn hn2 hStrict hStep h₀ hι0 hιn hα_pos hα (stoppedEstimator_def T θStar η_s θ₀ α hEx_s ▸
    empiricalQuadLoss_stoppedEstimator_ge_half hT hInv hn h₀ hInit hAtt_s hEx_s)
    (stoppedEstimator_def T θStar η_s θ₀ α hEx_s ▸ empiricalQuadLoss_stoppedEstimator_le T θStar η_s
    θ₀ α hEx_s) (stoppedEstimator_def T θStar η_b θ₀ α hEx_b ▸ empiricalQuadLoss_stoppedEstimator_le
    T θStar η_b θ₀ α hEx_b) hTarget
end CombinedBounds
end ComparisonTheorems
end AppendixAndMainBounds
/-- Evaluation of `populationLoss` at the identity operator as `(1 / 2) * ‖θ - νStar‖ ^ 2`. -/
theorem populationLoss_id {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (νStar θ : H) :
    populationLoss (ContinuousLinearMap.id ℝ H) νStar θ = (1 / 2 : ℝ) * ‖θ - νStar‖ ^ 2  := by
  rw [← hilbertPopLoss_eq_populationLoss_id, hilbertPopLoss_def]
section SubspaceIdAndHilbertNorm
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
/-- When `reducedOp U H_n.subtypeL = id`, every subspace eigenvalue of `U` equals `1`. -/
theorem subspaceEigenvalues_of_reducedOp_eq_id {U : H →L[ℝ] H} {H_n : Submodule ℝ H}
    [FiniteDimensional ℝ H_n] (hU : IsSPD (reducedOp U H_n.subtypeL)) {n : ℕ} (hn : Module.finrank
    ℝ H_n = n) (hId : reducedOp U H_n.subtypeL = ContinuousLinearMap.id ℝ H_n) :
    subspaceEigenvalues U H_n hU hn = fun _ ↦ 1 := funext fun i ↦ by
  let b := subspaceEigenbasis U H_n hU hn i
  have heig : reducedOp U H_n.subtypeL b = subspaceEigenvalues U H_n hU hn i • b := by
    dsimp only [b]; rw [subspaceEigenbasis_def, subspaceEigenvalues_def]
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      hU.isSelfAdjoint).apply_eigenvectorBasis hn i
  rw [hId, ContinuousLinearMap.id_apply] at heig; have hsmul : (1 - subspaceEigenvalues U H_n hU hn
    i) • b = 0 := (by rw [sub_smul, one_smul, ← heig, sub_self]); linarith [(smul_eq_zero.mp
    hsmul).resolve_right ((subspaceEigenbasis U H_n hU hn).orthonormal.ne_zero i)]
/-- When `reducedOp U H_n.subtypeL = id`, the subspace condition number of `U` equals `1`. -/
theorem condNum_of_reducedOp_eq_id {U : H →L[ℝ] H} {H_n : Submodule ℝ H} [FiniteDimensional ℝ H_n]
    (hU : IsSPD (reducedOp U H_n.subtypeL)) {n : ℕ} (hn : Module.finrank ℝ H_n = n) (hn_pos : 0 < n)
    (hId : reducedOp U H_n.subtypeL = ContinuousLinearMap.id ℝ H_n) : condNum hn_pos
    (subspaceEigenvalues U H_n hU hn) = 1  := by
  rw [subspaceEigenvalues_of_reducedOp_eq_id hU hn hId, condNum_def, div_one]
private lemma reducedOp_id_eq_id (H_n : Submodule ℝ H) [FiniteDimensional ℝ H_n] :
    reducedOp (ContinuousLinearMap.id ℝ H) H_n.subtypeL = .id ℝ H_n :=
  ContinuousLinearMap.ext fun u ↦ ext_inner_left ℝ fun v ↦ by rw [inner_reducedOp_right]; rfl
section IdCorollaries
variable {T : H →L[ℝ] H} {H_n : Submodule ℝ H} [FiniteDimensional ℝ H_n] (hT : IsSPD (reducedOp T
  H_n.subtypeL)) (hInv : ∀ v ∈ H_n, T v ∈ H_n) {n : ℕ} (hn : Module.finrank ℝ H_n = n) (hn2 : 2 ≤ n)
  (hStrict : StrictAnti (subspaceEigenvalues T H_n hT hn)) {η_s η_b : ℝ} (hStep : StepSizeRange
  (Nat.zero_lt_of_lt hn2) (subspaceEigenvalues T H_n hT hn) η_s η_b) {νStar θStar θ₀ : H} (h₀ : θ₀ -
  θStar ∈ H_n) (hι0 : ⟪θ₀ - θStar, ambientEigenvec T H_n hT hn ⟨0, Nat.zero_lt_of_lt hn2⟩⟫_ℝ ≠ 0)
  (hιn : ⟪θ₀ - θStar, ambientEigenvec T H_n hT hn ⟨n - 1, Nat.sub_one_lt_of_lt hn2⟩⟫_ℝ ≠ 0) {α : ℝ}
  (hα_pos : 0 < α) (hα : α ≤ alpha1 hn2 (subspaceEigenvalues T H_n hT hn) 1 η_s η_b (fun j ↦ ⟪θ₀ -
  θStar, ambientEigenvec T H_n hT hn j⟫_ℝ) (‖θ₀ - θStar‖ ^ 2)) {t_s t_b : ℕ} (hLow_s : α / 2 ≤
  empiricalQuadLoss T θStar (gdIter T θStar η_s θ₀ t_s)) (hHigh_s : empiricalQuadLoss T θStar
  (gdIter T θStar η_s θ₀ t_s) ≤ α) (hHigh_b : empiricalQuadLoss T θStar (gdIter T θStar η_b θ₀ t_b)
  ≤ α)
include hInv hStrict hStep h₀ hι0 hιn hα_pos hα hLow_s hHigh_s hHigh_b
/-- Subspace-identity corollary (`reducedOp U H_n.subtypeL = id`, so `κ_U = 1`). -/
theorem benefit_big_step_subspace_id {U : H →L[ℝ] H} (hU_pos : U.IsPositive) (hU : IsSPD (reducedOp
    U H_n.subtypeL)) (hId : reducedOp U H_n.subtypeL = ContinuousLinearMap.id ℝ H_n) (hTarget :
    TargetAccuracyBound hT hU hn (Nat.zero_lt_of_lt hn2) νStar θStar α) : populationLoss U νStar
    (gdIter T θStar η_b θ₀ t_b) - populationLoss U νStar νStar ≤ (34 / condNum (Nat.zero_lt_of_lt
    hn2) (subspaceEigenvalues T H_n hT hn)) * (populationLoss U νStar (gdIter T θStar η_s θ₀ t_s) -
    populationLoss U νStar νStar)  := by
  have hκ1 := condNum_of_reducedOp_eq_id hU hn (Nat.zero_lt_of_lt hn2) hId; have hmain :=
    benefits_of_large_learning_rates hU_pos hT hU hInv hn hn2 hStrict hStep h₀ hι0 hιn hα_pos
    (hκ1.symm ▸ hα) hLow_s hHigh_s hHigh_b hTarget; rwa [hκ1, mul_div_assoc', mul_one] at hmain
/-- Hilbert-norm proxy-loss bound and low-noise RKHS classification optimality corollary. -/
theorem benefit_big_step_hilbert_norm (hTarget : subspaceEigenvalues T H_n hT hn ⟨0,
    Nat.zero_lt_of_lt hn2⟩ * (hilbertPopLoss νStar θStar / α) ≤ min (1 / 4 : ℝ) (condNum
    (Nat.zero_lt_of_lt hn2) (subspaceEigenvalues T H_n hT hn) / 72)) : hilbertPopLoss νStar (gdIter
    T θStar η_b θ₀ t_b) ≤ (34 / condNum (Nat.zero_lt_of_lt hn2) (subspaceEigenvalues T H_n hT hn)) *
    hilbertPopLoss νStar (gdIter T θStar η_s θ₀ t_s) ∧ (∀ {X : Type*} [RKHS ℝ H X ℝ]
    [MeasurableSpace X] {ρ : Measure (X × ℝ)} [IsProbabilityMeasure ρ] {gStar : X → ℝ} {δ C_K : ℝ},
    (∀ᵐ p ∂ρ, p.2 = 1 ∨ p.2 = -1) → Integrable (fun p : X × ℝ ↦ gStar p.1) ρ → (∀ h : X → ℝ,
    Measurable h → (∀ x, |h x| ≤ 1) → ∫ p, h p.1 * p.2 ∂ρ = ∫ p, h p.1 * gStar p.1 ∂ρ) → (∀ θ' : H,
    Measurable (θ' : X → ℝ)) → 0 < C_K → (∀ x : X, ‖rkhsFeature H x‖ ≤ C_K) → StrongMarginCondition
    gStar δ → PopOptimumMargin gStar νStar δ → (34 / condNum (Nat.zero_lt_of_lt hn2)
    (subspaceEigenvalues T H_n hT hn)) * hilbertPopLoss νStar (gdIter T θStar η_s θ₀ t_s) < δ ^ 2 /
    (8 * C_K ^ 2) → ‖gdIter T θStar η_b θ₀ t_b - νStar‖ < δ / (2 * C_K) ∧ binaryTestError H ρ
    (gdIter T θStar η_b θ₀ t_b) - sInf (Set.range (binaryTestError H ρ)) = 0)  := by
  have hn_pos := Nat.zero_lt_of_lt hn2; have hId := reducedOp_id_eq_id H_n; have hU : IsSPD
    (reducedOp (ContinuousLinearMap.id ℝ H) H_n.subtypeL) := hId.symm ▸ isSPD_id
  have hbound := benefit_big_step_subspace_id hT hInv hn hn2 hStrict hStep h₀ hι0 hιn hα_pos hα
    hLow_s hHigh_s hHigh_b (isPositive_of_isSPD isSPD_id) hU hId (by
      rw [targetAccuracyBound_iff, congr_fun (subspaceEigenvalues_of_reducedOp_eq_id hU hn hId)
        ⟨0, hn_pos⟩, condNum_of_reducedOp_eq_id hU hn hn_pos hId, div_one, mul_one,
        ← hilbertPopLoss_eq_populationLoss_id]; exact hTarget)
  rw [populationLoss_self, sub_zero, sub_zero, ← hilbertPopLoss_eq_populationLoss_id, ←
    hilbertPopLoss_eq_populationLoss_id] at hbound; refine ⟨hbound, fun {X} _ _ {ρ} _ {gStar δ C_K}
    hBin hgInt hReg hMeas hCK_pos hCK hMarg hOpt hSmall ↦ ?_⟩
  have hlt := hbound.trans_lt hSmall; rw [hilbertPopLoss_def] at hlt; have hr_pos := div_pos
    (((strongMarginCondition_iff gStar δ).mp hMarg).1) (by positivity : 0 < 2 * C_K); have h8 : δ ^
    2 / (8 * C_K ^ 2) = (1 / 2 : ℝ) * (δ / (2 * C_K)) ^ 2 := (by field_simp [hCK_pos.ne']; ring);
    have hnorm : ‖gdIter T θStar η_b θ₀ t_b - νStar‖ < δ / (2 * C_K) :=
    (by by_contra hge; push Not at hge; nlinarith [mul_self_le_mul_self hr_pos.le hge]); exact
    ⟨hnorm, (small_hilbert_norm_statistically_optimal hBin hgInt hReg (hMeas _) hCK_pos hCK hMarg
    hOpt hnorm).2.2 hMeas⟩
end IdCorollaries
end SubspaceIdAndHilbertNorm
/-- RKHS square-loss excess-risk bound on `sampleSpan H x` for early-stopped gradient descent. -/
theorem rkhs_excess_risk_big_step_bound {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] [MeasurableSpace X] {m n : ℕ} (x : Fin m → X) {ρ : Measure (X ×
    ℝ)} (hT : IsSPD (reducedOp (empiricalCovOp H x) (sampleSpan H x).subtypeL)) (hU : IsSPD
    (reducedOp (popCovOp H (ρ.map Prod.fst)) (sampleSpan H x).subtypeL)) (hn : Module.finrank ℝ
    (sampleSpan H x) = n) (hn2 : 2 ≤ n) (hStrict : StrictAnti (subspaceEigenvalues (empiricalCovOp H
    x) (sampleSpan H x) hT hn)) {η_s η_b : ℝ} (hStep : StepSizeRange (Nat.zero_lt_of_lt hn2)
    (subspaceEigenvalues (empiricalCovOp H x) (sampleSpan H x) hT hn) η_s η_b) {νStar θStar θ₀ : H}
    (hIntCov : Integrable (fun z : X ↦ InnerProductSpace.rankOne ℝ (rkhsFeature H z) (rkhsFeature H
    z)) (ρ.map Prod.fst)) (hIntLoss : ∀ θ' : H, Integrable (fun p : X × ℝ ↦ (1 / 2 : ℝ) * (θ' p.1 -
    p.2) ^ 2) ρ) (hNormal : ∀ h : H, ∫ p : X × ℝ, h p.1 * (p.2 - νStar p.1) ∂ρ = 0) (h₀ : θ₀ - θStar
    ∈ sampleSpan H x) (hι0 : ⟪θ₀ - θStar, ambientEigenvec (empiricalCovOp H x) (sampleSpan H x) hT
    hn ⟨0, Nat.zero_lt_of_lt hn2⟩⟫_ℝ ≠ 0) (hιn : ⟪θ₀ - θStar, ambientEigenvec (empiricalCovOp H x)
    (sampleSpan H x) hT hn ⟨n - 1, Nat.sub_one_lt_of_lt hn2⟩⟫_ℝ ≠ 0) {α : ℝ} (hα_pos : 0 < α) (hα :
    α ≤ alpha1 hn2 (subspaceEigenvalues (empiricalCovOp H x) (sampleSpan H x) hT hn) (condNum
    (Nat.zero_lt_of_lt hn2) (subspaceEigenvalues (popCovOp H (ρ.map Prod.fst)) (sampleSpan H x) hU
    hn)) η_s η_b (fun j ↦ ⟪θ₀ - θStar, ambientEigenvec (empiricalCovOp H x) (sampleSpan H x) hT hn
    j⟫_ℝ) (‖θ₀ - θStar‖ ^ 2)) (hTarget : TargetAccuracyBound hT hU hn (Nat.zero_lt_of_lt hn2) νStar
    θStar α) {t_s t_b : ℕ} (hLow_s : α / 2 ≤ empiricalQuadLoss (empiricalCovOp H x) θStar (gdIter
    (empiricalCovOp H x) θStar η_s θ₀ t_s)) (hHigh_s : empiricalQuadLoss (empiricalCovOp H x) θStar
    (gdIter (empiricalCovOp H x) θStar η_s θ₀ t_s) ≤ α) (hHigh_b : empiricalQuadLoss (empiricalCovOp
    H x) θStar (gdIter (empiricalCovOp H x) θStar η_b θ₀ t_b) ≤ α) : rkhsPopLoss H ρ (gdIter
    (empiricalCovOp H x) θStar η_b θ₀ t_b) - sInf (Set.range (rkhsPopLoss H ρ)) ≤ 34 * (condNum
    (Nat.zero_lt_of_lt hn2) (subspaceEigenvalues (popCovOp H (ρ.map Prod.fst)) (sampleSpan H x) hU
    hn) / condNum (Nat.zero_lt_of_lt hn2) (subspaceEigenvalues (empiricalCovOp H x) (sampleSpan H x)
    hT hn)) * (rkhsPopLoss H ρ (gdIter (empiricalCovOp H x) θStar η_s θ₀ t_s) - sInf (Set.range
    (rkhsPopLoss H ρ)))  := by
  rw [rkhsPopLoss_sub_sInf_eq_populationLoss hIntCov hIntLoss hNormal,
    rkhsPopLoss_sub_sInf_eq_populationLoss hIntCov hIntLoss hNormal]; simpa using
    benefits_of_large_learning_rates (isPositive_popCovOp (ρ.map Prod.fst)) hT hU
    (mapsTo_empiricalCovOp_sampleSpan x) hn hn2 hStrict hStep h₀ hι0 hιn hα_pos hα hLow_s hHigh_s
    hHigh_b hTarget
private abbrev Euc2 := EuclideanSpace ℝ (Fin 2)
private noncomputable def diag2CLM (a b : ℝ) : Euc2 →L[ℝ] Euc2 := (Matrix.diagonal ![a,
    b]).toEuclideanLin.toContinuousLinearMap
private lemma diag2CLM_apply (a b : ℝ) (v : Euc2) (i : Fin 2) : diag2CLM a b v i = (![a, b] i) *
    v i := by simp [diag2CLM, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
private lemma opNormSq_diag2CLM (a b : ℝ) (v : Euc2) : opNormSq (diag2CLM a b) v = a * (v 0) ^ 2 + b
    * (v 1) ^ 2  := by
  rw [opNormSq_def, PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply,
    conj_trivial]; change (diag2CLM a b v) 0 * v 0 + (diag2CLM a b v) 1 * v 1 = _; rw
    [diag2CLM_apply, diag2CLM_apply]; simp; ring
private lemma isSPD_diag2CLM (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : IsSPD (diag2CLM a b)  := by
  refine (isSPD_def _).mpr ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun u w ↦ ?_, fun
    v hv ↦ ?_⟩
  · rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]; simp only
      [RCLike.inner_apply, conj_trivial]; change w 0 * (diag2CLM a b u) 0 + w 1 * (diag2CLM a b u) 1
      = (diag2CLM a b w) 0 * u 0 + (diag2CLM a b w) 1 * u 1; rw [diag2CLM_apply, diag2CLM_apply,
      diag2CLM_apply, diag2CLM_apply]; ring
  · rw [← opNormSq_def, opNormSq_diag2CLM]; have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 :=
      (by by_contra h; push Not at h; exact hv (by ext i; fin_cases i <;> simp [h])); rcases hne
      with h0 | h1 <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_pos_of_ne_zero ‹_›]
private lemma diag2CLM_eigen {a b : ℝ} (hab : b < a) (hD : IsSPD (reducedOp (diag2CLM a b) (⊤ :
    Submodule ℝ Euc2).subtypeL)) (hn : Module.finrank ℝ (⊤ : Submodule ℝ Euc2) = 2) :
    subspaceEigenvalues (diag2CLM a b) ⊤ hD hn = ![a, b] := by
  let σ := subspaceEigenvalues (diag2CLM a b) ⊤ hD hn; let e := ambientEigenvec (diag2CLM a b) ⊤ hD
    hn
  have unit_zero {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) (hx : x = 0) : y ≠ 0 := fun hy ↦ by nlinarith
  have heig (i k : Fin 2) : ((![a, b] k) - σ i) * e i k = 0 := by
    have h := congr_arg (fun w : Euc2 ↦ w k) (apply_ambientEigenvec hD (fun _ _ ↦ trivial) hn i)
    simp only [diag2CLM_apply, PiLp.smul_apply, smul_eq_mul] at h; linarith
  have hnorm (i : Fin 2) : (e i 0) ^ 2 + (e i 1) ^ 2 = 1 := by
    have h1 : ‖e i‖ ^ 2 = 1 := by simp [e]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have horth : e 0 0 * e 1 0 + e 0 1 * e 1 1 = 0 := by
    have h := (orthonormal_ambientEigenvec (diag2CLM a b) ⊤ hD hn).2 Fin.zero_ne_one
    dsimp only at h; rw [PiLp.inner_apply, Fin.sum_univ_two] at h
    simp only [RCLike.inner_apply, conj_trivial] at h
    change e 1 0 * e 0 0 + e 1 1 * e 0 1 = 0 at h; linarith
  have hant := subspaceEigenvalues_antitone (diag2CLM a b) ⊤ hD hn (Fin.zero_le 1); have eq_val {i k
    : Fin 2} (h : e i k ≠ 0) : σ i = ![a, b] k :=
    (by linarith [(mul_eq_zero.mp (heig i k)).resolve_right h])
  have hx0 : e 0 0 ≠ 0 := fun hx0 ↦ by
    have hy0 := unit_zero (hnorm 0) hx0; have hs0 : σ 0 = b := eq_val hy0; have hx1 :=
      (mul_eq_zero.mp (heig 1 0)).resolve_left (by simp; linarith); exact mul_ne_zero hy0 (unit_zero
      (hnorm 1) hx1) (by rw [hx0, zero_mul, zero_add] at horth; exact horth)
  have hs0 : σ 0 = a := eq_val hx0; have hy0 := (mul_eq_zero.mp (heig 0 1)).resolve_left
    (by simp [hs0]; linarith); have hx1 := (mul_eq_zero.mp
    (by rw [hy0, zero_mul, add_zero] at horth; exact horth)).resolve_left hx0; have hs1 : σ 1 = b :=
    eq_val (unit_zero (hnorm 1) hx1)
  exact funext fun i ↦ by fin_cases i <;> [exact hs0; exact hs1]
/-- Witness on `EuclideanSpace ℝ (Fin 2)` with nonzero model error and `R(θ_b) < R(θ_s)`. -/
theorem exists_intended_domain_main_theorem_witness : ∃ (T U : EuclideanSpace ℝ (Fin 2) →L[ℝ]
    EuclideanSpace ℝ (Fin 2)) (H_n : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (_ : FiniteDimensional
    ℝ H_n) (_ : U.IsPositive) (hT : IsSPD (reducedOp T H_n.subtypeL)) (hU : IsSPD (reducedOp U
    H_n.subtypeL)) (hn : Module.finrank ℝ H_n = 2) (η_s η_b α : ℝ) (νStar θStar θ₀ : EuclideanSpace
    ℝ (Fin 2)) (hEx_s : ∃ t : ℕ, empiricalQuadLoss T θStar (gdIter T θStar η_s θ₀ t) ≤ α) (hEx_b : ∃
    t : ℕ, empiricalQuadLoss T θStar (gdIter T θStar η_b θ₀ t) ≤ α), (∀ v ∈ H_n, T v ∈ H_n) ∧
    StrictAnti (subspaceEigenvalues T H_n hT hn) ∧ StrictAnti (subspaceEigenvalues U H_n hU hn) ∧ 1
    < condNum Nat.zero_lt_two (subspaceEigenvalues U H_n hU hn) ∧ 34 * condNum Nat.zero_lt_two
    (subspaceEigenvalues U H_n hU hn) < condNum Nat.zero_lt_two (subspaceEigenvalues T H_n hT hn) ∧
    θStar ≠ νStar ∧ 0 < populationLoss U νStar θStar ∧ StepSizeRange Nat.zero_lt_two
    (subspaceEigenvalues T H_n hT hn) η_s η_b ∧ TargetAccuracyBound hT hU hn Nat.zero_lt_two νStar
    θStar α ∧ 0 < α ∧ α ≤ alpha1 le_rfl (subspaceEigenvalues T H_n hT hn) (condNum Nat.zero_lt_two
    (subspaceEigenvalues U H_n hU hn)) η_s η_b (fun j ↦ ⟪θ₀ - θStar, ambientEigenvec T H_n hT hn
    j⟫_ℝ) (‖θ₀ - θStar‖ ^ 2) ∧ populationLoss U νStar (stoppedEstimator T θStar η_b θ₀ α hEx_b) <
    populationLoss U νStar (stoppedEstimator T θStar η_s θ₀ α hEx_s)  := by
  let T := diag2CLM 100 1; let U := diag2CLM 2 1; let H_n : Submodule ℝ Euc2 := ⊤; have hU_spd :=
    isSPD_diag2CLM 2 1 (by norm_num) (by norm_num); have hU_pos := isPositive_of_isSPD hU_spd; have
    hT := isSPD_reducedOp (P := H_n.subtypeL) (fun _ _ h ↦ Subtype.ext h) (isSPD_diag2CLM 100 1
    (by norm_num) (by norm_num)); have hU := isSPD_reducedOp (P := H_n.subtypeL) (fun _ _ h ↦
    Subtype.ext h) hU_spd; have hn : Module.finrank ℝ H_n = 2 :=
    (by rw [finrank_top, finrank_euclideanSpace_fin]); let σ := subspaceEigenvalues T H_n hT hn; let
    ς := subspaceEigenvalues U H_n hU hn; let e := ambientEigenvec T H_n hT hn; have horth :=
    orthonormal_ambientEigenvec T H_n hT hn; have hσ : σ = ![100, 1] := diag2CLM_eigen (by norm_num)
    hT hn; have hς : ς = ![2, 1] := diag2CLM_eigen (by norm_num) hU hn
  have strict2 {a b : ℝ} (h : b < a) : StrictAnti ![a, b] :=
    fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp_all
  have hStrictT : StrictAnti σ := hσ.symm ▸ strict2 (by norm_num); have hStrictU : StrictAnti ς :=
    hς.symm ▸ strict2 (by norm_num); have hκT : condNum Nat.zero_lt_two σ = 100 :=
    (by rw [condNum_def, hσ]; norm_num); have hκU : condNum Nat.zero_lt_two ς = 2 :=
    (by rw [condNum_def, hς]; norm_num); let η_s : ℝ := 1 / 400; let η_b : ℝ := 199 / 10000; let d₀
    : Euc2 := e 0 + e 1
  have hd₀_eq (i : Fin 2) : ⟪d₀, e i⟫_ℝ = 1 := by
    fin_cases i <;> [change ⟪e 0 + e 1, e 0⟫_ℝ = 1; change ⟪e 0 + e 1, e 1⟫_ℝ = 1]
    · rw [inner_add_left, real_inner_self_eq_norm_sq, horth.1 0, horth.2 Fin.zero_ne_one.symm]
      norm_num
    · rw [inner_add_left, horth.2 Fin.zero_ne_one, real_inner_self_eq_norm_sq, horth.1 1]; norm_num
  have hd₀_ne (i : Fin 2) : ⟪d₀, e i⟫_ℝ ≠ 0 := (by rw [hd₀_eq]; norm_num); let a1 := alpha1 le_rfl σ
    (condNum Nat.zero_lt_two ς) η_s η_b (fun j ↦ ⟪d₀, e j⟫_ℝ) (‖d₀‖ ^ 2); have ha1_pos : 0 < a1 :=
    alpha1_pos le_rfl (subspaceEigenvalues_pos T H_n hT hn) _ η_s η_b (ι := fun j ↦ ⟪d₀, e j⟫_ℝ)
    (hd₀_ne 0) (hd₀_ne 1) _; let α : ℝ := min 1 a1; have hα_pos : 0 < α := lt_min zero_lt_one
    ha1_pos; let νStar : Euc2 := 0; let θStar : Euc2 := WithLp.toLp 2 ![0, √α / 1000]; let θ₀ :=
    θStar + d₀; have hsub₀ := add_sub_cancel_left θStar d₀; have hα_le : α ≤ alpha1 le_rfl σ
    (condNum Nat.zero_lt_two ς) η_s η_b (fun j ↦ ⟪θ₀ - θStar, e j⟫_ℝ) (‖θ₀ - θStar‖ ^ 2) :=
    (by dsimp only [θ₀]; rw [hsub₀]; exact min_le_right 1 a1); have hStep : StepSizeRange
    Nat.zero_lt_two σ η_s η_b := (by rw [stepSizeRange_iff, hσ]; norm_num [η_s, η_b])
  have hRStar : populationLoss U νStar θStar = α / 2000000 := by
    rw [populationLoss_def, sub_zero, opNormSq_diag2CLM]; simp only [θStar, Matrix.cons_val_zero,
      Matrix.cons_val_one]; rw [div_pow, Real.sq_sqrt hα_pos.le]; ring
  have hR_pos : 0 < populationLoss U νStar θStar := (by rw [hRStar]; positivity)
  have hθ_ne : θStar ≠ νStar := fun h ↦ hR_pos.ne' (by rw [h, populationLoss_self])
  have hTarget : TargetAccuracyBound hT hU hn Nat.zero_lt_two νStar θStar α := by
    dsimp only [σ, ς] at hκT hκU hσ hς; rw [targetAccuracyBound_iff, hκT, hκU, hσ, hς, hRStar,
      show (α / 2000000) / α = 1 / 2000000 by field_simp [hα_pos.ne']]; norm_num
  have hInit : α < empiricalQuadLoss T θStar θ₀ := by
    dsimp only [θ₀]; dsimp only [e, σ] at hd₀_eq hσ; rw [empiricalQuadLoss_eq_sum_eigen T H_n hT
      hn trivial, Fin.sum_univ_two, hsub₀, hd₀_eq, hd₀_eq, hσ]; norm_num
    linarith [min_le_left 1 a1]
  have hAtt_s : ∀ i : Fin 2, ⟪θ₀ - θStar, e i⟫_ℝ ≠ 0 → 1 / 2 ≤ attenuation η_s (σ i) ^ 2 :=
    fun i _ ↦ by rw [hσ, attenuation_def]; fin_cases i <;> norm_num [η_s]
  have hσ0_eq := congr_fun hσ ⟨0, Nat.zero_lt_two⟩; have mkEx (η : ℝ) (h1 : 0 < η) (h2 : η < 2 / σ
    ⟨0, Nat.zero_lt_two⟩) := exists_gdIter_empiricalQuadLoss_le (θStar := θStar) (θ₀ := θ₀) (α := α)
    hT (fun _ _ ↦ trivial) hn Nat.zero_lt_two trivial h1 h2 hα_pos; have hEx_s := mkEx η_s
    (by norm_num [η_s]) (by rw [hσ0_eq]; norm_num [η_s]); have hEx_b := mkEx η_b (by norm_num [η_b])
    (by rw [hσ0_eq]; norm_num [η_b]); have hι_ne (i : Fin 2) := hsub₀ ▸ hd₀_ne i; have hmain :=
    benefits_of_large_learning_rates_stopped hU_pos hT hU (fun _ _ ↦ trivial) hn le_rfl hStrictT
    hStep trivial (hι_ne 0) (hι_ne 1) hα_pos hα_le hInit hTarget hAtt_s hEx_s hEx_b; dsimp only [σ,
    ς] at hκU hκT; rw [populationLoss_self, sub_zero, sub_zero, hκU, hκT] at hmain; have hs_ge :=
    populationLoss_small_lr_ge hU_pos hT hU (fun _ _ ↦ trivial) hn le_rfl hStrictT hStep (νStar :=
    νStar) trivial (hι_ne 1) hα_pos (le_alpha1_split hα_le).2 (stoppedEstimator_def T θStar η_s θ₀ α
    hEx_s ▸ empiricalQuadLoss_stoppedEstimator_ge_half hT (fun _ _ ↦ trivial) hn trivial hInit
    hAtt_s hEx_s) (stoppedEstimator_def T θStar η_s θ₀ α hEx_s ▸
    empiricalQuadLoss_stoppedEstimator_le T θStar η_s θ₀ α hEx_s)
  have hRs_pos : 0 < populationLoss U νStar (stoppedEstimator T θStar η_s θ₀ α hEx_s) := by
    rw [stoppedEstimator_def]; exact (mul_pos (mul_pos (by positivity) (div_pos
      (subspaceEigenvalues_pos U H_n hU hn _) (subspaceEigenvalues_pos T H_n hT hn _)))
      (lt_of_lt_of_le (by norm_num) (cAlpha_denom_ge_half hT hU hn Nat.zero_lt_two hU_pos hα_pos
      hTarget))).trans_le hs_ge
  exact ⟨T, U, H_n, inferInstance, hU_pos, hT, hU, hn, η_s, η_b, α, νStar, θStar, θ₀, hEx_s,
    hEx_b, fun _ _ ↦ trivial, hStrictT, hStrictU, by rw [hκU]; norm_num,
    by rw [hκU, hκT]; norm_num, hθ_ne, hR_pos, hStep, hTarget, hα_pos, hα_le, by linarith⟩
end Papers.arxiv_2202_13733
