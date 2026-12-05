module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter L. Bartlett, Philip M. Long, Olivier
   Bousquet, "The Dynamics of Sharpness-Aware Minimization: Bouncing Across Ravines and Drifting
   Towards Wide Minima", arXiv:2210.01513 (v2), https://arxiv.org/abs/2210.01513. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2210_01513.QuadraticConvergence

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Distributions.Uniform

/-!
# Section 2 Main Theorems for Quadratic Sharpness-Aware Minimization

This module derives the Section 2 main convergence theorems of Bartlett, Long, and Bousquet
(`arXiv:2210.01513v2`, `paper.tex:213-273`) from the quantitative convergence bound in
`Papers.«arxiv-2210.01513».QuadraticConvergence`:

* Theorem `\label{t:medium}` (`paper.tex:213-253`):
  `Papers.«arxiv-2210.01513».sam_quadratic_medium` (repaired with universal linear polynomial
  `p = 9 X` and an instance-dependent positive threshold `ε₀ > 0`) and
  `Papers.«arxiv-2210.01513».t_medium_universal_poly_counterexample` (refuting a universal
  polynomial threshold `p'` independent of the problem instance).
* Theorem `\label{t:simple}` (`paper.tex:256-273`):
  `Papers.«arxiv-2210.01513».samOscillatesNear_eventually_of_ne`,
  `Papers.«arxiv-2210.01513».volume_exists_norm_samGradIter_eq_gamma_zero`, and
  `Papers.«arxiv-2210.01513».sam_quadratic_almost_sure`.

All proofs rely only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization notes

* Theorem `\label{t:medium}` (`paper.tex:213-253`): under the universal-polynomial reading where
  both `p` and `p'(1/λ_1, λ_d, η, ρ, δ, 1/ρ, A, R)` are independent of the problem instance, any
  polynomial `p'` positive for all `R ≥ 4` is bounded below by `c₀ > 0`, fixing `ε = min (c₀/2) 1`
  and the step threshold `T` while a shifted unit-disk initialization near `(R - 1) e_1` stays far
  from the oscillation poles at step `T` for large `R`
  (`t_medium_universal_poly_counterexample`). Allowing an instance-dependent positive threshold
  `ε₀ > 0` with universal linear `p = 9 X` repairs the theorem (`sam_quadratic_medium`).
-/

public section

namespace Papers.arxiv_2210_01513

open MeasureTheory
open scoped ENNReal

/-! ### Polynomial-in-`log(1/ε)` Rate (Theorem `\label{t:medium}`) -/

section PolynomialLogRate

universe u

/-- Polynomial-in-`log (1 / ε)` convergence rate for SAM on a diagonal quadratic objective
(repaired Theorem `\label{t:medium}`, generalized without requiring `R > η ρ λ_1`): the universal
linear polynomial `p = 9 X` works across all problem instances for all `0 < ε < ε₀` below an
instance-dependent positive threshold `ε₀ > 0`. -/
theorem sam_quadratic_medium :
    ∃ p : Polynomial ℝ,
      ∀ {d : ℕ} [NeZero d] (hd : 2 ≤ d)
        {Ω : Type u} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
        {w₀ : Ω → EuclideanSpace ℝ (Fin d)} [HasPDF w₀ ℙ]
        {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
        (hlam_lt : lam ⟨1, by omega⟩ < lam ⟨0, by omega⟩) (hlam_pos : ∀ i, 0 < lam i)
        {η ρ R A q δ : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (hq : 0 < q) (hη_pos : 0 < η)
        (hη_lt : η < 1 / (2 * lam 0)) (hδ : 0 < δ)
        (hpdf : ∀ᵐ x ∂volume, pdf w₀ ℙ volume x ≤ ENNReal.ofReal A)
        (hinit : 1 - δ ≤ (ℙ {ω | ‖w₀ ω‖ ≤ R ∧ q ≤ (w₀ ω 0) ^ 2}).toReal),
        let last : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩
        let κ := lam 0 / lam last
        ∃ ε₀ : ℝ, 0 < ε₀ ∧
          ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
            1 - 2 * δ ≤ (ℙ {ω | ∀ t : ℕ,
              (κ ^ 5 / (η * lam last * samMu lam hd η) + (d : ℝ)) *
                  p.eval (Real.log (1 / ε)) ≤ (t : ℝ) →
                samOscillatesNear lam η ρ (w₀ ω) ε t}).toReal := by
  refine ⟨Polynomial.C (9 : ℝ) * Polynomial.X, ?_⟩
  intro d _ hd Ω _ ℙ _ w₀ _ lam hlam_anti hlam_lt hlam_pos η ρ R A q δ hρ hR hq hη_pos hη_lt hδ
    hpdf hinit last κ
  let μ := samMu lam hd η
  let M : ℝ := κ ^ 5 / (η * lam last * μ) + (d : ℝ)
  have hl0 := hlam_pos 0; have hll := hlam_pos last
  have hμ_pos : 0 < μ := samMu_pos hd hlam_lt hlam_pos hη_pos
  have hμ_half : μ ≤ 1 / 2 := samMu_le_half hd hlam_anti hl0 hη_pos hη_lt
  have hηl0_lt := eta_mul_lam_lt_half hlam_anti hη_pos hη_lt hl0 0
  have hηll_lt := eta_mul_lam_lt_half hlam_anti hη_pos hη_lt hl0 last
  have hκ5_ge : 1 ≤ κ ^ 5 := one_le_pow₀ ((one_le_div hll).mpr (hlam_anti (Fin.zero_le last)))
  have hM_pos : 0 < M := by positivity
  have hinv_μ : 1 / μ ≤ M := by
    have h1 : 1 / μ ≤ κ ^ 5 / (η * lam last * μ) := by
      rw [div_le_div_iff₀ hμ_pos (by positivity)]; nlinarith
    dsimp only [M]; linarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d]
  have hinv_ηl0 : 1 / (η * lam 0) ≤ M := by
    have h1 : 1 / (η * lam 0) ≤ 1 / (η * lam last) :=
      one_div_le_one_div_of_le (mul_pos hη_pos hll)
        (mul_le_mul_of_nonneg_left (hlam_anti (Fin.zero_le last)) hη_pos.le)
    have h2 : 1 / (η * lam last) ≤ κ ^ 5 / (η * lam last * μ) := by
      rw [div_le_div_iff₀ (mul_pos hη_pos hll) (by positivity)]; nlinarith [mul_pos hη_pos hll]
    dsimp only [M]; linarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d]
  let C_const : ℝ := samQuadConvTime d lam hd η ρ R A q δ 1
  let ε_max : ℝ := min (1 / (4 * ρ * lam 0 * lam last))
    (min (η * ρ * (lam 0) ^ 2 / (2 * lam last)) (1 / lam last))
  let ε₀ : ℝ := min ε_max (min (1 / 2) (Real.exp (-(posPart C_const / M))))
  have hε₀_pos : 0 < ε₀ :=
    lt_min (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
      (lt_min (by norm_num) (Real.exp_pos _))
  refine ⟨ε₀, hε₀_pos, ?_⟩
  intro ε hε_pos hε_lt
  have hε_max : ε < ε_max := hε_lt.trans_le (min_le_left _ _)
  have hε_half : ε < 1 / 2 := hε_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hε_exp : ε < Real.exp (-(posPart C_const / M)) :=
    hε_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hε_rho : lam last * ε < 1 / (4 * ρ * lam 0) := by
    have h : ε < 1 / (4 * ρ * lam 0 * lam last) := hε_max.trans_le (min_le_left _ _)
    rw [lt_div_iff₀ (by positivity)] at h; rw [lt_div_iff₀ (by positivity)]; linarith
  have hε_beta : lam last * ε < η * ρ * (lam 0) ^ 2 / 2 := by
    have h : ε < η * ρ * (lam 0) ^ 2 / (2 * lam last) :=
      hε_max.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rw [lt_div_iff₀ (by positivity)] at h; linarith
  have hε_one : lam last * ε < 1 := by
    have h : ε < 1 / lam last := hε_max.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ hll] at h; linarith
  have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε_pos).mpr (by linarith))
  have hC_le : C_const ≤ M * Real.log (1 / ε) := by
    have h1 : Real.exp (posPart C_const / M) < 1 / ε := by
      rw [lt_div_iff₀ hε_pos]
      have hmul := mul_lt_mul_of_pos_right hε_exp (Real.exp_pos (posPart C_const / M))
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul; linarith
    have h2 : posPart C_const / M < Real.log (1 / ε) :=
      (Real.lt_log_iff_exp_lt (div_pos one_pos hε_pos)).mpr h1
    have h3 : posPart C_const < M * Real.log (1 / ε) := by
      have := (div_lt_iff₀ hM_pos).mp h2; linarith
    exact (le_posPart C_const).trans h3.le
  have hsplit :
      samQuadConvTime d lam hd η ρ R A q δ ε =
        C_const + (2 / μ + 6 / (η * lam 0)) * Real.log (1 / ε) := by
    dsimp only [C_const]; rw [samQuadConvTime_def, samQuadConvTime_def]; dsimp only
    have h1 : Real.log (4 * (1 + η * ρ * (lam 0) ^ 2) ^ 2 / ((lam last) ^ 2 * ε ^ 2)) =
        Real.log (4 * (1 + η * ρ * (lam 0) ^ 2) ^ 2 / ((lam last) ^ 2 * 1 ^ 2)) +
          2 * Real.log (1 / ε) := by
      rw [show 4 * (1 + η * ρ * (lam 0) ^ 2) ^ 2 / ((lam last) ^ 2 * ε ^ 2) =
            (4 * (1 + η * ρ * (lam 0) ^ 2) ^ 2 / ((lam last) ^ 2 * 1 ^ 2)) * (1 / ε) ^ 2 by ring,
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat]
    have h2 : Real.log (2 * (1 + η * ρ * (lam 0) ^ 2) / (lam last * ε)) =
        Real.log (2 * (1 + η * ρ * (lam 0) ^ 2) / (lam last * 1)) + Real.log (1 / ε) := by
      rw [show 2 * (1 + η * ρ * (lam 0) ^ 2) / (lam last * ε) =
            (2 * (1 + η * ρ * (lam 0) ^ 2) / (lam last * 1)) * (1 / ε) by ring,
        Real.log_mul (by positivity) (by positivity)]
    rw [h1, h2]; ring
  have hbound : samQuadConvTime d lam hd η ρ R A q δ ε ≤
      M * (Polynomial.C (9 : ℝ) * Polynomial.X).eval (Real.log (1 / ε)) := by
    rw [hsplit, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have h2μ : 2 * (1 / μ) = 2 / μ := by ring
    have h6η : 6 * (1 / (η * lam 0)) = 6 / (η * lam 0) := by ring
    have hcoeff : 2 / μ + 6 / (η * lam 0) ≤ 8 * M := by linarith
    nlinarith
  exact (sam_quadratic_convergence hd hlam_anti hlam_lt hlam_pos hρ hR hq hη_pos hη_lt hδ
    hε_pos hε_rho hε_beta hε_one hpdf hinit).trans
    (ENNReal.toReal_mono (measure_ne_top ℙ _) (measure_mono fun ω hω t ht ↦ hω t (hbound.trans ht)))

private lemma poly_pos_eventually_ge_const (P : Polynomial ℝ)
    (hpos : ∀ R : ℝ, 4 ≤ R → 0 < P.eval R) :
    ∃ c₀ R₁ : ℝ, 0 < c₀ ∧ 4 ≤ R₁ ∧ ∀ R : ℝ, R₁ ≤ R → c₀ ≤ P.eval R := by
  by_cases hdeg : P.natDegree = 0
  · refine ⟨P.eval 4, 4, hpos 4 le_rfl, le_rfl, fun R _ ↦ ?_⟩
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]; simp only [Polynomial.eval_C]; exact le_rfl
  · have hP_ne : P ≠ 0 := fun h ↦ hdeg (by simp [h])
    set n := P.natDegree; have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hdeg
    set a := P.leadingCoeff; have ha_ne : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
    set S := ∑ k ∈ Finset.range n, |P.coeff k|
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hsplit : ∀ R : ℝ, 1 ≤ R → |P.eval R - a * R ^ n| ≤ S * R ^ (n - 1) := fun R hR ↦ by
      have heq : P.eval R - a * R ^ n = ∑ k ∈ Finset.range n, P.coeff k * R ^ k := by
        rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]; dsimp [a, n]; ring
      rw [heq]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [abs_mul, abs_pow, abs_of_nonneg (show 0 ≤ R by linarith)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hR (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk))) (abs_nonneg _)
    set R₁ := max 4 (2 * S / |a| + 2)
    have hR₁_4 : 4 ≤ R₁ := le_max_left _ _
    have hdom : ∀ R : ℝ, R₁ ≤ R → S * R ^ (n - 1) ≤ (|a| / 2) * R ^ n := fun R hR ↦ by
      have hR_pos : 0 < R := by linarith
      have hR_ge : 2 * S / |a| ≤ R := by linarith [le_max_right 4 (2 * S / |a| + 2)]
      have hS_le : S ≤ (|a| / 2) * R := by
        have := (div_le_iff₀ (abs_pos.mpr ha_ne)).mp hR_ge; linarith
      calc S * R ^ (n - 1) ≤ ((|a| / 2) * R) * R ^ (n - 1) :=
            mul_le_mul_of_nonneg_right hS_le (pow_nonneg hR_pos.le _)
        _ = (|a| / 2) * R ^ n := by
            rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hn]
    have ha_pos : 0 < a := by
      by_contra hle; push Not at hle
      have ha_neg : a < 0 := lt_of_le_of_ne hle ha_ne
      have h1 := hsplit R₁ (by linarith); have h2 := hdom R₁ le_rfl
      rw [abs_of_neg ha_neg] at h2; rw [abs_le] at h1
      have hRn : 0 < R₁ ^ n := pow_pos (by linarith) n
      linarith [hpos R₁ hR₁_4, mul_neg_of_neg_of_pos ha_neg hRn]
    refine ⟨a / 2, R₁, by linarith, hR₁_4, fun R hR ↦ ?_⟩
    have h1 := hsplit R (by linarith); have h2 := hdom R hR
    rw [abs_of_pos ha_pos] at h2; rw [abs_le] at h1
    have hRn : 1 ≤ R ^ n := one_le_pow₀ (by linarith)
    nlinarith

/-- Counterexample refuting the universal-polynomial reading of Theorem `\label{t:medium}`
(`paper.tex:213-253`): no universal pair `(p, p')` works across all problem instances satisfying
the hypotheses of Theorem `\label{t:medium}` (including `R > η ρ λ_1`), because for fixed
`d = 2, λ = (2, 1), η = 1/8, ρ = 1, A = 1, δ = 1/4, q = 1`, any polynomial `p'` positive for all
`R ≥ 4` is bounded below by `c₀ > 0`, fixing `ε = min (c₀ / 2) 1` and the step count `T` while
a shifted unit-disk initialization near `(R - 1) e_1` stays far from `±(1/7) e_1` at step `T`. -/
theorem t_medium_universal_poly_counterexample :
    ¬ ∃ (p : Polynomial ℝ) (p' : MvPolynomial (Fin 8) ℝ),
      ∀ (d : ℕ) [NeZero d] (hd : 2 ≤ d)
        {Ω : Type} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
        {w₀ : Ω → EuclideanSpace ℝ (Fin d)} (hHasPDF : HasPDF w₀ ℙ)
        {lam : Fin d → ℝ}, Antitone lam → lam ⟨1, by omega⟩ < lam ⟨0, by omega⟩ →
        (∀ i, 0 < lam i) → ∀ {η ρ R A q δ : ℝ},
        0 < ρ → 0 < η → η < 1 / (2 * lam 0) → η * ρ * lam 0 < R → 0 < q → 0 < δ →
        (∀ᵐ x ∂volume, pdf w₀ ℙ volume x ≤ ENNReal.ofReal A) →
        1 - δ ≤ (ℙ {ω | ‖w₀ ω‖ ≤ R ∧ q ≤ (w₀ ω 0) ^ 2}).toReal →
        let last : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩
        0 < MvPolynomial.eval ![1 / lam 0, lam last, η, ρ, δ, 1 / ρ, A, R] p' ∧
        ∀ {ε : ℝ}, 0 < ε →
          ε < MvPolynomial.eval ![1 / lam 0, lam last, η, ρ, δ, 1 / ρ, A, R] p' →
          1 - 2 * δ ≤ (ℙ {ω | ∀ t : ℕ,
            ((lam 0 / lam last) ^ 5 / (η * lam last * samMu lam hd η) + (d : ℝ)) *
                p.eval (Real.log (1 / ε)) ≤ (t : ℝ) →
              samOscillatesNear lam η ρ (w₀ ω) ε t}).toReal := by
  rintro ⟨p, p', hthm⟩
  let lam : Fin 2 → ℝ := ![2, 1]; let η : ℝ := 1 / 8; let ρ : ℝ := 1
  have hlam_anti : Antitone lam := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢
  have hlam_lt : lam ⟨1, by omega⟩ < lam ⟨0, by omega⟩ := by simp [lam]
  have hlam_pos : ∀ i, 0 < lam i := fun i ↦ by fin_cases i <;> simp [lam]
  have hη_lt : η < 1 / (2 * lam 0) := by simp [lam, η]; norm_num
  let base : Fin 8 → ℝ := ![1 / lam 0, lam 1, η, 1, 1 / 4, 1 / 1, 1, 0]
  let P : Polynomial ℝ := MvPolynomial.eval₂ Polynomial.C
    (fun i : Fin 8 ↦ if i = 7 then Polynomial.X else Polynomial.C (base i)) p'
  have hP_eval : ∀ (q : MvPolynomial (Fin 8) ℝ) (R : ℝ),
      (MvPolynomial.eval₂ Polynomial.C
        (fun i : Fin 8 ↦ if i = 7 then Polynomial.X else Polynomial.C (base i)) q).eval R =
      MvPolynomial.eval ![1 / lam 0, lam 1, η, 1, 1 / 4, 1 / 1, 1, R] q := by
    intro q R
    induction q using MvPolynomial.induction_on with
    | C r => simp
    | add f g hf hg => simp [hf, hg]
    | mul_X f i hf =>
      rw [MvPolynomial.eval₂_mul, Polynomial.eval_mul, map_mul, hf, MvPolynomial.eval₂_X,
        MvPolynomial.eval_X]
      congr 1; fin_cases i <;> simp [base]
  have hinst : ∀ R : ℝ, 4 ≤ R →
      let B : Set (EuclideanSpace ℝ (Fin 2)) :=
        Metric.closedBall (EuclideanSpace.single 0 (R - 1)) 1
      let ℙ : Measure (EuclideanSpace ℝ (Fin 2)) := ProbabilityTheory.cond volume B
      0 < P.eval R ∧ ∀ {ε : ℝ}, 0 < ε → ε < P.eval R →
        1 / 2 ≤ (ℙ {ω | ∀ t : ℕ,
          ((lam 0 / lam 1) ^ 5 / (η * lam 1 * samMu lam (le_refl 2) η) + 2) *
              p.eval (Real.log (1 / ε)) ≤ (t : ℝ) →
            samOscillatesNear lam η ρ ω ε t}).toReal := by
    intro R hR B ℙ
    have hvol_B : volume B = ENNReal.ofReal Real.pi := by
      dsimp only [B]; rw [EuclideanSpace.volume_closedBall]
      simp [Real.Gamma_add_one one_ne_zero, Real.sq_sqrt Real.pi_pos.le]
    have hvol_ne0 : volume B ≠ 0 := hvol_B ▸ (ENNReal.ofReal_pos.mpr Real.pi_pos).ne'
    have hvol_top : volume B ≠ ⊤ := hvol_B ▸ ENNReal.ofReal_ne_top
    have hunif : pdf.IsUniform (id : EuclideanSpace ℝ (Fin 2) → _) B ℙ volume := pdf.IsUniform.cond
    have : IsProbabilityMeasure ℙ := hunif.isProbabilityMeasure hvol_ne0 hvol_top
    have hpdf_le :
        ∀ᵐ x ∂volume, pdf (id : EuclideanSpace ℝ (Fin 2) → _) ℙ volume x ≤ ENNReal.ofReal 1 := by
      filter_upwards [hunif.pdf_eq measurableSet_closedBall] with x hx
      rw [hx]; change B.indicator ((volume B)⁻¹ • (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)) x ≤ _
      by_cases hxB : x ∈ B
      · rw [Set.indicator_of_mem hxB, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, hvol_B,
          ← ENNReal.ofReal_inv_of_pos Real.pi_pos]
        exact ENNReal.ofReal_le_ofReal
          ((inv_le_one₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three]))
      · rw [Set.indicator_of_notMem hxB]; exact zero_le
    have hB_sub : B ⊆ {ω : EuclideanSpace ℝ (Fin 2) | ‖ω‖ ≤ R ∧ 1 ≤ (ω 0) ^ 2} := by
      intro ω hω; rw [Metric.mem_closedBall, dist_eq_norm] at hω
      have hsn : ‖(EuclideanSpace.single 0 (R - 1) : EuclideanSpace ℝ (Fin 2))‖ = R - 1 := by
        rw [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      have h0 : |ω 0 - (R - 1)| ≤ 1 := by
        have h1 := PiLp.norm_apply_le (ω - EuclideanSpace.single 0 (R - 1)) 0
        simpa [EuclideanSpace.single, Real.norm_eq_abs] using h1.trans hω
      have hw0 : 2 ≤ ω 0 := by linarith [(abs_le.mp h0).1]
      exact ⟨by linarith [norm_sub_norm_le ω (EuclideanSpace.single 0 (R - 1)), hsn], by nlinarith⟩
    have hinit : 1 - (1 / 4 : ℝ) ≤ (ℙ {ω | ‖ω‖ ≤ R ∧ 1 ≤ (ω 0) ^ 2}).toReal := by
      have hPB : ℙ B = 1 := by
        have := hunif.measure_preimage
          (measurableSet_closedBall (x := EuclideanSpace.single 0 (R - 1)) (ε := 1))
        rw [Set.preimage_id, Set.inter_self, ENNReal.div_self hvol_ne0 hvol_top] at this; exact this
      have h1 : ℙ {ω | ‖ω‖ ≤ R ∧ 1 ≤ (ω 0) ^ 2} = 1 :=
        le_antisymm prob_le_one (hPB ▸ measure_mono hB_sub)
      rw [h1, ENNReal.toReal_one]; norm_num
    have hres := hthm 2 (le_refl 2) (hunif.hasPDF hvol_top) hlam_anti hlam_lt hlam_pos one_pos
      (by norm_num : (0 : ℝ) < η) hη_lt (by simp [lam, η]; linarith) one_pos (by norm_num)
      hpdf_le hinit
    dsimp only at hres
    have hlast : (⟨2 - 1, by omega⟩ : Fin 2) = 1 := rfl
    simp only [hlast, ← hP_eval p' R] at hres
    refine ⟨hres.1, fun hε hlt ↦ ?_⟩
    have h2 := hres.2 hε hlt
    have hhalf : (1 : ℝ) / 2 = 1 - 2 * (1 / 4) := by norm_num
    rw [hhalf]
    exact h2
  rcases poly_pos_eventually_ge_const P (fun R hR ↦ (hinst R hR).1) with ⟨c₀, R₁, hc₀, hR₁, hP_ge⟩
  set ε := min (c₀ / 2) 1
  have hε_pos : 0 < ε := lt_min (by linarith) one_pos
  have hε_le1 : ε ≤ 1 := min_le_right _ _
  set T : ℕ := Nat.ceil (max (((lam 0 / lam 1) ^ 5 / (η * lam 1 * samMu lam (le_refl 2) η) + 2) *
    p.eval (Real.log (1 / ε))) 0)
  set R := max R₁ (2 ^ T * 4 + 2)
  have hR_ge4 : 4 ≤ R := hR₁.trans (le_max_left _ _)
  have hε_lt : ε < P.eval R := lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le (by linarith)
    (hP_ge R (le_max_left _ _)))
  have hstep_lb : ∀ (w : EuclideanSpace ℝ (Fin 2)) (k : ℕ), 2 ^ k * 4 ≤ w 0 →
      4 ≤ samIter (quadLoss lam) η ρ w k 0 := by
    intro w k; induction k generalizing w with
    | zero => intro h; simpa using h
    | succ k ih =>
      intro h; have hw0 : 4 ≤ w 0 := by
        have : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num); nlinarith
      have hnorm : 2 * w 0 ≤ ‖diagCLM lam w‖ := by
        have h1 := PiLp.norm_apply_le (diagCLM lam w) 0
        rw [diagCLM_apply, show lam 0 = 2 from rfl, Real.norm_eq_abs,
          abs_of_pos (by linarith)] at h1
        exact h1
      have hnext : (1 / 2 : ℝ) * w 0 ≤ samStep (quadLoss lam) η ρ w 0 := by
        rw [samStep_quadLoss_apply, show lam 0 = 2 from rfl]
        have hdiv : (1 / 2 : ℝ) / ‖diagCLM lam w‖ ≤ (1 / 2 : ℝ) / (2 * w 0) :=
          div_le_div_of_nonneg_left (by norm_num) (by linarith) hnorm
        have hterm : ((1 / 2 : ℝ) / ‖diagCLM lam w‖) * w 0 ≤ 1 / 4 := by
          refine (mul_le_mul_of_nonneg_right hdiv (by linarith)).trans_eq ?_
          field_simp [(by linarith : w 0 ≠ 0)]; ring
        dsimp [η, ρ]; linarith
      have hrec : ∀ t (x : EuclideanSpace ℝ (Fin 2)),
          samIter (quadLoss lam) η ρ x (t + 1) =
            samIter (quadLoss lam) η ρ (samStep (quadLoss lam) η ρ x) t := by
        intro t; induction t with
        | zero => intro x; simp
        | succ t iht => intro x; rw [samIter_succ, iht, samIter_succ]
      rw [hrec]; exact ih (samStep (quadLoss lam) η ρ w) (by rw [pow_succ] at h; linarith)
  have hprob := (hinst R hR_ge4).2 hε_pos hε_lt
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall (EuclideanSpace.single 0 (R - 1)) 1
  have hdisj : B ∩ {ω | ∀ t : ℕ,
      ((lam 0 / lam 1) ^ 5 / (η * lam 1 * samMu lam (le_refl 2) η) + 2) *
          p.eval (Real.log (1 / ε)) ≤ (t : ℝ) →
        samOscillatesNear lam η ρ ω ε t} = ∅ := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hω hosc
    have h0 : |ω 0 - (R - 1)| ≤ 1 := by
      have h1 := PiLp.norm_apply_le (ω - EuclideanSpace.single 0 (R - 1)) 0
      rw [Metric.mem_closedBall, dist_eq_norm] at hω
      simpa [EuclideanSpace.single, Real.norm_eq_abs] using h1.trans hω
    have hwT : 4 ≤ samIter (quadLoss lam) η ρ ω T 0 :=
      hstep_lb ω T (by linarith [(abs_le.mp h0).1, le_max_right R₁ (2 ^ T * 4 + 2)])
    have hoscT := hosc T ((le_max_left _ _).trans (Nat.le_ceil _))
    rw [samOscillatesNear_def] at hoscT
    have hc : η * ρ * lam 0 / (2 - η * lam 0) = 1 / 7 := by simp [lam, η, ρ]; norm_num
    rcases hoscT with ⟨h1, _⟩ | ⟨h1, _⟩
    · have h2 := (PiLp.norm_apply_le _ 0).trans h1
      simp only [PiLp.sub_apply, EuclideanSpace.single, PiLp.single_apply, ite_true, hc,
        Real.norm_eq_abs] at h2; linarith [(abs_le.mp h2).2]
    · have h2 := (PiLp.norm_apply_le _ 0).trans h1
      simp only [PiLp.add_apply, EuclideanSpace.single, PiLp.single_apply, ite_true, hc,
        Real.norm_eq_abs] at h2; linarith [(abs_le.mp h2).2]
  have hzero : ProbabilityTheory.cond volume B {ω | ∀ t : ℕ,
      ((lam 0 / lam 1) ^ 5 / (η * lam 1 * samMu lam (le_refl 2) η) + 2) *
          p.eval (Real.log (1 / ε)) ≤ (t : ℝ) →
        samOscillatesNear lam η ρ ω ε t} = 0 := by
    rw [ProbabilityTheory.cond_apply measurableSet_closedBall, hdisj, measure_empty, mul_zero]
  rw [hzero, ENNReal.toReal_zero] at hprob; norm_num at hprob

end PolynomialLogRate

/-! ### Almost-Sure Convergence (Theorem `\label{t:simple}`) -/

section AlmostSureConvergence

variable {d : ℕ}

private lemma samOscillatesNear_mono_local [NeZero d] {lam : Fin d → ℝ} {η ρ : ℝ}
    {w₀ : EuclideanSpace ℝ (Fin d)} {ε₁ ε₂ : ℝ} {t : ℕ} (hε : ε₁ ≤ ε₂)
    (h : samOscillatesNear lam η ρ w₀ ε₁ t) : samOscillatesNear lam η ρ w₀ ε₂ t := by
  rw [samOscillatesNear_def] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.trans hε, h2.trans hε⟩
  · exact Or.inr ⟨h1.trans hε, h2.trans hε⟩

private lemma eps_bounds_for_grad_conv_local [NeZero d] {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
    (hlam_pos : ∀ i, 0 < lam i) {η ρ ε : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η)
    (hη_lt : η < 1 / (2 * lam 0)) (hε_pos : 0 < ε)
    (hε_rho : lam ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩ * ε < 1 / (4 * ρ * lam 0))
    (hε_beta : lam ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩ * ε <
      η * ρ * (lam 0) ^ 2 / 2) :
    let ε_v := lam ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩ * ε
    0 < ε_v ∧ ε_v < η * lam 0 / (2 * samGamma lam η ρ 0) ∧
      ε_v < 2 / samBallRadius lam η ρ ∧ ε_v < samBeta lam η ρ 0 := by
  let last : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩
  have hl0 := hlam_pos 0; have hll := hlam_pos last
  have hηl0_lt := eta_mul_lam_lt_half hlam_anti hη_pos hη_lt hl0 0
  have h2_pos : 0 < 2 - η * lam 0 := by linarith
  have hρl0 : 0 < ρ * lam 0 := mul_pos hρ hl0
  refine ⟨mul_pos hll hε_pos, ?_, ?_, ?_⟩
  · have hγ_eq : η * lam 0 / (2 * samGamma lam η ρ 0) = (1 - η * lam 0) / (2 * ρ * lam 0) := by
      rw [samGamma_def]
      field_simp [hη_pos.ne', hρ.ne', hl0.ne', (by linarith : 1 - η * lam 0 ≠ 0)]
    rw [hγ_eq]; refine hε_rho.trans ?_
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  · refine hε_rho.trans ?_
    rw [samBallRadius_def, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hρ hl0]
  · refine hε_beta.trans ?_
    rw [samBeta_def]; exact div_lt_div_of_pos_left (by positivity) h2_pos (by nlinarith)

/-- Deterministic convergence: if `w₀ 0 ≠ 0` and the gradient trajectory never hits the critical
sphere `‖v_t‖ = γ_1`, then `w_t` eventually oscillates within `ε` of
`±(η ρ λ_1 / (2 - η λ_1)) e_1` for every `ε > 0`. -/
theorem samOscillatesNear_eventually_of_ne [NeZero d] (hd : 2 ≤ d) {lam : Fin d → ℝ}
    (hlam_anti : Antitone lam) (hlam_lt : lam ⟨1, by omega⟩ < lam ⟨0, by omega⟩)
    (hlam_pos : ∀ i, 0 < lam i) {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η)
    (hη_lt : η < 1 / (2 * lam 0)) {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀_0 : w₀ 0 ≠ 0)
    (havoid : ∀ t : ℕ, ‖samGradIter lam η ρ (diagCLM lam w₀) t‖ ≠ samGamma lam η ρ 0) :
    ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ t ≥ T, samOscillatesNear lam η ρ w₀ ε t := by
  let last : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩
  let v₀ := diagCLM lam w₀
  have hv₀_0 : v₀ 0 ≠ 0 := by
    dsimp only [v₀]; rw [diagCLM_apply]; exact mul_ne_zero (hlam_pos 0).ne' hw₀_0
  have h1_pos := one_sub_eta_lam_pos hlam_anti hη_pos hη_lt (hlam_pos 0) 0
  have hcoord : ∀ t : ℕ, samGradIter lam η ρ v₀ t 0 ≠ 0 := by
    intro t; induction t with
    | zero => simpa using hv₀_0
    | succ t ih =>
      rw [samGradIter_succ, samGradStep_apply_eq_gamma ρ _ h1_pos.ne']
      have hne : samGradIter lam η ρ v₀ t ≠ 0 := fun h ↦ ih (by simp [h])
      exact mul_ne_zero (mul_ne_zero h1_pos.ne' (sub_ne_zero.mpr (havoid t)))
        (div_ne_zero ih (norm_ne_zero_iff.mpr hne))
  let R := max ‖v₀‖ 1
  have hR_pos : 0 < R := one_pos.trans_le (le_max_right _ _)
  let T₀ := Nat.ceil (posPart (Real.log (R / samBallRadius lam η ρ)) / (η * lam last))
  have hvT₀_ball : ‖samGradIter lam η ρ v₀ T₀‖ ≤ samBallRadius lam η ρ :=
    norm_samGradIter_le_ball_of_ge_fastTime hlam_anti hlam_pos hρ hη_pos hη_lt hR_pos
      (le_max_left _ _) (Nat.le_ceil _)
  have hvT₀_0 : samGradIter lam η ρ v₀ T₀ 0 ≠ 0 := hcoord T₀
  intro ε hε_pos
  have hl0 := hlam_pos 0; have hll := hlam_pos last
  let ε' := min ε (min (1 / (8 * ρ * lam 0 * lam last))
    (min (η * ρ * (lam 0) ^ 2 / (4 * lam last)) (1 / (2 * lam last))))
  have hε'_pos : 0 < ε' :=
    lt_min hε_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_rho : lam last * ε' < 1 / (4 * ρ * lam 0) := by
    have hle : ε' ≤ 1 / (8 * ρ * lam 0 * lam last) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at hle
    rw [lt_div_iff₀ (by positivity)]; nlinarith [show 0 < lam last * ε' by positivity]
  have hε'_beta : lam last * ε' < η * ρ * (lam 0) ^ 2 / 2 := by
    have hle : ε' ≤ η * ρ * (lam 0) ^ 2 / (4 * lam last) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at hle; nlinarith [show 0 < η * ρ * (lam 0) ^ 2 by positivity]
  have hε'_one : lam last * ε' < 1 := by
    have hle : ε' ≤ 1 / (2 * lam last) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at hle; linarith
  have hεv := eps_bounds_for_grad_conv_local hlam_anti hlam_pos hρ hη_pos hη_lt hε'_pos
    hε'_rho hε'_beta
  refine ⟨samVecConvStep lam hd η ρ (lam last * ε') v₀ T₀, fun t ht ↦ ?_⟩
  have hT₀_le_t : T₀ ≤ t :=
    (by rw [samVecConvStep_def, samLeadConvStep_def]; exact Nat.le_add_right T₀ _ :
      T₀ ≤ samVecConvStep lam hd η ρ (lam last * ε') v₀ T₀).trans ht
  have hv_t := norm_samGradIter_sub_alt_T₀_le hd hlam_anti hlam_lt hlam_pos hρ hη_pos hη_lt
    hvT₀_ball hvT₀_0 hεv.1 hεv.2.1 hεv.2.2.1 hεv.2.2.2 hε'_one ht
  have hv_t1 := norm_samGradIter_sub_alt_T₀_le hd hlam_anti hlam_lt hlam_pos hρ hη_pos hη_lt
    hvT₀_ball hvT₀_0 hεv.1 hεv.2.1 hεv.2.2.1 hεv.2.2.2 hε'_one (ht.trans (Nat.le_succ t))
  set s := (-1 : ℝ) ^ (t - T₀) * samLeadSign (samGradIter lam η ρ v₀ T₀)
  have hs_pm : s = 1 ∨ s = -1 := by
    have hst : samLeadSign (samGradIter lam η ρ v₀ T₀) = 1 ∨
        samLeadSign (samGradIter lam η ρ v₀ T₀) = -1 := by
      rw [samLeadSign_def]
      rcases lt_or_gt_of_ne hvT₀_0 with h | h
      · exact Or.inr (Real.sign_of_neg h)
      · exact Or.inl (Real.sign_of_pos h)
    rcases neg_one_pow_eq_or ℝ (t - T₀) with hp | hp <;> rcases hst with hq | hq <;>
      simp [s, hp, hq]
  have hv_t1' : ‖samGradIter lam η ρ v₀ (t + 1) -
      EuclideanSpace.single 0 (-s * samBeta lam η ρ 0)‖ ≤ lam last * ε' := by
    have hexp : (-1 : ℝ) ^ (t + 1 - T₀) * samLeadSign (samGradIter lam η ρ v₀ T₀) = -s := by
      dsimp only [s]; rw [show t + 1 - T₀ = (t - T₀) + 1 by omega, pow_succ]; ring
    rwa [hexp] at hv_t1
  exact samOscillatesNear_mono_local hε'_le
    (samOscillatesNear_of_norm_samGradIter_sub_alt hlam_anti hlam_pos hs_pm hv_t hv_t1')

private lemma measurable_samGradStep_local (lam : Fin d → ℝ) (η ρ : ℝ) :
    Measurable (samGradStep lam η ρ) := by
  have hpi : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦
      fun i : Fin d ↦ (1 - η * lam i - η * ρ * (lam i) ^ 2 / ‖v‖) * v i) :=
    measurable_pi_iff.mpr fun i ↦
      (measurable_const.sub (measurable_const.div continuous_norm.measurable)).mul
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable
  have heq : samGradStep lam η ρ =
      (WithLp.equiv 2 (Fin d → ℝ)).symm ∘
        fun v : EuclideanSpace ℝ (Fin d) ↦
          fun i : Fin d ↦ (1 - η * lam i - η * ρ * (lam i) ^ 2 / ‖v‖) * v i := by
    ext v i; simp [samGradStep_apply]
  rw [heq]
  exact (PiLp.continuous_toLp 2 _).measurable.comp hpi

private lemma measurable_samGradIter_local (lam : Fin d → ℝ) (η ρ : ℝ) :
    ∀ t : ℕ, Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ samGradIter lam η ρ v t)
  | 0 => by
      have : (fun v : EuclideanSpace ℝ (Fin d) ↦ samGradIter lam η ρ v 0) = id := by
        ext v i; simp
      rw [this]; exact measurable_id
  | t + 1 => by
      have : (fun v : EuclideanSpace ℝ (Fin d) ↦ samGradIter lam η ρ v (t + 1)) =
          samGradStep lam η ρ ∘ (fun v ↦ samGradIter lam η ρ v t) := by
        ext v i; simp
      rw [this]
      exact (measurable_samGradStep_local lam η ρ).comp (measurable_samGradIter_local lam η ρ t)

/-- The set of initial gradients whose SAM trajectory ever hits the critical sphere
`‖v_t‖ = γ_1` has Lebesgue measure zero. -/
theorem volume_exists_norm_samGradIter_eq_gamma_zero [NeZero d] {lam : Fin d → ℝ}
    (hlam_anti : Antitone lam) (hlam_pos : ∀ i, 0 < lam i) {η ρ : ℝ} (hρ : 0 < ρ)
    (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0)) :
    volume {v : EuclideanSpace ℝ (Fin d) |
      ∃ t : ℕ, ‖samGradIter lam η ρ v t‖ = samGamma lam η ρ 0} = 0 := by
  let S : Set (EuclideanSpace ℝ (Fin d)) :=
    {v | ∃ t : ℕ, ‖samGradIter lam η ρ v t‖ = samGamma lam η ρ 0}
  have hS_meas : MeasurableSet S := by
    have hEq : S = ⋃ t : ℕ, (fun v ↦ ‖samGradIter lam η ρ v t‖) ⁻¹' {samGamma lam η ρ 0} := by
      ext v; simp [S]
    rw [hEq]
    exact MeasurableSet.iUnion fun t ↦
      (measurableSet_singleton _).preimage (measurable_samGradIter_local lam η ρ t).norm
  have hcov : S = ⋃ n : ℕ, (S ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (n + 1 : ℝ)) := by
    ext v; simp only [Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun hv ↦ ⟨Nat.ceil ‖v‖, hv, (Nat.le_ceil ‖v‖).trans (by linarith)⟩, fun ⟨_, hv, _⟩ ↦ hv⟩
  change volume S = 0
  rw [hcov]
  refine measure_iUnion_null fun n ↦ ?_
  let R : ℝ := (n : ℝ) + 1
  have hR_pos : 0 < R := by positivity
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
  let ℙ : Measure (EuclideanSpace ℝ (Fin d)) := ProbabilityTheory.cond volume B
  have hvol_ne0 : volume B ≠ 0 := (Metric.measure_closedBall_pos volume 0 hR_pos).ne'
  have hvol_top : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
  have hunif : MeasureTheory.pdf.IsUniform (id : EuclideanSpace ℝ (Fin d) → _) B ℙ volume :=
    MeasureTheory.pdf.IsUniform.cond
  have hprob : IsProbabilityMeasure ℙ := hunif.isProbabilityMeasure hvol_ne0 hvol_top
  have hpdf_inst : HasPDF (id : EuclideanSpace ℝ (Fin d) → _) ℙ := hunif.hasPDF hvol_top
  let A : ℝ := (volume B).toReal⁻¹
  have hvol_pos : 0 < (volume B).toReal := ENNReal.toReal_pos hvol_ne0 hvol_top
  have hpdf_le : ∀ᵐ x ∂volume,
      pdf (id : EuclideanSpace ℝ (Fin d) → _) ℙ volume x ≤ ENNReal.ofReal A := by
    filter_upwards [hunif.pdf_eq measurableSet_closedBall] with x hx
    rw [hx]; change B.indicator ((volume B)⁻¹ • (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)) x ≤ _
    by_cases hxB : x ∈ B
    · rw [Set.indicator_of_mem hxB, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      dsimp only [A]
      rw [ENNReal.ofReal_inv_of_pos hvol_pos, ENNReal.ofReal_toReal hvol_top]
    · rw [Set.indicator_of_notMem hxB]; exact zero_le
  have htail_zero : ℙ {v : EuclideanSpace ℝ (Fin d) | R < ‖v‖} = 0 := by
    have hpre := hunif.measure_preimage
      (show MeasurableSet {v : EuclideanSpace ℝ (Fin d) | R < ‖v‖} from
        measurableSet_Ioi.preimage continuous_norm.measurable)
    have hinter : B ∩ {v : EuclideanSpace ℝ (Fin d) | R < ‖v‖} = ∅ := by
      ext v; simp [B, Metric.mem_closedBall, dist_zero_right]
    rw [Set.preimage_id, hinter, measure_empty, ENNReal.zero_div] at hpre; exact hpre
  have hPS_le : ∀ δ : ℝ, 0 < δ → (ℙ S).toReal ≤ 2 * δ := by
    intro δ hδ
    have htail_le : (ℙ {ω | R < ‖id ω‖}).toReal ≤ δ := by
      change (ℙ {v : EuclideanSpace ℝ (Fin d) | R < ‖v‖}).toReal ≤ δ
      rw [htail_zero, ENNReal.toReal_zero]; exact hδ.le
    rcases prob_forall_abs_norm_sub_gamma_ge_max (v₀ := id) (ℙ := ℙ) (R := R) (A := A)
        hpdf_inst hlam_anti hlam_pos hρ hη_pos hη_lt hδ htail_le hpdf_le with
      ⟨T₀, _, _, hΔ_pos, havoid_prob, _⟩
    have hsub : {v : EuclideanSpace ℝ (Fin d) | ∀ t : ℕ,
        samAvoidDelta d lam η ρ (max R (samGamma lam η ρ 0)) A δ T₀ ≤
          |‖samGradIter lam η ρ v t‖ - samGamma lam η ρ 0|} ⊆ Sᶜ := by
      intro v hv ⟨t, ht⟩
      have h1 := hv t; rw [ht, sub_self, abs_zero] at h1; linarith
    have hcompl_ge : 1 - 2 * δ ≤ (ℙ Sᶜ).toReal :=
      havoid_prob.trans (ENNReal.toReal_mono (measure_ne_top ℙ _) (measure_mono hsub))
    have hsum : (ℙ S).toReal + (ℙ Sᶜ).toReal = 1 := by
      rw [← ENNReal.toReal_add (measure_ne_top ℙ _) (measure_ne_top ℙ _),
        measure_add_measure_compl hS_meas, measure_univ, ENNReal.toReal_one]
    linarith
  have hPS_toReal : (ℙ S).toReal = 0 := by
    refine le_antisymm ?_ ENNReal.toReal_nonneg
    by_contra hpos; push Not at hpos
    linarith [hPS_le ((ℙ S).toReal / 4) (by linarith)]
  have hPS_zero : ℙ S = 0 :=
    ((ENNReal.toReal_eq_zero_iff (ℙ S)).mp hPS_toReal).resolve_right (measure_ne_top ℙ S)
  have hpre := hunif.measure_preimage hS_meas
  rw [Set.preimage_id, hPS_zero] at hpre
  have hBS : volume (B ∩ S) = 0 := by
    have hdiv : volume (B ∩ S) / volume B = 0 := hpre.symm
    rw [ENNReal.div_eq_zero_iff] at hdiv
    exact hdiv.resolve_right hvol_top
  rwa [Set.inter_comm]

/-- Almost-sure convergence of quadratic SAM iterates to the alternating period-2 orbit
`±(η ρ λ_1 / (2 - η λ_1)) e_1` (Theorem `\label{t:simple}`, generalized without requiring
finite second moment `𝔼[‖w₀‖²] < ∞`). -/
theorem sam_quadratic_almost_sure {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {w₀ : Ω → EuclideanSpace ℝ (Fin d)} [HasPDF w₀ ℙ]
    {lam : Fin d → ℝ} (hlam_anti : Antitone lam)
    (hlam_lt : lam ⟨1, by omega⟩ < lam ⟨0, by omega⟩) (hlam_pos : ∀ i, 0 < lam i)
    {η ρ : ℝ} (hρ : 0 < ρ) (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * lam 0)) :
    ∀ᵐ ω ∂ℙ, ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ t ≥ T, samOscillatesNear lam η ρ (w₀ ω) ε t := by
  let v₀ : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ diagCLM lam (w₀ ω)
  have hpdf_v₀ : HasPDF v₀ ℙ := hasPDF_diagCLM_comp inferInstance hlam_pos
  let Bad₁ : Set (EuclideanSpace ℝ (Fin d)) := {v | v 0 = 0}
  let Bad₂ : Set (EuclideanSpace ℝ (Fin d)) :=
    {v | ∃ t : ℕ, ‖samGradIter lam η ρ v t‖ = samGamma lam η ρ 0}
  have hBad₁_zero : volume Bad₁ = 0 := by
    let K : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      LinearMap.ker (EuclideanSpace.proj (0 : Fin d)).toLinearMap
    have hK_ne : K ≠ ⊤ := by
      intro htop
      have hmem : EuclideanSpace.single (0 : Fin d) (1 : ℝ) ∈ K := htop.symm ▸ Submodule.mem_top
      have h0 : (EuclideanSpace.single (0 : Fin d) (1 : ℝ)) 0 = 0 := hmem
      simp [EuclideanSpace.single] at h0
    have hK_eq : (K : Set (EuclideanSpace ℝ (Fin d))) = Bad₁ := by ext v; rfl
    rw [← hK_eq]
    exact Measure.addHaar_submodule volume K hK_ne
  have hBad₂_zero : volume Bad₂ = 0 :=
    volume_exists_norm_samGradIter_eq_gamma_zero hlam_anti hlam_pos hρ hη_pos hη_lt
  have hvol_bad : volume (Bad₁ ∪ Bad₂) = 0 :=
    le_antisymm ((measure_union_le _ _).trans (by rw [hBad₁_zero, hBad₂_zero, add_zero])) zero_le
  have hmap_ac : Measure.map v₀ ℙ ≪ volume := by
    rw [map_eq_withDensity_pdf v₀ ℙ volume]
    exact withDensity_absolutelyContinuous _ _
  have hae_v₀ : ∀ᵐ v ∂(Measure.map v₀ ℙ), v ∉ Bad₁ ∪ Bad₂ := by
    rw [ae_iff]; simp only [not_not]; exact hmap_ac hvol_bad
  have hae_ω : ∀ᵐ ω ∂ℙ, v₀ ω ∉ Bad₁ ∪ Bad₂ :=
    ae_of_ae_map (HasPDF.aemeasurable v₀ ℙ volume) hae_v₀
  filter_upwards [hae_ω] with ω hω
  have hv₀_0 : v₀ ω 0 ≠ 0 := fun h ↦ hω (Or.inl h)
  have hw₀_0 : w₀ ω 0 ≠ 0 := fun h ↦
    hv₀_0 (by dsimp only [v₀]; rw [diagCLM_apply, h, mul_zero])
  have havoid : ∀ t : ℕ, ‖samGradIter lam η ρ (diagCLM lam (w₀ ω)) t‖ ≠ samGamma lam η ρ 0 :=
    fun t ht ↦ hω (Or.inr ⟨t, ht⟩)
  exact samOscillatesNear_eventually_of_ne hd hlam_anti hlam_lt hlam_pos hρ hη_pos hη_lt
    hw₀_0 havoid

end AlmostSureConvergence

end Papers.arxiv_2210_01513
