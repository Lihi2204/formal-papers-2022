module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antônio H. Ribeiro, Dave Zachariah, Thomas
   B. Schön, "Surprises in adversarially-trained linear regression", arXiv:2205.12695 (v1),
   https://arxiv.org/abs/2205.12695. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_12695.Overparameterized

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Multi-Observation Entrywise Threshold Claims

Formalization under standard Lean axioms of explicit full-row-rank overparameterized ($n = 2 <
m = 3$) counterexamples refuting the $n \ge 2$ extensions of Propositions 4
(`sec:minimizer-lp-attacks`) and 5 (`sec:minimizer-l2-attacks`) and their component subdifferential
steps (`main.tex` lines 451 and 469) in Antônio H. Ribeiro, Dave Zachariah, and Thomas B. Schön,
*Surprises in adversarially-trained linear regression* (`arXiv:2205.12695v1`), together with the
explicit universal-negation disproofs and a joint standing-hypothesis non-vacuity witness:

1. **Proposition 4 counterexamples ($p = \infty$, $p = 2$, and general $p \ge 1$)**:
   `Papers.«arxiv-2205.12695».counterexample_prop_lp_linf` and
   `Papers.«arxiv-2205.12695».counterexample_prop_lp_l2` construct a $2 \times 3$ full-row-rank
   matrix $X$ with all entries in $\{1, 2\}$ ($\gamma_{\min}(X) = 1$), response $y = (-1, 1)$, and
   $\delta = 1/2 \in (0, \gamma_{\min}(X))$ for which global minimizers exist and every global
   minimizer satisfies $X\beta \ne y$; extending this construction to every $p \in [1, \infty]$
   yields the universal-negation disproofs
   `Papers.«arxiv-2205.12695».not_forall_minimizer_lp_attacks` and
   `Papers.«arxiv-2205.12695».not_exists_minimizer_lp_attacks`.
2. **Proposition 5 reduced-$QR$ counterexample ($p = 2$)**:
   `Papers.«arxiv-2205.12695».counterexample_prop_l2_orth` constructs an exact rational orthonormal
   row basis $Q \in \mathbb{R}^{2 \times 3}$ ($Q Q^\top = I_2$) and full-row-rank design matrix $X$
   with reduced-$QR$ factor $X Q^\top = \begin{bmatrix} 1 & 0 \\ 2 & 1 \end{bmatrix}$
   ($\gamma_{\min}(X Q^\top) = 1$), response $y = (1, -1)$, and $\delta = 1/2 \in
   (0, \gamma_{\min}(X Q^\top))$ for which global minimizers exist and every global minimizer
   satisfies $X\beta \ne y$, yielding the universal-negation disproofs
   `Papers.«arxiv-2205.12695».not_forall_minimizer_l2_attacks` and
   `Papers.«arxiv-2205.12695».not_exists_minimizer_l2_attacks`.
3. **Component subdifferential counterexamples (`TauCeti.subdifferential`)**:
   `Papers.«arxiv-2205.12695».counterexample_subdiff_step_l2` and
   `Papers.«arxiv-2205.12695».counterexample_subdiff_step_lp` refute the single-component
   subdifferential equivalences asserted on `main.tex` lines 451 and 469 by exhibiting interpolating
   points where $y_i = r_i^\top \alpha$ (respectively $y_i = x_i^\top \beta$) and
   $0 < \delta < \gamma_{\min}$, yet $0 \notin \partial f_i(Q^\top \alpha)$ and
   $0 \notin \partial g_i(\beta)$.
4. **Standing-hypothesis non-vacuity witness**:
   `Papers.«arxiv-2205.12695».exists_standing_hypotheses_witness` inhabits all standing
   overparameterized, reduced-$QR$, entrywise-minimum, right-inverse column-norm, and
   minimum-$\ell_1$/$\ell_2$-interpolator hypotheses jointly on a concrete $2 \times 3$ instance.

## Main declarations

* `Papers.«arxiv-2205.12695».counterexample_prop_lp_linf`,
  `Papers.«arxiv-2205.12695».counterexample_prop_lp_l2`,
  `Papers.«arxiv-2205.12695».not_forall_minimizer_lp_attacks`,
  `Papers.«arxiv-2205.12695».not_exists_minimizer_lp_attacks`.
* `Papers.«arxiv-2205.12695».counterexample_prop_l2_orth`,
  `Papers.«arxiv-2205.12695».not_forall_minimizer_l2_attacks`,
  `Papers.«arxiv-2205.12695».not_exists_minimizer_l2_attacks`.
* `Papers.«arxiv-2205.12695».counterexample_subdiff_step_l2`,
  `Papers.«arxiv-2205.12695».counterexample_subdiff_step_lp`.
* `Papers.«arxiv-2205.12695».exists_standing_hypotheses_witness`.

## Source correspondence

From `main.tex` (`arXiv:2205.12695v1`, Section 3):

* Proposition 4 (`sec:minimizer-lp-attacks`, `main.tex` lines 306–309) and Section 3.4
  (`main.tex` line 469): `counterexample_prop_lp_linf`, `counterexample_prop_lp_l2`,
  `not_forall_minimizer_lp_attacks`, `not_exists_minimizer_lp_attacks`,
  `counterexample_subdiff_step_lp`.
* Proposition 5 (`sec:minimizer-l2-attacks`, `main.tex` lines 384–387) and Section 3.3
  (`main.tex` lines 391, 451, 456): `counterexample_prop_l2_orth`,
  `not_forall_minimizer_l2_attacks`, `not_exists_minimizer_l2_attacks`,
  `counterexample_subdiff_step_l2`.
* Standing overparameterized and reduced-$QR$ hypotheses (Section 1.2 & Section 3):
  `exists_standing_hypotheses_witness`.

## Formalization notes

Documents and verifies the multi-observation ($n = 2 < m = 3$) counterexamples summarized in
`Papers/arxiv-2205.12695/README.md` (`## Formalization Notes` and `## Refuted Key Results`).
-/

public section

noncomputable section

open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2205_12695

/-! ### 1. Coercivity Helper and Entrywise-Minimum Base Matrix -/

section Helpers

private lemma rank_eq_of_mul_eq_one {n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ}
    {B : Matrix (Fin m) (Fin n) ℝ} (hXB : X * B = 1) :
    X.rank = n := by
  have hrange : LinearMap.range X.mulVecLin = ⊤ := by
    rw [eq_top_iff]
    intro v _
    refine ⟨B *ᵥ v, ?_⟩
    change X *ᵥ (B *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, hXB, Matrix.one_mulVec]
  rw [Matrix.rank, hrange, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

private lemma exists_isMinOn_empiricalAdvRisk {n m : ℕ} [NeZero n] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ βMin : Fin m → ℝ, IsMinOn (ProbabilityTheory.empiricalAdvRisk p X y δ) Set.univ βMin := by
  classical
  let q := ENNReal.conjExponent p
  have hpq : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent Fact.out
  have hq : Fact (1 ≤ q) := ⟨(ENNReal.isConjExponent_comm.mp hpq).one_le⟩
  let e : WithLp q (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) := WithLp.linearEquiv q ℝ (Fin m → ℝ)
  have hfin : FiniteDimensional ℝ (WithLp q (Fin m → ℝ)) := e.symm.finiteDimensional
  have hprop : ProperSpace (WithLp q (Fin m → ℝ)) := FiniteDimensional.proper ℝ _
  let C₀ : ℝ := ProbabilityTheory.empiricalAdvRisk p X y δ 0
  have hC₀_nonneg : 0 ≤ C₀ := ProbabilityTheory.empiricalAdvRisk_nonneg p X y δ 0
  let R : ℝ := Real.sqrt (C₀ / δ ^ 2) + 1
  have hR_nonneg : 0 ≤ R := by positivity
  have hsqrt_lt : Real.sqrt (C₀ / δ ^ 2) < R := lt_add_one _
  have hsq_lt : C₀ / δ ^ 2 < R ^ 2 := by
    calc
      C₀ / δ ^ 2 = Real.sqrt (C₀ / δ ^ 2) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ < R ^ 2 := pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg _) (by norm_num)
  have hC₀_lt : C₀ < δ ^ 2 * R ^ 2 := by
    have hmul := (div_lt_iff₀ (sq_pos_of_pos hδ)).mp hsq_lt
    linarith
  let K : Set (Fin m → ℝ) := e '' Metric.closedBall (0 : WithLp q (Fin m → ℝ)) R
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : WithLp q (Fin m → ℝ)) R).image
      e.toLinearMap.continuous_of_finiteDimensional
  have h0K : (0 : Fin m → ℝ) ∈ K := ⟨0, Metric.mem_closedBall_self hR_nonneg, rfl⟩
  have hcont : Continuous (ProbabilityTheory.empiricalAdvRisk p X y δ) := by
    have heq : ProbabilityTheory.empiricalAdvRisk p X y δ =
        fun β ↦ (∑ i : Fin n, (|y i - (X *ᵥ β) i| + δ * ‖e.symm β‖) ^ 2) / (n : ℝ) := by
      ext β
      exact dualFormulationAdversarialRisk hpq X y hδ.le β
    rw [heq]
    have hnorm_cont : Continuous (fun β : Fin m → ℝ ↦ ‖e.symm β‖) :=
      continuous_norm.comp e.symm.toLinearMap.continuous_of_finiteDimensional
    have hcoord_cont : ∀ i : Fin n, Continuous (fun β : Fin m → ℝ ↦ (X *ᵥ β) i) := fun i ↦
      ((LinearMap.proj i).comp X.mulVecLin).continuous_of_finiteDimensional
    fun_prop
  obtain ⟨βMin, _, hβMin⟩ := hK.exists_isMinOn ⟨0, h0K⟩ hcont.continuousOn
  refine ⟨βMin, fun β' _ ↦ ?_⟩
  rcases le_or_gt ‖WithLp.toLp q β'‖ R with hle | hgt
  · exact hβMin ⟨WithLp.toLp q β', mem_closedBall_zero_iff.mpr hle, rfl⟩
  · have hmin_le : ProbabilityTheory.empiricalAdvRisk p X y δ βMin ≤ C₀ := hβMin h0K
    have hpow_lt : R ^ 2 < ‖WithLp.toLp q β'‖ ^ 2 := pow_lt_pow_left₀ hgt hR_nonneg (by norm_num)
    have hquad_lt : δ ^ 2 * R ^ 2 < δ ^ 2 * ‖WithLp.toLp q β'‖ ^ 2 :=
      mul_lt_mul_of_pos_left hpow_lt (sq_pos_of_pos hδ)
    have hadd := empiricalAdvRisk_eq_mse_add_cross_add_pen hpq X y hδ.le β'
    have hquad_le : δ ^ 2 * ‖WithLp.toLp q β'‖ ^ 2 ≤
        ProbabilityTheory.empiricalAdvRisk p X y δ β' := by
      have ht1 : 0 ≤ ‖WithLp.toLp 2 (y - X *ᵥ β')‖ ^ 2 / (n : ℝ) := by positivity
      have ht2 : 0 ≤ (2 * δ / (n : ℝ)) * ‖WithLp.toLp q β'‖ * ‖WithLp.toLp 1 (y - X *ᵥ β')‖ := by
        have hdn : 0 ≤ 2 * δ / (n : ℝ) := div_nonneg (by linarith) (by positivity)
        exact mul_nonneg (mul_nonneg hdn (norm_nonneg _)) (norm_nonneg _)
      linarith
    exact lt_of_le_of_lt hmin_le (lt_trans hC₀_lt (lt_of_lt_of_le hquad_lt hquad_le)) |>.le

private lemma not_mulVec_eq_of_isMinOn {n m : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {X : Matrix (Fin n) (Fin m) ℝ} {y : Fin n → ℝ} {δ : ℝ}
    (hlt : ∀ β : Fin m → ℝ, X *ᵥ β = y →
      ProbabilityTheory.empiricalAdvRisk p X y δ 0 <
        ProbabilityTheory.empiricalAdvRisk p X y δ β)
    (βMin : Fin m → ℝ)
    (hmin : IsMinOn (ProbabilityTheory.empiricalAdvRisk p X y δ) Set.univ βMin) :
    X *ᵥ βMin ≠ y :=
  fun hxy ↦ (hlt βMin hxy).not_ge (hmin (Set.mem_univ 0))

private def ceLpX : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then 1 else 2

private def ceLpY : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 1

private lemma counterexample_lp_base :
    ceLpX.rank = 2 ∧ gammaMin ceLpX = 1 ∧ (∀ i j, ceLpX i j ≠ 0) ∧ (∀ i, ceLpY i ≠ 0) ∧
      (∀ β : Fin 3 → ℝ, ceLpX *ᵥ β = ceLpY → β 0 = -3 ∧ β 1 + β 2 = 2) := by
  have hrank : ceLpX.rank = 2 := by
    refine rank_eq_of_mul_eq_one (B := Matrix.of fun j i ↦
      if j = 0 then (if i = 0 then 2 else -1)
      else if j = 1 then (if i = 0 then -1 else 1)
      else 0) ?_
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [ceLpX, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hge : ∀ i j, 1 ≤ |ceLpX i j| := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ceLpX]
  have hne : ∀ i j, ceLpX i j ≠ 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ceLpX]
  have hgamma : gammaMin ceLpX = 1 := by
    apply le_antisymm
    · simpa [ceLpX] using gammaMin_le_abs_of_ne_zero (hne 0 0)
    · have hs : (Finset.univ.filter fun p : Fin 2 × Fin 3 ↦ ceLpX p.1 p.2 ≠ 0).Nonempty :=
        ⟨(0, 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne 0 0⟩⟩
      rw [gammaMin_def, dite_eq_left hs]
      exact Finset.le_inf' hs _ fun p _ ↦ hge p.1 p.2
  have hy : ∀ i, ceLpY i ≠ 0 := by
    intro i
    fin_cases i <;> simp [ceLpY]
  have hsol : ∀ β : Fin 3 → ℝ, ceLpX *ᵥ β = ceLpY → β 0 = -3 ∧ β 1 + β 2 = 2 := by
    intro β hβ
    have hr0 : β 0 + β 1 + β 2 = -1 := by
      simpa [ceLpX, ceLpY, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hβ 0
    have hr1 : β 0 + 2 * β 1 + 2 * β 2 = 1 := by
      simpa [ceLpX, ceLpY, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hβ 1
    exact ⟨by linarith, by linarith⟩
  exact ⟨hrank, hgamma, hne, hy, hsol⟩

private lemma counterexample_lp_all_p (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    let δ : ℝ := 1 / 2
    ceLpX.rank = 2 ∧ gammaMin ceLpX = 1 ∧ (∀ i j, ceLpX i j ≠ 0) ∧ (∀ i, ceLpY i ≠ 0) ∧
      0 < δ ∧ δ < gammaMin ceLpX ∧
      (∃ βMin, IsMinOn (ProbabilityTheory.empiricalAdvRisk p ceLpX ceLpY δ) Set.univ βMin) ∧
      (∀ β : Fin 3 → ℝ, ceLpX *ᵥ β = ceLpY →
        ProbabilityTheory.empiricalAdvRisk p ceLpX ceLpY δ 0 <
          ProbabilityTheory.empiricalAdvRisk p ceLpX ceLpY δ β) ∧
      (∀ βMin : Fin 3 → ℝ,
        IsMinOn (ProbabilityTheory.empiricalAdvRisk p ceLpX ceLpY δ) Set.univ βMin →
          ceLpX *ᵥ βMin ≠ ceLpY) := by
  intro δ
  obtain ⟨hrank, hgamma, hne, hy, hsol⟩ := counterexample_lp_base
  have hδpos : 0 < δ := by norm_num
  have hδlt : δ < gammaMin ceLpX := by rw [hgamma]; norm_num
  have hex : ∃ βMin, IsMinOn (ProbabilityTheory.empiricalAdvRisk p ceLpX ceLpY δ) Set.univ βMin :=
    exists_isMinOn_empiricalAdvRisk p ceLpX ceLpY hδpos
  have hlt : ∀ β : Fin 3 → ℝ, ceLpX *ᵥ β = ceLpY →
      ProbabilityTheory.empiricalAdvRisk p ceLpX ceLpY δ 0 <
        ProbabilityTheory.empiricalAdvRisk p ceLpX ceLpY δ β := by
    intro β hβ
    let q := ENNReal.conjExponent p
    have hpq : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent Fact.out
    have hq : Fact (1 ≤ q) := ⟨(ENNReal.isConjExponent_comm.mp hpq).one_le⟩
    have h0 : ProbabilityTheory.empiricalAdvRisk p ceLpX ceLpY δ 0 = 1 := by
      rw [ProbabilityTheory.empiricalAdvRisk_zero_param p ceLpX ceLpY hδpos.le,
        Fin.sum_univ_two, Fintype.card_fin]
      simp [ceLpY]
    obtain ⟨hβ0, _⟩ := hsol β hβ
    have hnorm : 3 ≤ ‖WithLp.toLp q β‖ := by
      have hle : ‖(WithLp.toLp q β) 0‖ ≤ ‖WithLp.toLp q β‖ :=
        PiLp.norm_apply_le (WithLp.toLp q β) 0
      simpa [Real.norm_eq_abs, hβ0] using hle
    rw [h0, empiricalAdvRisk_eq_sq_of_mulVec_eq hpq hβ hδpos.le]
    dsimp [δ]
    nlinarith
  exact ⟨hrank, hgamma, hne, hy, hδpos, hδlt, hex, hlt, not_mulVec_eq_of_isMinOn p hlt⟩

private def ceQ : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦
  if i = 0 then (if j = 0 then 2 / 7 else if j = 1 then 3 / 7 else 6 / 7)
  else (if j = 0 then 6 / 7 else if j = 1 then 2 / 7 else -3 / 7)

private def ceX : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦
  if i = 0 then (if j = 0 then 2 / 7 else if j = 1 then 3 / 7 else 6 / 7)
  else (if j = 0 then 10 / 7 else if j = 1 then 8 / 7 else 9 / 7)

private def ceLinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i k ↦
  if i = 0 then (if k = 0 then 1 else 0) else (if k = 0 then -2 else 1)

private def ceY : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1

private lemma counterexample_l2_orth_reduced_rank :
    (ceX * ceQᵀ) * ceLinv = 1 ∧ (ceX * ceQᵀ).rank = 2 := by
  have hXQL : (ceX * ceQᵀ) * ceLinv = 1 := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [ceX, ceQ, ceLinv, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;>
      norm_num
  exact ⟨hXQL, rank_eq_of_mul_eq_one hXQL⟩

end Helpers

/-! ### 2. Counterexamples to Propositions 4 and 5 at $n = 2 < m = 3$ -/

section PropositionCounterexamples

/-- Explicit $2 \times 3$ full-row-rank counterexample showing failure of the entrywise-minimum
threshold $0 < \delta < \gamma_{\min}(X)$ for $\ell_\infty$-adversarial training ($p = \infty$) at
$n = 2$: with $\gamma_{\min}(X) = 1$, $y = (-1, 1)$, and $\delta = 1/2 \in (0, \gamma_{\min}(X))$,
global minimizers exist and every global minimizer satisfies $X\beta \ne y$. -/
theorem counterexample_prop_lp_linf :
    let X : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then 1 else 2
    let y : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 1
    let δ : ℝ := 1 / 2
    X.rank = 2 ∧ gammaMin X = 1 ∧ (∀ i j, X i j ≠ 0) ∧ (∀ i, y i ≠ 0) ∧
      0 < δ ∧ δ < gammaMin X ∧
      (∃ βMin, IsMinOn (ProbabilityTheory.empiricalAdvRisk ⊤ X y δ) Set.univ βMin) ∧
      (∀ β : Fin 3 → ℝ, X *ᵥ β = y →
        ProbabilityTheory.empiricalAdvRisk ⊤ X y δ 0 <
          ProbabilityTheory.empiricalAdvRisk ⊤ X y δ β) ∧
      (∀ βMin : Fin 3 → ℝ,
        IsMinOn (ProbabilityTheory.empiricalAdvRisk ⊤ X y δ) Set.univ βMin →
          X *ᵥ βMin ≠ y) :=
  counterexample_lp_all_p ⊤

/-- Explicit $2 \times 3$ full-row-rank counterexample showing failure of the entrywise-minimum
threshold $0 < \delta < \gamma_{\min}(X)$ for $\ell_2$-adversarial training ($p = 2$) at $n = 2$:
with $\gamma_{\min}(X) = 1$, $y = (-1, 1)$, and $\delta = 1/2 \in (0, \gamma_{\min}(X))$, global
minimizers exist and every global minimizer satisfies $X\beta \ne y$. -/
theorem counterexample_prop_lp_l2 :
    let X : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then 1 else 2
    let y : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 1
    let δ : ℝ := 1 / 2
    X.rank = 2 ∧ gammaMin X = 1 ∧ (∀ i j, X i j ≠ 0) ∧ (∀ i, y i ≠ 0) ∧
      0 < δ ∧ δ < gammaMin X ∧
      (∃ βMin, IsMinOn (ProbabilityTheory.empiricalAdvRisk 2 X y δ) Set.univ βMin) ∧
      (∀ β : Fin 3 → ℝ, X *ᵥ β = y →
        ProbabilityTheory.empiricalAdvRisk 2 X y δ 0 <
          ProbabilityTheory.empiricalAdvRisk 2 X y δ β) ∧
      (∀ βMin : Fin 3 → ℝ,
        IsMinOn (ProbabilityTheory.empiricalAdvRisk 2 X y δ) Set.univ βMin →
          X *ᵥ βMin ≠ y) :=
  counterexample_lp_all_p 2

/-- Explicit $2 \times 3$ reduced-$QR$ counterexample showing failure of the projected
entrywise-minimum threshold $0 < \delta < \gamma_{\min}(X Q^\top)$ for $\ell_2$-adversarial
training at $n = 2$: $Q \in \mathbb{R}^{2 \times 3}$ has orthonormal rows ($Q Q^\top = I_2$)
spanning the rows of $X$ ($(X Q^\top) Q = X$) with lower-triangular factor
$X Q^\top = \begin{bmatrix} 1 & 0 \\ 2 & 1 \end{bmatrix}$ ($\gamma_{\min}(X Q^\top) = 1$), yet for
$y = (1, -1)$ and $\delta = 1/2 \in (0, \gamma_{\min}(X Q^\top))$, global minimizers exist and
every global minimizer satisfies $X\beta \ne y$. -/
theorem counterexample_prop_l2_orth :
    let Q : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 2 / 7 else if j = 1 then 3 / 7 else 6 / 7)
        else (if j = 0 then 6 / 7 else if j = 1 then 2 / 7 else -3 / 7)
    let X : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 2 / 7 else if j = 1 then 3 / 7 else 6 / 7)
        else (if j = 0 then 10 / 7 else if j = 1 then 8 / 7 else 9 / 7)
    let y : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
    let δ : ℝ := 1 / 2
    X.rank = 2 ∧ Q * Qᵀ = 1 ∧ (X * Qᵀ) * Q = X ∧ (X * Qᵀ) 0 1 = 0 ∧
      gammaMin (X * Qᵀ) = 1 ∧ (∀ i j, X i j ≠ 0) ∧ (∀ i, y i ≠ 0) ∧
      0 < δ ∧ δ < gammaMin (X * Qᵀ) ∧
      (∃ βMin, IsMinOn (ProbabilityTheory.empiricalAdvRisk 2 X y δ) Set.univ βMin) ∧
      (∀ β : Fin 3 → ℝ, X *ᵥ β = y →
        ProbabilityTheory.empiricalAdvRisk 2 X y δ 0 <
          ProbabilityTheory.empiricalAdvRisk 2 X y δ β) ∧
      (∀ βMin : Fin 3 → ℝ,
        IsMinOn (ProbabilityTheory.empiricalAdvRisk 2 X y δ) Set.univ βMin →
          X *ᵥ βMin ≠ y) := by
  intro Q X y δ
  have hQ : Q * Qᵀ = 1 := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hXQT_eval : X * Qᵀ =
      Matrix.of fun i k : Fin 2 ↦
        if i = 0 then (if k = 0 then 1 else 0) else (if k = 0 then 2 else 1) := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [X, Q, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hXQ : (X * Qᵀ) * Q = X := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, Q, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hupper : (X * Qᵀ) 0 1 = 0 := by rw [hXQT_eval]; simp
  have hrank : X.rank = 2 := by
    let Linv : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i k ↦ if i = 0 then (if k = 0 then 1 else 0) else (if k = 0 then -2 else 1)
    refine rank_eq_of_mul_eq_one (B := Qᵀ * Linv) ?_
    have hXQL : (X * Qᵀ) * Linv = 1 := by
      ext i k
      rw [hXQT_eval]
      fin_cases i <;> fin_cases k <;>
        simp [Linv, Matrix.mul_apply, Fin.sum_univ_two]
    calc
      X * (Qᵀ * Linv) = (X * Qᵀ) * Linv := (Matrix.mul_assoc X Qᵀ Linv).symm
      _ = 1 := hXQL
  have hgamma : gammaMin (X * Qᵀ) = 1 := by
    have h00 : (X * Qᵀ) 0 0 = 1 := by rw [hXQT_eval]; simp
    have h00_ne : (X * Qᵀ) 0 0 ≠ 0 := by rw [h00]; norm_num
    apply le_antisymm
    · simpa [h00] using gammaMin_le_abs_of_ne_zero h00_ne
    · have hs : (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ (X * Qᵀ) p.1 p.2 ≠ 0).Nonempty :=
        ⟨(0, 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h00_ne⟩⟩
      rw [gammaMin_def, dite_eq_left hs]
      refine Finset.le_inf' hs _ fun p hp ↦ ?_
      have hp_ne : (X * Qᵀ) p.1 p.2 ≠ 0 := (Finset.mem_filter.mp hp).2
      rcases p with ⟨i, k⟩
      fin_cases i <;> fin_cases k
      · simp [hXQT_eval]
      · exact False.elim (hp_ne hupper)
      · simp [hXQT_eval]
      · simp [hXQT_eval]
  have hX_ne : ∀ i j, X i j ≠ 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [X]
  have hy_ne : ∀ i, y i ≠ 0 := by
    intro i
    fin_cases i <;> simp [y]
  have hδpos : 0 < δ := by norm_num
  have hδlt : δ < gammaMin (X * Qᵀ) := by rw [hgamma]; norm_num
  have hex : ∃ βMin, IsMinOn (ProbabilityTheory.empiricalAdvRisk 2 X y δ) Set.univ βMin :=
    exists_isMinOn_empiricalAdvRisk 2 X y hδpos
  have hlt : ∀ β : Fin 3 → ℝ, X *ᵥ β = y →
      ProbabilityTheory.empiricalAdvRisk 2 X y δ 0 <
        ProbabilityTheory.empiricalAdvRisk 2 X y δ β := by
    intro β hβ
    have hpq : (2 : ℝ≥0∞).HolderConjugate 2 := inferInstance
    have h0 : ProbabilityTheory.empiricalAdvRisk 2 X y δ 0 = 1 := by
      rw [ProbabilityTheory.empiricalAdvRisk_zero_param 2 X y hδpos.le,
        Fin.sum_univ_two, Fintype.card_fin]
      simp [y]
    have hrow0 : (2 / 7 : ℝ) * β 0 + (3 / 7 : ℝ) * β 1 + (6 / 7 : ℝ) * β 2 = 1 := by
      simpa [X, y, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hβ 0
    have hrow1 : (10 / 7 : ℝ) * β 0 + (8 / 7 : ℝ) * β 1 + (9 / 7 : ℝ) * β 2 = -1 := by
      simpa [X, y, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hβ 1
    have hq0 : 2 * β 0 + 3 * β 1 + 6 * β 2 = 7 := by linarith
    have hq1 : 6 * β 0 + 2 * β 1 - 3 * β 2 = -21 := by linarith
    have hlagrange :
        49 * (β 0 ^ 2 + β 1 ^ 2 + β 2 ^ 2) =
          (2 * β 0 + 3 * β 1 + 6 * β 2) ^ 2 +
            (6 * β 0 + 2 * β 1 - 3 * β 2) ^ 2 +
            (3 * β 0 - 6 * β 1 + 2 * β 2) ^ 2 := by ring
    have hnorm_sq : ‖WithLp.toLp 2 β‖ ^ 2 = β 0 ^ 2 + β 1 ^ 2 + β 2 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin 3 ↦ ℝ), Fin.sum_univ_three]
      simp [Real.norm_eq_abs]
    rw [h0, empiricalAdvRisk_eq_sq_of_mulVec_eq hpq hβ hδpos.le, hnorm_sq]
    dsimp [δ]
    nlinarith [sq_nonneg (3 * β 0 - 6 * β 1 + 2 * β 2)]
  exact ⟨hrank, hQ, hXQ, hupper, hgamma, hX_ne, hy_ne, hδpos, hδlt, hex, hlt,
    not_mulVec_eq_of_isMinOn 2 hlt⟩

/-- Universal-negation refutation of Proposition 4 (`sec:minimizer-lp-attacks`,
`main.tex` lines 306–309) in the universal-minimizer form: for every $p \in [1, \infty]$, there
exist full-row-rank overparameterized data $(X, y)$ with $n = 2 < m = 3$, all entries nonzero,
and $0 < \delta < \gamma_{\min}(X)$, together with a global minimizer $\beta$ of
`ProbabilityTheory.empiricalAdvRisk p X y δ`, such that $X\beta \ne y$. -/
theorem not_forall_minimizer_lp_attacks (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ (∀ {n m : ℕ} [NeZero n] (X : Matrix (Fin n) (Fin m) ℝ),
      X.rank = n → n < m → (∀ i j, X i j ≠ 0) →
      ∀ (y : Fin n → ℝ), (∀ i, y i ≠ 0) →
      ∀ (δ : ℝ), 0 < δ → δ < gammaMin X →
      ∀ (β : Fin m → ℝ), IsMinOn (ProbabilityTheory.empiricalAdvRisk p X y δ) Set.univ β →
        X *ᵥ β = y) := by
  intro h
  let δ : ℝ := 1 / 2
  obtain ⟨hrank, _, hX_ne, hy_ne, hδpos, hδlt, ⟨βMin, hmin⟩, _, hnot_interp⟩ :=
    counterexample_lp_all_p p
  exact hnot_interp βMin hmin
    (h (n := 2) (m := 3) ceLpX hrank (by norm_num) hX_ne ceLpY hy_ne δ hδpos hδlt βMin hmin)

/-- Universal-negation refutation of Proposition 4 (`sec:minimizer-lp-attacks`,
`main.tex` lines 306–309) in the existential-interpolating-minimizer form: for every
$p \in [1, \infty]$, there exist full-row-rank overparameterized data $(X, y)$ with $n = 2 < m = 3$,
all entries nonzero, and $0 < \delta < \gamma_{\min}(X)$ such that no global minimizer $\beta$ of
`ProbabilityTheory.empiricalAdvRisk p X y δ` satisfies $X\beta = y$. -/
theorem not_exists_minimizer_lp_attacks (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ (∀ {n m : ℕ} [NeZero n] (X : Matrix (Fin n) (Fin m) ℝ),
      X.rank = n → n < m → (∀ i j, X i j ≠ 0) →
      ∀ (y : Fin n → ℝ), (∀ i, y i ≠ 0) →
      ∀ (δ : ℝ), 0 < δ → δ < gammaMin X →
      ∃ β : Fin m → ℝ, IsMinOn (ProbabilityTheory.empiricalAdvRisk p X y δ) Set.univ β ∧
        X *ᵥ β = y) := by
  intro h
  let δ : ℝ := 1 / 2
  obtain ⟨hrank, _, hX_ne, hy_ne, hδpos, hδlt, _, _, hnot_interp⟩ :=
    counterexample_lp_all_p p
  obtain ⟨βMin, hmin, hinterp⟩ :=
    h (n := 2) (m := 3) ceLpX hrank (by norm_num) hX_ne ceLpY hy_ne δ hδpos hδlt
  exact hnot_interp βMin hmin hinterp

/-- Universal-negation refutation of Proposition 5 (`sec:minimizer-l2-attacks`,
`main.tex` lines 384–387) in the universal-minimizer form: there exist full-row-rank
overparameterized data $(X, Q, y)$ with $n = 2 < m = 3$, $Q Q^\top = I_2$, $(X Q^\top) Q = X$,
$\mathrm{rank}(X Q^\top) = 2$, all entries of $X$ nonzero, and
$0 < \delta < \gamma_{\min}(X Q^\top)$, together with a global minimizer $\beta$ of
`ProbabilityTheory.empiricalAdvRisk 2 X y δ`, such that $X\beta \ne y$. -/
theorem not_forall_minimizer_l2_attacks :
    ¬ (∀ {n m : ℕ} [NeZero n] (X Q : Matrix (Fin n) (Fin m) ℝ),
      X.rank = n → n < m → Q * Qᵀ = 1 → (X * Qᵀ) * Q = X → (X * Qᵀ).rank = n →
      (∀ i j, X i j ≠ 0) →
      ∀ (y : Fin n → ℝ), (∀ i, y i ≠ 0) →
      ∀ (δ : ℝ), 0 < δ → δ < gammaMin (X * Qᵀ) →
      ∀ (β : Fin m → ℝ), IsMinOn (ProbabilityTheory.empiricalAdvRisk 2 X y δ) Set.univ β →
        X *ᵥ β = y) := by
  intro h
  let δ : ℝ := 1 / 2
  obtain ⟨hrank, hQ, hXQ, _, _, hX_ne, hy_ne, hδpos, hδlt, ⟨βMin, hmin⟩, _, hnot_interp⟩ :=
    counterexample_prop_l2_orth
  obtain ⟨_, hXQT_rank⟩ := counterexample_l2_orth_reduced_rank
  exact hnot_interp βMin hmin
    (h (n := 2) (m := 3) ceX ceQ hrank (by norm_num) hQ hXQ hXQT_rank
      hX_ne ceY hy_ne δ hδpos hδlt βMin hmin)

/-- Universal-negation refutation of Proposition 5 (`sec:minimizer-l2-attacks`,
`main.tex` lines 384–387) in the existential-interpolating-minimizer form: there exist full-row-rank
overparameterized data $(X, Q, y)$ with $n = 2 < m = 3$, $Q Q^\top = I_2$, $(X Q^\top) Q = X$,
$\mathrm{rank}(X Q^\top) = 2$, all entries of $X$ nonzero, and
$0 < \delta < \gamma_{\min}(X Q^\top)$ such that no global minimizer $\beta$ of
`ProbabilityTheory.empiricalAdvRisk 2 X y δ` satisfies $X\beta = y$. -/
theorem not_exists_minimizer_l2_attacks :
    ¬ (∀ {n m : ℕ} [NeZero n] (X Q : Matrix (Fin n) (Fin m) ℝ),
      X.rank = n → n < m → Q * Qᵀ = 1 → (X * Qᵀ) * Q = X → (X * Qᵀ).rank = n →
      (∀ i j, X i j ≠ 0) →
      ∀ (y : Fin n → ℝ), (∀ i, y i ≠ 0) →
      ∀ (δ : ℝ), 0 < δ → δ < gammaMin (X * Qᵀ) →
      ∃ β : Fin m → ℝ, IsMinOn (ProbabilityTheory.empiricalAdvRisk 2 X y δ) Set.univ β ∧
        X *ᵥ β = y) := by
  intro h
  let δ : ℝ := 1 / 2
  obtain ⟨hrank, hQ, hXQ, _, _, hX_ne, hy_ne, hδpos, hδlt, _, _, hnot_interp⟩ :=
    counterexample_prop_l2_orth
  obtain ⟨_, hXQT_rank⟩ := counterexample_l2_orth_reduced_rank
  obtain ⟨βMin, hmin, hinterp⟩ :=
    h (n := 2) (m := 3) ceX ceQ hrank (by norm_num) hQ hXQ hXQT_rank
      hX_ne ceY hy_ne δ hδpos hδlt
  exact hnot_interp βMin hmin hinterp

end PropositionCounterexamples

/-! ### 3. Counterexamples to the Component Subdifferential Steps (Lines 451 & 469) -/

section SubdifferentialCounterexamples

/-- Counterexample showing failure of single-component $\ell_2$ subdifferential stationarity at an
interpolating point when $n = 2$: on the reduced-$QR$ instance $(Q, X, y, \delta = 1/2)$ with
$0 < \delta < \gamma_{\min}(X Q^\top) = 1$, the coordinate vector $\alpha = (1, -3)$ satisfies
$X(Q^\top \alpha) = y$ and $((X Q^\top) \alpha)_1 = y_1$ with $\delta \le |(X Q^\top)_{1, j}|$ for
all $j$, yet $0$ lies in neither $\partial f_1(Q^\top \alpha) \subset \mathbb{R}^3$ nor
$\partial (\alpha' \mapsto f_1(Q^\top \alpha'))(\alpha) \subset \mathbb{R}^2$. -/
theorem counterexample_subdiff_step_l2 :
    let Q : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 2 / 7 else if j = 1 then 3 / 7 else 6 / 7)
        else (if j = 0 then 6 / 7 else if j = 1 then 2 / 7 else -3 / 7)
    let X : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 2 / 7 else if j = 1 then 3 / 7 else 6 / 7)
        else (if j = 0 then 10 / 7 else if j = 1 then 8 / 7 else 9 / 7)
    let y : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
    let δ : ℝ := 1 / 2
    let α : Fin 2 → ℝ := fun k ↦ if k = 0 then 1 else -3
    Q * Qᵀ = 1 ∧ (X * Qᵀ) * Q = X ∧ 0 < δ ∧ δ < gammaMin (X * Qᵀ) ∧
      (∀ k : Fin 2, δ ≤ |(X * Qᵀ) 1 k|) ∧
      X *ᵥ (Qᵀ *ᵥ α) = y ∧ ((X * Qᵀ) *ᵥ α) 1 = y 1 ∧
      (0 : Fin 3 → ℝ) ∉ TauCeti.subdifferential (dotPairing 3)
        (fun β ↦ (advComponentL2 X y δ 1 β : EReal)) (Qᵀ *ᵥ α) ∧
      (0 : Fin 2 → ℝ) ∉ TauCeti.subdifferential (dotPairing 2)
        (fun α' ↦ (advComponentL2 X y δ 1 (Qᵀ *ᵥ α') : EReal)) α := by
  intro Q X y δ α
  obtain ⟨_, hQ, hXQ, _, hgamma, _, _, hδpos, hδlt, _, _, _⟩ := counterexample_prop_l2_orth
  have hrow1_le : ∀ k : Fin 2, δ ≤ |(X * Qᵀ) 1 k| := by
    intro k
    fin_cases k <;>
      simp [X, Q, δ, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hinterp : X *ᵥ (Qᵀ *ᵥ α) = y := by
    ext i
    fin_cases i <;>
      simp [X, Q, y, α, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three] <;>
      norm_num
  have hcoord1 : ((X * Qᵀ) *ᵥ α) 1 = y 1 := by
    rw [← Matrix.mulVec_mulVec, hinterp]
  have hstrict : advComponentL2 X y δ 1 0 < advComponentL2 X y δ 1 (Qᵀ *ᵥ α) := by
    have hf0 : advComponentL2 X y δ 1 0 = 1 := by
      rw [advComponentL2_def]
      simp [y]
    have hres : y 1 - (X *ᵥ (Qᵀ *ᵥ α)) 1 = 0 := by rw [hinterp, sub_self]
    have hnorm_sq : ‖WithLp.toLp 2 (Qᵀ *ᵥ α)‖ ^ 2 = 10 := by
      rw [PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin 3 ↦ ℝ), Fin.sum_univ_three]
      simp [Q, α, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Real.norm_eq_abs]
      norm_num
    have hgt3 : (3 : ℝ) < ‖WithLp.toLp 2 (Qᵀ *ᵥ α)‖ := by
      by_contra hle
      have hsq : ‖WithLp.toLp 2 (Qᵀ *ᵥ α)‖ ^ 2 ≤ 9 := by
        nlinarith [not_lt.mp hle, norm_nonneg (WithLp.toLp 2 (Qᵀ *ᵥ α))]
      linarith
    rw [hf0, advComponentL2_def, hres, abs_zero, zero_add]
    dsimp [δ]
    linarith
  have hnot_m : (0 : Fin 3 → ℝ) ∉ TauCeti.subdifferential (dotPairing 3)
      (fun β ↦ (advComponentL2 X y δ 1 β : EReal)) (Qᵀ *ᵥ α) := by
    rw [zero_mem_subdifferential_iff_isMinOn, isMinOn_iff]
    intro hmin
    exact hstrict.not_ge (hmin 0 (Set.mem_univ 0))
  have hnot_n : (0 : Fin 2 → ℝ) ∉ TauCeti.subdifferential (dotPairing 2)
      (fun α' ↦ (advComponentL2 X y δ 1 (Qᵀ *ᵥ α') : EReal)) α := by
    rw [zero_mem_subdifferential_iff_isMinOn, isMinOn_iff]
    intro hmin
    have hle := hmin 0 (Set.mem_univ 0)
    rw [Matrix.mulVec_zero] at hle
    exact hstrict.not_ge hle
  exact ⟨hQ, hXQ, hδpos, hδlt, hrow1_le, hinterp, hcoord1, hnot_m, hnot_n⟩

/-- Counterexample showing failure of single-component $\ell_p$ subdifferential stationarity at an
interpolating point when $n = 2$: on $(X, y, \delta = 1/2)$ with $p = \infty$ ($q = 1$) and
$0 < \delta < \gamma_{\min}(X) = 1$, the interpolating vector $\beta^\star = (-3, 2, 0)$ satisfies
$X \beta^\star = y$ and $\delta \le |X_{0, j}|$ for every $j$, yet
$0 \notin \partial g_0(\beta^\star)$. -/
theorem counterexample_subdiff_step_lp :
    let X : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then 1 else 2
    let y : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 1
    let δ : ℝ := 1 / 2
    let βStar : Fin 3 → ℝ := fun j ↦ if j = 0 then -3 else if j = 1 then 2 else 0
    0 < δ ∧ δ < gammaMin X ∧ (∀ j : Fin 3, δ ≤ |X 0 j|) ∧
      X *ᵥ βStar = y ∧ (X *ᵥ βStar) 0 = y 0 ∧
      (0 : Fin 3 → ℝ) ∉ TauCeti.subdifferential (dotPairing 3)
        (fun β ↦ (advComponentLp 1 X y δ 0 β : EReal)) βStar := by
  intro X y δ βStar
  obtain ⟨_, hgamma, _, _, _⟩ := counterexample_lp_base
  have hδpos : 0 < δ := by norm_num
  have hδlt : δ < gammaMin X := by rw [show gammaMin X = 1 from hgamma]; norm_num
  have hrow0 : ∀ j : Fin 3, δ ≤ |X 0 j| := by
    intro j
    fin_cases j <;> simp [X, δ] <;> norm_num
  have hinterp : X *ᵥ βStar = y := by
    ext i
    fin_cases i <;>
      simp [X, y, βStar, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hg0_zero : advComponentLp 1 X y δ 0 0 = 1 := by
    rw [advComponentLp_def]
    simp [y]
  have hg0_star : advComponentLp 1 X y δ 0 βStar = 5 / 2 := by
    rw [advComponentLp_def, hinterp, sub_self, abs_zero, zero_add,
      PiLp.norm_eq_of_L1 (β := fun _ : Fin 3 ↦ ℝ), Fin.sum_univ_three]
    simp [βStar, δ]
    norm_num
  have hnot : (0 : Fin 3 → ℝ) ∉ TauCeti.subdifferential (dotPairing 3)
      (fun β ↦ (advComponentLp 1 X y δ 0 β : EReal)) βStar := by
    rw [zero_mem_subdifferential_iff_isMinOn, isMinOn_iff]
    intro hmin
    have hle := hmin 0 (Set.mem_univ 0)
    rw [hg0_star, hg0_zero] at hle
    linarith
  exact ⟨hδpos, hδlt, hrow0, hinterp, congrFun hinterp 0, hnot⟩

end SubdifferentialCounterexamples

/-! ### 4. Joint Standing-Hypothesis Non-Vacuity Witness -/

section StandingHypothesesWitness

/-- Joint non-vacuity witness inhabiting all standing overparameterized ($n = 2 < m = 3$),
reduced-$QR$, entrywise-minimum, right-inverse column-norm, and minimum-$\ell_1$/$\ell_2$
interpolator hypotheses on a concrete $2 \times 3$ instance. -/
theorem exists_standing_hypotheses_witness :
    ∃ (X Q : Matrix (Fin 2) (Fin 3) ℝ) (B : Matrix (Fin 3) (Fin 2) ℝ)
      (y : Fin 2 → ℝ) (δ : ℝ),
      X.rank = 2 ∧ Q * Qᵀ = 1 ∧ (X * Qᵀ) * Q = X ∧ (X * Qᵀ).rank = 2 ∧
      (X * Qᵀ) 0 1 = 0 ∧ 0 < (X * Qᵀ) 0 0 ∧ 0 < (X * Qᵀ) 1 1 ∧
      X * B = 1 ∧ (∀ i j, X i j ≠ 0) ∧ (∀ i, y i ≠ 0) ∧
      0 < δ ∧ δ < gammaMin X ∧ δ < gammaMin (X * Qᵀ) ∧
      δ < interpThreshold 1 B ∧ δ < interpThreshold 2 B ∧
      (∃ β₁ : Fin 3 → ℝ, IsMinL1Interpolator X y β₁) ∧
      (∃ β₂ : Fin 3 → ℝ, IsMinL2Interpolator X y β₂) := by
  let B : Matrix (Fin 3) (Fin 2) ℝ := ceQᵀ * ceLinv
  let δ : ℝ := min (1 / 10) (min (interpThreshold 1 B / 2) (interpThreshold 2 B / 2))
  obtain ⟨hrank, hQ, hXQ, hupper, hgammaXQT, hX_ne, hy_ne, _, _, _, _, _⟩ :=
    counterexample_prop_l2_orth
  obtain ⟨hXQL, hXQT_rank⟩ := counterexample_l2_orth_reduced_rank
  have hXB : ceX * B = 1 := by
    calc
      ceX * (ceQᵀ * ceLinv) = (ceX * ceQᵀ) * ceLinv := (Matrix.mul_assoc ceX ceQᵀ ceLinv).symm
      _ = 1 := hXQL
  have h00 : 0 < (ceX * ceQᵀ) 0 0 := by
    simp [ceX, ceQ, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  have h11 : 0 < (ceX * ceQᵀ) 1 1 := by
    simp [ceX, ceQ, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  have ht1 : 0 < interpThreshold 1 B := interpThreshold_pos_of_mul_eq_one 1 hXB
  have ht2 : 0 < interpThreshold 2 B := interpThreshold_pos_of_mul_eq_one 2 hXB
  have hδpos : 0 < δ := lt_min (by norm_num) (lt_min (half_pos ht1) (half_pos ht2))
  have hδ_le : δ ≤ 1 / 10 := min_le_left _ _
  have hgammaX_ge : (2 / 7 : ℝ) ≤ gammaMin ceX := by
    have hs : (Finset.univ.filter fun p : Fin 2 × Fin 3 ↦ ceX p.1 p.2 ≠ 0).Nonempty :=
      ⟨(0, 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX_ne 0 0⟩⟩
    rw [gammaMin_def, dite_eq_left hs]
    refine Finset.le_inf' hs _ fun p _ ↦ ?_
    rcases p with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [ceX] <;> norm_num
  have hδ_gammaX : δ < gammaMin ceX := by linarith
  have hδ_gammaXQT : δ < gammaMin (ceX * ceQᵀ) := by
    rw [show gammaMin (ceX * ceQᵀ) = 1 from hgammaXQT]
    linarith
  have hδ_t1 : δ < interpThreshold 1 B := by
    have h1 : δ ≤ interpThreshold 1 B / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have hδ_t2 : δ < interpThreshold 2 B := by
    have h2 : δ ≤ interpThreshold 2 B / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  have hex1 : ∃ β₁ : Fin 3 → ℝ, IsMinL1Interpolator ceX ceY β₁ :=
    exists_isMinL1Interpolator_of_rank_eq hrank ceY
  have hex2 : ∃ β₂ : Fin 3 → ℝ, IsMinL2Interpolator ceX ceY β₂ :=
    (existsUnique_isMinL2Interpolator_of_rank_eq hrank ceY).exists
  exact ⟨ceX, ceQ, B, ceY, δ, hrank, hQ, hXQ, hXQT_rank, hupper, h00, h11, hXB, hX_ne, hy_ne,
    hδpos, hδ_gammaX, hδ_gammaXQT, hδ_t1, hδ_t2, hex1, hex2⟩

end StandingHypothesesWitness

end Papers.arxiv_2205_12695

end
