module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoshu Zeng, Roger Ghanem, "Projection
   pursuit adaptation on polynomial chaos expansions", arXiv:2211.13420,
   https://arxiv.org/abs/2211.13420, DOI: https://doi.org/10.1016/j.cma.2022.115845. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_13420.PpaObjectiveAndTaylor

/-!
# Projection Pursuit Adaptation: Gauss–Newton WLS and Gram–Schmidt Maintenance

Formalization of the second half of Section 3.2 ("Integration of projection pursuit and basis
adaptation", lines 520–565, including Algorithm `\label{algo:ppa}`) of Xiaoshu Zeng and Roger
Ghanem, *Projection pursuit adaptation on polynomial chaos expansions* (`arXiv:2211.13420`,
`PPA.tex`):

1. **Gauss–Newton WLS reduction, repaired target, and Erratum 2 counterexample**:
   `ppaLinearizedLoss`, `ppaWlsWeights`, shifted target `ppaWlsTarget`, printed increment target
   `ppaWlsIncrementTarget`, unconditional minimizer equivalences, increment bridge
   `wlsEstimate_ppaWlsTarget_eq_add_increment`, and counterexample
   `unshifted_ppa_wls_counterexample`.
2. **Gram–Schmidt orthogonality maintenance and Algorithm 2 witness**: `gramSchmidtAppendRow`,
   row preservation `gramSchmidtAppendRow_castSucc`, normalized orthogonal complement formula
   `gramSchmidtAppendRow_last`, orthogonality maintenance (`gramSchmidtAppendRow_mul_transpose`,
   `gramSchmidtAppendRow_mul_transpose_of_res_ne_zero`), and the end-to-end stage witness
   `ppa_algorithm_stage_witness`.
3. **General Algorithm 2 alternating inner-loop step and exact-fit fixed-point theorem**:
   `ppaAdaptedPceFDeriv`, `hasFDerivAt_adaptedPceEval_ppaAdaptedPceFDeriv`, `ppaInnerStepProj`,
   `ppaInnerStepCoeffs`, `ppaInnerStepProj_mul_transpose`, `ppaInnerStepCoeffs_loss_le`, and
   `ppaInnerStep_fixedPoint_of_exact_fit`.

## Main declarations

* `Papers.«arxiv-2211.13420».ppaLinearizedLoss`, `Papers.«arxiv-2211.13420».ppaWlsWeights`,
  `Papers.«arxiv-2211.13420».ppaWlsTarget`, `Papers.«arxiv-2211.13420».ppaWlsIncrementTarget`,
  `Papers.«arxiv-2211.13420».ppaLinearizedLoss_eq_wlsObjective_add`,
  `Papers.«arxiv-2211.13420».ppaLinearizedLoss_eq_wlsObjective`,
  `Papers.«arxiv-2211.13420».isMinOn_ppaLinearizedLoss_iff_wlsObjective`,
  `Papers.«arxiv-2211.13420».isMinOn_ppaLinearizedLoss_iff_normalEq`,
  `Papers.«arxiv-2211.13420».isMinOn_ppaLinearizedLoss_iff_eq_wlsEstimate`,
  `Papers.«arxiv-2211.13420».wlsEstimate_ppaWlsTarget_eq_add_increment`,
  `Papers.«arxiv-2211.13420».unshifted_ppa_wls_counterexample`.
* `Papers.«arxiv-2211.13420».gramSchmidtAppendRow`,
  `Papers.«arxiv-2211.13420».gramSchmidtAppendRow_castSucc`,
  `Papers.«arxiv-2211.13420».gramSchmidtAppendRow_last`,
  `Papers.«arxiv-2211.13420».gramSchmidtAppendRow_mul_transpose`,
  `Papers.«arxiv-2211.13420».gramSchmidtAppendRow_mul_transpose_of_res_ne_zero`,
  `Papers.«arxiv-2211.13420».ppa_algorithm_stage_witness`.
* `Papers.«arxiv-2211.13420».ppaAdaptedPceFDeriv`,
  `Papers.«arxiv-2211.13420».ppaAdaptedPceFDeriv_def`,
  `Papers.«arxiv-2211.13420».hasFDerivAt_adaptedPceEval_ppaAdaptedPceFDeriv`,
  `Papers.«arxiv-2211.13420».ppaInnerStepProj`,
  `Papers.«arxiv-2211.13420».ppaInnerStepProj_def`,
  `Papers.«arxiv-2211.13420».ppaInnerStepCoeffs`,
  `Papers.«arxiv-2211.13420».ppaInnerStepCoeffs_def`,
  `Papers.«arxiv-2211.13420».ppaInnerStepProj_mul_transpose`,
  `Papers.«arxiv-2211.13420».ppaInnerStepCoeffs_loss_le`,
  `Papers.«arxiv-2211.13420».ppaInnerStep_fixedPoint_of_exact_fit`.

## Source correspondence

From `PPA.tex`:

* Section 3.2, lines 520–530 and `\eqref{eq:opt_ols_multid}`, `\eqref{eq:ols_multid}`:
  `ppaLinearizedLoss`, `ppaWlsWeights`, `ppaWlsTarget`, `ppaWlsIncrementTarget`,
  `ppaLinearizedLoss_eq_wlsObjective_add`, `ppaLinearizedLoss_eq_wlsObjective`,
  `isMinOn_ppaLinearizedLoss_iff_wlsObjective`, `isMinOn_ppaLinearizedLoss_iff_normalEq`,
  `isMinOn_ppaLinearizedLoss_iff_eq_wlsEstimate`, `wlsEstimate_ppaWlsTarget_eq_add_increment`,
  `unshifted_ppa_wls_counterexample`.
* Section 3.2, lines 530, 552 and Algorithm `\label{algo:ppa}`:
  `gramSchmidtAppendRow`, `gramSchmidtAppendRow_castSucc`, `gramSchmidtAppendRow_last`,
  `gramSchmidtAppendRow_mul_transpose`, `gramSchmidtAppendRow_mul_transpose_of_res_ne_zero`,
  `ppa_algorithm_stage_witness`.
* Section 3.2, lines 530–560 and Algorithm `\label{algo:ppa}` (inner alternating loop):
  `ppaAdaptedPceFDeriv`, `ppaAdaptedPceFDeriv_def`,
  `hasFDerivAt_adaptedPceEval_ppaAdaptedPceFDeriv`, `ppaInnerStepProj`,
  `ppaInnerStepProj_def`, `ppaInnerStepCoeffs`, `ppaInnerStepCoeffs_def`,
  `ppaInnerStepProj_mul_transpose`, `ppaInnerStepCoeffs_loss_le`,
  `ppaInnerStep_fixedPoint_of_exact_fit`.

## Formalization notes

* Section 3.2, lines 523–528 (`\eqref{eq:opt_ols_multid}` vs. `\eqref{eq:ols_multid}`):
  statement discrepancy in the target vector for the Gauss–Newton WLS step. Equation
  `\eqref{eq:opt_ols_multid}` uses the shifted pseudo-target
  $u_i = \bm{c}_{r,\mathrm{old}}^{\mathsf{T}} \bm{x}^i + (y^i - g_r(\bm{z}_{\mathrm{old}}^i))
  / (\partial g_r(\bm{z}_{\mathrm{old}}^i) / \partial z_{r,\mathrm{old}}^i)$, whereas lines
  525–528 define $\hat{u}_i$ without the shift
  $\bm{c}_{r,\mathrm{old}}^{\mathsf{T}} \bm{x}^i$ while still minimizing
  $\|\hat{\bm{u}} - \bm{X}\bm{c}_r\|_{\hat{\bm{W}}}^2$ over the full vector $\bm{c}_r$ rather
  than the increment $\bm{c}_r - \bm{c}_{r,\mathrm{old}}$. The repaired relation
  `wlsEstimate_ppaWlsTarget_eq_add_increment` and counterexample
  `unshifted_ppa_wls_counterexample` formalize this discrepancy.
-/

@[expose] public section

noncomputable section

open scoped Matrix Asymptotics Topology
open ProbabilityTheory

namespace Papers.arxiv_2211_13420

/-! ### 1. Gauss–Newton WLS Reduction, Repaired Target, and Erratum 2 Counterexample -/

section GaussNewtonPpaWLS

/-- Gauss–Newton linearized stage-`r` loss
$\sum_{i=0}^{N-1} (y^i - \widehat{g}_{r,\mathrm{lin}}(c_{\mathrm{old}}, \bm{x}^i; c))^2$. -/
def ppaLinearizedLoss {N r d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (g : (Fin (r + 1) → ℝ) → ℝ) (g' : Fin N → (Fin (r + 1) → ℝ) →L[ℝ] ℝ)
    (C_prev : Matrix (Fin r) (Fin d) ℝ) (c_old c : Fin d → ℝ) : ℝ :=
  ∑ i : Fin N, (y i - ppaLinearizedPred g (g' i) C_prev c_old (X i) c) ^ 2

lemma ppaLinearizedLoss_def {N r d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (g : (Fin (r + 1) → ℝ) → ℝ) (g' : Fin N → (Fin (r + 1) → ℝ) →L[ℝ] ℝ)
    (C_prev : Matrix (Fin r) (Fin d) ℝ) (c_old c : Fin d → ℝ) :
    ppaLinearizedLoss X y g g' C_prev c_old c =
      ∑ i : Fin N, (y i - ppaLinearizedPred g (g' i) C_prev c_old (X i) c) ^ 2 := rfl

@[simp, grind =]
lemma ppaLinearizedLoss_apply {N r d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (g : (Fin (r + 1) → ℝ) → ℝ) (g' : Fin N → (Fin (r + 1) → ℝ) →L[ℝ] ℝ)
    (C_prev : Matrix (Fin r) (Fin d) ℝ) (c_old c : Fin d → ℝ) :
    ppaLinearizedLoss X y g g' C_prev c_old c =
      ∑ i : Fin N, (y i - ppaLinearizedPred g (g' i) C_prev c_old (X i) c) ^ 2 := rfl

lemma ppaLinearizedLoss_nonneg {N r d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (g : (Fin (r + 1) → ℝ) → ℝ) (g' : Fin N → (Fin (r + 1) → ℝ) →L[ℝ] ℝ)
    (C_prev : Matrix (Fin r) (Fin d) ℝ) (c_old c : Fin d → ℝ) :
    0 ≤ ppaLinearizedLoss X y g g' C_prev c_old c :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Gauss–Newton WLS weights $\hat{\omega}_i = (\mathrm{ppaLastPartialDeriv}(g'_i))^2$. -/
def ppaWlsWeights {N r : ℕ} (g' : Fin N → (Fin (r + 1) → ℝ) →L[ℝ] ℝ) (i : Fin N) : ℝ :=
  (ppaLastPartialDeriv (g' i)) ^ 2

lemma ppaWlsWeights_def {N r : ℕ} (g' : Fin N → (Fin (r + 1) → ℝ) →L[ℝ] ℝ) :
    ppaWlsWeights g' = fun i ↦ (ppaLastPartialDeriv (g' i)) ^ 2 := rfl

@[simp, grind =]
lemma ppaWlsWeights_apply {N r : ℕ} (g' : Fin N → (Fin (r + 1) → ℝ) →L[ℝ] ℝ) (i : Fin N) :
    ppaWlsWeights g' i = (ppaLastPartialDeriv (g' i)) ^ 2 := rfl

lemma ppaWlsWeights_nonneg {N r : ℕ} (g' : Fin N → (Fin (r + 1) → ℝ) →L[ℝ] ℝ) (i : Fin N) :
    0 ≤ ppaWlsWeights g' i :=
  sq_nonneg _

/-- Shifted Gauss–Newton WLS pseudo-target:
$u_i = \bm{c}_{\mathrm{old}}^{\mathsf{T}} \bm{x}^i +
(y^i - g(\bm{z}_{\mathrm{old}}^i)) / \mathrm{ppaLastPartialDeriv}(g'_i)$
(totalized to `c_old ⬝ᵥ X i` when `ppaLastPartialDeriv (g' i) = 0`). -/
def ppaWlsTarget {N r d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (g : (Fin (r + 1) → ℝ) → ℝ) (g' : Fin N → (Fin (r + 1) → ℝ) →L[ℝ] ℝ)
    (C_prev : Matrix (Fin r) (Fin d) ℝ) (c_old : Fin d → ℝ) (i : Fin N) : ℝ :=
  c_old ⬝ᵥ X i + (y i - g (appendRow C_prev c_old *ᵥ X i)) / ppaLastPartialDeriv (g' i)

lemma ppaWlsTarget_def {N r d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (g : (Fin (r + 1) → ℝ) → ℝ) (g' : Fin N → (Fin (r + 1) → ℝ) →L[ℝ] ℝ)
    (C_prev : Matrix (Fin r) (Fin d) ℝ) (c_old : Fin d → ℝ) :
    ppaWlsTarget X y g g' C_prev c_old =
      fun i ↦ c_old ⬝ᵥ X i +
        (y i - g (appendRow C_prev c_old *ᵥ X i)) / ppaLastPartialDeriv (g' i) := rfl

@[simp, grind =]
lemma ppaWlsTarget_apply {N r d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (g : (Fin (r + 1) → ℝ) → ℝ) (g' : Fin N → (Fin (r + 1) → ℝ) →L[ℝ] ℝ)
    (C_prev : Matrix (Fin r) (Fin d) ℝ) (c_old : Fin d → ℝ) (i : Fin N) :
    ppaWlsTarget X y g g' C_prev c_old i =
      c_old ⬝ᵥ X i + (y i - g (appendRow C_prev c_old *ᵥ X i)) / ppaLastPartialDeriv (g' i) :=
  rfl

/-- Unshifted Gauss–Newton increment target $\hat{u}_i =
(y^i - g(\bm{z}_{\mathrm{old}}^i)) / \mathrm{ppaLastPartialDeriv}(g'_i)$
(totalized to `0` when `ppaLastPartialDeriv (g' i) = 0`). -/
def ppaWlsIncrementTarget {N r d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (g : (Fin (r + 1) → ℝ) → ℝ) (g' : Fin N → (Fin (r + 1) → ℝ) →L[ℝ] ℝ)
    (C_prev : Matrix (Fin r) (Fin d) ℝ) (c_old : Fin d → ℝ) (i : Fin N) : ℝ :=
  (y i - g (appendRow C_prev c_old *ᵥ X i)) / ppaLastPartialDeriv (g' i)

lemma ppaWlsIncrementTarget_def {N r d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (g : (Fin (r + 1) → ℝ) → ℝ) (g' : Fin N → (Fin (r + 1) → ℝ) →L[ℝ] ℝ)
    (C_prev : Matrix (Fin r) (Fin d) ℝ) (c_old : Fin d → ℝ) :
    ppaWlsIncrementTarget X y g g' C_prev c_old =
      fun i ↦ (y i - g (appendRow C_prev c_old *ᵥ X i)) / ppaLastPartialDeriv (g' i) := rfl

@[simp, grind =]
lemma ppaWlsIncrementTarget_apply {N r d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (g : (Fin (r + 1) → ℝ) → ℝ) (g' : Fin N → (Fin (r + 1) → ℝ) →L[ℝ] ℝ)
    (C_prev : Matrix (Fin r) (Fin d) ℝ) (c_old : Fin d → ℝ) (i : Fin N) :
    ppaWlsIncrementTarget X y g g' C_prev c_old i =
      (y i - g (appendRow C_prev c_old *ᵥ X i)) / ppaLastPartialDeriv (g' i) := rfl

private lemma ppaLinearized_term_eq {N r d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (g : (Fin (r + 1) → ℝ) → ℝ) (g' : Fin N → (Fin (r + 1) → ℝ) →L[ℝ] ℝ)
    (C_prev : Matrix (Fin r) (Fin d) ℝ) (c_old c : Fin d → ℝ) (i : Fin N) :
    (y i - ppaLinearizedPred g (g' i) C_prev c_old (X i) c) ^ 2 =
      ppaWlsWeights g' i * (ppaWlsTarget X y g g' C_prev c_old i - (X *ᵥ c) i) ^ 2 +
        (if ppaLastPartialDeriv (g' i) = 0 then
          (y i - g (appendRow C_prev c_old *ᵥ X i)) ^ 2 else 0) := by
  have hXc : (X *ᵥ c) i = c ⬝ᵥ X i := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hsub : (c - c_old) ⬝ᵥ X i = c ⬝ᵥ X i - c_old ⬝ᵥ X i := sub_dotProduct c c_old (X i)
  rw [ppaLinearizedPred_apply, ppaWlsWeights_apply, ppaWlsTarget_apply, hXc, hsub]
  simp only [ppaLastPartialDeriv_apply]
  by_cases h0' : (g' i) (Pi.single (Fin.last r) 1) = 0
  · simp [h0']
  · simp only [h0', ↓reduceIte, add_zero]
    have hlin : y i - (g (appendRow C_prev c_old *ᵥ X i) +
          (g' i) (Pi.single (Fin.last r) 1) * (c ⬝ᵥ X i - c_old ⬝ᵥ X i)) =
        (g' i) (Pi.single (Fin.last r) 1) *
          (c_old ⬝ᵥ X i + (y i - g (appendRow C_prev c_old *ᵥ X i)) /
            (g' i) (Pi.single (Fin.last r) 1) - c ⬝ᵥ X i) := by
      field_simp [h0']
      ring
    rw [hlin, mul_pow]

/-- Unconditional decomposition of `ppaLinearizedLoss` as `wlsObjective` with target
`ppaWlsTarget` plus a `c`-independent constant from samples where
`ppaLastPartialDeriv (g' i) = 0`. -/
theorem ppaLinearizedLoss_eq_wlsObjective_add {N r d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    (y : Fin N → ℝ) (g : (Fin (r + 1) → ℝ) → ℝ) (g' : Fin N → (Fin (r + 1) → ℝ) →L[ℝ] ℝ)
    (C_prev : Matrix (Fin r) (Fin d) ℝ) (c_old c : Fin d → ℝ) :
    ppaLinearizedLoss X y g g' C_prev c_old c =
      wlsObjective (ppaWlsWeights g') (ppaWlsTarget X y g g' C_prev c_old) X c +
        ∑ i : Fin N, if ppaLastPartialDeriv (g' i) = 0 then
          (y i - g (appendRow C_prev c_old *ᵥ X i)) ^ 2 else 0 := by
  rw [ppaLinearizedLoss_def, wlsObjective_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ppaLinearized_term_eq X y g g' C_prev c_old c i

/-- Under nonvanishing partial derivatives `ppaLastPartialDeriv (g' i) ≠ 0`, `ppaLinearizedLoss`
coincides exactly with `wlsObjective` for weights `ppaWlsWeights` and target `ppaWlsTarget`. -/
theorem ppaLinearizedLoss_eq_wlsObjective {N r d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    (y : Fin N → ℝ) (g : (Fin (r + 1) → ℝ) → ℝ) (g' : Fin N → (Fin (r + 1) → ℝ) →L[ℝ] ℝ)
    (C_prev : Matrix (Fin r) (Fin d) ℝ) (c_old c : Fin d → ℝ)
    (hg' : ∀ i, ppaLastPartialDeriv (g' i) ≠ 0) :
    ppaLinearizedLoss X y g g' C_prev c_old c =
      wlsObjective (ppaWlsWeights g') (ppaWlsTarget X y g g' C_prev c_old) X c := by
  rw [ppaLinearizedLoss_eq_wlsObjective_add]
  have hzero : (∑ i : Fin N, if ppaLastPartialDeriv (g' i) = 0 then
      (y i - g (appendRow C_prev c_old *ᵥ X i)) ^ 2 else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have hi := hg' i
      rw [ppaLastPartialDeriv_apply] at hi
      simp [hi]
  rw [hzero, add_zero]

/-- Unconditional global-minimizer equivalence between `ppaLinearizedLoss` and `wlsObjective`
with the shifted target `ppaWlsTarget`. -/
theorem isMinOn_ppaLinearizedLoss_iff_wlsObjective {N r d : ℕ}
    (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ) (g : (Fin (r + 1) → ℝ) → ℝ)
    (g' : Fin N → (Fin (r + 1) → ℝ) →L[ℝ] ℝ) (C_prev : Matrix (Fin r) (Fin d) ℝ)
    (c_old c : Fin d → ℝ) :
    IsMinOn (ppaLinearizedLoss X y g g' C_prev c_old) Set.univ c ↔
      IsMinOn (wlsObjective (ppaWlsWeights g') (ppaWlsTarget X y g g' C_prev c_old) X)
        Set.univ c := by
  set C : ℝ := ∑ i : Fin N, if ppaLastPartialDeriv (g' i) = 0 then
    (y i - g (appendRow C_prev c_old *ᵥ X i)) ^ 2 else 0
  refine ⟨fun hmin c' hc' ↦ ?_, fun hmin c' hc' ↦ ?_⟩
  · have hle : ppaLinearizedLoss X y g g' C_prev c_old c ≤
        ppaLinearizedLoss X y g g' C_prev c_old c' := hmin hc'
    rw [ppaLinearizedLoss_eq_wlsObjective_add, ppaLinearizedLoss_eq_wlsObjective_add] at hle
    exact (add_le_add_iff_right C).mp hle
  · change ppaLinearizedLoss X y g g' C_prev c_old c ≤ ppaLinearizedLoss X y g g' C_prev c_old c'
    rw [ppaLinearizedLoss_eq_wlsObjective_add, ppaLinearizedLoss_eq_wlsObjective_add]
    exact add_le_add (hmin hc') le_rfl

/-- Unconditional normal-equation characterization of global minimizers of `ppaLinearizedLoss`. -/
theorem isMinOn_ppaLinearizedLoss_iff_normalEq {N r d : ℕ}
    (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ) (g : (Fin (r + 1) → ℝ) → ℝ)
    (g' : Fin N → (Fin (r + 1) → ℝ) →L[ℝ] ℝ) (C_prev : Matrix (Fin r) (Fin d) ℝ)
    (c_old c : Fin d → ℝ) :
    IsMinOn (ppaLinearizedLoss X y g g' C_prev c_old) Set.univ c ↔
      wlsGramMatrix X (ppaWlsWeights g') *ᵥ c =
        wlsRhs X (ppaWlsWeights g') (ppaWlsTarget X y g g' C_prev c_old) := by
  rw [isMinOn_ppaLinearizedLoss_iff_wlsObjective,
    isMinOn_wlsObjective_iff_normalEq (ppaWlsWeights_nonneg g')]

/-- Unique closed-form Gauss–Newton update: whenever `(wlsGramMatrix X (ppaWlsWeights g')).det`
is invertible, `c` globally minimizes `ppaLinearizedLoss` if and only if
`c = wlsEstimate X (ppaWlsWeights g') (ppaWlsTarget X y g g' C_prev c_old)`. -/
theorem isMinOn_ppaLinearizedLoss_iff_eq_wlsEstimate {N r d : ℕ}
    (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ) (g : (Fin (r + 1) → ℝ) → ℝ)
    (g' : Fin N → (Fin (r + 1) → ℝ) →L[ℝ] ℝ) (C_prev : Matrix (Fin r) (Fin d) ℝ)
    (c_old : Fin d → ℝ) (hdet : IsUnit (wlsGramMatrix X (ppaWlsWeights g')).det)
    (c : Fin d → ℝ) :
    IsMinOn (ppaLinearizedLoss X y g g' C_prev c_old) Set.univ c ↔
      c = wlsEstimate X (ppaWlsWeights g') (ppaWlsTarget X y g g' C_prev c_old) := by
  rw [isMinOn_ppaLinearizedLoss_iff_wlsObjective,
    isMinOn_wlsObjective_iff_eq_wlsEstimate (ppaWlsWeights_nonneg g') hdet]

/-- Affine relation between the shifted and unshifted Gauss–Newton WLS estimators: under
invertible weighted Gram determinant, `wlsEstimate` with the shifted target `ppaWlsTarget` equals
`c_old` plus `wlsEstimate` with the unshifted increment target `ppaWlsIncrementTarget`. -/
theorem wlsEstimate_ppaWlsTarget_eq_add_increment {N r d : ℕ}
    (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ) (g : (Fin (r + 1) → ℝ) → ℝ)
    (g' : Fin N → (Fin (r + 1) → ℝ) →L[ℝ] ℝ) (C_prev : Matrix (Fin r) (Fin d) ℝ)
    (c_old : Fin d → ℝ) (hdet : IsUnit (wlsGramMatrix X (ppaWlsWeights g')).det) :
    wlsEstimate X (ppaWlsWeights g') (ppaWlsTarget X y g g' C_prev c_old) =
      c_old + wlsEstimate X (ppaWlsWeights g')
        (ppaWlsIncrementTarget X y g g' C_prev c_old) := by
  have htarget : ppaWlsTarget X y g g' C_prev c_old =
      (X *ᵥ c_old) + ppaWlsIncrementTarget X y g g' C_prev c_old := by
    ext i
    have hXc : (X *ᵥ c_old) i = c_old ⬝ᵥ X i := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    simp only [Pi.add_apply, hXc, ppaWlsTarget_apply, ppaWlsIncrementTarget_apply]
  rw [htarget, wlsEstimate_add, wlsEstimate_mulVec hdet c_old]

/-- Separating witness between shifted `ppaWlsTarget` and unshifted `ppaWlsIncrementTarget`: for
$r = 1$, $d = 2$, $N = 2$, $X = I_2$, $C_{\mathrm{prev}} = [1 \; 0]$, $c_{\mathrm{old}} = (0, 1)$,
$g(z) = z_0 + z_1$, and $y = (1, 1)$, `appendRow C_prev c_old` is orthogonal, `c_old` uniquely
minimizes `ppaLinearizedLoss` with value `0`, and `wlsEstimate` with `ppaWlsTarget` equals
`c_old`, whereas `wlsEstimate` with `ppaWlsIncrementTarget` equals `0 ≠ c_old` and incurs linearized
loss `1 > 0`. -/
theorem unshifted_ppa_wls_counterexample :
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C_prev : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![ ![1, 0] ]
    let c_old : Fin 2 → ℝ := ![0, 1]
    let g : (Fin 2 → ℝ) → ℝ := fun z ↦ z 0 + z 1
    let g' : Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ :=
      fun _ ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
    let y : Fin 2 → ℝ := ![1, 1]
    appendRow C_prev c_old * (appendRow C_prev c_old)ᵀ = 1 ∧
      (∀ i, HasFDerivAt g (g' i) (appendRow C_prev c_old *ᵥ X i)) ∧
      ppaLinearizedLoss X y g g' C_prev c_old c_old = 0 ∧
      (∀ c : Fin 2 → ℝ, IsMinOn (ppaLinearizedLoss X y g g' C_prev c_old) Set.univ c ↔
        c = c_old) ∧
      wlsEstimate X (ppaWlsWeights g') (ppaWlsTarget X y g g' C_prev c_old) = c_old ∧
      wlsEstimate X (ppaWlsWeights g') (ppaWlsIncrementTarget X y g g' C_prev c_old) = 0 ∧
      (0 : Fin 2 → ℝ) ≠ c_old ∧
      0 < ppaLinearizedLoss X y g g' C_prev c_old 0 ∧
      ppaLinearizedLoss X y g g' C_prev c_old 0 = 1 := by
  intro X C_prev c_old g g' y
  have hC : appendRow C_prev c_old = 1 := by
    ext j k
    fin_cases j
    · change appendRow C_prev c_old (0 : Fin 1).castSucc k = (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 k
      rw [appendRow_castSucc]
      fin_cases k <;> simp [C_prev, Matrix.one_apply]
    · change appendRow C_prev c_old (Fin.last 1) k = (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 k
      rw [appendRow_last]
      fin_cases k <;> simp [c_old, Matrix.one_apply]
  have horth : appendRow C_prev c_old * (appendRow C_prev c_old)ᵀ = 1 := by
    rw [hC]
    simp
  have hderiv : ∀ i, HasFDerivAt g (g' i) (appendRow C_prev c_old *ᵥ X i) := fun i ↦ by
    change HasFDerivAt (fun z : Fin 2 → ℝ ↦ (g' i) z) (g' i) (appendRow C_prev c_old *ᵥ X i)
    exact (g' i).hasFDerivAt
  have hg' : ∀ i, ppaLastPartialDeriv (g' i) = 1 := fun i ↦ by
    simp [ppaLastPartialDeriv_apply, g']
  have hω : ppaWlsWeights g' = fun _ ↦ 1 := by
    ext i
    simp [ppaWlsWeights_apply, g']
  have hgram : wlsGramMatrix X (ppaWlsWeights g') = 1 := by
    ext j k
    simp [wlsGramMatrix_apply, hω, X, Matrix.one_apply, eq_comm]
  have hdet : IsUnit (wlsGramMatrix X (ppaWlsWeights g')).det := by
    rw [hgram]
    simp
  have hres : ∀ i, y i - g (appendRow C_prev c_old *ᵥ X i) = 0 := fun i ↦ by
    rw [hC, Matrix.one_mulVec]
    fin_cases i <;> simp [g, X, y]
  have hinc : ppaWlsIncrementTarget X y g g' C_prev c_old = 0 := by
    ext i
    simp [ppaWlsIncrementTarget_apply, hres i]
  have hrhs0 : wlsRhs X (ppaWlsWeights g') 0 = 0 := by
    ext j
    simp [wlsRhs_apply]
  have hest_inc : wlsEstimate X (ppaWlsWeights g')
      (ppaWlsIncrementTarget X y g g' C_prev c_old) = 0 := by
    rw [hinc, wlsEstimate_def, hrhs0, Matrix.mulVec_zero]
  have hest_shift : wlsEstimate X (ppaWlsWeights g') (ppaWlsTarget X y g g' C_prev c_old) =
      c_old := by
    rw [wlsEstimate_ppaWlsTarget_eq_add_increment X y g g' C_prev c_old hdet, hest_inc, add_zero]
  have hmin : ∀ c : Fin 2 → ℝ, IsMinOn (ppaLinearizedLoss X y g g' C_prev c_old) Set.univ c ↔
      c = c_old := fun c ↦ by
    rw [isMinOn_ppaLinearizedLoss_iff_eq_wlsEstimate X y g g' C_prev c_old hdet c, hest_shift]
  have hloss_old : ppaLinearizedLoss X y g g' C_prev c_old c_old = 0 := by
    simp [ppaLinearizedLoss_apply, hres]
  have hloss_zero : ppaLinearizedLoss X y g g' C_prev c_old 0 = 1 := by
    rw [ppaLinearizedLoss_apply, Fin.sum_univ_two]
    simp only [ppaLinearizedPred_apply, hg', one_mul, zero_sub, hC, Matrix.one_mulVec]
    norm_num [X, y, g, c_old, dotProduct, Fin.sum_univ_two]
  have hne : (0 : Fin 2 → ℝ) ≠ c_old := by
    intro h
    have h1 := congrFun h 1
    norm_num [c_old] at h1
  refine ⟨horth, hderiv, hloss_old, hmin, hest_shift, hest_inc, hne, ?_, hloss_zero⟩
  linarith

end GaussNewtonPpaWLS

/-! ### 2. Gram–Schmidt Orthogonality Maintenance and Concrete Algorithm 2 Witness -/

section GramSchmidtMaintenance

/-- Gram–Schmidt orthogonalization and normalization applied to the `(r + 1)` rows of
`appendRow C_prev c_new`, returning an `(r + 1) × d` matrix. -/
def gramSchmidtAppendRow {r d : ℕ} (C_prev : Matrix (Fin r) (Fin d) ℝ) (c_new : Fin d → ℝ) :
    Matrix (Fin (r + 1)) (Fin d) ℝ :=
  Matrix.of fun j ↦
    (InnerProductSpace.gramSchmidtNormed ℝ
      (fun k : Fin (r + 1) ↦ WithLp.toLp 2 (appendRow C_prev c_new k)) j).ofLp

lemma gramSchmidtAppendRow_def {r d : ℕ} (C_prev : Matrix (Fin r) (Fin d) ℝ)
    (c_new : Fin d → ℝ) :
    gramSchmidtAppendRow C_prev c_new = Matrix.of fun j ↦
      (InnerProductSpace.gramSchmidtNormed ℝ
        (fun k : Fin (r + 1) ↦ WithLp.toLp 2 (appendRow C_prev c_new k)) j).ofLp := rfl

@[simp, grind =]
lemma gramSchmidtAppendRow_row {r d : ℕ} (C_prev : Matrix (Fin r) (Fin d) ℝ)
    (c_new : Fin d → ℝ) (j : Fin (r + 1)) :
    gramSchmidtAppendRow C_prev c_new j =
      (InnerProductSpace.gramSchmidtNormed ℝ
        (fun k : Fin (r + 1) ↦ WithLp.toLp 2 (appendRow C_prev c_new k)) j).ofLp := rfl

private lemma gramSchmidt_appendRow_castSucc {r d : ℕ}
    {C_prev : Matrix (Fin r) (Fin d) ℝ} (hC : C_prev * C_prevᵀ = 1) (c_new : Fin d → ℝ)
    (j : Fin r) :
    InnerProductSpace.gramSchmidt ℝ
      (fun k : Fin (r + 1) ↦ WithLp.toLp 2 (appendRow C_prev c_new k)) j.castSucc =
      WithLp.toLp 2 (C_prev j) := by
  let v : Fin (r + 1) → EuclideanSpace ℝ (Fin d) :=
    fun k ↦ WithLp.toLp 2 (appendRow C_prev c_new k)
  have horth : Orthonormal ℝ (fun m : Fin r ↦ WithLp.toLp 2 (C_prev m)) :=
    (ppaRowOrthonormal_iff_orthonormal C_prev).mp hC
  have hmain : ∀ k : Fin (r + 1), ∀ j : Fin r, k = j.castSucc →
      InnerProductSpace.gramSchmidt ℝ v k = WithLp.toLp 2 (C_prev j) := by
    intro k
    induction k using WellFoundedLT.induction with
    | ind k ih =>
      intro j hk
      subst hk
      rw [InnerProductSpace.gramSchmidt_def]
      have hvk : v j.castSucc = WithLp.toLp 2 (C_prev j) := by simp [v]
      rw [hvk]
      have hsum : (∑ i ∈ Finset.Iio j.castSucc,
          Submodule.starProjection (ℝ ∙ InnerProductSpace.gramSchmidt ℝ v i)
            (WithLp.toLp 2 (C_prev j))) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi_lt : i < j.castSucc := Finset.mem_Iio.mp hi
        have hi_last : i < Fin.last r := hi_lt.trans (Fin.castSucc_lt_last j)
        let m : Fin r := ⟨i.1, hi_last⟩
        have hm_eq : i = m.castSucc := Fin.ext rfl
        have hm_ne : m ≠ j := by
          intro h
          subst h
          exact hi_lt.ne hm_eq
        rw [ih i hi_lt m hm_eq, Submodule.starProjection_singleton]
        have hinner0 : inner ℝ (WithLp.toLp 2 (C_prev m)) (WithLp.toLp 2 (C_prev j)) = 0 := by
          rw [orthonormal_iff_ite.mp horth m j]
          exact ite_eq_right_iff.mpr (fun h ↦ (hm_ne h).elim)
        simp [hinner0]
      rw [hsum, sub_zero]
  exact hmain j.castSucc j rfl

/-- When the existing matrix `C_prev` has orthonormal rows (`C_prev * C_prevᵀ = 1`),
`gramSchmidtAppendRow C_prev c_new` leaves every earlier row `j.castSucc` unchanged. -/
theorem gramSchmidtAppendRow_castSucc {r d : ℕ} {C_prev : Matrix (Fin r) (Fin d) ℝ}
    (hC : C_prev * C_prevᵀ = 1) (c_new : Fin d → ℝ) (j : Fin r) :
    gramSchmidtAppendRow C_prev c_new j.castSucc = C_prev j := by
  let v : Fin (r + 1) → EuclideanSpace ℝ (Fin d) :=
    fun k ↦ WithLp.toLp 2 (appendRow C_prev c_new k)
  have horth : Orthonormal ℝ (fun m : Fin r ↦ WithLp.toLp 2 (C_prev m)) :=
    (ppaRowOrthonormal_iff_orthonormal C_prev).mp hC
  have hnorm : ‖WithLp.toLp 2 (C_prev j)‖ = 1 := horth.norm_eq_one j
  have hgs : InnerProductSpace.gramSchmidtNormed ℝ v j.castSucc = WithLp.toLp 2 (C_prev j) := by
    change ‖InnerProductSpace.gramSchmidt ℝ v j.castSucc‖⁻¹ •
        InnerProductSpace.gramSchmidt ℝ v j.castSucc = WithLp.toLp 2 (C_prev j)
    rw [gramSchmidt_appendRow_castSucc hC c_new j, hnorm, inv_one, one_smul]
  rw [gramSchmidtAppendRow_row]
  exact congrArg WithLp.ofLp hgs

/-- Explicit formula for the newly orthogonalized and normalized last row of
`gramSchmidtAppendRow C_prev c_new` whenever `C_prev * C_prevᵀ = 1`: it equals the normalized
orthogonal complement of `c_new` against the span of the rows of `C_prev`. -/
theorem gramSchmidtAppendRow_last {r d : ℕ} {C_prev : Matrix (Fin r) (Fin d) ℝ}
    (hC : C_prev * C_prevᵀ = 1) (c_new : Fin d → ℝ) :
    let res : Fin d → ℝ := c_new - ∑ j : Fin r, (c_new ⬝ᵥ C_prev j) • C_prev j
    gramSchmidtAppendRow C_prev c_new (Fin.last r) = (‖WithLp.toLp 2 res‖)⁻¹ • res := by
  intro res
  let v : Fin (r + 1) → EuclideanSpace ℝ (Fin d) :=
    fun k ↦ WithLp.toLp 2 (appendRow C_prev c_new k)
  have horth : Orthonormal ℝ (fun m : Fin r ↦ WithLp.toLp 2 (C_prev m)) :=
    (ppaRowOrthonormal_iff_orthonormal C_prev).mp hC
  have hgs_last : InnerProductSpace.gramSchmidt ℝ v (Fin.last r) = WithLp.toLp 2 res := by
    rw [InnerProductSpace.gramSchmidt_def]
    have hv_last : v (Fin.last r) = WithLp.toLp 2 c_new := by simp [v]
    rw [hv_last]
    have hsum : (∑ i ∈ Finset.Iio (Fin.last r),
        Submodule.starProjection (ℝ ∙ InnerProductSpace.gramSchmidt ℝ v i)
          (WithLp.toLp 2 c_new)) =
        ∑ j : Fin r, (c_new ⬝ᵥ C_prev j) • WithLp.toLp 2 (C_prev j) := by
      symm
      refine Finset.sum_bij (fun (j : Fin r) _ ↦ j.castSucc)
        (fun j _ ↦ Finset.mem_Iio.mpr (Fin.castSucc_lt_last j))
        (fun j₁ _ j₂ _ h ↦ Fin.castSucc_injective r h)
        (fun i hi ↦ ⟨⟨i.1, Fin.lt_def.mp (Finset.mem_Iio.mp hi)⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        fun j _ ↦ ?_
      rw [gramSchmidt_appendRow_castSucc hC c_new j, Submodule.starProjection_singleton]
      have hnorm : ‖WithLp.toLp 2 (C_prev j)‖ = 1 := horth.norm_eq_one j
      have hinner : inner ℝ (WithLp.toLp 2 (C_prev j)) (WithLp.toLp 2 c_new) =
          c_new ⬝ᵥ C_prev j := by
        simp [PiLp.inner_apply, dotProduct]
      rw [hinner, hnorm]
      simp
    rw [hsum]
    ext k
    simp [res]
  have hnormed : InnerProductSpace.gramSchmidtNormed ℝ v (Fin.last r) =
      (‖WithLp.toLp 2 res‖)⁻¹ • WithLp.toLp 2 res := by
    change ‖InnerProductSpace.gramSchmidt ℝ v (Fin.last r)‖⁻¹ •
        InnerProductSpace.gramSchmidt ℝ v (Fin.last r) = _
    rw [hgs_last]
  rw [gramSchmidtAppendRow_row, hnormed]
  rfl

/-- Gram–Schmidt maintenance of row orthonormality: whenever the rows of `appendRow C_prev c_new`
are linearly independent in `EuclideanSpace ℝ (Fin d)`, `gramSchmidtAppendRow C_prev c_new`
satisfies `G * Gᵀ = 1`. -/
theorem gramSchmidtAppendRow_mul_transpose {r d : ℕ} (C_prev : Matrix (Fin r) (Fin d) ℝ)
    (c_new : Fin d → ℝ)
    (hlin : LinearIndependent ℝ
      (fun k : Fin (r + 1) ↦ WithLp.toLp 2 (appendRow C_prev c_new k))) :
    gramSchmidtAppendRow C_prev c_new * (gramSchmidtAppendRow C_prev c_new)ᵀ = 1 := by
  rw [ppaRowOrthonormal_iff_orthonormal]
  simpa [gramSchmidtAppendRow_row] using InnerProductSpace.gramSchmidtNormed_orthonormal hlin

private lemma dotProduct_sub_proj_eq_zero {r d : ℕ} {C_prev : Matrix (Fin r) (Fin d) ℝ}
    (hC : C_prev * C_prevᵀ = 1) (c_new : Fin d → ℝ) (k : Fin r) :
    (c_new - ∑ j : Fin r, (c_new ⬝ᵥ C_prev j) • C_prev j) ⬝ᵥ C_prev k = 0 := by
  simp only [sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  have horth := (ppaRowOrthonormal_iff C_prev).mp hC
  have hsum : ∑ j : Fin r, (c_new ⬝ᵥ C_prev j) * (C_prev j ⬝ᵥ C_prev k) =
      c_new ⬝ᵥ C_prev k := by
    simp [horth]
  linarith

/-- Orthonormality of `gramSchmidtAppendRow C_prev c_new` derived from `C_prev * C_prevᵀ = 1` and
a nonzero orthogonal residual `c_new - ∑ j, (c_new ⬝ᵥ C_prev j) • C_prev j ≠ 0`. -/
theorem gramSchmidtAppendRow_mul_transpose_of_res_ne_zero {r d : ℕ}
    {C_prev : Matrix (Fin r) (Fin d) ℝ} (hC : C_prev * C_prevᵀ = 1) (c_new : Fin d → ℝ)
    (hres : c_new - ∑ j : Fin r, (c_new ⬝ᵥ C_prev j) • C_prev j ≠ 0) :
    gramSchmidtAppendRow C_prev c_new * (gramSchmidtAppendRow C_prev c_new)ᵀ = 1 := by
  rw [ppaRowOrthonormal_iff]
  intro j k
  refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> refine Fin.lastCases ?_ (fun k' ↦ ?_) k
  · rw [gramSchmidtAppendRow_last hC c_new]
    set res := c_new - ∑ l : Fin r, (c_new ⬝ᵥ C_prev l) • C_prev l
    have hres_lp : WithLp.toLp 2 res ≠ 0 := fun h ↦ hres (congrArg WithLp.ofLp h)
    have hnorm_ne : ‖WithLp.toLp 2 res‖ ≠ 0 := norm_ne_zero_iff.mpr hres_lp
    have hdot : res ⬝ᵥ res = ‖WithLp.toLp 2 res‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, sq]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hdot, ↓reduceIte]
    field_simp [hnorm_ne]
  · rw [gramSchmidtAppendRow_last hC c_new, gramSchmidtAppendRow_castSucc hC c_new k']
    have hne : Fin.last r ≠ k'.castSucc := (Fin.castSucc_lt_last k').ne'
    simp [hne, smul_dotProduct, dotProduct_sub_proj_eq_zero hC c_new k']
  · rw [gramSchmidtAppendRow_castSucc hC c_new j', gramSchmidtAppendRow_last hC c_new]
    have hne : j'.castSucc ≠ Fin.last r := (Fin.castSucc_lt_last j').ne
    simp [hne, dotProduct_comm (C_prev j'), dotProduct_sub_proj_eq_zero hC c_new j']
  · rw [gramSchmidtAppendRow_castSucc hC c_new j', gramSchmidtAppendRow_castSucc hC c_new k']
    simpa [Fin.castSucc_inj] using (ppaRowOrthonormal_iff C_prev).mp hC j' k'

private lemma pceIndexSet_finTwo_one_eq :
    let β00 : pceIndexSet 2 1 := ⟨![0, 0], by simp [mem_pceIndexSet_iff, multiIndexDeg_apply]⟩
    let β10 : pceIndexSet 2 1 := ⟨![1, 0], by simp [mem_pceIndexSet_iff, multiIndexDeg_apply]⟩
    let β01 : pceIndexSet 2 1 := ⟨![0, 1], by simp [mem_pceIndexSet_iff, multiIndexDeg_apply]⟩
    (Finset.univ : Finset (pceIndexSet 2 1)) = {β00, β10, β01} := by
  intro β00 β10 β01
  ext β
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hdeg := mem_pceIndexSet_iff.mp β.2
  rw [multiIndexDeg_apply, Fin.sum_univ_two] at hdeg
  have hcases : (β.1 0 = 0 ∧ β.1 1 = 0) ∨ (β.1 0 = 1 ∧ β.1 1 = 0) ∨
      (β.1 0 = 0 ∧ β.1 1 = 1) := by omega
  rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left; ext i; fin_cases i <;> simp [β00, h0, h1]
  · right; left; ext i; fin_cases i <;> simp [β10, h0, h1]
  · right; right; ext i; fin_cases i <;> simp [β01, h0, h1]

private lemma sum_pceIndexSet_finTwo_one (f : pceIndexSet 2 1 → ℝ) :
    ∑ β : pceIndexSet 2 1, f β =
      f ⟨![0, 0], by simp [mem_pceIndexSet_iff, multiIndexDeg_apply]⟩ +
        f ⟨![1, 0], by simp [mem_pceIndexSet_iff, multiIndexDeg_apply]⟩ +
        f ⟨![0, 1], by simp [mem_pceIndexSet_iff, multiIndexDeg_apply]⟩ := by
  rw [pceIndexSet_finTwo_one_eq, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_singleton]
  ring

private lemma normHermiteFun_finTwo_degOne (z : Fin 2 → ℝ) :
    normHermiteFun ![0, 0] z = 1 ∧
      normHermiteFun ![1, 0] z = z 0 ∧
      normHermiteFun ![0, 1] z = z 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [normHermiteFun_apply, Fin.prod_univ_two]

/-- Concrete end-to-end stage-wise PPA witness (`r = 1 → 2`, `d = 2`, `p = 1`, `N = 3`): starting
from `C_prev = Matrix.of ![ ![1, 0] ]`, guess `c_old = ![0, 1]`, and degree-1 PCE
$g(z) = 1 + 2 z_1$ on data $X = [(0,0), (1,0), (0,1)]^{\mathsf{T}}$, $y = [1, 3, 5]^{\mathsf{T}}$,
the Gauss–Newton WLS step with shifted target yields `c_new = ![1, 2]`, Gram–Schmidt
(`gramSchmidtAppendRow`) updates the projection matrix to `Matrix.of ![ ![1, 0], ![0, 1] ]`
preserving row orthonormality, and degree-1 PCE OLS refitting recovers the exact zero-loss
coefficients for $1 + 2 z_0 + 4 z_1$. -/
theorem ppa_algorithm_stage_witness :
    let X : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![ ![0, 0], ![1, 0], ![0, 1] ]
    let y : Fin 3 → ℝ := ![1, 3, 5]
    let C_prev : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![ ![1, 0] ]
    let c_old : Fin 2 → ℝ := ![0, 1]
    let coeffs_old : pceIndexSet 2 1 → ℝ :=
      fun β ↦ if β.1 1 = 1 then 2 else if β.1 0 = 0 then 1 else 0
    let g := adaptedPceEval coeffs_old
    let g' : Fin 3 → (Fin 2 → ℝ) →L[ℝ] ℝ :=
      fun _ ↦ 2 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
    let c_new := wlsEstimate X (ppaWlsWeights g') (ppaWlsTarget X y g g' C_prev c_old)
    let C_gs := gramSchmidtAppendRow C_prev c_new
    let Z_new : Fin 3 → Fin 2 → ℝ := fun i ↦ ppaProj C_gs (X i)
    let coeffs_new := pceOlsCoeffs Z_new y 1
    C_prev * C_prevᵀ = 1 ∧
      (∀ i, HasFDerivAt g (g' i) (appendRow C_prev c_old *ᵥ X i)) ∧
      c_new = ![1, 2] ∧
      C_gs = Matrix.of ![ ![1, 0], ![0, 1] ] ∧
      C_gs * C_gsᵀ = 1 ∧
      IsUnit (gramMatrix (pceDesignMatrix Z_new 1)).det ∧
      ppaPceOlsObjective X y C_gs 1 coeffs_new = 0 ∧
      (∀ c : pceIndexSet 2 1 → ℝ,
        IsMinOn (ppaPceOlsObjective X y C_gs 1) Set.univ c ↔ c = coeffs_new) := by
  intro X y C_prev c_old coeffs_old g g' c_new C_gs Z_new coeffs_new
  have hC_prev : C_prev * C_prevᵀ = 1 := by
    rw [ppaRowOrthonormal_iff]
    intro j k; fin_cases j; fin_cases k
    simp [C_prev, dotProduct, Fin.sum_univ_two]
  have hg_eq : g = fun z ↦ 1 + 2 * z 1 := by
    ext z
    rw [show g z = adaptedPceEval coeffs_old z from rfl, adaptedPceEval_apply,
      sum_pceIndexSet_finTwo_one]
    have hψ := normHermiteFun_finTwo_degOne z
    simp [coeffs_old, hψ.1, hψ.2.1, hψ.2.2]
  have hderiv : ∀ i, HasFDerivAt g (g' i) (appendRow C_prev c_old *ᵥ X i) := fun i ↦ by
    rw [hg_eq, show (fun z : Fin 2 → ℝ ↦ 1 + 2 * z 1) = fun z ↦ 1 + (g' i) z from by
      ext z; simp [g']]
    exact (g' i).hasFDerivAt.const_add 1
  have hg'_last : ∀ i, ppaLastPartialDeriv (g' i) = 2 := fun i ↦ by
    simp [ppaLastPartialDeriv_apply, g']
  have hω : ppaWlsWeights g' = fun _ ↦ 4 := by
    ext i; simp [ppaWlsWeights_apply, g']; norm_num
  have hX_inj : Function.Injective X.mulVec := by
    intro u v huv
    have h1 := congrFun huv 1; have h2 := congrFun huv 2
    simp only [Matrix.mulVec, dotProduct, X, Matrix.of_apply, Fin.sum_univ_two] at h1 h2
    norm_num at h1 h2
    ext j; fin_cases j <;> simp <;> linarith
  have hdet_wls : IsUnit (wlsGramMatrix X (ppaWlsWeights g')).det :=
    isUnit_det_wlsGramMatrix_of_pos (fun i ↦ by rw [hω]; norm_num) hX_inj
  have hC_old : appendRow C_prev c_old = 1 := by
    ext j k
    fin_cases j
    · change appendRow C_prev c_old (0 : Fin 1).castSucc k = (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 k
      rw [appendRow_castSucc]
      fin_cases k <;> simp [C_prev, Matrix.one_apply]
    · change appendRow C_prev c_old (Fin.last 1) k = (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 k
      rw [appendRow_last]
      fin_cases k <;> simp [c_old, Matrix.one_apply]
  have hu : ppaWlsTarget X y g g' C_prev c_old = X *ᵥ ![1, 2] := by
    ext i
    rw [ppaWlsTarget_apply, hg_eq, hg'_last i, hC_old, Matrix.one_mulVec]
    fin_cases i <;> simp [X, y, c_old, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hc_new : c_new = ![1, 2] := by
    change wlsEstimate X (ppaWlsWeights g') (ppaWlsTarget X y g g' C_prev c_old) = ![1, 2]
    rw [hu]
    exact wlsEstimate_mulVec hdet_wls ![1, 2]
  have hC_gs_eq : C_gs = Matrix.of ![ ![1, 0], ![0, 1] ] := by
    have hrow0 : C_gs 0 = ![1, 0] := by
      change gramSchmidtAppendRow C_prev c_new (0 : Fin 1).castSucc = ![1, 0]
      rw [gramSchmidtAppendRow_castSucc hC_prev c_new 0]
      ext k; fin_cases k <;> simp [C_prev]
    have hrow1 : C_gs 1 = ![0, 1] := by
      change gramSchmidtAppendRow C_prev c_new (Fin.last 1) = ![0, 1]
      rw [gramSchmidtAppendRow_last hC_prev c_new, hc_new]
      have hres_eq : (![1, 2] : Fin 2 → ℝ) -
          ∑ j : Fin 1, ((![1, 2] : Fin 2 → ℝ) ⬝ᵥ C_prev j) • C_prev j = ![0, 2] := by
        ext k; rw [Fin.sum_univ_one]
        fin_cases k <;> simp [C_prev, dotProduct, Fin.sum_univ_two]
      rw [hres_eq]
      have hnorm : ‖WithLp.toLp 2 (![0, 2] : Fin 2 → ℝ)‖ = 2 := by
        have hsq : ‖WithLp.toLp 2 (![0, 2] : Fin 2 → ℝ)‖ ^ 2 = 2 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
        nlinarith [norm_nonneg (WithLp.toLp 2 (![0, 2] : Fin 2 → ℝ))]
      rw [hnorm]
      ext k; fin_cases k <;> norm_num
    ext j k; fin_cases j
    · simp [hrow0]
    · simp [hrow1]
  have hC_gs_orth : C_gs * C_gsᵀ = 1 := by
    rw [hC_gs_eq, ppaRowOrthonormal_iff]
    intro j k; fin_cases j <;> fin_cases k <;> simp [dotProduct, Fin.sum_univ_two]
  have hZ_eq : Z_new = fun i ↦ X i := by
    ext i k
    rw [show Z_new i k = ppaProj C_gs (X i) k from rfl, ppaProj_apply, hC_gs_eq]
    fin_cases k <;> simp [dotProduct, Fin.sum_univ_two]
  let β00 : pceIndexSet 2 1 := ⟨![0, 0], by simp [mem_pceIndexSet_iff, multiIndexDeg_apply]⟩
  let β10 : pceIndexSet 2 1 := ⟨![1, 0], by simp [mem_pceIndexSet_iff, multiIndexDeg_apply]⟩
  let β01 : pceIndexSet 2 1 := ⟨![0, 1], by simp [mem_pceIndexSet_iff, multiIndexDeg_apply]⟩
  have hZ_inj : Function.Injective (pceDesignMatrix Z_new 1).mulVec := by
    intro u v huv
    have hrow (w : pceIndexSet 2 1 → ℝ) (i : Fin 3) :
        (pceDesignMatrix Z_new 1 *ᵥ w) i =
          w β00 + w β10 * Z_new i 0 + w β01 * Z_new i 1 := by
      simp only [Matrix.mulVec, dotProduct, pceDesignMatrix_apply]
      rw [sum_pceIndexSet_finTwo_one]
      have hψ := normHermiteFun_finTwo_degOne (Z_new i)
      rw [show (⟨![0, 0], _⟩ : pceIndexSet 2 1) = β00 from rfl,
        show (⟨![1, 0], _⟩ : pceIndexSet 2 1) = β10 from rfl,
        show (⟨![0, 1], _⟩ : pceIndexSet 2 1) = β01 from rfl,
        hψ.1, hψ.2.1, hψ.2.2]
      ring
    have heq0 : u β00 = v β00 := by
      have h0 := congrFun huv 0
      rw [hrow u 0, hrow v 0, hZ_eq] at h0
      simpa [X] using h0
    have heq1 : u β10 = v β10 := by
      have h1 := congrFun huv 1
      have hX10 : X 1 0 = 1 := by norm_num [X]
      have hX11 : X 1 1 = 0 := by norm_num [X]
      rw [hrow u 1, hrow v 1, hZ_eq] at h1
      dsimp only at h1
      rw [hX10, hX11] at h1
      linarith
    have heq2 : u β01 = v β01 := by
      have h2 := congrFun huv 2
      have hX20 : X 2 0 = 0 := by norm_num [X]
      have hX21 : X 2 1 = 1 := by norm_num [X]
      rw [hrow u 2, hrow v 2, hZ_eq] at h2
      dsimp only at h2
      rw [hX20, hX21] at h2
      linarith
    ext β
    have hmem : β ∈ ({β00, β10, β01} : Finset (pceIndexSet 2 1)) := by
      rw [← pceIndexSet_finTwo_one_eq]; exact Finset.mem_univ _
    rcases Finset.mem_insert.mp hmem with rfl | hmem
    · exact heq0
    · rcases Finset.mem_insert.mp hmem with rfl | hmem
      · exact heq1
      · rw [Finset.mem_singleton.mp hmem]; exact heq2
  have hfull_pce : IsUnit (gramMatrix (pceDesignMatrix Z_new 1)).det :=
    (isUnit_det_gramMatrix_iff_injective (pceDesignMatrix Z_new 1)).mpr hZ_inj
  let c_true : pceIndexSet 2 1 → ℝ :=
    fun β ↦ if β.1 0 = 0 then (if β.1 1 = 0 then 1 else 4) else 2
  have hy_pce : y = fun i ↦ ∑ β : pceIndexSet 2 1, c_true β * normHermiteFun β.1 (Z_new i) := by
    ext i
    rw [sum_pceIndexSet_finTwo_one]
    have hψ := normHermiteFun_finTwo_degOne (Z_new i)
    rw [hψ.1, hψ.2.1, hψ.2.2, hZ_eq]
    fin_cases i <;> simp [c_true, X, y] <;> norm_num
  have hrec : coeffs_new = c_true := by
    change pceOlsCoeffs Z_new y 1 = c_true
    rw [hy_pce]
    exact pceOlsCoeffs_exact_recovery Z_new 1 hfull_pce c_true
  have hloss_zero : ppaPceOlsObjective X y C_gs 1 coeffs_new = 0 := by
    rw [ppaPceOlsObjective_eq_pceOlsObjective, show (fun i ↦ ppaProj C_gs (X i)) = Z_new from rfl,
      pceOlsObjective_apply, hrec]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi := congrFun hy_pce i
    rw [← hi, sub_self, sq]
    ring
  have hmin_pce : ∀ c : pceIndexSet 2 1 → ℝ,
      IsMinOn (ppaPceOlsObjective X y C_gs 1) Set.univ c ↔ c = coeffs_new := fun c ↦ by
    have hfull' : IsUnit (gramMatrix (pceDesignMatrix (fun i ↦ C_gs *ᵥ X i) 1)).det := hfull_pce
    exact isMinOn_ppaPceOlsObjective_iff_eq_pceOlsCoeffs X y C_gs 1 hfull' c
  exact ⟨hC_prev, hderiv, hc_new, hC_gs_eq, hC_gs_orth, hfull_pce, hloss_zero, hmin_pce⟩

end GramSchmidtMaintenance

/-! ### 3. General Algorithm 2 Alternating Inner-Loop Step and Fixed-Point Theorem -/

section Algorithm2InnerLoop

/-- Exact Fréchet derivative of `adaptedPceEval coeffs` at `appendRow C_prev c_old *ᵥ X i`,
from `hasFDerivAt_adaptedPceEval`. -/
def ppaAdaptedPceFDeriv {N r d p : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    (C_prev : Matrix (Fin r) (Fin d) ℝ) (c_old : Fin d → ℝ)
    (coeffs : pceIndexSet (r + 1) p → ℝ) (i : Fin N) : (Fin (r + 1) → ℝ) →L[ℝ] ℝ :=
  ∑ β : pceIndexSet (r + 1) p, coeffs β •
    (∑ j : Fin (r + 1),
      (if β.1 j = 0 then (0 : ℝ) else
        Real.sqrt (β.1 j : ℝ) *
          normHermiteFun (Function.update β.1 j (β.1 j - 1))
            (appendRow C_prev c_old *ᵥ X i)) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (r + 1) ↦ ℝ) j)

lemma ppaAdaptedPceFDeriv_def {N r d p : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    (C_prev : Matrix (Fin r) (Fin d) ℝ) (c_old : Fin d → ℝ)
    (coeffs : pceIndexSet (r + 1) p → ℝ) (i : Fin N) :
    ppaAdaptedPceFDeriv X C_prev c_old coeffs i =
      ∑ β : pceIndexSet (r + 1) p, coeffs β •
        (∑ j : Fin (r + 1),
          (if β.1 j = 0 then (0 : ℝ) else
            Real.sqrt (β.1 j : ℝ) *
              normHermiteFun (Function.update β.1 j (β.1 j - 1))
                (appendRow C_prev c_old *ᵥ X i)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (r + 1) ↦ ℝ) j) := rfl

/-- `ppaAdaptedPceFDeriv X C_prev c_old coeffs i` is the exact Fréchet derivative of
`adaptedPceEval coeffs` at `appendRow C_prev c_old *ᵥ X i`. -/
theorem hasFDerivAt_adaptedPceEval_ppaAdaptedPceFDeriv {N r d p : ℕ}
    (X : Matrix (Fin N) (Fin d) ℝ) (C_prev : Matrix (Fin r) (Fin d) ℝ) (c_old : Fin d → ℝ)
    (coeffs : pceIndexSet (r + 1) p → ℝ) (i : Fin N) :
    HasFDerivAt (adaptedPceEval coeffs) (ppaAdaptedPceFDeriv X C_prev c_old coeffs i)
      (appendRow C_prev c_old *ᵥ X i) :=
  hasFDerivAt_adaptedPceEval coeffs (appendRow C_prev c_old *ᵥ X i)

/-- Single inner-loop projection-matrix update in Algorithm 2 (`\label{algo:ppa}`): solves the
Gauss–Newton WLS problem with shifted pseudo-target `ppaWlsTarget` and applies Gram–Schmidt
orthogonalization (`gramSchmidtAppendRow`) against `C_prev`. -/
def ppaInnerStepProj {N r d p : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (C_prev : Matrix (Fin r) (Fin d) ℝ) (c_old : Fin d → ℝ)
    (coeffs : pceIndexSet (r + 1) p → ℝ) : Matrix (Fin (r + 1)) (Fin d) ℝ :=
  gramSchmidtAppendRow C_prev
    (wlsEstimate X (ppaWlsWeights (ppaAdaptedPceFDeriv X C_prev c_old coeffs))
      (ppaWlsTarget X y (adaptedPceEval coeffs) (ppaAdaptedPceFDeriv X C_prev c_old coeffs)
        C_prev c_old))

lemma ppaInnerStepProj_def {N r d p : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (C_prev : Matrix (Fin r) (Fin d) ℝ) (c_old : Fin d → ℝ)
    (coeffs : pceIndexSet (r + 1) p → ℝ) :
    ppaInnerStepProj X y C_prev c_old coeffs =
      gramSchmidtAppendRow C_prev
        (wlsEstimate X (ppaWlsWeights (ppaAdaptedPceFDeriv X C_prev c_old coeffs))
          (ppaWlsTarget X y (adaptedPceEval coeffs) (ppaAdaptedPceFDeriv X C_prev c_old coeffs)
            C_prev c_old)) := rfl

/-- Single inner-loop PCE coefficient update in Algorithm 2 (`\label{algo:ppa}`): refits the
`(r + 1)`-dimensional degree-`p` PCE coefficients by ordinary least squares (`pceOlsCoeffs`) on
the samples projected along `ppaInnerStepProj X y C_prev c_old coeffs`. -/
def ppaInnerStepCoeffs {N r d p : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (C_prev : Matrix (Fin r) (Fin d) ℝ) (c_old : Fin d → ℝ)
    (coeffs : pceIndexSet (r + 1) p → ℝ) : pceIndexSet (r + 1) p → ℝ :=
  pceOlsCoeffs (fun i ↦ ppaProj (ppaInnerStepProj X y C_prev c_old coeffs) (X i)) y p

lemma ppaInnerStepCoeffs_def {N r d p : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (C_prev : Matrix (Fin r) (Fin d) ℝ) (c_old : Fin d → ℝ)
    (coeffs : pceIndexSet (r + 1) p → ℝ) :
    ppaInnerStepCoeffs X y C_prev c_old coeffs =
      pceOlsCoeffs (fun i ↦ ppaProj (ppaInnerStepProj X y C_prev c_old coeffs) (X i)) y p := rfl

/-- Orthogonality and prior-row preservation for `ppaInnerStepProj`: whenever
`C_prev * C_prevᵀ = 1` and the WLS update `c_next` has nonzero orthogonal residual against the
rows of `C_prev`, `C_next := ppaInnerStepProj X y C_prev c_old coeffs` satisfies
`C_next * C_nextᵀ = 1` and `C_next j.castSucc = C_prev j` for all `j : Fin r`. -/
theorem ppaInnerStepProj_mul_transpose {N r d p : ℕ}
    (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (C_prev : Matrix (Fin r) (Fin d) ℝ) (c_old : Fin d → ℝ)
    (coeffs : pceIndexSet (r + 1) p → ℝ)
    (hC : C_prev * C_prevᵀ = 1)
    (hres :
      wlsEstimate X (ppaWlsWeights (ppaAdaptedPceFDeriv X C_prev c_old coeffs))
          (ppaWlsTarget X y (adaptedPceEval coeffs)
            (ppaAdaptedPceFDeriv X C_prev c_old coeffs) C_prev c_old) -
        ∑ j : Fin r,
          (wlsEstimate X (ppaWlsWeights (ppaAdaptedPceFDeriv X C_prev c_old coeffs))
              (ppaWlsTarget X y (adaptedPceEval coeffs)
                (ppaAdaptedPceFDeriv X C_prev c_old coeffs) C_prev c_old) ⬝ᵥ
            C_prev j) • C_prev j ≠ 0) :
    ppaInnerStepProj X y C_prev c_old coeffs *
        (ppaInnerStepProj X y C_prev c_old coeffs)ᵀ = 1 ∧
      ∀ j : Fin r, ppaInnerStepProj X y C_prev c_old coeffs j.castSucc = C_prev j := by
  let c_next := wlsEstimate X (ppaWlsWeights (ppaAdaptedPceFDeriv X C_prev c_old coeffs))
    (ppaWlsTarget X y (adaptedPceEval coeffs) (ppaAdaptedPceFDeriv X C_prev c_old coeffs)
      C_prev c_old)
  refine ⟨?_, fun j ↦ ?_⟩
  · rw [ppaInnerStepProj_def]
    exact gramSchmidtAppendRow_mul_transpose_of_res_ne_zero hC c_next hres
  · rw [ppaInnerStepProj_def]
    exact gramSchmidtAppendRow_castSucc hC c_next j

/-- Global PCE optimality of `ppaInnerStepCoeffs`: whenever the projected PCE design matrix
along `C_next := ppaInnerStepProj X y C_prev c_old coeffs` has invertible Gram determinant,
`ppaInnerStepCoeffs X y C_prev c_old coeffs` globally minimizes `ppaPceOlsObjective X y C_next p`
over all `c : pceIndexSet (r + 1) p → ℝ`. -/
theorem ppaInnerStepCoeffs_loss_le {N r d p : ℕ}
    (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (C_prev : Matrix (Fin r) (Fin d) ℝ) (c_old : Fin d → ℝ)
    (coeffs : pceIndexSet (r + 1) p → ℝ)
    (hfull : IsUnit (gramMatrix
      (pceDesignMatrix (fun i ↦ ppaProj (ppaInnerStepProj X y C_prev c_old coeffs) (X i))
        p)).det)
    (c : pceIndexSet (r + 1) p → ℝ) :
    ppaPceOlsObjective X y (ppaInnerStepProj X y C_prev c_old coeffs) p
        (ppaInnerStepCoeffs X y C_prev c_old coeffs) ≤
      ppaPceOlsObjective X y (ppaInnerStepProj X y C_prev c_old coeffs) p c := by
  rw [ppaPceOlsObjective_eq_pceOlsObjective, ppaPceOlsObjective_eq_pceOlsObjective,
    ppaInnerStepCoeffs_def]
  exact pceOlsObjective_pceOlsCoeffs_le
    (fun i ↦ ppaProj (ppaInnerStepProj X y C_prev c_old coeffs) (X i)) y p hfull c

/-- **Exact-fit fixed-point theorem for Algorithm 2 (`\label{algo:ppa}`)**: if
`C_star := appendRow C_prev c_old` has orthonormal rows (`C_star * C_starᵀ = 1`), the data `y` is
exactly represented by `adaptedPceEval coeffs (C_star *ᵥ X i)` for every sample `i : Fin N`, and
both the Gauss–Newton WLS Gram matrix and the projected PCE Gram matrix have invertible
determinants, then one inner-loop iteration leaves both `C_star` and `coeffs` unchanged. -/
theorem ppaInnerStep_fixedPoint_of_exact_fit {N r d p : ℕ}
    (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (C_prev : Matrix (Fin r) (Fin d) ℝ) (c_old : Fin d → ℝ)
    (coeffs : pceIndexSet (r + 1) p → ℝ)
    (hC_orth : appendRow C_prev c_old * (appendRow C_prev c_old)ᵀ = 1)
    (hfit : ∀ i : Fin N, y i = adaptedPceEval coeffs (appendRow C_prev c_old *ᵥ X i))
    (hdet_wls :
      IsUnit (wlsGramMatrix X (ppaWlsWeights (ppaAdaptedPceFDeriv X C_prev c_old coeffs))).det)
    (hdet_pce :
      IsUnit (gramMatrix
        (pceDesignMatrix (fun i ↦ ppaProj (appendRow C_prev c_old) (X i)) p)).det) :
    ppaInnerStepProj X y C_prev c_old coeffs = appendRow C_prev c_old ∧
      ppaInnerStepCoeffs X y C_prev c_old coeffs = coeffs := by
  let g := adaptedPceEval coeffs
  let g' := ppaAdaptedPceFDeriv X C_prev c_old coeffs
  have hinc : ppaWlsIncrementTarget X y g g' C_prev c_old = 0 := by
    ext i
    simp [ppaWlsIncrementTarget_apply, g, hfit i]
  have hrhs0 : wlsRhs X (ppaWlsWeights g') 0 = 0 := by
    ext j
    simp [wlsRhs_apply]
  have hc_next :
      wlsEstimate X (ppaWlsWeights g') (ppaWlsTarget X y g g' C_prev c_old) = c_old := by
    rw [wlsEstimate_ppaWlsTarget_eq_add_increment X y g g' C_prev c_old hdet_wls, hinc,
      wlsEstimate_def, hrhs0, Matrix.mulVec_zero, add_zero]
  have horth_rows := (ppaRowOrthonormal_iff (appendRow C_prev c_old)).mp hC_orth
  have hC_prev : C_prev * C_prevᵀ = 1 := by
    rw [ppaRowOrthonormal_iff]
    intro j k
    have hjk := horth_rows j.castSucc k.castSucc
    simpa [Fin.castSucc_inj] using hjk
  have hc_orth : ∀ j : Fin r, c_old ⬝ᵥ C_prev j = 0 := fun j ↦ by
    have hlj := horth_rows (Fin.last r) j.castSucc
    have hne : Fin.last r ≠ j.castSucc := (Fin.castSucc_lt_last j).ne'
    simpa [hne] using hlj
  have hc_norm : ‖WithLp.toLp 2 c_old‖ = 1 := by
    have hll := horth_rows (Fin.last r) (Fin.last r)
    simp only [appendRow_last, ↓reduceIte] at hll
    have hsq : ‖WithLp.toLp 2 c_old‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [dotProduct, sq] using hll
    nlinarith [norm_nonneg (WithLp.toLp 2 c_old)]
  have hgs : gramSchmidtAppendRow C_prev c_old = appendRow C_prev c_old := by
    ext k m
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · rw [gramSchmidtAppendRow_last hC_prev c_old, appendRow_last]
      have hres : c_old - ∑ j : Fin r, (c_old ⬝ᵥ C_prev j) • C_prev j = c_old := by
        simp [hc_orth]
      rw [hres, hc_norm, inv_one, one_smul]
    · rw [gramSchmidtAppendRow_castSucc hC_prev c_old j, appendRow_castSucc]
  have hproj : ppaInnerStepProj X y C_prev c_old coeffs = appendRow C_prev c_old := by
    rw [ppaInnerStepProj_def]
    change gramSchmidtAppendRow C_prev
      (wlsEstimate X (ppaWlsWeights g') (ppaWlsTarget X y g g' C_prev c_old)) =
      appendRow C_prev c_old
    rw [hc_next, hgs]
  refine ⟨hproj, ?_⟩
  rw [ppaInnerStepCoeffs_def, hproj]
  have hy : y = fun i ↦
      ∑ β : pceIndexSet (r + 1) p, coeffs β *
        normHermiteFun β.1 (ppaProj (appendRow C_prev c_old) (X i)) := by
    ext i
    rw [hfit i, adaptedPceEval_apply, ppaProj_def]
  rw [hy]
  exact pceOlsCoeffs_exact_recovery
    (fun i ↦ ppaProj (appendRow C_prev c_old) (X i)) p hdet_pce coeffs

end Algorithm2InnerLoop

end Papers.arxiv_2211_13420

end
