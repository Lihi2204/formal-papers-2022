module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2210_16716.SystemModel
public import Papers.arxiv_2210_16716.Vertices

import TauCeti.Analysis.Matrix.PosSemidef.FinTwo

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilong Chen, Haocheng Hua, Jie Xu,
   "Transmit Optimization for Multi-functional MIMO Systems Integrating Sensing, Communication,
   and Powering", arXiv:2210.16716 (v1), https://arxiv.org/abs/2210.16716. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Pareto Tradeoff Edges, Schur-Complement SDP Reformulation, and Problem `(P1)`

Formalizes Sections III-B and III-C of Yilong Chen, Haocheng Hua, and Jie Xu, *"Transmit
Optimization for Multi-functional MIMO Systems Integrating Sensing, Communication, and Powering"*
(`arXiv:2210.16716v1`):

1. **Schur-Complement SDP Reformulation of the CRB Constraint (Section III-B &
   \eqref{Rb-reformulation})**:
   - `schurCrbMatrix`: the `2 × 2` Hermitian matrix
     `[[tr(Ȧ^H Ȧ S) - 1/Γ_{S,1}, tr(Ȧ^H A S)†], [tr(Ȧ^H A S), tr(A^H A S)]]`, its Hermitian
     property (`isHermitian_schurCrbMatrix`), agreement with the complex trace form on Hermitian
     `S` (`schurCrbMatrix_eq_of_isHermitian`), convexity (`schurCrbMatrix_convex_combo`), and
     exact positive-semidefiniteness equivalence `schurCrbMatrix_posSemidef_iff_crb_le`.
2. **Three Tradeoff Edges of the Pareto Boundary (Section III-B)**:
   - Feasible sets `crEdgeFeasible` and Schur-complement SDP reformulation `crSchurFeasible`
     (C-R edge), `reEdgeFeasible` (R-E edge), `ceEdgeFeasible` and `ceSchurFeasible` (C-E edge),
     equivalences (`crEdgeFeasible_iff_crSchurFeasible`, `ceEdgeFeasible_iff_ceSchurFeasible`),
     convexity (`crSchurFeasible_convex`, `reEdgeFeasible_convex`), nonemptiness and vertex
     endpoint memberships (`cminCov_mem_crEdgeFeasible`, `cminCov_mem_ceEdgeFeasible`,
     `rmaxCov_mem_crEdgeFeasible`, `rmaxCov_mem_reEdgeFeasible`, `emaxCov_mem_reEdgeFeasible`,
     `emaxCov_mem_ceEdgeFeasible`), optimal values (`crEdgeOptVal`, `crSchurOptVal`,
     `reEdgeOptVal`, `ceEdgeOptVal`, `ceSchurOptVal`), upper-boundedness, illumination
     equivalences, and vertex endpoint values (`crEdgeOptVal_eq_rmax_of_crb_le`,
     `reEdgeOptVal_eq_rmax_of_energy_le`, `ceEdgeOptVal_eq_emax_of_crb_le`).
3. **CRB-and-Energy-Constrained Rate Maximization Problem `(P1)` (Section III-C)**:
   - Feasible sets `p1Feasible` and `p1SchurFeasible`, equivalence
     `p1Feasible_iff_p1SchurFeasible`, convexity `p1SchurFeasible_convex`, optimal value
     `p1OptVal`, boundedness `bddAbove_achievableRate_p1Feasible`, and exact Pareto boundary
     correspondence (`mem_creRegion_iff_exists_p1Feasible`, `p1_optimal_achieves_boundary`,
     `isParetoOptimal_creRegion_implies_p1`).

## Main declarations

- `Papers.arxiv_2210_16716.schurCrbMatrix`,
  `Papers.arxiv_2210_16716.isHermitian_schurCrbMatrix`,
  `Papers.arxiv_2210_16716.schurCrbMatrix_eq_of_isHermitian`,
  `Papers.arxiv_2210_16716.schurCrbMatrix_convex_combo`,
  `Papers.arxiv_2210_16716.schurCrbMatrix_posSemidef_iff_crb_le`.
- `Papers.arxiv_2210_16716.crEdgeFeasible`, `Papers.arxiv_2210_16716.crSchurFeasible`,
  `Papers.arxiv_2210_16716.crEdgeFeasible_iff_crSchurFeasible`,
  `Papers.arxiv_2210_16716.crSchurFeasible_convex`,
  `Papers.arxiv_2210_16716.reEdgeFeasible`, `Papers.arxiv_2210_16716.reEdgeFeasible_convex`,
  `Papers.arxiv_2210_16716.ceEdgeFeasible`, `Papers.arxiv_2210_16716.ceSchurFeasible`,
  `Papers.arxiv_2210_16716.ceEdgeFeasible_iff_ceSchurFeasible`,
  `Papers.arxiv_2210_16716.cminCov_mem_crEdgeFeasible`,
  `Papers.arxiv_2210_16716.cminCov_mem_ceEdgeFeasible`,
  `Papers.arxiv_2210_16716.rmaxCov_mem_crEdgeFeasible`,
  `Papers.arxiv_2210_16716.rmaxCov_mem_reEdgeFeasible`,
  `Papers.arxiv_2210_16716.emaxCov_mem_reEdgeFeasible`,
  `Papers.arxiv_2210_16716.emaxCov_mem_ceEdgeFeasible`,
  `Papers.arxiv_2210_16716.crEdgeOptVal`, `Papers.arxiv_2210_16716.crSchurOptVal`,
  `Papers.arxiv_2210_16716.bddAbove_achievableRate_crEdgeFeasible`,
  `Papers.arxiv_2210_16716.bddAbove_achievableRate_crSchurFeasible`,
  `Papers.arxiv_2210_16716.crEdgeFeasible_eq_crSchurFeasible_of_forall_illumination`,
  `Papers.arxiv_2210_16716.crEdgeOptVal_eq_crSchurOptVal_of_forall_illumination`,
  `Papers.arxiv_2210_16716.crEdgeOptVal_eq_rmax_of_crb_le`,
  `Papers.arxiv_2210_16716.reEdgeOptVal`,
  `Papers.arxiv_2210_16716.bddAbove_achievableRate_reEdgeFeasible`,
  `Papers.arxiv_2210_16716.reEdgeOptVal_eq_rmax_of_energy_le`,
  `Papers.arxiv_2210_16716.ceEdgeOptVal`, `Papers.arxiv_2210_16716.ceSchurOptVal`,
  `Papers.arxiv_2210_16716.bddAbove_harvestedEnergy_ceEdgeFeasible`,
  `Papers.arxiv_2210_16716.bddAbove_harvestedEnergy_ceSchurFeasible`,
  `Papers.arxiv_2210_16716.ceEdgeFeasible_eq_ceSchurFeasible_of_forall_illumination`,
  `Papers.arxiv_2210_16716.ceEdgeOptVal_eq_ceSchurOptVal_of_forall_illumination`,
  `Papers.arxiv_2210_16716.ceEdgeOptVal_eq_emax_of_crb_le`.
- `Papers.arxiv_2210_16716.p1Feasible`, `Papers.arxiv_2210_16716.p1SchurFeasible`,
  `Papers.arxiv_2210_16716.p1Feasible_iff_p1SchurFeasible`,
  `Papers.arxiv_2210_16716.p1SchurFeasible_convex`, `Papers.arxiv_2210_16716.p1OptVal`,
  `Papers.arxiv_2210_16716.bddAbove_achievableRate_p1Feasible`,
  `Papers.arxiv_2210_16716.mem_creRegion_iff_exists_p1Feasible`,
  `Papers.arxiv_2210_16716.p1_optimal_achieves_boundary`,
  `Papers.arxiv_2210_16716.isParetoOptimal_creRegion_implies_p1`.

## Source correspondence

Anchored to `ISACSWIPT.tex` (`arXiv:2210.16716v1`, Sections III-B–C):
- Section III-B (Three edges & Schur complement): `schurCrbMatrix`,
  `schurCrbMatrix_posSemidef_iff_crb_le`, `crEdgeFeasible`, `reEdgeFeasible`, `ceEdgeFeasible`,
  `ceSchurFeasible`.
- Section III-C (`\label{R}`–`\label{Rc}`): `p1Feasible`, `p1SchurFeasible`, `p1OptVal`,
  `p1_optimal_achieves_boundary`, `isParetoOptimal_creRegion_implies_p1`.

## Formalization Notes

None in Sections III-B–C (to avoid totalized `0 / 0 = 0` division artifacts when target
illumination vanishes, `crEdgeFeasible`, `ceEdgeFeasible`, and `p1Feasible` require positive target
illumination `0 < Re tr(A^H A S)`).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2210_16716

/-! ### Section III-B: Three Tradeoff Edges and Schur-Complement SDP Reformulation -/

section Edges

/-- Exact `2 × 2` Hermitian Schur-complement matrix associated with the CRB constraint
`CRB(S) ≤ Γ_S`, parameterized by `invGammaS1 = 1 / Γ_{S,1} = σ_S² / (2 |α|² L Γ_S)`:
`[[tr(Ȧ^H Ȧ S) - invGammaS1, tr(Ȧ^H A S)†], [tr(Ȧ^H A S), tr(A^H A S)]]`. -/
noncomputable def schurCrbMatrix {NS M : ℕ} (theta : ℝ) (invGammaS1 : ℝ)
    (S : Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let A := targetResponse NS M theta
  let Adot := targetResponseDeriv NS M theta
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then (((Adotᴴ * Adot * S).trace.re - invGammaS1 : ℝ) : ℂ)
      else star ((Adotᴴ * A * S).trace)
    else
      if j = 0 then (Adotᴴ * A * S).trace
      else (((Aᴴ * A * S).trace.re : ℝ) : ℂ)

lemma schurCrbMatrix_def {NS M : ℕ} (theta : ℝ) (invGammaS1 : ℝ)
    (S : Matrix (Fin M) (Fin M) ℂ) :
    schurCrbMatrix (NS := NS) theta invGammaS1 S =
      let A := targetResponse NS M theta
      let Adot := targetResponseDeriv NS M theta
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then (((Adotᴴ * Adot * S).trace.re - invGammaS1 : ℝ) : ℂ)
          else star ((Adotᴴ * A * S).trace)
        else
          if j = 0 then (Adotᴴ * A * S).trace
          else (((Aᴴ * A * S).trace.re : ℝ) : ℂ) := rfl

@[simp, grind =]
lemma schurCrbMatrix_apply {NS M : ℕ} (theta : ℝ) (invGammaS1 : ℝ)
    (S : Matrix (Fin M) (Fin M) ℂ) (i j : Fin 2) :
    schurCrbMatrix (NS := NS) theta invGammaS1 S i j =
      let A := targetResponse NS M theta
      let Adot := targetResponseDeriv NS M theta
      if i = 0 then
        if j = 0 then (((Adotᴴ * Adot * S).trace.re - invGammaS1 : ℝ) : ℂ)
        else star ((Adotᴴ * A * S).trace)
      else
        if j = 0 then (Adotᴴ * A * S).trace
        else (((Aᴴ * A * S).trace.re : ℝ) : ℂ) := rfl

/-- `schurCrbMatrix` is Hermitian for every `S`. -/
theorem isHermitian_schurCrbMatrix {NS M : ℕ} (theta : ℝ) (invGammaS1 : ℝ)
    (S : Matrix (Fin M) (Fin M) ℂ) :
    (schurCrbMatrix (NS := NS) theta invGammaS1 S).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [schurCrbMatrix, Matrix.conjTranspose_apply]

/-- For Hermitian `S` (in particular `S.PosSemidef`), `tr(Ȧ^H Ȧ S)` and `tr(A^H A S)` are real,
so `schurCrbMatrix` agrees entrywise with the complex-trace `2 × 2` Schur-complement matrix. -/
theorem schurCrbMatrix_eq_of_isHermitian {NS M : ℕ} (theta : ℝ) (invGammaS1 : ℝ)
    {S : Matrix (Fin M) (Fin M) ℂ} (hS : S.IsHermitian) :
    let A := targetResponse NS M theta
    let Adot := targetResponseDeriv NS M theta
    schurCrbMatrix (NS := NS) theta invGammaS1 S =
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then (Adotᴴ * Adot * S).trace - (invGammaS1 : ℂ)
          else star ((Adotᴴ * A * S).trace)
        else
          if j = 0 then (Adotᴴ * A * S).trace
          else (Aᴴ * A * S).trace := by
  intro A Adot
  have hreal : ∀ B : Matrix (Fin NS) (Fin M) ℂ,
      (((Bᴴ * B * S).trace.re : ℝ) : ℂ) = (Bᴴ * B * S).trace := by
    intro B
    refine Complex.conj_eq_iff_re.mp ?_
    rw [← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hS.eq,
      Matrix.trace_mul_comm S (Bᴴ * B), Matrix.mul_assoc]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [schurCrbMatrix, A, Adot, hreal Adot]
  · simp [schurCrbMatrix, A, Adot]
  · simp [schurCrbMatrix, A, Adot]
  · simp [schurCrbMatrix, A, Adot, hreal A]

/-- Convexity of the Schur-complement LMI `schurCrbMatrix theta invGammaS1 S ⪰ 0` in `S`. -/
theorem schurCrbMatrix_convex_combo {NS M : ℕ} (theta : ℝ) (invGammaS1 : ℝ)
    {S₁ S₂ : Matrix (Fin M) (Fin M) ℂ}
    (h₁ : (schurCrbMatrix (NS := NS) theta invGammaS1 S₁).PosSemidef)
    (h₂ : (schurCrbMatrix (NS := NS) theta invGammaS1 S₂).PosSemidef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (schurCrbMatrix (NS := NS) theta invGammaS1 (a • S₁ + b • S₂)).PosSemidef := by
  let A := targetResponse NS M theta
  let Adot := targetResponseDeriv NS M theta
  have hlin : schurCrbMatrix (NS := NS) theta invGammaS1 (a • S₁ + b • S₂) =
      ((a : ℝ) : ℂ) • schurCrbMatrix (NS := NS) theta invGammaS1 S₁ +
        ((b : ℝ) : ℂ) • schurCrbMatrix (NS := NS) theta invGammaS1 S₂ := by
    have h1 : (Adotᴴ * Adot * (a • S₁ + b • S₂)).trace.re =
        a * (Adotᴴ * Adot * S₁).trace.re + b * (Adotᴴ * Adot * S₂).trace.re := by
      have hm : Adotᴴ * Adot * (a • S₁ + b • S₂) =
          a • (Adotᴴ * Adot * S₁) + b • (Adotᴴ * Adot * S₂) := by
        simp [Matrix.mul_add]
      rw [hm]; simp [Complex.real_smul]
    have h2 : (Aᴴ * A * (a • S₁ + b • S₂)).trace.re =
        a * (Aᴴ * A * S₁).trace.re + b * (Aᴴ * A * S₂).trace.re := by
      have hm : Aᴴ * A * (a • S₁ + b • S₂) =
          a • (Aᴴ * A * S₁) + b • (Aᴴ * A * S₂) := by
        simp [Matrix.mul_add]
      rw [hm]; simp [Complex.real_smul]
    have h3 : (Adotᴴ * A * (a • S₁ + b • S₂)).trace =
        (a : ℂ) * (Adotᴴ * A * S₁).trace + (b : ℂ) * (Adotᴴ * A * S₂).trace := by
      have hm : Adotᴴ * A * (a • S₁ + b • S₂) =
          a • (Adotᴴ * A * S₁) + b • (Adotᴴ * A * S₂) := by
        simp [Matrix.mul_add]
      rw [hm]; simp [Complex.real_smul]
    have hab_c : (((a + b : ℝ) : ℂ) * (invGammaS1 : ℂ)) = (invGammaS1 : ℂ) := by
      rw [hab, Complex.ofReal_one, one_mul]
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [schurCrbMatrix, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, h1, Adot]
      push_cast
      calc ((a : ℂ) * ↑(Adotᴴ * Adot * S₁).trace.re +
              (b : ℂ) * ↑(Adotᴴ * Adot * S₂).trace.re - ↑invGammaS1)
          = (a : ℂ) * ↑(Adotᴴ * Adot * S₁).trace.re +
              (b : ℂ) * ↑(Adotᴴ * Adot * S₂).trace.re -
              (((a + b : ℝ) : ℂ) * (invGammaS1 : ℂ)) := by rw [hab_c]
        _ = (a : ℂ) * (↑(Adotᴴ * Adot * S₁).trace.re - ↑invGammaS1) +
              (b : ℂ) * (↑(Adotᴴ * Adot * S₂).trace.re - ↑invGammaS1) := by
              rw [Complex.ofReal_add]
              ring
    · simp [schurCrbMatrix, h3, A, Adot]
    · simp [schurCrbMatrix, h3, A, Adot]
    · simp only [schurCrbMatrix, Matrix.of_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, h2, A]
      push_cast
      ring
  rw [hlin]
  exact (h₁.smul (RCLike.ofReal_nonneg.mpr ha)).add (h₂.smul (RCLike.ofReal_nonneg.mpr hb))

/-- Exact Schur-complement equivalence: under positive target illumination
`0 < Re tr(A^H A S)`, `schurCrbMatrix ⪰ 0` if and only if `CRB(S) ≤ Γ_S`. -/
theorem schurCrbMatrix_posSemidef_iff_crb_le {NS M L : ℕ} (hNS : 1 < NS) (hL : 0 < L)
    {theta : ℝ} (hcos : Real.cos theta ≠ 0) {alpha : ℂ} (halpha : alpha ≠ 0)
    {sigmaSSq GammaS : ℝ} (hsigmaS : 0 < sigmaSSq) (hGammaS : 0 < GammaS)
    {S : Matrix (Fin M) (Fin M) ℂ} (hS : S.PosSemidef)
    (hill : 0 < (((targetResponse NS M theta)ᴴ * targetResponse NS M theta * S).trace).re) :
    (schurCrbMatrix (NS := NS) theta
      (sigmaSSq / (2 * Complex.normSq alpha * (L : ℝ) * GammaS)) S).PosSemidef ↔
      crb NS M theta alpha L sigmaSSq S ≤ GammaS := by
  set invG : ℝ := sigmaSSq / (2 * Complex.normSq alpha * (L : ℝ) * GammaS)
  let M_schur := schurCrbMatrix (NS := NS) theta invG S
  have hHerm : M_schur.IsHermitian := isHermitian_schurCrbMatrix theta invG S
  rw [hHerm.posSemidef_iff_trace_nonneg_and_det_nonneg]
  let A := targetResponse NS M theta
  let Adot := targetResponseDeriv NS M theta
  set u : ℝ := (Adotᴴ * Adot * S).trace.re
  set v : ℝ := (Aᴴ * A * S).trace.re
  set w : ℂ := (Adotᴴ * A * S).trace
  have htr : M_schur.trace = ((u - invG + v : ℝ) : ℂ) := by
    rw [Matrix.trace_fin_two]
    simp only [M_schur, schurCrbMatrix, Matrix.of_apply, ↓reduceIte, one_ne_zero, u, v, A, Adot]
    push_cast
    ring
  have hdet : M_schur.det = (((u - invG) * v - Complex.normSq w : ℝ) : ℂ) := by
    rw [Matrix.det_fin_two]
    simp only [M_schur, schurCrbMatrix, Matrix.of_apply, ↓reduceIte, one_ne_zero, u, v, w, A, Adot]
    have hw_conj : star w * w = ((Complex.normSq w : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
        Complex.normSq_eq_norm_sq]
    rw [hw_conj]
    push_cast
    ring
  have hiff : (0 ≤ M_schur.trace ∧ 0 ≤ M_schur.det) ↔
      (0 ≤ (u - invG + v) ∧ 0 ≤ ((u - invG) * v - Complex.normSq w)) := by
    rw [htr, hdet]
    exact and_congr
      (by rw [RCLike.nonneg_iff]; simp)
      (by rw [RCLike.nonneg_iff]; simp)
  rw [hiff]
  have halpha_pos : 0 < Complex.normSq alpha := Complex.normSq_pos.mpr halpha
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hinvG_pos : 0 < invG := by positivity
  have hden_pos : 0 < u * v - Complex.normSq w :=
    (crbDenom_pos_iff hNS M hcos hS).mpr hill
  have hcrb_eq : crb NS M theta alpha L sigmaSSq S =
      (invG * GammaS) * (v / (u * v - Complex.normSq w)) := by
    rw [crb_def]
    change (sigmaSSq / (2 * Complex.normSq alpha * (L : ℝ))) * (v / crbDenom NS M theta S) = _
    rw [crbDenom_def]
    dsimp only [invG, u, v, w, A, Adot]
    field_simp [halpha_pos.ne', hL_pos.ne', hGammaS.ne']
  rw [hcrb_eq]
  constructor
  · rintro ⟨_, hdet_nn⟩
    have hv_pos : 0 < v := hill
    have hmul_le : invG * v ≤ u * v - Complex.normSq w := by linarith
    have hdiv_le : v / (u * v - Complex.normSq w) ≤ 1 / invG := by
      rw [div_le_div_iff₀ hden_pos hinvG_pos]
      linarith
    calc invG * GammaS * (v / (u * v - Complex.normSq w))
        ≤ invG * GammaS * (1 / invG) :=
          mul_le_mul_of_nonneg_left hdiv_le (mul_nonneg hinvG_pos.le hGammaS.le)
      _ = GammaS := by field_simp [hinvG_pos.ne']
  · intro hcrb_le
    have hv_pos : 0 < v := hill
    have hdiv_le : v / (u * v - Complex.normSq w) ≤ 1 / invG := by
      have h1 : invG * (v / (u * v - Complex.normSq w)) ≤ 1 := by
        have hmul : invG * GammaS * (v / (u * v - Complex.normSq w)) =
            GammaS * (invG * (v / (u * v - Complex.normSq w))) := by ring
        rw [hmul] at hcrb_le
        exact (mul_le_iff_le_one_right hGammaS).mp hcrb_le
      rw [le_div_iff₀ hinvG_pos]
      linarith
    have hdet_nn : 0 ≤ (u - invG) * v - Complex.normSq w := by
      rw [div_le_div_iff₀ hden_pos hinvG_pos] at hdiv_le
      linarith
    have hu_sub_nn : 0 ≤ u - invG := by
      have hprod_nn : 0 ≤ (u - invG) * v := by linarith [Complex.normSq_nonneg w]
      exact nonneg_of_mul_nonneg_left hprod_nn hv_pos
    exact ⟨by linarith, hdet_nn⟩

/-- Feasible set of the C-R tradeoff edge:
`max_{S ⪰ 0} R(S) s.t. CRB(S) ≤ CRB_{C-R}, tr(S) ≤ P`. -/
def crEdgeFeasible (NS : ℕ) {M : ℕ} (theta : ℝ) (alpha : ℂ) (L : ℕ)
    (sigmaSSq P crbCap : ℝ) : Set (Matrix (Fin M) (Fin M) ℂ) :=
  {S | S.PosSemidef ∧
    0 < (((targetResponse NS M theta)ᴴ * targetResponse NS M theta * S).trace).re ∧
    crb NS M theta alpha L sigmaSSq S ≤ crbCap ∧
    (S.trace).re ≤ P}

/-- Feasible set of the R-E tradeoff edge:
`max_{S ⪰ 0} R(S) s.t. E(S) ≥ E_{R-E}, tr(S) ≤ P`. -/
def reEdgeFeasible {NEH M : ℕ} (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (P energyFloor : ℝ) : Set (Matrix (Fin M) (Fin M) ℂ) :=
  {S | S.PosSemidef ∧ energyFloor ≤ harvestedEnergy H_EH S ∧ (S.trace).re ≤ P}

/-- Feasible set of the C-E tradeoff edge:
`max_{S ⪰ 0} E(S) s.t. CRB(S) ≤ CRB_{C-E}, tr(S) ≤ P`. -/
def ceEdgeFeasible (NS : ℕ) {M : ℕ} (theta : ℝ) (alpha : ℂ) (L : ℕ)
    (sigmaSSq P crbCap : ℝ) : Set (Matrix (Fin M) (Fin M) ℂ) :=
  crEdgeFeasible NS theta alpha L sigmaSSq P crbCap

/-- Convex Schur-complement SDP feasible set of the C-E tradeoff edge. -/
def ceSchurFeasible (NS : ℕ) {M : ℕ} (theta : ℝ) (alpha : ℂ) (L : ℕ)
    (sigmaSSq P crbCap : ℝ) : Set (Matrix (Fin M) (Fin M) ℂ) :=
  {S | S.PosSemidef ∧
    (schurCrbMatrix (NS := NS) theta
      (sigmaSSq / (2 * Complex.normSq alpha * (L : ℝ) * crbCap)) S).PosSemidef ∧
    (S.trace).re ≤ P}

/-- Under positive target illumination, `ceEdgeFeasible` coincides with `ceSchurFeasible`. -/
theorem ceEdgeFeasible_iff_ceSchurFeasible {NS M L : ℕ} (hNS : 1 < NS) (hL : 0 < L)
    {theta : ℝ} (hcos : Real.cos theta ≠ 0) {alpha : ℂ} (halpha : alpha ≠ 0)
    {sigmaSSq P crbCap : ℝ} (hsigmaS : 0 < sigmaSSq) (hcrbCap : 0 < crbCap)
    {S : Matrix (Fin M) (Fin M) ℂ}
    (hill : 0 < (((targetResponse NS M theta)ᴴ * targetResponse NS M theta * S).trace).re) :
    S ∈ ceEdgeFeasible NS theta alpha L sigmaSSq P crbCap ↔
      S ∈ ceSchurFeasible NS theta alpha L sigmaSSq P crbCap := by
  simp only [ceEdgeFeasible, crEdgeFeasible, ceSchurFeasible, Set.mem_ofPred_eq]
  refine and_congr_right fun hS ↦ ?_
  rw [and_iff_right hill,
    schurCrbMatrix_posSemidef_iff_crb_le hNS hL hcos halpha hsigmaS hcrbCap hS hill]

/-- Nonemptiness of `crEdgeFeasible` (and `ceEdgeFeasible`) for every threshold `crbCap ≥ CRB(S_S)`
when `0 < N_S`, `0 < M`, and `0 < P`. -/
theorem cminCov_mem_crEdgeFeasible {NS M : ℕ} (hNS : 0 < NS) (hM : 0 < M)
    (theta : ℝ) (alpha : ℂ) (L : ℕ) {sigmaSSq P crbCap : ℝ} (hP : 0 < P)
    (hcap : crb NS M theta alpha L sigmaSSq (cminCov M theta P) ≤ crbCap) :
    cminCov M theta P ∈ crEdgeFeasible NS theta alpha L sigmaSSq P crbCap := by
  refine ⟨posSemidef_cminCov M theta hP.le, ?_, hcap, (trace_cminCov_eq hM theta P).le⟩
  rw [re_trace_targetResponse_gram_mul_cminCov NS hM theta P]
  have hNS_pos : (0 : ℝ) < (NS : ℝ) := by exact_mod_cast hNS
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  positivity

/-- Nonemptiness of `reEdgeFeasible` for every energy floor `energyFloor ≤ E(S_EH)` when `0 < M`
and `0 ≤ P`. -/
theorem emaxCov_mem_reEdgeFeasible {NEH M : ℕ} (hM : 0 < M)
    (H_EH : Matrix (Fin NEH) (Fin M) ℂ) {P energyFloor : ℝ} (hP : 0 ≤ P)
    (hfloor : energyFloor ≤ harvestedEnergy H_EH (emaxCov H_EH P)) :
    emaxCov H_EH P ∈ reEdgeFeasible H_EH P energyFloor :=
  ⟨posSemidef_emaxCov H_EH hP, hfloor, (trace_emaxCov_eq hM H_EH P).le⟩

/-- Convex Schur-complement SDP feasible set of the C-R tradeoff edge. -/
def crSchurFeasible (NS : ℕ) {M : ℕ} (theta : ℝ) (alpha : ℂ) (L : ℕ)
    (sigmaSSq P crbCap : ℝ) : Set (Matrix (Fin M) (Fin M) ℂ) :=
  ceSchurFeasible NS theta alpha L sigmaSSq P crbCap

/-- Under positive target illumination, `crEdgeFeasible` coincides with `crSchurFeasible`. -/
theorem crEdgeFeasible_iff_crSchurFeasible {NS M L : ℕ} (hNS : 1 < NS) (hL : 0 < L)
    {theta : ℝ} (hcos : Real.cos theta ≠ 0) {alpha : ℂ} (halpha : alpha ≠ 0)
    {sigmaSSq P crbCap : ℝ} (hsigmaS : 0 < sigmaSSq) (hcrbCap : 0 < crbCap)
    {S : Matrix (Fin M) (Fin M) ℂ}
    (hill : 0 < (((targetResponse NS M theta)ᴴ * targetResponse NS M theta * S).trace).re) :
    S ∈ crEdgeFeasible NS theta alpha L sigmaSSq P crbCap ↔
      S ∈ crSchurFeasible NS theta alpha L sigmaSSq P crbCap :=
  ceEdgeFeasible_iff_ceSchurFeasible hNS hL hcos halpha hsigmaS hcrbCap hill

private lemma re_trace_convex_combo_le {M : ℕ} {S₁ S₂ : Matrix (Fin M) (Fin M) ℂ}
    {P a b : ℝ} (htr₁ : (S₁.trace).re ≤ P) (htr₂ : (S₂.trace).re ≤ P)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ((a • S₁ + b • S₂).trace).re ≤ P := by
  have htr_eq : ((a • S₁ + b • S₂).trace).re = a * (S₁.trace).re + b * (S₂.trace).re := by
    simp [Complex.real_smul]
  rw [htr_eq]
  calc a * (S₁.trace).re + b * (S₂.trace).re
      ≤ a * P + b * P := add_le_add (mul_le_mul_of_nonneg_left htr₁ ha)
        (mul_le_mul_of_nonneg_left htr₂ hb)
    _ = (a + b) * P := by ring
    _ = P := by rw [hab, one_mul]

private lemma harvestedEnergy_convex_combo_ge {NEH M : ℕ}
    (H_EH : Matrix (Fin NEH) (Fin M) ℂ) {S₁ S₂ : Matrix (Fin M) (Fin M) ℂ}
    {GammaEH a b : ℝ} (hE₁ : GammaEH ≤ harvestedEnergy H_EH S₁)
    (hE₂ : GammaEH ≤ harvestedEnergy H_EH S₂) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    GammaEH ≤ harvestedEnergy H_EH (a • S₁ + b • S₂) := by
  simp only [harvestedEnergy_add, harvestedEnergy_smul]
  calc GammaEH = (a + b) * GammaEH := by rw [hab, one_mul]
    _ = a * GammaEH + b * GammaEH := by ring
    _ ≤ a * harvestedEnergy H_EH S₁ + b * harvestedEnergy H_EH S₂ :=
        add_le_add (mul_le_mul_of_nonneg_left hE₁ ha) (mul_le_mul_of_nonneg_left hE₂ hb)

/-- Convexity of the Schur-complement SDP feasible set `crSchurFeasible` for the C-R edge. -/
theorem crSchurFeasible_convex {M : ℕ} (NS : ℕ) (theta : ℝ) (alpha : ℂ) (L : ℕ)
    (sigmaSSq P crbCap : ℝ) :
    Convex ℝ (crSchurFeasible NS (M := M) theta alpha L sigmaSSq P crbCap) := by
  rintro S₁ ⟨hS₁, hLMI₁, htr₁⟩ S₂ ⟨hS₂, hLMI₂, htr₂⟩ a b ha hb hab
  exact ⟨(hS₁.smul ha).add (hS₂.smul hb),
    schurCrbMatrix_convex_combo theta _ hLMI₁ hLMI₂ ha hb hab,
    re_trace_convex_combo_le htr₁ htr₂ ha hb hab⟩

/-- Convexity of the R-E tradeoff edge feasible set `reEdgeFeasible`. -/
theorem reEdgeFeasible_convex {NEH M : ℕ} (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (P energyFloor : ℝ) :
    Convex ℝ (reEdgeFeasible H_EH P energyFloor) := by
  rintro S₁ ⟨hS₁, hE₁, htr₁⟩ S₂ ⟨hS₂, hE₂, htr₂⟩ a b ha hb hab
  exact ⟨(hS₁.smul ha).add (hS₂.smul hb),
    harvestedEnergy_convex_combo_ge H_EH hE₁ hE₂ ha hb hab,
    re_trace_convex_combo_le htr₁ htr₂ ha hb hab⟩

/-- Nonemptiness of `ceEdgeFeasible` at the C-min vertex `cminCov` when `0 < N_S`, `0 < M`,
`0 < P`, and `CRB(S_S) ≤ crbCap`. -/
theorem cminCov_mem_ceEdgeFeasible {NS M : ℕ} (hNS : 0 < NS) (hM : 0 < M)
    (theta : ℝ) (alpha : ℂ) (L : ℕ) {sigmaSSq P crbCap : ℝ} (hP : 0 < P)
    (hcap : crb NS M theta alpha L sigmaSSq (cminCov M theta P) ≤ crbCap) :
    cminCov M theta P ∈ ceEdgeFeasible NS theta alpha L sigmaSSq P crbCap :=
  cminCov_mem_crEdgeFeasible hNS hM theta alpha L hP hcap

/-- Membership of the R-max vertex `rmaxCov` in `crEdgeFeasible` when `0 ≤ P`, target
illumination is positive, and `CRB(S_ID) ≤ crbCap`. -/
theorem rmaxCov_mem_crEdgeFeasible {NID NS M : ℕ} (H_ID : Matrix (Fin NID) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ) {sigmaSSq sigmaIDSq P crbCap : ℝ} (hP : 0 ≤ P)
    (hill : 0 < (((targetResponse NS M theta)ᴴ * targetResponse NS M theta *
      rmaxCov H_ID sigmaIDSq P).trace).re)
    (hcap : crb NS M theta alpha L sigmaSSq (rmaxCov H_ID sigmaIDSq P) ≤ crbCap) :
    rmaxCov H_ID sigmaIDSq P ∈ crEdgeFeasible NS theta alpha L sigmaSSq P crbCap :=
  ⟨posSemidef_rmaxCov H_ID sigmaIDSq P, hill, hcap, trace_rmaxCov_le H_ID sigmaIDSq hP⟩

/-- Membership of the R-max vertex `rmaxCov` in `reEdgeFeasible` when `0 ≤ P` and
`energyFloor ≤ E(S_ID)`. -/
theorem rmaxCov_mem_reEdgeFeasible {NID NEH M : ℕ}
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    {sigmaIDSq P energyFloor : ℝ} (hP : 0 ≤ P)
    (hfloor : energyFloor ≤ harvestedEnergy H_EH (rmaxCov H_ID sigmaIDSq P)) :
    rmaxCov H_ID sigmaIDSq P ∈ reEdgeFeasible H_EH P energyFloor :=
  ⟨posSemidef_rmaxCov H_ID sigmaIDSq P, hfloor, trace_rmaxCov_le H_ID sigmaIDSq hP⟩

/-- Membership of the E-max vertex `emaxCov` in `ceEdgeFeasible` when `0 < M`, `0 ≤ P`, target
illumination is positive, and `CRB(S_EH) ≤ crbCap`. -/
theorem emaxCov_mem_ceEdgeFeasible {NEH NS M : ℕ} (hM : 0 < M)
    (H_EH : Matrix (Fin NEH) (Fin M) ℂ) (theta : ℝ) (alpha : ℂ) (L : ℕ)
    {sigmaSSq P crbCap : ℝ} (hP : 0 ≤ P)
    (hill : 0 < (((targetResponse NS M theta)ᴴ * targetResponse NS M theta *
      emaxCov H_EH P).trace).re)
    (hcap : crb NS M theta alpha L sigmaSSq (emaxCov H_EH P) ≤ crbCap) :
    emaxCov H_EH P ∈ ceEdgeFeasible NS theta alpha L sigmaSSq P crbCap :=
  ⟨posSemidef_emaxCov H_EH hP, hill, hcap, (trace_emaxCov_eq hM H_EH P).le⟩

/-- Optimal communication rate along the C-R tradeoff edge. -/
noncomputable def crEdgeOptVal {NID M : ℕ} (NS : ℕ) (H_ID : Matrix (Fin NID) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ) (sigmaSSq sigmaIDSq P crbCap : ℝ) : ℝ :=
  sSup (achievableRate H_ID sigmaIDSq ''
    crEdgeFeasible NS theta alpha L sigmaSSq P crbCap)

/-- Optimal communication rate of the Schur-reformulated C-R tradeoff edge SDP. -/
noncomputable def crSchurOptVal {NID M : ℕ} (NS : ℕ) (H_ID : Matrix (Fin NID) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ) (sigmaSSq sigmaIDSq P crbCap : ℝ) : ℝ :=
  sSup (achievableRate H_ID sigmaIDSq ''
    crSchurFeasible NS theta alpha L sigmaSSq P crbCap)

/-- Upper boundedness of `achievableRate` on `crEdgeFeasible` when `0 < σ_ID²` and `0 ≤ P`. -/
theorem bddAbove_achievableRate_crEdgeFeasible {NID M : ℕ} (NS : ℕ)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (theta : ℝ) (alpha : ℂ) (L : ℕ)
    {sigmaSSq sigmaIDSq P : ℝ} (hsigmaID : 0 < sigmaIDSq) (hP : 0 ≤ P) (crbCap : ℝ) :
    BddAbove (achievableRate H_ID sigmaIDSq ''
      crEdgeFeasible NS theta alpha L sigmaSSq P crbCap) := by
  refine ⟨achievableRate H_ID sigmaIDSq (rmaxCov H_ID sigmaIDSq P), ?_⟩
  rintro r ⟨S, ⟨hS, _, _, htr⟩, rfl⟩
  exact isMaxOn_achievableRate_rmaxCov H_ID hsigmaID hP ⟨hS, htr⟩

/-- Upper boundedness of `achievableRate` on `crSchurFeasible` when `0 < σ_ID²` and `0 ≤ P`. -/
theorem bddAbove_achievableRate_crSchurFeasible {NID M : ℕ} (NS : ℕ)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (theta : ℝ) (alpha : ℂ) (L : ℕ)
    {sigmaSSq sigmaIDSq P : ℝ} (hsigmaID : 0 < sigmaIDSq) (hP : 0 ≤ P) (crbCap : ℝ) :
    BddAbove (achievableRate H_ID sigmaIDSq ''
      crSchurFeasible NS theta alpha L sigmaSSq P crbCap) := by
  refine ⟨achievableRate H_ID sigmaIDSq (rmaxCov H_ID sigmaIDSq P), ?_⟩
  rintro r ⟨S, ⟨hS, _, htr⟩, rfl⟩
  exact isMaxOn_achievableRate_rmaxCov H_ID hsigmaID hP ⟨hS, htr⟩

/-- Equality `crEdgeFeasible = crSchurFeasible` whenever every matrix in `crSchurFeasible` has
positive target illumination `0 < Re tr(A^H A S)`. -/
theorem crEdgeFeasible_eq_crSchurFeasible_of_forall_illumination {NS M L : ℕ}
    (hNS : 1 < NS) (hL : 0 < L) {theta : ℝ} (hcos : Real.cos theta ≠ 0)
    {alpha : ℂ} (halpha : alpha ≠ 0) {sigmaSSq P crbCap : ℝ}
    (hsigmaS : 0 < sigmaSSq) (hcrbCap : 0 < crbCap)
    (hill_all : ∀ S ∈ crSchurFeasible NS (M := M) theta alpha L sigmaSSq P crbCap,
      0 < (((targetResponse NS M theta)ᴴ * targetResponse NS M theta * S).trace).re) :
    crEdgeFeasible NS (M := M) theta alpha L sigmaSSq P crbCap =
      crSchurFeasible NS (M := M) theta alpha L sigmaSSq P crbCap := by
  ext S
  exact ⟨fun hS ↦ (crEdgeFeasible_iff_crSchurFeasible hNS hL hcos halpha hsigmaS hcrbCap
    hS.2.1).mp hS,
    fun hS ↦ (crEdgeFeasible_iff_crSchurFeasible hNS hL hcos halpha hsigmaS hcrbCap
      (hill_all S hS)).mpr hS⟩

/-- Equality `crEdgeOptVal = crSchurOptVal` whenever every matrix in `crSchurFeasible` has
positive target illumination `0 < Re tr(A^H A S)`. -/
theorem crEdgeOptVal_eq_crSchurOptVal_of_forall_illumination {NID M L : ℕ} (NS : ℕ)
    (hNS : 1 < NS) (hL : 0 < L) (H_ID : Matrix (Fin NID) (Fin M) ℂ)
    {theta : ℝ} (hcos : Real.cos theta ≠ 0) {alpha : ℂ} (halpha : alpha ≠ 0)
    {sigmaSSq sigmaIDSq P crbCap : ℝ} (hsigmaS : 0 < sigmaSSq) (hcrbCap : 0 < crbCap)
    (hill_all : ∀ S ∈ crSchurFeasible NS (M := M) theta alpha L sigmaSSq P crbCap,
      0 < (((targetResponse NS M theta)ᴴ * targetResponse NS M theta * S).trace).re) :
    crEdgeOptVal NS H_ID theta alpha L sigmaSSq sigmaIDSq P crbCap =
      crSchurOptVal NS H_ID theta alpha L sigmaSSq sigmaIDSq P crbCap := by
  dsimp only [crEdgeOptVal, crSchurOptVal]
  rw [crEdgeFeasible_eq_crSchurFeasible_of_forall_illumination hNS hL hcos halpha
    hsigmaS hcrbCap hill_all]

/-- Endpoint value on the C-R edge: when `CRB(S_ID) ≤ crbCap` (with positive target illumination),
`crEdgeOptVal = R_max = R(S_ID)`. -/
theorem crEdgeOptVal_eq_rmax_of_crb_le {NID M : ℕ} (NS : ℕ)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (theta : ℝ) (alpha : ℂ) (L : ℕ)
    {sigmaSSq sigmaIDSq P crbCap : ℝ} (hsigmaID : 0 < sigmaIDSq) (hP : 0 ≤ P)
    (hill : 0 < (((targetResponse NS M theta)ᴴ * targetResponse NS M theta *
      rmaxCov H_ID sigmaIDSq P).trace).re)
    (hcap : crb NS M theta alpha L sigmaSSq (rmaxCov H_ID sigmaIDSq P) ≤ crbCap) :
    crEdgeOptVal NS H_ID theta alpha L sigmaSSq sigmaIDSq P crbCap =
      achievableRate H_ID sigmaIDSq (rmaxCov H_ID sigmaIDSq P) := by
  have hmem := rmaxCov_mem_crEdgeFeasible H_ID theta alpha L hP hill hcap
  refine le_antisymm ?_ (le_csSup
    (bddAbove_achievableRate_crEdgeFeasible NS H_ID theta alpha L hsigmaID hP crbCap)
    ⟨rmaxCov H_ID sigmaIDSq P, hmem, rfl⟩)
  refine csSup_le ⟨achievableRate H_ID sigmaIDSq (rmaxCov H_ID sigmaIDSq P),
    ⟨rmaxCov H_ID sigmaIDSq P, hmem, rfl⟩⟩ ?_
  rintro r ⟨S, ⟨hS, _, _, htr⟩, rfl⟩
  exact isMaxOn_achievableRate_rmaxCov H_ID hsigmaID hP ⟨hS, htr⟩

/-- Optimal communication rate along the R-E tradeoff edge. -/
noncomputable def reEdgeOptVal {NID NEH M : ℕ} (H_ID : Matrix (Fin NID) (Fin M) ℂ)
    (H_EH : Matrix (Fin NEH) (Fin M) ℂ) (sigmaIDSq P energyFloor : ℝ) : ℝ :=
  sSup (achievableRate H_ID sigmaIDSq '' reEdgeFeasible H_EH P energyFloor)

/-- Upper boundedness of `achievableRate` on `reEdgeFeasible` when `0 < σ_ID²` and `0 ≤ P`. -/
theorem bddAbove_achievableRate_reEdgeFeasible {NID NEH M : ℕ}
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    {sigmaIDSq P : ℝ} (hsigmaID : 0 < sigmaIDSq) (hP : 0 ≤ P) (energyFloor : ℝ) :
    BddAbove (achievableRate H_ID sigmaIDSq '' reEdgeFeasible H_EH P energyFloor) := by
  refine ⟨achievableRate H_ID sigmaIDSq (rmaxCov H_ID sigmaIDSq P), ?_⟩
  rintro r ⟨S, ⟨hS, _, htr⟩, rfl⟩
  exact isMaxOn_achievableRate_rmaxCov H_ID hsigmaID hP ⟨hS, htr⟩

/-- Endpoint value on the R-E edge: when `energyFloor ≤ E(S_ID)`,
`reEdgeOptVal = R_max = R(S_ID)`. -/
theorem reEdgeOptVal_eq_rmax_of_energy_le {NID NEH M : ℕ}
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    {sigmaIDSq P energyFloor : ℝ} (hsigmaID : 0 < sigmaIDSq) (hP : 0 ≤ P)
    (hfloor : energyFloor ≤ harvestedEnergy H_EH (rmaxCov H_ID sigmaIDSq P)) :
    reEdgeOptVal H_ID H_EH sigmaIDSq P energyFloor =
      achievableRate H_ID sigmaIDSq (rmaxCov H_ID sigmaIDSq P) := by
  have hmem := rmaxCov_mem_reEdgeFeasible H_ID H_EH hP hfloor
  refine le_antisymm ?_ (le_csSup
    (bddAbove_achievableRate_reEdgeFeasible H_ID H_EH hsigmaID hP energyFloor)
    ⟨rmaxCov H_ID sigmaIDSq P, hmem, rfl⟩)
  refine csSup_le ⟨achievableRate H_ID sigmaIDSq (rmaxCov H_ID sigmaIDSq P),
    ⟨rmaxCov H_ID sigmaIDSq P, hmem, rfl⟩⟩ ?_
  rintro r ⟨S, ⟨hS, _, htr⟩, rfl⟩
  exact isMaxOn_achievableRate_rmaxCov H_ID hsigmaID hP ⟨hS, htr⟩

/-- Optimal harvested energy along the C-E tradeoff edge. -/
noncomputable def ceEdgeOptVal {NEH M : ℕ} (NS : ℕ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ) (sigmaSSq P crbCap : ℝ) : ℝ :=
  sSup (harvestedEnergy H_EH ''
    ceEdgeFeasible NS theta alpha L sigmaSSq P crbCap)

/-- Optimal harvested energy of the Schur-reformulated C-E tradeoff edge SDP. -/
noncomputable def ceSchurOptVal {NEH M : ℕ} (NS : ℕ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ) (sigmaSSq P crbCap : ℝ) : ℝ :=
  sSup (harvestedEnergy H_EH ''
    ceSchurFeasible NS theta alpha L sigmaSSq P crbCap)

/-- Upper boundedness of `harvestedEnergy` on `ceEdgeFeasible` when `0 ≤ P`
(bounded above by `harvestedEnergy H_EH (emaxCov H_EH P)`). -/
theorem bddAbove_harvestedEnergy_ceEdgeFeasible {NEH M : ℕ} (NS : ℕ)
    (H_EH : Matrix (Fin NEH) (Fin M) ℂ) (theta : ℝ) (alpha : ℂ) (L : ℕ)
    {sigmaSSq P : ℝ} (_hP : 0 ≤ P) (crbCap : ℝ) :
    BddAbove (harvestedEnergy H_EH ''
      ceEdgeFeasible NS theta alpha L sigmaSSq P crbCap) := by
  refine ⟨harvestedEnergy H_EH (emaxCov H_EH P), ?_⟩
  rintro e ⟨S, ⟨hS, _, _, htr⟩, rfl⟩
  exact isMaxOn_harvestedEnergy_emaxCov H_EH P ⟨hS, htr⟩

/-- Upper boundedness of `harvestedEnergy` on `ceSchurFeasible` when `0 ≤ P`
(bounded above by `harvestedEnergy H_EH (emaxCov H_EH P)`). -/
theorem bddAbove_harvestedEnergy_ceSchurFeasible {NEH M : ℕ} (NS : ℕ)
    (H_EH : Matrix (Fin NEH) (Fin M) ℂ) (theta : ℝ) (alpha : ℂ) (L : ℕ)
    {sigmaSSq P : ℝ} (_hP : 0 ≤ P) (crbCap : ℝ) :
    BddAbove (harvestedEnergy H_EH ''
      ceSchurFeasible NS theta alpha L sigmaSSq P crbCap) := by
  refine ⟨harvestedEnergy H_EH (emaxCov H_EH P), ?_⟩
  rintro e ⟨S, ⟨hS, _, htr⟩, rfl⟩
  exact isMaxOn_harvestedEnergy_emaxCov H_EH P ⟨hS, htr⟩

/-- Equality `ceEdgeFeasible = ceSchurFeasible` whenever every matrix in `ceSchurFeasible` has
positive target illumination `0 < Re tr(A^H A S)`. -/
theorem ceEdgeFeasible_eq_ceSchurFeasible_of_forall_illumination {NS M L : ℕ}
    (hNS : 1 < NS) (hL : 0 < L) {theta : ℝ} (hcos : Real.cos theta ≠ 0)
    {alpha : ℂ} (halpha : alpha ≠ 0) {sigmaSSq P crbCap : ℝ}
    (hsigmaS : 0 < sigmaSSq) (hcrbCap : 0 < crbCap)
    (hill_all : ∀ S ∈ ceSchurFeasible NS (M := M) theta alpha L sigmaSSq P crbCap,
      0 < (((targetResponse NS M theta)ᴴ * targetResponse NS M theta * S).trace).re) :
    ceEdgeFeasible NS (M := M) theta alpha L sigmaSSq P crbCap =
      ceSchurFeasible NS (M := M) theta alpha L sigmaSSq P crbCap :=
  crEdgeFeasible_eq_crSchurFeasible_of_forall_illumination hNS hL hcos halpha
    hsigmaS hcrbCap hill_all

/-- Equality `ceEdgeOptVal = ceSchurOptVal` whenever every matrix in `ceSchurFeasible` has
positive target illumination `0 < Re tr(A^H A S)`. -/
theorem ceEdgeOptVal_eq_ceSchurOptVal_of_forall_illumination {NEH M L : ℕ} (NS : ℕ)
    (hNS : 1 < NS) (hL : 0 < L) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    {theta : ℝ} (hcos : Real.cos theta ≠ 0) {alpha : ℂ} (halpha : alpha ≠ 0)
    {sigmaSSq P crbCap : ℝ} (hsigmaS : 0 < sigmaSSq) (hcrbCap : 0 < crbCap)
    (hill_all : ∀ S ∈ ceSchurFeasible NS (M := M) theta alpha L sigmaSSq P crbCap,
      0 < (((targetResponse NS M theta)ᴴ * targetResponse NS M theta * S).trace).re) :
    ceEdgeOptVal NS H_EH theta alpha L sigmaSSq P crbCap =
      ceSchurOptVal NS H_EH theta alpha L sigmaSSq P crbCap := by
  dsimp only [ceEdgeOptVal, ceSchurOptVal]
  rw [ceEdgeFeasible_eq_ceSchurFeasible_of_forall_illumination hNS hL hcos halpha
    hsigmaS hcrbCap hill_all]

/-- Endpoint value on the C-E edge: when `CRB(S_EH) ≤ crbCap` (with `0 < M`, `0 ≤ P`, and
positive target illumination), `ceEdgeOptVal = E_max = E(S_EH)`. -/
theorem ceEdgeOptVal_eq_emax_of_crb_le {NEH M : ℕ} (NS : ℕ) (hM : 0 < M)
    (H_EH : Matrix (Fin NEH) (Fin M) ℂ) (theta : ℝ) (alpha : ℂ) (L : ℕ)
    {sigmaSSq P crbCap : ℝ} (hP : 0 ≤ P)
    (hill : 0 < (((targetResponse NS M theta)ᴴ * targetResponse NS M theta *
      emaxCov H_EH P).trace).re)
    (hcap : crb NS M theta alpha L sigmaSSq (emaxCov H_EH P) ≤ crbCap) :
    ceEdgeOptVal NS H_EH theta alpha L sigmaSSq P crbCap =
      harvestedEnergy H_EH (emaxCov H_EH P) := by
  have hmem := emaxCov_mem_ceEdgeFeasible hM H_EH theta alpha L hP hill hcap
  refine le_antisymm ?_ (le_csSup
    (bddAbove_harvestedEnergy_ceEdgeFeasible NS H_EH theta alpha L hP crbCap)
    ⟨emaxCov H_EH P, hmem, rfl⟩)
  refine csSup_le ⟨harvestedEnergy H_EH (emaxCov H_EH P),
    ⟨emaxCov H_EH P, hmem, rfl⟩⟩ ?_
  rintro e ⟨S, ⟨hS, _, _, htr⟩, rfl⟩
  exact isMaxOn_harvestedEnergy_emaxCov H_EH P ⟨hS, htr⟩

end Edges

/-! ### Section III-C: Problem `(P1)` and Complete Pareto Boundary Characterization -/

section ProblemP1

/-- Feasible set of Problem `(P1)` (with positive target illumination so `CRB(S)` is
nonsingular). -/
def p1Feasible {NEH M : ℕ} (NS : ℕ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ) (sigmaSSq P GammaEH GammaS : ℝ) :
    Set (Matrix (Fin M) (Fin M) ℂ) :=
  {S | S.PosSemidef ∧
    GammaEH ≤ harvestedEnergy H_EH S ∧
    0 < (((targetResponse NS M theta)ᴴ * targetResponse NS M theta * S).trace).re ∧
    crb NS M theta alpha L sigmaSSq S ≤ GammaS ∧
    (S.trace).re ≤ P}

/-- Convex Schur-complement SDP feasible set of Problem `(P1)` obtained by replacing the CRB
upper bound with its `2 × 2` Schur-complement LMI. -/
def p1SchurFeasible {NEH M : ℕ} (NS : ℕ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ) (sigmaSSq P GammaEH GammaS : ℝ) :
    Set (Matrix (Fin M) (Fin M) ℂ) :=
  {S | S.PosSemidef ∧
    GammaEH ≤ harvestedEnergy H_EH S ∧
    (schurCrbMatrix (NS := NS) theta
      (sigmaSSq / (2 * Complex.normSq alpha * (L : ℝ) * GammaS)) S).PosSemidef ∧
    (S.trace).re ≤ P}

/-- Under positive target illumination, `p1Feasible` coincides with `p1SchurFeasible`. -/
theorem p1Feasible_iff_p1SchurFeasible {NEH M L : ℕ} (NS : ℕ) (hNS : 1 < NS) (hL : 0 < L)
    (H_EH : Matrix (Fin NEH) (Fin M) ℂ) {theta : ℝ} (hcos : Real.cos theta ≠ 0)
    {alpha : ℂ} (halpha : alpha ≠ 0) {sigmaSSq P GammaEH GammaS : ℝ}
    (hsigmaS : 0 < sigmaSSq) (hGammaS : 0 < GammaS) {S : Matrix (Fin M) (Fin M) ℂ}
    (hill : 0 < (((targetResponse NS M theta)ᴴ * targetResponse NS M theta * S).trace).re) :
    S ∈ p1Feasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS ↔
      S ∈ p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS := by
  simp only [p1Feasible, p1SchurFeasible, Set.mem_ofPred_eq]
  refine and_congr_right fun hS ↦ and_congr_right fun _ ↦ ?_
  rw [and_iff_right hill,
    schurCrbMatrix_posSemidef_iff_crb_le hNS hL hcos halpha hsigmaS hGammaS hS hill]

/-- Convexity of the Schur-reformulated `(P1)` feasible set `p1SchurFeasible`. -/
theorem p1SchurFeasible_convex {NEH M : ℕ} (NS : ℕ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ) (sigmaSSq P GammaEH GammaS : ℝ) :
    Convex ℝ (p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS) := by
  rintro S₁ ⟨hS₁, hE₁, hLMI₁, htr₁⟩ S₂ ⟨hS₂, hE₂, hLMI₂, htr₂⟩ a b ha hb hab
  exact ⟨(hS₁.smul ha).add (hS₂.smul hb),
    harvestedEnergy_convex_combo_ge H_EH hE₁ hE₂ ha hb hab,
    schurCrbMatrix_convex_combo theta _ hLMI₁ hLMI₂ ha hb hab,
    re_trace_convex_combo_le htr₁ htr₂ ha hb hab⟩

/-- Optimal communication rate `R⋆(Γ_EH, Γ_S)` of Problem `(P1)`. -/
noncomputable def p1OptVal {NID NEH M : ℕ} (NS : ℕ) (H_ID : Matrix (Fin NID) (Fin M) ℂ)
    (H_EH : Matrix (Fin NEH) (Fin M) ℂ) (theta : ℝ) (alpha : ℂ) (L : ℕ)
    (sigmaSSq sigmaIDSq P GammaEH GammaS : ℝ) : ℝ :=
  sSup (achievableRate H_ID sigmaIDSq ''
    p1Feasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS)

/-- Upper boundedness of `achievableRate` on `p1Feasible` when `0 < σ_ID²` and `0 ≤ P`
(bounded above by `achievableRate H_ID sigmaIDSq (rmaxCov H_ID sigmaIDSq P)`). -/
theorem bddAbove_achievableRate_p1Feasible {NID NEH M : ℕ} (NS : ℕ)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ) {sigmaSSq sigmaIDSq P : ℝ}
    (hsigmaID : 0 < sigmaIDSq) (hP : 0 ≤ P) (GammaEH GammaS : ℝ) :
    BddAbove (achievableRate H_ID sigmaIDSq ''
      p1Feasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS) := by
  refine ⟨achievableRate H_ID sigmaIDSq (rmaxCov H_ID sigmaIDSq P), ?_⟩
  rintro r ⟨S, ⟨hS, _, _, _, htr⟩, rfl⟩
  exact isMaxOn_achievableRate_rmaxCov H_ID hsigmaID hP ⟨hS, htr⟩

/-- Exact membership characterization of `creRegion` in terms of Problem `(P1)` feasibility:
`(Γ_S, r, Γ_EH) ∈ C` iff there exists `S` feasible for `(P1)` with `r ≤ R(S)`. -/
theorem mem_creRegion_iff_exists_p1Feasible {NID NEH M : ℕ} (NS : ℕ)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ) (sigmaSSq sigmaIDSq P GammaEH GammaS r : ℝ) :
    (GammaS, r, GammaEH) ∈ creRegion NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P ↔
      ∃ S ∈ p1Feasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS,
        r ≤ achievableRate H_ID sigmaIDSq S := by
  rw [mem_creRegion_iff]
  constructor
  · rintro ⟨S, hS, htr, hill, hcrb, hr, he⟩
    exact ⟨S, ⟨hS, he, hill, hcrb, htr⟩, hr⟩
  · rintro ⟨S, ⟨hS, he, hill, hcrb, htr⟩, hr⟩
    exact ⟨S, hS, htr, hill, hcrb, hr, he⟩

/-- If `S⋆` maximizes `achievableRate` on `p1Feasible`, then `p1OptVal = R(S⋆)`,
`(Γ_S, R(S⋆), Γ_EH) ∈ C`, and no point `(c', r', e') ∈ C` with `c' ≤ Γ_S` and `Γ_EH ≤ e'`
achieves `R(S⋆) < r'`. -/
theorem p1_optimal_achieves_boundary {NID NEH M : ℕ} (NS : ℕ)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ) (sigmaSSq sigmaIDSq P GammaEH GammaS : ℝ)
    {S_opt : Matrix (Fin M) (Fin M) ℂ}
    (hfeas : S_opt ∈ p1Feasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS)
    (hmax : IsMaxOn (achievableRate H_ID sigmaIDSq)
      (p1Feasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS) S_opt) :
    p1OptVal NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS =
      achievableRate H_ID sigmaIDSq S_opt ∧
    (GammaS, achievableRate H_ID sigmaIDSq S_opt, GammaEH) ∈
      creRegion NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P ∧
    ∀ pt' ∈ creRegion NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P,
      pt'.1 ≤ GammaS → GammaEH ≤ pt'.2.2 → pt'.2.1 ≤ achievableRate H_ID sigmaIDSq S_opt := by
  have hval : p1OptVal NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS =
      achievableRate H_ID sigmaIDSq S_opt := by
    refine le_antisymm ?_
      (le_csSup ⟨achievableRate H_ID sigmaIDSq S_opt, ?_⟩ ⟨S_opt, hfeas, rfl⟩)
    · refine csSup_le ⟨achievableRate H_ID sigmaIDSq S_opt, ⟨S_opt, hfeas, rfl⟩⟩ ?_
      rintro r ⟨S, hS, rfl⟩
      exact hmax hS
    · rintro r ⟨S, hS, rfl⟩
      exact hmax hS
  have hmem : (GammaS, achievableRate H_ID sigmaIDSq S_opt, GammaEH) ∈
      creRegion NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P :=
    (mem_creRegion_iff_exists_p1Feasible NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P
      GammaEH GammaS _).mpr ⟨S_opt, hfeas, le_rfl⟩
  refine ⟨hval, hmem, ?_⟩
  rintro ⟨c', r', e'⟩ hpt' hc' he'
  rw [mem_creRegion_iff] at hpt'
  obtain ⟨S', hS', htr', hill', hcrb', hr', heS'⟩ := hpt'
  have hS'_feas : S' ∈ p1Feasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS :=
    ⟨hS', he'.trans heS', hill', hcrb'.trans hc', htr'⟩
  exact hr'.trans (hmax hS'_feas)

/-- Every Pareto-optimal point `(Γ_S, R, Γ_EH)` of `creRegion` is attained by a global maximizer of
Problem `(P1)` with `R = p1OptVal ... Γ_EH Γ_S`. -/
theorem isParetoOptimal_creRegion_implies_p1 {NID NEH M : ℕ} (NS : ℕ)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ) (sigmaSSq sigmaIDSq P : ℝ)
    {pt : ℝ × ℝ × ℝ}
    (hpareto : IsParetoOptimal (creRegion NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P) pt) :
    ∃ S_opt ∈ p1Feasible NS H_EH theta alpha L sigmaSSq P pt.2.2 pt.1,
      IsMaxOn (achievableRate H_ID sigmaIDSq)
        (p1Feasible NS H_EH theta alpha L sigmaSSq P pt.2.2 pt.1) S_opt ∧
      pt.2.1 = achievableRate H_ID sigmaIDSq S_opt ∧
      pt.2.1 = p1OptVal NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P pt.2.2 pt.1 := by
  rcases pt with ⟨GammaS, r, GammaEH⟩
  obtain ⟨hmem, hno_dom⟩ := hpareto
  obtain ⟨S_opt, hfeas, hr_le⟩ :=
    (mem_creRegion_iff_exists_p1Feasible NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P
      GammaEH GammaS r).mp hmem
  have hr_eq : r = achievableRate H_ID sigmaIDSq S_opt := by
    have hmem_opt : (GammaS, achievableRate H_ID sigmaIDSq S_opt, GammaEH) ∈
        creRegion NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P :=
      (mem_creRegion_iff_exists_p1Feasible NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P
        GammaEH GammaS _).mpr ⟨S_opt, hfeas, le_rfl⟩
    have heq := hno_dom (GammaS, achievableRate H_ID sigmaIDSq S_opt, GammaEH)
      hmem_opt le_rfl hr_le le_rfl
    exact (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
  have hmax : IsMaxOn (achievableRate H_ID sigmaIDSq)
      (p1Feasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS) S_opt := by
    intro S' hS'
    change achievableRate H_ID sigmaIDSq S' ≤ achievableRate H_ID sigmaIDSq S_opt
    by_contra! hlt
    have hmem' : (GammaS, achievableRate H_ID sigmaIDSq S', GammaEH) ∈
        creRegion NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P :=
      (mem_creRegion_iff_exists_p1Feasible NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P
        GammaEH GammaS _).mpr ⟨S', hS', le_rfl⟩
    have heq := hno_dom (GammaS, achievableRate H_ID sigmaIDSq S', GammaEH)
      hmem' le_rfl (hr_eq ▸ hlt.le) le_rfl
    have hr_eq' : achievableRate H_ID sigmaIDSq S' = r :=
      (Prod.mk.inj (Prod.mk.inj heq).2).1
    linarith
  have hopt_val := (p1_optimal_achieves_boundary NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P
    GammaEH GammaS hfeas hmax).1
  exact ⟨S_opt, hfeas, hmax, hr_eq, hr_eq.trans hopt_val.symm⟩

end ProblemP1

end Papers.arxiv_2210_16716
