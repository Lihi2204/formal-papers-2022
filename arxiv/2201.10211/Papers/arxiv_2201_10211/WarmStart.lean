module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spyridon Pougkakiotis and Jacek Gondzio,
   "A semismooth Newton-proximal method of multipliers for $\ell_1$-regularized convex quadratic
   programming", arXiv:2201.10211v1 (later arXiv revision with Dionysios S. Kalogerias titled
   "An active-set method for sparse approximations. Part I: Separable $\ell_1$ terms"),
   https://arxiv.org/abs/2201.10211. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10211.ProblemDuality
public import Papers.arxiv_2201_10211.SaddlePreconditioner

import PaperLib.Optimization.VariationalAnalysis.ProximalRescaling

/-!
# Proximal ADMM Warm-Starting, Symmetric Quasi-Definite Subproblem System, and KKT Recovery

This module formalizes under standard Lean axioms the proximal alternating direction method of
multipliers (`pADMM`) warm-starting scheme, its $3 \times 3$ symmetric quasi-definite linear
subproblem reformulation, the multiplier recovery map into the primal-dual proximal method of
multipliers, and the relative residual termination criteria `(A.3)` from Spyridon Pougkakiotis and
Jacek Gondzio, *A semismooth Newton-proximal method of multipliers for $\ell_1$-regularized convex
quadratic programming* (`arXiv:2201.10211v1`).

## Main declarations

- **ADMM split reformulation `(P')` & primal equivalence**: `padmmSplitObj`, `padmmSplitObj_def`,
  `padmmSplitObj_self`, `padmmSplitObj_eq_top_of_ne`,
  `iInf_padmmSplitObj_eq_iInf_primalObjective`, `padmmSplitObj_isMinOn_iff`.
- **Augmented Lagrangian & closed-form $w$-step**: `padmmAugLagrangian`, `padmmAugLagrangian_def`,
  `padmm_proximalOp_l1Reg_eq_softThreshold`, `isMinOn_padmmAugLagrangian_w_iff`,
  `isMinOn_padmmAugLagrangian_w_iff_proximalOp`.
- **Proximal $x$-step, Algorithm `pADMM`, & $3 \times 3$ SQD linear system**:
  `padmmXSubproblemObj`, `isMinOn_padmmXSubproblemObj_iff`, `padmmXSubproblemObj_lt_of_ne`,
  `IsPADMMStep`, `IsPADMMTrajectory`, `padmm_offDiagProxMatrix_add_eq`, `padmmSystemMatrix`,
  `padmmPackVec`, `padmmSystemRHS`, `isSymm_padmmSystemMatrix`, `isUnit_padmmSystemMatrix`,
  `padmm_step_iff_linear_system`, `padmm_existsUnique_step`.
- **Warm-start recovery & Appendix A.3 termination `(A.3)`**: `padmmWarmStartZ`,
  `padmmWarmStartTriple`, `padmmTerminationCriterion`,
  `eq_boxProj_softThreshold_iff_mem_sum_subdiff`,
  `padmmWarmStartZ_mem_subdifferential_charIndicator`,
  `padmmTerminationCriterion_zero_iff_warmStart_mem_zeroSet`,
  `padmmTerminationCriterion_zero_imp_warmStart_mem_zeroSet`,
  `padmmTerminationCriterion_zero_of_mem_zeroSet`,
  `padmm_optimality_of_terminationCriterion_zero`, `exists_padmm_nonvacuity_witness`.

## Source correspondence

Anchored to `SSN_PMM_report.tex` (`arXiv:2201.10211v1`):
- Section 4 (`(P')`, augmented Lagrangian, Algorithm `pADMM` $w$-step, $x$-subproblem, $R_x$
  diagonalization, $3 \times 3$ SQD linear system, and warm-start KKT recovery, lines 564–615):
  `padmmSplitObj`, `iInf_padmmSplitObj_eq_iInf_primalObjective`, `padmmSplitObj_isMinOn_iff`,
  `padmmAugLagrangian`, `isMinOn_padmmAugLagrangian_w_iff`,
  `isMinOn_padmmAugLagrangian_w_iff_proximalOp`, `isMinOn_padmmXSubproblemObj_iff`,
  `IsPADMMStep`, `IsPADMMTrajectory`, `padmm_offDiagProxMatrix_add_eq`,
  `padmm_step_iff_linear_system`, `padmm_existsUnique_step`,
  `padmmWarmStartZ_mem_subdifferential_charIndicator`.
- Appendix A.3 (`(A.3)`, lines 793–796): `padmmTerminationCriterion`,
  `eq_boxProj_softThreshold_iff_mem_sum_subdiff`,
  `padmmTerminationCriterion_zero_iff_warmStart_mem_zeroSet`,
  `padmmTerminationCriterion_zero_imp_warmStart_mem_zeroSet`,
  `padmm_optimality_of_terminationCriterion_zero`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Matrix Set
open scoped BigOperators InnerProductSpace NNReal Topology

namespace Papers.arxiv_2201_10211

/-! ### 1. ADMM Split Reformulation `(P')` and Equivalence with `(P)` -/

section SplitReformulation

variable {n m : ℕ}

/-- Extended-real objective of the ADMM variable-splitting reformulation `(P')` introducing the
auxiliary variable $w \in \mathbb{R}^n$ with $A x = b$ and $w - x = 0$:
$$c^\top x + \tfrac{1}{2} x^\top Q x + \|D w\|_1 + \delta_{\mathcal{K}}(w)
  + \delta_{\{0\}}(b - A x) + \delta_{\{0\}}(w - x).$$ -/
noncomputable def padmmSplitObj (c : EuclideanSpace ℝ (Fin n)) (Q D : Matrix (Fin n) (Fin n) ℝ)
    (l u : Fin n → EReal) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x w : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((quadSmoothObj c Q x + l1Reg D w : ℝ) : EReal) +
    VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u) w +
    VariationalAnalysis.charIndicator {0} (b - A.toEuclideanLin x) +
    VariationalAnalysis.charIndicator {0} (w - x)

theorem padmmSplitObj_def (c : EuclideanSpace ℝ (Fin n)) (Q D : Matrix (Fin n) (Fin n) ℝ)
    (l u : Fin n → EReal) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x w : EuclideanSpace ℝ (Fin n)) :
    padmmSplitObj c Q D l u A b x w =
      ((quadSmoothObj c Q x + l1Reg D w : ℝ) : EReal) +
        VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u) w +
        VariationalAnalysis.charIndicator {0} (b - A.toEuclideanLin x) +
        VariationalAnalysis.charIndicator {0} (w - x) := rfl

/-- Along the diagonal `w = x`, `padmmSplitObj` coincides with `primalObjective`. -/
@[simp, grind =] theorem padmmSplitObj_self (c : EuclideanSpace ℝ (Fin n))
    (Q D : Matrix (Fin n) (Fin n) ℝ) (l u : Fin n → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    padmmSplitObj c Q D l u A b x x = primalObjective c Q D l u A b x := by
  rw [padmmSplitObj_def, primalObjective_def, sub_self,
    VariationalAnalysis.charIndicator_of_mem (Set.mem_singleton 0), add_zero]

/-- Off the diagonal `w ≠ x`, `padmmSplitObj` takes the value `⊤`. -/
theorem padmmSplitObj_eq_top_of_ne (c : EuclideanSpace ℝ (Fin n))
    (Q D : Matrix (Fin n) (Fin n) ℝ) (l u : Fin n → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {x w : EuclideanSpace ℝ (Fin n)} (hwx : w ≠ x) :
    padmmSplitObj c Q D l u A b x w = ⊤ := by
  have hnotMem : w - x ∉ ({0} : Set (EuclideanSpace ℝ (Fin n))) := fun h0 ↦
    hwx (sub_eq_zero.mp (Set.mem_singleton_iff.mp h0))
  have hbot₁ : ((quadSmoothObj c Q x + l1Reg D w : ℝ) : EReal) +
      VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u) w ≠ ⊥ :=
    EReal.add_ne_bot_iff.mpr
      ⟨EReal.coe_ne_bot _, VariationalAnalysis.charIndicator_ne_bot _ _⟩
  have hbot₂ : ((quadSmoothObj c Q x + l1Reg D w : ℝ) : EReal) +
      VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u) w +
      VariationalAnalysis.charIndicator {0} (b - A.toEuclideanLin x) ≠ ⊥ :=
    EReal.add_ne_bot_iff.mpr ⟨hbot₁, VariationalAnalysis.charIndicator_ne_bot _ _⟩
  rw [padmmSplitObj_def, VariationalAnalysis.charIndicator_of_notMem hnotMem,
    EReal.add_top_of_ne_bot hbot₂]

/-- Global optimal value equivalence between `(P')` and `(P)`:
$\inf_{x, w} \Phi_{\mathrm{split}}(x, w) = \inf_x \varphi(x)$. -/
theorem iInf_padmmSplitObj_eq_iInf_primalObjective (c : EuclideanSpace ℝ (Fin n))
    (Q D : Matrix (Fin n) (Fin n) ℝ) (l u : Fin n → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    (⨅ x, ⨅ w, padmmSplitObj c Q D l u A b x w) = ⨅ x, primalObjective c Q D l u A b x := by
  refine iInf_congr fun x ↦ le_antisymm ?_ (le_iInf fun w ↦ ?_)
  · exact (iInf_le _ x).trans_eq (padmmSplitObj_self c Q D l u A b x)
  · by_cases hwx : w = x
    · subst hwx; exact (padmmSplitObj_self c Q D l u A b w).ge
    · rw [padmmSplitObj_eq_top_of_ne c Q D l u A b hwx]; exact le_top

/-- Global minimizer equivalence between `(P')` and `(P)` under primal feasibility: `(xStar, wStar)`
minimizes `padmmSplitObj` if and only if `wStar = xStar` and `xStar` minimizes `primalObjective`. -/
theorem padmmSplitObj_isMinOn_iff (c : EuclideanSpace ℝ (Fin n))
    (Q D : Matrix (Fin n) (Fin n) ℝ) {l u : Fin n → EReal} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hFeas : IsPrimalFeasible l u A b)
    (xStar wStar : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        padmmSplitObj c Q D l u A b p.1 p.2) Set.univ (xStar, wStar) ↔
      wStar = xStar ∧ IsMinOn (primalObjective c Q D l u A b) Set.univ xStar := by
  rw [isMinOn_univ_iff, isMinOn_univ_iff]
  constructor
  · intro hmin
    have hwx : wStar = xStar := by
      by_contra hne
      obtain ⟨x₀, hx₀⟩ :=
        (isPrimalFeasible_iff_exists_primalObjective_lt_top c Q D l u A b).mp hFeas
      have hle := hmin (x₀, x₀)
      rw [padmmSplitObj_eq_top_of_ne c Q D l u A b hne,
        padmmSplitObj_self c Q D l u A b x₀] at hle
      exact lt_irrefl ⊤ (lt_of_le_of_lt hle hx₀)
    refine ⟨hwx, fun x ↦ ?_⟩
    have hle := hmin (x, x)
    rwa [hwx, padmmSplitObj_self, padmmSplitObj_self] at hle
  · rintro ⟨rfl, hmin⟩ ⟨x, w⟩
    rw [padmmSplitObj_self]
    by_cases hwx : w = x
    · subst hwx; rw [padmmSplitObj_self]; exact hmin w
    · rw [padmmSplitObj_eq_top_of_ne c Q D l u A b hwx]; exact le_top

end SplitReformulation

/-! ### 2. Augmented Lagrangian $\widehat{\mathcal{L}}_\sigma$ and Closed-Form $w$-Subproblem -/

section AugmentedLagrangianAndWStep

variable {n m : ℕ}

/-- Augmented Lagrangian $\widehat{\mathcal{L}}_\sigma(x, w, y_1, y_2)$ associated with `(P')` for
penalty parameter $\sigma$. -/
noncomputable def padmmAugLagrangian (c : EuclideanSpace ℝ (Fin n))
    (Q D : Matrix (Fin n) (Fin n) ℝ) (l u : Fin n → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) (x w : EuclideanSpace ℝ (Fin n))
    (y₁ : EuclideanSpace ℝ (Fin m)) (y₂ : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((quadSmoothObj c Q x + l1Reg D w - ⟪y₁, A.toEuclideanLin x - b⟫_ℝ - ⟪y₂, w - x⟫_ℝ +
      (σ / 2) * ‖A.toEuclideanLin x - b‖ ^ 2 + (σ / 2) * ‖w - x‖ ^ 2 : ℝ) : EReal) +
    VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u) w

theorem padmmAugLagrangian_def (c : EuclideanSpace ℝ (Fin n)) (Q D : Matrix (Fin n) (Fin n) ℝ)
    (l u : Fin n → EReal) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    (x w : EuclideanSpace ℝ (Fin n)) (y₁ : EuclideanSpace ℝ (Fin m))
    (y₂ : EuclideanSpace ℝ (Fin n)) :
    padmmAugLagrangian c Q D l u A b σ x w y₁ y₂ =
      ((quadSmoothObj c Q x + l1Reg D w - ⟪y₁, A.toEuclideanLin x - b⟫_ℝ - ⟪y₂, w - x⟫_ℝ +
          (σ / 2) * ‖A.toEuclideanLin x - b‖ ^ 2 + (σ / 2) * ‖w - x‖ ^ 2 : ℝ) : EReal) +
        VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u) w := rfl

private noncomputable def padmmScalarProxObj (τ v t : ℝ) : ℝ := τ * |t| + (1 / 2 : ℝ) * (t - v) ^ 2

private lemma padmmScalarProxObj_softThreshold_quad_lower {τ : ℝ} (hτ : 0 ≤ τ) (v t : ℝ) :
    let s := max (|v| - τ) 0 * Real.sign v
    padmmScalarProxObj τ v s + (1 / 2 : ℝ) * (t - s) ^ 2 ≤ padmmScalarProxObj τ v t := by
  intro s
  dsimp only [padmmScalarProxObj]
  rcases le_or_gt (|v|) τ with hle | hgt
  · have hs : s = 0 := by dsimp [s]; rw [max_eq_right (sub_nonpos.mpr hle), zero_mul]
    rw [hs, abs_zero, mul_zero, zero_add, sub_zero, zero_sub, neg_sq]
    have hvt : v * t ≤ |v| * |t| := by rw [← abs_mul]; exact le_abs_self (v * t)
    have hvt' : |v| * |t| ≤ τ * |t| := mul_le_mul_of_nonneg_right hle (abs_nonneg t)
    nlinarith
  · have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hgt; linarith
    rcases lt_or_gt_of_ne hv_ne with hneg | hpos
    · have hs : s = v + τ := by
        dsimp [s]
        rw [max_eq_left (sub_nonneg.mpr hgt.le), Real.sign_of_neg hneg, abs_of_neg hneg]; ring
      have hs_neg : v + τ < 0 := by rw [abs_of_neg hneg] at hgt; linarith
      rw [hs, abs_of_neg hs_neg]
      have htabs : -t ≤ |t| := neg_le_abs t
      nlinarith
    · have hs : s = v - τ := by
        dsimp [s]
        rw [max_eq_left (sub_nonneg.mpr hgt.le), Real.sign_of_pos hpos, abs_of_pos hpos]; ring
      have hs_pos : 0 < v - τ := by rw [abs_of_pos hpos] at hgt; linarith
      rw [hs, abs_of_pos hs_pos]
      have htabs : t ≤ |t| := le_abs_self t
      nlinarith

private lemma padmmScalarProxObj_strongly_convex {τ : ℝ} (hτ : 0 ≤ τ) (v a b : ℝ) {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    padmmScalarProxObj τ v ((1 - θ) * a + θ * b) ≤
      (1 - θ) * padmmScalarProxObj τ v a + θ * padmmScalarProxObj τ v b -
        (1 / 2 : ℝ) * θ * (1 - θ) * (b - a) ^ 2 := by
  dsimp only [padmmScalarProxObj]
  have h1mθ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ₁
  have habs : |(1 - θ) * a + θ * b| ≤ (1 - θ) * |a| + θ * |b| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg h1mθ, abs_of_nonneg hθ₀])
  have hmul := mul_le_mul_of_nonneg_left habs hτ
  have hquad : (1 / 2 : ℝ) * ((1 - θ) * a + θ * b - v) ^ 2 =
      (1 - θ) * ((1 / 2 : ℝ) * (a - v) ^ 2) + θ * ((1 / 2 : ℝ) * (b - v) ^ 2) -
        (1 / 2 : ℝ) * θ * (1 - θ) * (b - a) ^ 2 := by ring
  linarith

private lemma scalar_boxProj_vi {a b : EReal} (hab : a ≤ b) (ha : a ≠ ⊤) (hb : b ≠ ⊥)
    (s : ℝ) {t : ℝ} (ht : t ∈ BoxProjection.extendedScalarInterval a b) :
    (s - BoxProjection.extendedScalarBoxProj a b s) *
      (t - BoxProjection.extendedScalarBoxProj a b s) ≤ 0 := by
  let l₁ : Fin 1 → EReal := fun _ ↦ a
  let u₁ : Fin 1 → EReal := fun _ ↦ b
  have hBox : BoxProjection.IsExtendedBox l₁ u₁ := fun _ ↦ ⟨hab, ha, hb⟩
  let sVec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ s
  let tVec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ t
  have htVec : tVec ∈ BoxProjection.extendedBox l₁ u₁ := fun _ ↦ ht
  have hvi := (BoxProjection.isVariationalInequalitySol_extendedEuclideanBoxProj hBox sVec).2
    tVec htVec
  simp only [PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    PiLp.sub_apply, BoxProjection.extendedEuclideanBoxProj_apply, RCLike.inner_apply,
    conj_trivial, l₁, u₁, sVec, tVec] at hvi
  nlinarith

private lemma padmmScalarProxObj_boxProj_lt_of_ne {a b : EReal} (hab : a ≤ b) (ha : a ≠ ⊤)
    (hb : b ≠ ⊥) {τ : ℝ} (hτ : 0 ≤ τ) (v : ℝ) {t : ℝ}
    (ht : t ∈ BoxProjection.extendedScalarInterval a b)
    (hne : t ≠ BoxProjection.extendedScalarBoxProj a b (max (|v| - τ) 0 * Real.sign v)) :
    let s := max (|v| - τ) 0 * Real.sign v
    let p := BoxProjection.extendedScalarBoxProj a b s
    padmmScalarProxObj τ v p < padmmScalarProxObj τ v t := by
  intro s p
  have hlow := padmmScalarProxObj_softThreshold_quad_lower hτ v t
  have hvi : (s - p) * (t - p) ≤ 0 := scalar_boxProj_vi hab ha hb s ht
  have htp_ne : t - p ≠ 0 := sub_ne_zero.mpr hne
  rcases eq_or_ne p s with hps | hps
  · rw [hps]
    have hts_pos : 0 < (t - s) ^ 2 := sq_pos_of_ne_zero (hps ▸ htp_ne)
    linarith
  · have hu_ne : p - s ≠ 0 := sub_ne_zero.mpr hps
    have huw_nonneg : 0 ≤ (p - s) * (t - p) := by linarith
    have huw_ne : (p - s) * (t - p) ≠ 0 := mul_ne_zero hu_ne htp_ne
    have huw_pos : 0 < (p - s) * (t - p) := lt_of_le_of_ne huw_nonneg huw_ne.symm
    have hts_prod : 0 < (t - s) * (t - p) := by
      have hid : (t - s) * (t - p) = (p - s) * (t - p) + (t - p) ^ 2 := by ring
      rw [hid]
      linarith [sq_pos_of_ne_zero htp_ne]
    have hts_ne : t - s ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hts_prod; exact lt_irrefl 0 hts_prod
    let θ : ℝ := (p - s) / (t - s)
    have hθ₀ : 0 < θ := by
      have hid : θ = ((p - s) * (t - p)) / ((t - s) * (t - p)) := by
        dsimp [θ]; exact (mul_div_mul_right (p - s) (t - s) htp_ne).symm
      rw [hid]; exact div_pos huw_pos hts_prod
    have h1mθ : 0 < 1 - θ := by
      have hid : 1 - θ = (t - p) ^ 2 / ((t - s) * (t - p)) := by
        dsimp [θ]; field_simp [hts_ne]; ring
      rw [hid]; exact div_pos (sq_pos_of_ne_zero htp_ne) hts_prod
    have hp_comb : (1 - θ) * s + θ * t = p := by
      dsimp [θ]; field_simp [hts_ne]; ring
    have hsc := padmmScalarProxObj_strongly_convex hτ v s t hθ₀.le (by linarith)
    rw [hp_comb] at hsc
    have hhs_le : padmmScalarProxObj τ v s ≤ padmmScalarProxObj τ v t := by
      linarith [sq_nonneg (t - s)]
    have hconv_le : (1 - θ) * padmmScalarProxObj τ v s + θ * padmmScalarProxObj τ v t ≤
        padmmScalarProxObj τ v t := by
      have hmul := mul_le_mul_of_nonneg_left hhs_le h1mθ.le
      linarith
    have hstrict : 0 < (1 / 2 : ℝ) * θ * (1 - θ) * (t - s) ^ 2 := by
      have := sq_pos_of_ne_zero hts_ne; positivity
    linarith

private lemma padmmAugLagrangian_w_decomp (c : EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag) {l u : Fin n → EReal}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {σ : ℝ} (hσ : 0 < σ)
    (xk : EuclideanSpace ℝ (Fin n)) {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ BoxProjection.extendedBox l u)
    (y₁k : EuclideanSpace ℝ (Fin m)) (y₂k : EuclideanSpace ℝ (Fin n)) :
    padmmAugLagrangian c Q D l u A b σ xk w y₁k y₂k =
      (((quadSmoothObj c Q xk - ⟪y₁k, A.toEuclideanLin xk - b⟫_ℝ +
          (σ / 2) * ‖A.toEuclideanLin xk - b‖ ^ 2 - (1 / (2 * σ)) * ‖y₂k‖ ^ 2) +
        σ * ∑ i : Fin n, padmmScalarProxObj (σ⁻¹ * D i i) ((xk + σ⁻¹ • y₂k) i) (w i) : ℝ) :
        EReal) := by
  rw [padmmAugLagrangian_def, VariationalAnalysis.charIndicator_of_mem hw, add_zero]
  congr 1
  set v : EuclideanSpace ℝ (Fin n) := xk + σ⁻¹ • y₂k
  have hdiff : w - v = (w - xk) - σ⁻¹ • y₂k := by dsimp [v]; abel
  have hnorm_v : (σ / 2) * ‖w - v‖ ^ 2 =
      (σ / 2) * ‖w - xk‖ ^ 2 - ⟪y₂k, w - xk⟫_ℝ + (1 / (2 * σ)) * ‖y₂k‖ ^ 2 := by
    rw [hdiff, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le), mul_pow,
      real_inner_smul_right, real_inner_comm (w - xk) y₂k]
    field_simp [hσ.ne']
  have hsum : σ * ∑ i : Fin n, padmmScalarProxObj (σ⁻¹ * D i i) (v i) (w i) =
      l1Reg D w + (σ / 2) * ‖w - v‖ ^ 2 := by
    rw [l1Reg_eq_sum_diag hD_psd hD_diag, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [padmmScalarProxObj, PiLp.sub_apply]
    field_simp [hσ.ne']
  rw [hsum, hnorm_v]
  ring

/-- Identification of the `VariationalAnalysis.proximalOp` forms
$\mathbf{prox}_{1 \cdot (\sigma^{-1} g)}$ and $\mathbf{prox}_{\sigma^{-1} g}$ with
`softThreshold D σ⁻¹` for positive semidefinite diagonal `D` and `0 < σ`. -/
theorem padmm_proximalOp_l1Reg_eq_softThreshold {D : Matrix (Fin n) (Fin n) ℝ}
    (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag) {σ : ℝ} (hσ : 0 < σ)
    (v : EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.proximalOp (fun w ↦ ((σ⁻¹ : ℝ) : EReal) * l1RegEReal D w) 1 v =
        VariationalAnalysis.proximalOp (l1RegEReal D) (Real.toNNReal σ⁻¹) v ∧
      VariationalAnalysis.proximalOp (l1RegEReal D) (Real.toNNReal σ⁻¹) v =
        softThreshold D σ⁻¹ v := by
  have hσ_inv : 0 < σ⁻¹ := inv_pos.mpr hσ
  refine ⟨?_, proximalOp_l1RegEReal_eq_softThreshold hD_psd hD_diag hσ_inv v⟩
  rw [VariationalAnalysis.proximalOp_coe_mul (l1RegEReal D) hσ_inv zero_lt_one v, one_mul]

/-- **Closed-form solution of the `pADMM` $w$-subproblem** (`softThreshold` form): for positive
semidefinite diagonal `D`, nonempty box `IsExtendedBox l u`, and `0 < σ`, `wNext` globally
minimizes `w ↦ padmmAugLagrangian c Q D l u A b σ xk w y₁k y₂k` if and only if
`wNext = extendedEuclideanBoxProj l u (softThreshold D σ⁻¹ (xk + σ⁻¹ • y₂k))`. -/
theorem isMinOn_padmmAugLagrangian_w_iff (c : EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag)
    {l u : Fin n → EReal} (hBox : BoxProjection.IsExtendedBox l u)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {σ : ℝ} (hσ : 0 < σ)
    (xk : EuclideanSpace ℝ (Fin n)) (y₁k : EuclideanSpace ℝ (Fin m))
    (y₂k wNext : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun w ↦ padmmAugLagrangian c Q D l u A b σ xk w y₁k y₂k) Set.univ wNext ↔
      wNext = BoxProjection.extendedEuclideanBoxProj l u
        (softThreshold D σ⁻¹ (xk + σ⁻¹ • y₂k)) := by
  set v := xk + σ⁻¹ • y₂k
  set p := BoxProjection.extendedEuclideanBoxProj l u (softThreshold D σ⁻¹ v)
  have hp_box : p ∈ BoxProjection.extendedBox l u :=
    BoxProjection.extendedEuclideanBoxProj_mem hBox _
  have hstrict : ∀ w ∈ BoxProjection.extendedBox l u,
      padmmAugLagrangian c Q D l u A b σ xk p y₁k y₂k ≤
        padmmAugLagrangian c Q D l u A b σ xk w y₁k y₂k ∧
      (w ≠ p → padmmAugLagrangian c Q D l u A b σ xk p y₁k y₂k <
        padmmAugLagrangian c Q D l u A b σ xk w y₁k y₂k) := by
    intro w hw
    rw [padmmAugLagrangian_w_decomp c Q hD_psd hD_diag A b hσ xk hp_box y₁k y₂k,
      padmmAugLagrangian_w_decomp c Q hD_psd hD_diag A b hσ xk hw y₁k y₂k,
      EReal.coe_le_coe_iff, EReal.coe_lt_coe_iff]
    have hcoord_le (i : Fin n) :
        padmmScalarProxObj (σ⁻¹ * D i i) (v i) (p i) ≤
          padmmScalarProxObj (σ⁻¹ * D i i) (v i) (w i) := by
      by_cases hwi : w i = p i
      · rw [hwi]
      · have hτ_nn : 0 ≤ σ⁻¹ * D i i := mul_nonneg (inv_nonneg.mpr hσ.le) hD_psd.diag_nonneg
        exact (padmmScalarProxObj_boxProj_lt_of_ne (hBox i).1 (hBox i).2.1 (hBox i).2.2
          hτ_nn (v i) (hw i) hwi).le
    have hsum_le : ∑ i : Fin n, padmmScalarProxObj (σ⁻¹ * D i i) (v i) (p i) ≤
        ∑ i : Fin n, padmmScalarProxObj (σ⁻¹ * D i i) (v i) (w i) :=
      Finset.sum_le_sum fun i _ ↦ hcoord_le i
    refine ⟨by nlinarith [mul_le_mul_of_nonneg_left hsum_le hσ.le], fun hw_ne ↦ ?_⟩
    have hex_i : ∃ i : Fin n, w i ≠ p i := by
      by_contra! hall; exact hw_ne (by ext i; exact hall i)
    obtain ⟨i₀, hi₀⟩ := hex_i
    have hτ_nn : 0 ≤ σ⁻¹ * D i₀ i₀ := mul_nonneg (inv_nonneg.mpr hσ.le) hD_psd.diag_nonneg
    have hi₀_lt := padmmScalarProxObj_boxProj_lt_of_ne (hBox i₀).1 (hBox i₀).2.1 (hBox i₀).2.2
      hτ_nn (v i₀) (hw i₀) hi₀
    have hsum_lt : ∑ i : Fin n, padmmScalarProxObj (σ⁻¹ * D i i) (v i) (p i) <
        ∑ i : Fin n, padmmScalarProxObj (σ⁻¹ * D i i) (v i) (w i) :=
      Finset.sum_lt_sum (fun i _ ↦ hcoord_le i) ⟨i₀, Finset.mem_univ i₀, hi₀_lt⟩
    nlinarith [mul_lt_mul_of_pos_left hsum_lt hσ]
  rw [isMinOn_univ_iff]
  constructor
  · intro hmin
    have hle_p := hmin p
    have hw_box : wNext ∈ BoxProjection.extendedBox l u := by
      by_contra hnot
      rw [padmmAugLagrangian_def, VariationalAnalysis.charIndicator_of_notMem hnot,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        padmmAugLagrangian_w_decomp c Q hD_psd hD_diag A b hσ xk hp_box y₁k y₂k] at hle_p
      exact lt_irrefl ⊤ (lt_of_le_of_lt hle_p (EReal.coe_lt_top _))
    by_contra hne
    exact lt_irrefl _ ((hstrict wNext hw_box).2 hne |>.trans_le hle_p)
  · rintro rfl w
    by_cases hw : w ∈ BoxProjection.extendedBox l u
    · exact (hstrict w hw).1
    · rw [padmmAugLagrangian_def (w := w), VariationalAnalysis.charIndicator_of_notMem hw,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top

/-- Companion `VariationalAnalysis.proximalOp` form of the closed-form `pADMM` $w$-subproblem
characterization: `wNext` minimizes `padmmAugLagrangian` in `w` if and only if
$w_{k+1} = \Pi_{\mathcal{K}}(\mathbf{prox}_{\sigma^{-1} g}(x_k + \sigma^{-1} y_{2,k}))$. -/
theorem isMinOn_padmmAugLagrangian_w_iff_proximalOp (c : EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag)
    {l u : Fin n → EReal} (hBox : BoxProjection.IsExtendedBox l u)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {σ : ℝ} (hσ : 0 < σ)
    (xk : EuclideanSpace ℝ (Fin n)) (y₁k : EuclideanSpace ℝ (Fin m))
    (y₂k wNext : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun w ↦ padmmAugLagrangian c Q D l u A b σ xk w y₁k y₂k) Set.univ wNext ↔
      wNext = BoxProjection.extendedEuclideanBoxProj l u
        (VariationalAnalysis.proximalOp (l1RegEReal D) (Real.toNNReal σ⁻¹) (xk + σ⁻¹ • y₂k)) := by
  rw [isMinOn_padmmAugLagrangian_w_iff c Q hD_psd hD_diag hBox A b hσ xk y₁k y₂k wNext,
    (padmm_proximalOp_l1Reg_eq_softThreshold hD_psd hD_diag hσ (xk + σ⁻¹ • y₂k)).2]
end AugmentedLagrangianAndWStep
/-! ### 3. Proximal $x$-Step, Algorithm `pADMM`, $R_x$, and $3 \times 3$ SQD Linear System -/
section ProximalXStepAndSQDSystem
variable {n m : ℕ}
/-- Extended-real objective of the proximal `pADMM` $x$-subproblem. -/
noncomputable def padmmXSubproblemObj (c : EuclideanSpace ℝ (Fin n))
    (Q D : Matrix (Fin n) (Fin n) ℝ) (l u : Fin n → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) (R_x : Matrix (Fin n) (Fin n) ℝ)
    (xk wNext : EuclideanSpace ℝ (Fin n)) (y₁k : EuclideanSpace ℝ (Fin m))
    (y₂k x : EuclideanSpace ℝ (Fin n)) : EReal :=
  padmmAugLagrangian c Q D l u A b σ x wNext y₁k y₂k +
    (((1 / 2 : ℝ) * ⟪x - xk, R_x.toEuclideanLin (x - xk)⟫_ℝ : ℝ) : EReal)
theorem padmmXSubproblemObj_def (c : EuclideanSpace ℝ (Fin n)) (Q D : Matrix (Fin n) (Fin n) ℝ)
    (l u : Fin n → EReal) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    (R_x : Matrix (Fin n) (Fin n) ℝ) (xk wNext : EuclideanSpace ℝ (Fin n))
    (y₁k : EuclideanSpace ℝ (Fin m)) (y₂k x : EuclideanSpace ℝ (Fin n)) :
    padmmXSubproblemObj c Q D l u A b σ R_x xk wNext y₁k y₂k x =
      padmmAugLagrangian c Q D l u A b σ x wNext y₁k y₂k +
        (((1 / 2 : ℝ) * ⟪x - xk, R_x.toEuclideanLin (x - xk)⟫_ℝ : ℝ) : EReal) := rfl

/-- Real-valued formula for `padmmXSubproblemObj` whenever `wNext ∈ extendedBox l u`. -/
theorem padmmXSubproblemObj_of_mem (c : EuclideanSpace ℝ (Fin n)) (Q D : Matrix (Fin n) (Fin n) ℝ)
    {l u : Fin n → EReal} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    (R_x : Matrix (Fin n) (Fin n) ℝ) (xk : EuclideanSpace ℝ (Fin n))
    {wNext : EuclideanSpace ℝ (Fin n)} (hw : wNext ∈ BoxProjection.extendedBox l u)
    (y₁k : EuclideanSpace ℝ (Fin m)) (y₂k x : EuclideanSpace ℝ (Fin n)) :
    padmmXSubproblemObj c Q D l u A b σ R_x xk wNext y₁k y₂k x =
      ((quadSmoothObj c Q x + l1Reg D wNext - ⟪y₁k, A.toEuclideanLin x - b⟫_ℝ -
          ⟪y₂k, wNext - x⟫_ℝ + (σ / 2) * ‖A.toEuclideanLin x - b‖ ^ 2 +
          (σ / 2) * ‖wNext - x‖ ^ 2 +
          (1 / 2 : ℝ) * ⟪x - xk, R_x.toEuclideanLin (x - xk)⟫_ℝ : ℝ) : EReal) := by
  rw [padmmXSubproblemObj_def, padmmAugLagrangian_def, VariationalAnalysis.charIndicator_of_mem hw,
    add_zero, ← EReal.coe_add]

private lemma padmmXSubproblemObj_taylor (c : EuclideanSpace ℝ (Fin n))
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) (D : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (σ : ℝ) {R_x : Matrix (Fin n) (Fin n) ℝ} (hRx : R_x.PosDef)
    (xk wNext : EuclideanSpace ℝ (Fin n)) (y₁k : EuclideanSpace ℝ (Fin m))
    (y₂k xNext x : EuclideanSpace ℝ (Fin n)) :
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
      quadSmoothObj c Q z + l1Reg D wNext - ⟪y₁k, A.toEuclideanLin z - b⟫_ℝ -
        ⟪y₂k, wNext - z⟫_ℝ + (σ / 2) * ‖A.toEuclideanLin z - b‖ ^ 2 +
        (σ / 2) * ‖wNext - z‖ ^ 2 + (1 / 2 : ℝ) * ⟪z - xk, R_x.toEuclideanLin (z - xk)⟫_ℝ
    let grad : EuclideanSpace ℝ (Fin n) :=
      ((Q + R_x).toEuclideanLin xNext + σ • Aᵀ.toEuclideanLin (A.toEuclideanLin xNext - b) +
        σ • (xNext - wNext)) - (-c + R_x.toEuclideanLin xk + Aᵀ.toEuclideanLin y₁k - y₂k)
    let d := x - xNext
    φ x - φ xNext = ⟪grad, d⟫_ℝ +
      ((1 / 2 : ℝ) * ⟪d, Q.toEuclideanLin d⟫_ℝ + (1 / 2 : ℝ) * ⟪d, R_x.toEuclideanLin d⟫_ℝ +
        (σ / 2) * ‖A.toEuclideanLin d‖ ^ 2 + (σ / 2) * ‖d‖ ^ 2) := by
  intro φ grad d
  have hq := quadSmoothObj_taylor hQ c xNext x
  have hy₁ : ⟪y₁k, A.toEuclideanLin x - b⟫_ℝ - ⟪y₁k, A.toEuclideanLin xNext - b⟫_ℝ =
      ⟪Aᵀ.toEuclideanLin y₁k, d⟫_ℝ := by
    have hsub : (A.toEuclideanLin x - b) - (A.toEuclideanLin xNext - b) =
        A.toEuclideanLin d := by dsimp [d]; rw [map_sub]; abel
    rw [← inner_sub_right, hsub, real_inner_comm, inner_toEuclideanLin_transpose, real_inner_comm]
  have hy₂ : ⟪y₂k, wNext - x⟫_ℝ - ⟪y₂k, wNext - xNext⟫_ℝ = -⟪y₂k, d⟫_ℝ := by
    have hsub : (wNext - x) - (wNext - xNext) = -d := by dsimp [d]; abel
    rw [← inner_sub_right, hsub, inner_neg_right]
  have hAnorm : ‖A.toEuclideanLin x - b‖ ^ 2 - ‖A.toEuclideanLin xNext - b‖ ^ 2 =
      2 * ⟪Aᵀ.toEuclideanLin (A.toEuclideanLin xNext - b), d⟫_ℝ + ‖A.toEuclideanLin d‖ ^ 2 := by
    have hsplit : A.toEuclideanLin x - b = (A.toEuclideanLin xNext - b) + A.toEuclideanLin d := by
      dsimp [d]; rw [map_sub]; abel
    have htr : ⟪A.toEuclideanLin xNext - b, A.toEuclideanLin d⟫_ℝ =
        ⟪Aᵀ.toEuclideanLin (A.toEuclideanLin xNext - b), d⟫_ℝ := by
      rw [real_inner_comm, inner_toEuclideanLin_transpose, real_inner_comm]
    rw [hsplit, norm_add_sq_real, htr]
    ring
  have hwnorm : ‖wNext - x‖ ^ 2 - ‖wNext - xNext‖ ^ 2 =
      2 * ⟪xNext - wNext, d⟫_ℝ + ‖d‖ ^ 2 := by
    have h1 : ‖wNext - x‖ = ‖(xNext - wNext) + d‖ := by
      rw [norm_sub_rev]; congr 1; dsimp [d]; abel
    have h2 : ‖wNext - xNext‖ = ‖xNext - wNext‖ := norm_sub_rev _ _
    rw [h1, h2, norm_add_sq_real]
    ring
  have hRx_term : (1 / 2 : ℝ) * ⟪x - xk, R_x.toEuclideanLin (x - xk)⟫_ℝ -
      (1 / 2 : ℝ) * ⟪xNext - xk, R_x.toEuclideanLin (xNext - xk)⟫_ℝ =
      ⟪R_x.toEuclideanLin xNext - R_x.toEuclideanLin xk, d⟫_ℝ +
        (1 / 2 : ℝ) * ⟪d, R_x.toEuclideanLin d⟫_ℝ := by
    have hsplit : x - xk = (xNext - xk) + d := by dsimp [d]; abel
    have hsym : ⟪xNext - xk, R_x.toEuclideanLin d⟫_ℝ =
        ⟪R_x.toEuclideanLin (xNext - xk), d⟫_ℝ := by
      rw [inner_posSemidef_symm hRx.posSemidef (xNext - xk) d, real_inner_comm]
    have hcomm : ⟪d, R_x.toEuclideanLin xNext - R_x.toEuclideanLin xk⟫_ℝ =
        ⟪R_x.toEuclideanLin xNext - R_x.toEuclideanLin xk, d⟫_ℝ := real_inner_comm _ _
    rw [hsplit, map_add, inner_add_left, inner_add_right, inner_add_right, hsym, map_sub, hcomm]
    ring
  have hQR_lin : (Q + R_x).toEuclideanLin xNext =
      Q.toEuclideanLin xNext + R_x.toEuclideanLin xNext := by
    ext i; simp [Matrix.toLpLin_apply]
  have hgrad_inner : ⟪grad, d⟫_ℝ =
      ⟪c + Q.toEuclideanLin xNext, d⟫_ℝ - ⟪Aᵀ.toEuclideanLin y₁k, d⟫_ℝ + ⟪y₂k, d⟫_ℝ +
        σ * ⟪Aᵀ.toEuclideanLin (A.toEuclideanLin xNext - b), d⟫_ℝ +
        σ * ⟪xNext - wNext, d⟫_ℝ +
        ⟪R_x.toEuclideanLin xNext - R_x.toEuclideanLin xk, d⟫_ℝ := by
    dsimp only [grad]
    rw [hQR_lin]
    simp only [inner_sub_left, inner_add_left, inner_neg_left, real_inner_smul_left]
    ring
  have hcomb : φ x - φ xNext = (quadSmoothObj c Q x - quadSmoothObj c Q xNext) -
      (⟪y₁k, A.toEuclideanLin x - b⟫_ℝ - ⟪y₁k, A.toEuclideanLin xNext - b⟫_ℝ) -
      (⟪y₂k, wNext - x⟫_ℝ - ⟪y₂k, wNext - xNext⟫_ℝ) +
      (σ / 2) * (‖A.toEuclideanLin x - b‖ ^ 2 - ‖A.toEuclideanLin xNext - b‖ ^ 2) +
      (σ / 2) * (‖wNext - x‖ ^ 2 - ‖wNext - xNext‖ ^ 2) +
      ((1 / 2 : ℝ) * ⟪x - xk, R_x.toEuclideanLin (x - xk)⟫_ℝ -
        (1 / 2 : ℝ) * ⟪xNext - xk, R_x.toEuclideanLin (xNext - xk)⟫_ℝ) := by
    dsimp only [φ]; ring
  have hq' : quadSmoothObj c Q x - quadSmoothObj c Q xNext =
      ⟪c + Q.toEuclideanLin xNext, d⟫_ℝ + (1 / 2 : ℝ) * ⟪d, Q.toEuclideanLin d⟫_ℝ := by
    dsimp only [d]; linarith [hq]
  rw [hcomb, hq', hy₁, hy₂, hAnorm, hwnorm, hRx_term, hgrad_inner]
  ring

private lemma inner_posDef_pos {R_x : Matrix (Fin n) (Fin n) ℝ} (hRx : R_x.PosDef)
    {d : EuclideanSpace ℝ (Fin n)} (hd : d ≠ 0) :
    0 < ⟪d, R_x.toEuclideanLin d⟫_ℝ := by
  have hd_ofLp : d.ofLp ≠ 0 := fun h0 ↦ hd (WithLp.ofLp_injective 2 h0)
  have hpos := hRx.dotProduct_mulVec_pos hd_ofLp
  rw [star_trivial, dotProduct_comm] at hpos
  rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

/-- **Unique global minimizer characterization of the `pADMM` $x$-subproblem**: for positive
semidefinite `Q`, positive definite `R_x`, `0 ≤ σ`, and `wNext ∈ extendedBox l u`, `xNext`
minimizes `padmmXSubproblemObj` if and only if it satisfies the stationary linear equation
$$(Q + R_x) x_{k+1} + \sigma A^\top (A x_{k+1} - b) + \sigma (x_{k+1} - w_{k+1})
  = -c + R_x x_k + A^\top y_{1,k} - y_{2,k}.$$ -/
theorem isMinOn_padmmXSubproblemObj_iff (c : EuclideanSpace ℝ (Fin n))
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) (D : Matrix (Fin n) (Fin n) ℝ)
    {l u : Fin n → EReal} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {σ : ℝ} (hσ : 0 ≤ σ) {R_x : Matrix (Fin n) (Fin n) ℝ} (hRx : R_x.PosDef)
    (xk : EuclideanSpace ℝ (Fin n)) {wNext : EuclideanSpace ℝ (Fin n)}
    (hw : wNext ∈ BoxProjection.extendedBox l u)
    (y₁k : EuclideanSpace ℝ (Fin m)) (y₂k xNext : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (padmmXSubproblemObj c Q D l u A b σ R_x xk wNext y₁k y₂k) Set.univ xNext ↔
      (Q + R_x).toEuclideanLin xNext + σ • Aᵀ.toEuclideanLin (A.toEuclideanLin xNext - b) +
        σ • (xNext - wNext) =
      -c + R_x.toEuclideanLin xk + Aᵀ.toEuclideanLin y₁k - y₂k := by
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    quadSmoothObj c Q x + l1Reg D wNext - ⟪y₁k, A.toEuclideanLin x - b⟫_ℝ -
      ⟪y₂k, wNext - x⟫_ℝ + (σ / 2) * ‖A.toEuclideanLin x - b‖ ^ 2 +
      (σ / 2) * ‖wNext - x‖ ^ 2 + (1 / 2 : ℝ) * ⟪x - xk, R_x.toEuclideanLin (x - xk)⟫_ℝ
  let grad : EuclideanSpace ℝ (Fin n) :=
    ((Q + R_x).toEuclideanLin xNext + σ • Aᵀ.toEuclideanLin (A.toEuclideanLin xNext - b) +
      σ • (xNext - wNext)) - (-c + R_x.toEuclideanLin xk + Aᵀ.toEuclideanLin y₁k - y₂k)
  let quadRem : EuclideanSpace ℝ (Fin n) → ℝ := fun d ↦
    (1 / 2 : ℝ) * ⟪d, Q.toEuclideanLin d⟫_ℝ + (1 / 2 : ℝ) * ⟪d, R_x.toEuclideanLin d⟫_ℝ +
      (σ / 2) * ‖A.toEuclideanLin d‖ ^ 2 + (σ / 2) * ‖d‖ ^ 2
  have htaylor (x : EuclideanSpace ℝ (Fin n)) :
      φ x - φ xNext = ⟪grad, x - xNext⟫_ℝ + quadRem (x - xNext) :=
    padmmXSubproblemObj_taylor c hQ D A b σ hRx xk wNext y₁k y₂k xNext x
  rw [isMinOn_univ_iff]
  simp_rw [padmmXSubproblemObj_of_mem c Q D A b σ R_x xk hw y₁k y₂k, EReal.coe_le_coe_iff]
  change (∀ x, φ xNext ≤ φ x) ↔ _
  rw [← sub_eq_zero]
  change (∀ x, φ xNext ≤ φ x) ↔ grad = 0
  constructor
  · intro hmin
    by_contra hgrad_ne
    have hgrad_pos : 0 < ‖grad‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgrad_ne)
    have hrem_nn : 0 ≤ quadRem grad := by
      dsimp only [quadRem]
      have h1 := inner_posSemidef_nonneg hQ grad
      have h2 := inner_posSemidef_nonneg hRx.posSemidef grad
      have h3 : 0 ≤ (σ / 2) * ‖A.toEuclideanLin grad‖ ^ 2 :=
        mul_nonneg (div_nonneg hσ zero_le_two) (sq_nonneg _)
      have h4 : 0 ≤ (σ / 2) * ‖grad‖ ^ 2 := mul_nonneg (div_nonneg hσ zero_le_two) (sq_nonneg _)
      linarith
    let t : ℝ := ‖grad‖ ^ 2 / (2 * (quadRem grad + 1))
    have hden_pos : 0 < 2 * (quadRem grad + 1) := by linarith
    have ht_pos : 0 < t := div_pos hgrad_pos hden_pos
    have hle := hmin (xNext - t • grad)
    have hd_eq : (xNext - t • grad) - xNext = (-t) • grad := by module
    have hrem_smul : quadRem ((-t) • grad) = t ^ 2 * quadRem grad := by
      dsimp only [quadRem]
      rw [map_smul, map_smul, map_smul, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul, Real.norm_eq_abs,
        abs_neg, abs_of_pos ht_pos, mul_pow, mul_pow]
      ring
    have ht_eval := htaylor (xNext - t • grad)
    rw [hd_eq, real_inner_smul_right, real_inner_self_eq_norm_sq, hrem_smul] at ht_eval
    have hneg_diff : φ (xNext - t • grad) - φ xNext < 0 := by
      rw [ht_eval]
      have hexp : (-t * ‖grad‖ ^ 2 + t ^ 2 * quadRem grad) * (2 * (quadRem grad + 1)) ^ 2 =
          -(‖grad‖ ^ 4 * (quadRem grad + 2)) := by
        dsimp only [t]; field_simp [hden_pos.ne']; ring
      have hprod_neg : (-t * ‖grad‖ ^ 2 + t ^ 2 * quadRem grad) *
          (2 * (quadRem grad + 1)) ^ 2 < 0 := by
        rw [hexp]; nlinarith [sq_pos_of_pos hgrad_pos]
      exact neg_of_mul_neg_left hprod_neg (sq_nonneg _)
    linarith
  · intro hgrad0 x
    have ht_eval := htaylor x
    rw [hgrad0, inner_zero_left, zero_add] at ht_eval
    have hrem_nn : 0 ≤ quadRem (x - xNext) := by
      dsimp only [quadRem]
      have h1 := inner_posSemidef_nonneg hQ (x - xNext)
      have h2 := inner_posSemidef_nonneg hRx.posSemidef (x - xNext)
      have h3 : 0 ≤ (σ / 2) * ‖A.toEuclideanLin (x - xNext)‖ ^ 2 :=
        mul_nonneg (div_nonneg hσ zero_le_two) (sq_nonneg _)
      have h4 : 0 ≤ (σ / 2) * ‖x - xNext‖ ^ 2 :=
        mul_nonneg (div_nonneg hσ zero_le_two) (sq_nonneg _)
      linarith
    linarith

/-- Strict uniqueness of the proximal $x$-subproblem minimizer when `R_x` is positive definite:
for every `x ≠ xNext`, `padmmXSubproblemObj` is strictly smaller at its stationary point `xNext`. -/
theorem padmmXSubproblemObj_lt_of_ne (c : EuclideanSpace ℝ (Fin n))
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) (D : Matrix (Fin n) (Fin n) ℝ)
    {l u : Fin n → EReal} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {σ : ℝ} (hσ : 0 ≤ σ) {R_x : Matrix (Fin n) (Fin n) ℝ} (hRx : R_x.PosDef)
    (xk : EuclideanSpace ℝ (Fin n)) {wNext : EuclideanSpace ℝ (Fin n)}
    (hw : wNext ∈ BoxProjection.extendedBox l u)
    (y₁k : EuclideanSpace ℝ (Fin m)) (y₂k : EuclideanSpace ℝ (Fin n))
    {xNext x : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (padmmXSubproblemObj c Q D l u A b σ R_x xk wNext y₁k y₂k) Set.univ xNext)
    (hne : x ≠ xNext) :
    padmmXSubproblemObj c Q D l u A b σ R_x xk wNext y₁k y₂k xNext <
      padmmXSubproblemObj c Q D l u A b σ R_x xk wNext y₁k y₂k x := by
  have hstat := (isMinOn_padmmXSubproblemObj_iff c hQ D A b hσ hRx xk hw y₁k y₂k xNext).mp hmin
  rw [padmmXSubproblemObj_of_mem c Q D A b σ R_x xk hw y₁k y₂k xNext,
    padmmXSubproblemObj_of_mem c Q D A b σ R_x xk hw y₁k y₂k x, EReal.coe_lt_coe_iff]
  set d := x - xNext
  have hRx_pos : 0 < ⟪d, R_x.toEuclideanLin d⟫_ℝ := inner_posDef_pos hRx (sub_ne_zero.mpr hne)
  have hQ_nn : 0 ≤ ⟪d, Q.toEuclideanLin d⟫_ℝ := inner_posSemidef_nonneg hQ d
  have hA_nn : 0 ≤ (σ / 2) * ‖A.toEuclideanLin d‖ ^ 2 :=
    mul_nonneg (div_nonneg hσ zero_le_two) (sq_nonneg _)
  have hd_nn : 0 ≤ (σ / 2) * ‖d‖ ^ 2 := mul_nonneg (div_nonneg hσ zero_le_two) (sq_nonneg _)
  have ht := padmmXSubproblemObj_taylor c hQ D A b σ hRx xk wNext y₁k y₂k xNext x
  have hgrad0 : ((Q + R_x).toEuclideanLin xNext +
      σ • Aᵀ.toEuclideanLin (A.toEuclideanLin xNext - b) + σ • (xNext - wNext)) -
      (-c + R_x.toEuclideanLin xk + Aᵀ.toEuclideanLin y₁k - y₂k) = 0 :=
    sub_eq_zero.mpr hstat
  dsimp only at ht
  rw [hgrad0, inner_zero_left, zero_add] at ht
  linarith [ht]

/-- Single iteration predicate for Algorithm `pADMM` updating `(xk, y₁k, y₂k)` to
`(xNext, wNext, y₁Next, y₂Next)`. -/
def IsPADMMStep (c : EuclideanSpace ℝ (Fin n)) (Q D : Matrix (Fin n) (Fin n) ℝ)
    (l u : Fin n → EReal) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (σ : ℝ) (R_x : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (xk : EuclideanSpace ℝ (Fin n)) (y₁k : EuclideanSpace ℝ (Fin m))
    (y₂k xNext wNext : EuclideanSpace ℝ (Fin n)) (y₁Next : EuclideanSpace ℝ (Fin m))
    (y₂Next : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsMinOn (fun w ↦ padmmAugLagrangian c Q D l u A b σ xk w y₁k y₂k) Set.univ wNext ∧
    IsMinOn (padmmXSubproblemObj c Q D l u A b σ R_x xk wNext y₁k y₂k) Set.univ xNext ∧
    y₁Next = y₁k - (γ * σ) • (A.toEuclideanLin xNext - b) ∧
    y₂Next = y₂k - (γ * σ) • (wNext - xNext)

theorem isPADMMStep_def (c : EuclideanSpace ℝ (Fin n)) (Q D : Matrix (Fin n) (Fin n) ℝ)
    (l u : Fin n → EReal) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (σ : ℝ) (R_x : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (y₁k : EuclideanSpace ℝ (Fin m)) (y₂k xNext wNext : EuclideanSpace ℝ (Fin n))
    (y₁Next : EuclideanSpace ℝ (Fin m)) (y₂Next : EuclideanSpace ℝ (Fin n)) :
    IsPADMMStep c Q D l u A b σ R_x γ xk y₁k y₂k xNext wNext y₁Next y₂Next =
      (IsMinOn (fun w ↦ padmmAugLagrangian c Q D l u A b σ xk w y₁k y₂k) Set.univ wNext ∧
        IsMinOn (padmmXSubproblemObj c Q D l u A b σ R_x xk wNext y₁k y₂k) Set.univ xNext ∧
        y₁Next = y₁k - (γ * σ) • (A.toEuclideanLin xNext - b) ∧
        y₂Next = y₂k - (γ * σ) • (wNext - xNext)) := rfl

@[simp, grind =]
theorem isPADMMStep_iff {c : EuclideanSpace ℝ (Fin n)} {Q D : Matrix (Fin n) (Fin n) ℝ}
    {l u : Fin n → EReal} {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {σ : ℝ} {R_x : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ} {xk : EuclideanSpace ℝ (Fin n)}
    {y₁k : EuclideanSpace ℝ (Fin m)} {y₂k xNext wNext : EuclideanSpace ℝ (Fin n)}
    {y₁Next : EuclideanSpace ℝ (Fin m)} {y₂Next : EuclideanSpace ℝ (Fin n)} :
    IsPADMMStep c Q D l u A b σ R_x γ xk y₁k y₂k xNext wNext y₁Next y₂Next ↔
      IsMinOn (fun w ↦ padmmAugLagrangian c Q D l u A b σ xk w y₁k y₂k) Set.univ wNext ∧
        IsMinOn (padmmXSubproblemObj c Q D l u A b σ R_x xk wNext y₁k y₂k) Set.univ xNext ∧
        y₁Next = y₁k - (γ * σ) • (A.toEuclideanLin xNext - b) ∧
        y₂Next = y₂k - (γ * σ) • (wNext - xNext) := Iff.rfl

/-- Full algorithmic trajectory predicate for Algorithm `pADMM` with penalty $\sigma > 0$,
positive definite proximal matrix $R_x \succ 0$, Fortin–Glowinski step-length
$\gamma \in (0, \frac{1 + \sqrt{5}}{2})$, and iterate sequences `(xSeq, wSeq, y₁Seq, y₂Seq)`. -/
def IsPADMMTrajectory (c : EuclideanSpace ℝ (Fin n)) (Q D : Matrix (Fin n) (Fin n) ℝ)
    (l u : Fin n → EReal) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (σ : ℝ) (R_x : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (xSeq wSeq : ℕ → EuclideanSpace ℝ (Fin n)) (y₁Seq : ℕ → EuclideanSpace ℝ (Fin m))
    (y₂Seq : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  0 < σ ∧ R_x.PosDef ∧ γ ∈ Set.Ioo 0 ((1 + Real.sqrt 5) / 2) ∧
    ∀ k : ℕ, IsPADMMStep c Q D l u A b σ R_x γ
      (xSeq k) (y₁Seq k) (y₂Seq k) (xSeq (k + 1)) (wSeq (k + 1)) (y₁Seq (k + 1)) (y₂Seq (k + 1))

theorem isPADMMTrajectory_def (c : EuclideanSpace ℝ (Fin n)) (Q D : Matrix (Fin n) (Fin n) ℝ)
    (l u : Fin n → EReal) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (σ : ℝ) (R_x : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (xSeq wSeq : ℕ → EuclideanSpace ℝ (Fin n)) (y₁Seq : ℕ → EuclideanSpace ℝ (Fin m))
    (y₂Seq : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsPADMMTrajectory c Q D l u A b σ R_x γ xSeq wSeq y₁Seq y₂Seq =
      (0 < σ ∧ R_x.PosDef ∧ γ ∈ Set.Ioo 0 ((1 + Real.sqrt 5) / 2) ∧
        ∀ k : ℕ, IsPADMMStep c Q D l u A b σ R_x γ
          (xSeq k) (y₁Seq k) (y₂Seq k)
          (xSeq (k + 1)) (wSeq (k + 1)) (y₁Seq (k + 1)) (y₂Seq (k + 1))) := rfl

@[simp, grind =]
theorem isPADMMTrajectory_iff {c : EuclideanSpace ℝ (Fin n)} {Q D : Matrix (Fin n) (Fin n) ℝ}
    {l u : Fin n → EReal} {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {σ : ℝ} {R_x : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ}
    {xSeq wSeq : ℕ → EuclideanSpace ℝ (Fin n)} {y₁Seq : ℕ → EuclideanSpace ℝ (Fin m)}
    {y₂Seq : ℕ → EuclideanSpace ℝ (Fin n)} :
    IsPADMMTrajectory c Q D l u A b σ R_x γ xSeq wSeq y₁Seq y₂Seq ↔
      0 < σ ∧ R_x.PosDef ∧ γ ∈ Set.Ioo 0 ((1 + Real.sqrt 5) / 2) ∧
        ∀ k : ℕ, IsPADMMStep c Q D l u A b σ R_x γ
          (xSeq k) (y₁Seq k) (y₂Seq k)
          (xSeq (k + 1)) (wSeq (k + 1)) (y₁Seq (k + 1)) (y₂Seq (k + 1)) := Iff.rfl

/-- Off-diagonal cancellation for the `pADMM` proximal matrix $R_x = \hat{\sigma} I_n -
\mathrm{Off}(Q)$: whenever `Q.PosSemidef` and `(offDiagProxMatrix Q σHat).PosDef`, the regularized
primal block $Q + R_x = \mathrm{Diag}(Q) + \hat{\sigma} I_n$ is both diagonal and positive
definite. -/
theorem padmm_offDiagProxMatrix_add_eq {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    {σHat : ℝ} (hProx : (offDiagProxMatrix Q σHat).PosDef) :
    Q + offDiagProxMatrix Q σHat = diagPart Q + σHat • 1 ∧
      (Q + offDiagProxMatrix Q σHat).IsDiag ∧
      (Q + offDiagProxMatrix Q σHat).PosDef := by
  refine ⟨add_offDiagProxMatrix Q σHat, ?_, Matrix.PosDef.posSemidef_add hQ hProx⟩
  rw [add_offDiagProxMatrix, diagPart_def]
  exact (Matrix.isDiag_diagonal Q.diag).add (Matrix.isDiag_one.smul σHat)

/-- Symmetric quasi-definite $3 \times 3$ block matrix governing the merged $(x, y_1, y_2)$
subproblem of Algorithm `pADMM`. -/
noncomputable def padmmSystemMatrix (Q R_x : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (σ γ : ℝ) :
    Matrix (Fin n ⊕ (Fin m ⊕ Fin n)) (Fin n ⊕ (Fin m ⊕ Fin n)) ℝ :=
  sqdSaddleMatrix (γ • (Q + R_x)) (Matrix.fromRows A (-1)) ((γ * σ)⁻¹ • 1)

theorem padmmSystemMatrix_def (Q R_x : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (σ γ : ℝ) :
    padmmSystemMatrix Q R_x A σ γ =
      sqdSaddleMatrix (γ • (Q + R_x)) (Matrix.fromRows A (-1)) ((γ * σ)⁻¹ • 1) := rfl

/-- Packs Euclidean components `(x, y₁, y₂)` into a block vector indexed by
`Fin n ⊕ (Fin m ⊕ Fin n)`. -/
def padmmPackVec (x : EuclideanSpace ℝ (Fin n)) (y₁ : EuclideanSpace ℝ (Fin m))
    (y₂ : EuclideanSpace ℝ (Fin n)) : Fin n ⊕ (Fin m ⊕ Fin n) → ℝ :=
  Sum.elim x.ofLp (Sum.elim y₁.ofLp y₂.ofLp)

theorem padmmPackVec_def (x : EuclideanSpace ℝ (Fin n)) (y₁ : EuclideanSpace ℝ (Fin m))
    (y₂ : EuclideanSpace ℝ (Fin n)) :
    padmmPackVec x y₁ y₂ = Sum.elim x.ofLp (Sum.elim y₁.ofLp y₂.ofLp) := rfl

@[simp, grind =]
theorem padmmPackVec_inj {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    {y₁₁ y₁₂ : EuclideanSpace ℝ (Fin m)} {y₂₁ y₂₂ : EuclideanSpace ℝ (Fin n)} :
    padmmPackVec x₁ y₁₁ y₂₁ = padmmPackVec x₂ y₁₂ y₂₂ ↔
      x₁ = x₂ ∧ y₁₁ = y₁₂ ∧ y₂₁ = y₂₂ := by
  constructor
  · intro h
    refine ⟨WithLp.ofLp_injective 2 (funext fun i ↦ congrFun h (Sum.inl i)),
      WithLp.ofLp_injective 2 (funext fun j ↦ congrFun h (Sum.inr (Sum.inl j))),
      WithLp.ofLp_injective 2 (funext fun i ↦ congrFun h (Sum.inr (Sum.inr i)))⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

/-- Right-hand side vector of the $3 \times 3$ `pADMM` linear system. -/
noncomputable def padmmSystemRHS (c : EuclideanSpace ℝ (Fin n)) (R_x : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (σ γ : ℝ)
    (xk wNext : EuclideanSpace ℝ (Fin n)) (y₁k : EuclideanSpace ℝ (Fin m))
    (y₂k : EuclideanSpace ℝ (Fin n)) : Fin n ⊕ (Fin m ⊕ Fin n) → ℝ :=
  padmmPackVec
    (γ • (c - R_x.toEuclideanLin xk) + (1 - γ) • (Aᵀ.toEuclideanLin y₁k - y₂k))
    (b + (γ * σ)⁻¹ • y₁k) ((γ * σ)⁻¹ • y₂k - wNext)

theorem padmmSystemRHS_def (c : EuclideanSpace ℝ (Fin n)) (R_x : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (σ γ : ℝ)
    (xk wNext : EuclideanSpace ℝ (Fin n)) (y₁k : EuclideanSpace ℝ (Fin m))
    (y₂k : EuclideanSpace ℝ (Fin n)) :
    padmmSystemRHS c R_x A b σ γ xk wNext y₁k y₂k =
      padmmPackVec (γ • (c - R_x.toEuclideanLin xk) + (1 - γ) • (Aᵀ.toEuclideanLin y₁k - y₂k))
        (b + (γ * σ)⁻¹ • y₁k) ((γ * σ)⁻¹ • y₂k - wNext) := rfl

/-- Block evaluation of `padmmSystemMatrix Q R_x A σ γ` on `padmmPackVec x y₁ y₂`. -/
theorem padmmSystemMatrix_mulVec_padmmPackVec (Q R_x : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (σ γ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (y₁ : EuclideanSpace ℝ (Fin m)) (y₂ : EuclideanSpace ℝ (Fin n)) :
    padmmSystemMatrix Q R_x A σ γ *ᵥ padmmPackVec x y₁ y₂ =
      padmmPackVec (-(γ • (Q + R_x).toEuclideanLin x) + Aᵀ.toEuclideanLin y₁ - y₂)
        (A.toEuclideanLin x + (γ * σ)⁻¹ • y₁) (-x + (γ * σ)⁻¹ • y₂) := by
  rw [padmmSystemMatrix_def, sqdSaddleMatrix_def, padmmPackVec_def, Matrix.fromBlocks_mulVec]
  ext idx
  rcases idx with i | (j | i)
  · have hinl : (Sum.elim x.ofLp (Sum.elim y₁.ofLp y₂.ofLp)) ∘ Sum.inl = x.ofLp := rfl
    have hinr : (Sum.elim x.ofLp (Sum.elim y₁.ofLp y₂.ofLp)) ∘ Sum.inr =
        Sum.elim y₁.ofLp y₂.ofLp := rfl
    simp only [padmmPackVec_def, Sum.elim_inl, Sum.elim_inr, hinl, hinr, Matrix.neg_mulVec,
      Pi.neg_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.add_mulVec,
      Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.transpose_apply,
      Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.neg_apply, Matrix.one_apply,
      neg_mul, ite_mul, one_mul, zero_mul, Finset.sum_neg_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply,
      PiLp.smul_apply, Matrix.toLpLin_apply]
    ring
  · simp [padmmPackVec_def, Matrix.mulVec, dotProduct, Matrix.toLpLin_apply, Matrix.one_apply]
  · simp [padmmPackVec_def, Matrix.mulVec, dotProduct, Matrix.one_apply]

/-- Symmetry of `padmmSystemMatrix Q R_x A σ γ` when `Q` and `R_x` are symmetric. -/
theorem isSymm_padmmSystemMatrix {Q R_x : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (hRx : R_x.IsSymm) (A : Matrix (Fin m) (Fin n) ℝ) (σ γ : ℝ) :
    (padmmSystemMatrix Q R_x A σ γ).IsSymm :=
  isSymm_sqdSaddleMatrix ((hQ.add hRx).smul γ) (Matrix.fromRows A (-1))
    (Matrix.isSymm_one.smul (γ * σ)⁻¹)

/-- Nonsingularity (`IsUnit`) of the symmetric quasi-definite matrix
`padmmSystemMatrix Q R_x A σ γ` for positive semidefinite `Q`, positive definite `R_x`,
`0 < σ`, and `0 < γ`. -/
theorem isUnit_padmmSystemMatrix {Q R_x : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (hRx : R_x.PosDef) (A : Matrix (Fin m) (Fin n) ℝ)
    {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    IsUnit (padmmSystemMatrix Q R_x A σ γ) :=
  isUnit_sqdSaddleMatrix (Matrix.fromRows A (-1))
    ((Matrix.PosDef.posSemidef_add hQ hRx).smul hγ)
    (Matrix.PosDef.one.smul (inv_pos.mpr (mul_pos hγ hσ)))

/-- **Exact equivalence between steps 2–4 of Algorithm `pADMM` and the $3 \times 3$ symmetric
quasi-definite linear system**: for `Q.PosSemidef`, `R_x.PosDef`, `0 < σ`, `0 < γ`, and
`wNext ∈ extendedBox l u`, `(xNext, y₁Next, y₂Next)` solves the proximal $x$-subproblem and dual
multiplier updates if and only if `padmmPackVec xNext y₁Next y₂Next` solves
`padmmSystemMatrix Q R_x A σ γ *ᵥ · = padmmSystemRHS c R_x A b σ γ xk wNext y₁k y₂k`. -/
theorem padmm_step_iff_linear_system (c : EuclideanSpace ℝ (Fin n))
    {Q R_x : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) (hRx : R_x.PosDef)
    (D : Matrix (Fin n) (Fin n) ℝ) {l u : Fin n → EReal}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (xk : EuclideanSpace ℝ (Fin n)) {wNext : EuclideanSpace ℝ (Fin n)}
    (hw : wNext ∈ BoxProjection.extendedBox l u)
    (y₁k : EuclideanSpace ℝ (Fin m)) (y₂k : EuclideanSpace ℝ (Fin n))
    (xNext : EuclideanSpace ℝ (Fin n)) (y₁Next : EuclideanSpace ℝ (Fin m))
    (y₂Next : EuclideanSpace ℝ (Fin n)) :
    (IsMinOn (padmmXSubproblemObj c Q D l u A b σ R_x xk wNext y₁k y₂k) Set.univ xNext ∧
        y₁Next = y₁k - (γ * σ) • (A.toEuclideanLin xNext - b) ∧
        y₂Next = y₂k - (γ * σ) • (wNext - xNext)) ↔
      padmmSystemMatrix Q R_x A σ γ *ᵥ padmmPackVec xNext y₁Next y₂Next =
        padmmSystemRHS c R_x A b σ γ xk wNext y₁k y₂k := by
  have hγσ : γ * σ ≠ 0 := (mul_pos hγ hσ).ne'
  rw [isMinOn_padmmXSubproblemObj_iff c hQ D A b hσ.le hRx xk hw y₁k y₂k xNext,
    padmmSystemMatrix_mulVec_padmmPackVec, padmmSystemRHS_def, padmmPackVec_inj]
  have hy₁_iff : y₁Next = y₁k - (γ * σ) • (A.toEuclideanLin xNext - b) ↔
      A.toEuclideanLin xNext + (γ * σ)⁻¹ • y₁Next = b + (γ * σ)⁻¹ • y₁k := by
    constructor
    · rintro rfl; rw [smul_sub, inv_smul_smul₀ hγσ]; abel
    · intro h
      have hmul := congrArg ((γ * σ) • ·) h
      rw [smul_add, smul_add, smul_inv_smul₀ hγσ, smul_inv_smul₀ hγσ] at hmul
      calc y₁Next = ((γ * σ) • A.toEuclideanLin xNext + y₁Next) -
            (γ * σ) • A.toEuclideanLin xNext := by abel
        _ = ((γ * σ) • b + y₁k) - (γ * σ) • A.toEuclideanLin xNext := by rw [hmul]
        _ = y₁k - (γ * σ) • (A.toEuclideanLin xNext - b) := by rw [smul_sub]; abel
  have hy₂_iff : y₂Next = y₂k - (γ * σ) • (wNext - xNext) ↔
      -xNext + (γ * σ)⁻¹ • y₂Next = (γ * σ)⁻¹ • y₂k - wNext := by
    constructor
    · rintro rfl; rw [smul_sub, inv_smul_smul₀ hγσ]; abel
    · intro h
      have hmul := congrArg ((γ * σ) • ·) h
      rw [smul_add, smul_sub, smul_inv_smul₀ hγσ, smul_inv_smul₀ hγσ, smul_neg] at hmul
      calc y₂Next = (-((γ * σ) • xNext) + y₂Next) + (γ * σ) • xNext := by abel
        _ = (y₂k - (γ * σ) • wNext) + (γ * σ) • xNext := by rw [hmul]
        _ = y₂k - (γ * σ) • (wNext - xNext) := by rw [smul_sub]; abel
  constructor
  · rintro ⟨hx, hy₁, hy₂⟩
    refine ⟨?_, hy₁_iff.mp hy₁, hy₂_iff.mp hy₂⟩
    rw [hy₁, hy₂, map_sub, map_smul]
    have hmul := congrArg ((-γ) • ·) hx
    have h1 : (-γ) • ((Q + R_x).toEuclideanLin xNext +
        σ • Aᵀ.toEuclideanLin (A.toEuclideanLin xNext - b) + σ • (xNext - wNext)) =
        -(γ • (Q + R_x).toEuclideanLin xNext) -
          (γ * σ) • Aᵀ.toEuclideanLin (A.toEuclideanLin xNext - b) +
          (γ * σ) • (wNext - xNext) := by module
    have h2 : -(γ • (Q + R_x).toEuclideanLin xNext) +
        (Aᵀ.toEuclideanLin y₁k - (γ * σ) • Aᵀ.toEuclideanLin (A.toEuclideanLin xNext - b)) -
        (y₂k - (γ * σ) • (wNext - xNext)) =
        ((-γ) • ((Q + R_x).toEuclideanLin xNext +
          σ • Aᵀ.toEuclideanLin (A.toEuclideanLin xNext - b) + σ • (xNext - wNext))) +
        (Aᵀ.toEuclideanLin y₁k - y₂k) := by rw [h1]; abel
    rw [h2, hmul]; module
  · rintro ⟨h1, h2, h3⟩
    have hy₁ := hy₁_iff.mpr h2
    have hy₂ := hy₂_iff.mpr h3
    refine ⟨?_, hy₁, hy₂⟩
    rw [hy₁, hy₂, map_sub, map_smul] at h1
    have hrearr : γ • ((Q + R_x).toEuclideanLin xNext +
        σ • Aᵀ.toEuclideanLin (A.toEuclideanLin xNext - b) + σ • (xNext - wNext)) =
        γ • (-c + R_x.toEuclideanLin xk + Aᵀ.toEuclideanLin y₁k - y₂k) := by
      have hsub := congrArg (fun v ↦ (Aᵀ.toEuclideanLin y₁k - y₂k) - v) h1
      have hL : (Aᵀ.toEuclideanLin y₁k - y₂k) -
          (-(γ • (Q + R_x).toEuclideanLin xNext) +
            (Aᵀ.toEuclideanLin y₁k - (γ * σ) • Aᵀ.toEuclideanLin (A.toEuclideanLin xNext - b)) -
            (y₂k - (γ * σ) • (wNext - xNext))) =
          γ • ((Q + R_x).toEuclideanLin xNext +
            σ • Aᵀ.toEuclideanLin (A.toEuclideanLin xNext - b) + σ • (xNext - wNext)) := by
        module
      have hR : (Aᵀ.toEuclideanLin y₁k - y₂k) -
          (γ • (c - R_x.toEuclideanLin xk) + (1 - γ) • (Aᵀ.toEuclideanLin y₁k - y₂k)) =
          γ • (-c + R_x.toEuclideanLin xk + Aᵀ.toEuclideanLin y₁k - y₂k) := by module
      rwa [hL, hR] at hsub
    have hinv := congrArg (γ⁻¹ • ·) hrearr
    rwa [inv_smul_smul₀ hγ.ne', inv_smul_smul₀ hγ.ne'] at hinv

/-- Existence and uniqueness of a single `IsPADMMStep` update from any current state
`(xk, y₁k, y₂k)` under `Q.PosSemidef`, `D.PosSemidef`, `D.IsDiag`, `IsExtendedBox l u`,
`R_x.PosDef`, `0 < σ`, and `0 < γ`. -/
theorem padmm_existsUnique_step (c : EuclideanSpace ℝ (Fin n))
    {Q D R_x : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag) (hRx : R_x.PosDef)
    {l u : Fin n → EReal} (hBox : BoxProjection.IsExtendedBox l u)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (xk : EuclideanSpace ℝ (Fin n)) (y₁k : EuclideanSpace ℝ (Fin m))
    (y₂k : EuclideanSpace ℝ (Fin n)) :
    ∃! next : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n),
      IsPADMMStep c Q D l u A b σ R_x γ xk y₁k y₂k
        next.1 next.2.1 next.2.2.1 next.2.2.2 := by
  let wNext := BoxProjection.extendedEuclideanBoxProj l u
    (softThreshold D σ⁻¹ (xk + σ⁻¹ • y₂k))
  have hw_box : wNext ∈ BoxProjection.extendedBox l u :=
    BoxProjection.extendedEuclideanBoxProj_mem hBox _
  let M := padmmSystemMatrix Q R_x A σ γ
  have hM_unit : IsUnit M := isUnit_padmmSystemMatrix hQ hRx A hσ hγ
  have hM_det : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM_unit
  let rhs := padmmSystemRHS c R_x A b σ γ xk wNext y₁k y₂k
  let sol := M⁻¹ *ᵥ rhs
  let xNext : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (sol ∘ Sum.inl)
  let y₁Next : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (sol ∘ Sum.inr ∘ Sum.inl)
  let y₂Next : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (sol ∘ Sum.inr ∘ Sum.inr)
  have hpack_sol : padmmPackVec xNext y₁Next y₂Next = sol := by ext (i | (j | i)) <;> rfl
  have hM_sol : M *ᵥ padmmPackVec xNext y₁Next y₂Next = rhs := by
    rw [hpack_sol, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_det, Matrix.one_mulVec]
  refine ⟨(xNext, wNext, y₁Next, y₂Next), ?_, ?_⟩
  · dsimp only
    rw [isPADMMStep_iff,
      isMinOn_padmmAugLagrangian_w_iff c Q hD_psd hD_diag hBox A b hσ xk y₁k y₂k wNext]
    exact ⟨rfl,
      (padmm_step_iff_linear_system c hQ hRx D A b hσ hγ xk hw_box y₁k y₂k
        xNext y₁Next y₂Next).mpr hM_sol⟩
  · rintro ⟨x', w', y₁', y₂'⟩ hstep
    rw [isPADMMStep_iff,
      isMinOn_padmmAugLagrangian_w_iff c Q hD_psd hD_diag hBox A b hσ xk y₁k y₂k w'] at hstep
    obtain ⟨hw', hrest⟩ := hstep
    change w' = wNext at hw'
    subst hw'
    have hM_sol' : M *ᵥ padmmPackVec x' y₁' y₂' = rhs :=
      (padmm_step_iff_linear_system c hQ hRx D A b hσ hγ xk hw_box y₁k y₂k x' y₁' y₂').mp hrest
    have heq_pack : padmmPackVec x' y₁' y₂' = padmmPackVec xNext y₁Next y₂Next := by
      have h1 := congrArg (M⁻¹ *ᵥ ·) (hM_sol'.trans hM_sol.symm)
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM_det,
        Matrix.one_mulVec, Matrix.one_mulVec] at h1
    obtain ⟨rfl, rfl, rfl⟩ := padmmPackVec_inj.mp heq_pack
    rfl
end ProximalXStepAndSQDSystem
/-! ### 4. Warm-Start Multiplier Recovery and Appendix A.3 Termination Criteria `(A.3)` -/
section WarmStartAndTermination
variable {n m : ℕ}
/-- Warm-start box multiplier recovery map
$z = \tilde{y}_2 - \Pi_{\partial g(\tilde{w})}(\tilde{y}_2)$ passing from a `pADMM` iterate
$(\tilde{x}, \tilde{w}, \tilde{y}_1, \tilde{y}_2)$ to a primal-dual PMM triple. -/
noncomputable def padmmWarmStartZ (D : Matrix (Fin n) (Fin n) ℝ)
    (wTilde y₂Tilde : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  y₂Tilde - subdiffL1Proj D wTilde y₂Tilde
theorem padmmWarmStartZ_def (D : Matrix (Fin n) (Fin n) ℝ)
    (wTilde y₂Tilde : EuclideanSpace ℝ (Fin n)) :
    padmmWarmStartZ D wTilde y₂Tilde = y₂Tilde - subdiffL1Proj D wTilde y₂Tilde := rfl

/-- Warm-start primal-dual triple $(x_0, y_0, z_0) = (\tilde{x}, \tilde{y}_1, \tilde{y}_2 -
\Pi_{\partial g(\tilde{w})}(\tilde{y}_2))$ feeding Algorithm `PD-PMM`. -/
noncomputable def padmmWarmStartTriple (D : Matrix (Fin n) (Fin n) ℝ)
    (xTilde wTilde : EuclideanSpace ℝ (Fin n)) (y₁Tilde : EuclideanSpace ℝ (Fin m))
    (y₂Tilde : EuclideanSpace ℝ (Fin n)) : PrimalDualTriple n m :=
  mkTriple xTilde y₁Tilde (padmmWarmStartZ D wTilde y₂Tilde)

theorem padmmWarmStartTriple_def (D : Matrix (Fin n) (Fin n) ℝ)
    (xTilde wTilde : EuclideanSpace ℝ (Fin n)) (y₁Tilde : EuclideanSpace ℝ (Fin m))
    (y₂Tilde : EuclideanSpace ℝ (Fin n)) :
    padmmWarmStartTriple D xTilde wTilde y₁Tilde y₂Tilde =
      mkTriple xTilde y₁Tilde (padmmWarmStartZ D wTilde y₂Tilde) := rfl

@[simp, grind =]
theorem tripleX_padmmWarmStartTriple (D : Matrix (Fin n) (Fin n) ℝ)
    (xTilde wTilde : EuclideanSpace ℝ (Fin n)) (y₁Tilde : EuclideanSpace ℝ (Fin m))
    (y₂Tilde : EuclideanSpace ℝ (Fin n)) :
    tripleX (padmmWarmStartTriple D xTilde wTilde y₁Tilde y₂Tilde) = xTilde := rfl

@[simp, grind =]
theorem tripleY_padmmWarmStartTriple (D : Matrix (Fin n) (Fin n) ℝ)
    (xTilde wTilde : EuclideanSpace ℝ (Fin n)) (y₁Tilde : EuclideanSpace ℝ (Fin m))
    (y₂Tilde : EuclideanSpace ℝ (Fin n)) :
    tripleY (padmmWarmStartTriple D xTilde wTilde y₁Tilde y₂Tilde) = y₁Tilde := rfl

@[simp, grind =]
theorem tripleZ_padmmWarmStartTriple (D : Matrix (Fin n) (Fin n) ℝ)
    (xTilde wTilde : EuclideanSpace ℝ (Fin n)) (y₁Tilde : EuclideanSpace ℝ (Fin m))
    (y₂Tilde : EuclideanSpace ℝ (Fin n)) :
    tripleZ (padmmWarmStartTriple D xTilde wTilde y₁Tilde y₂Tilde) =
      padmmWarmStartZ D wTilde y₂Tilde := rfl

/-- Relative residual termination criteria `(A.3)` for Algorithm `pADMM` at tolerance `ε`. -/
noncomputable def padmmTerminationCriterion (c : EuclideanSpace ℝ (Fin n))
    (Q D : Matrix (Fin n) (Fin n) ℝ) (l u : Fin n → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ε : ℝ) (x w : EuclideanSpace ℝ (Fin n))
    (y₁ : EuclideanSpace ℝ (Fin m)) (y₂ : EuclideanSpace ℝ (Fin n)) : Prop :=
  ‖c + Q.toEuclideanLin x - Aᵀ.toEuclideanLin y₁ + y₂‖ / (1 + ‖c‖) ≤ ε ∧
    ‖mkPair (A.toEuclideanLin x - b) (w - x)‖ / (1 + ‖b‖) ≤ ε ∧
    ‖w - BoxProjection.extendedEuclideanBoxProj l u (softThreshold D 1 (w + y₂))‖ /
      (1 + ‖w‖ + ‖y₂‖) ≤ ε

theorem padmmTerminationCriterion_def (c : EuclideanSpace ℝ (Fin n))
    (Q D : Matrix (Fin n) (Fin n) ℝ) (l u : Fin n → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ε : ℝ) (x w : EuclideanSpace ℝ (Fin n))
    (y₁ : EuclideanSpace ℝ (Fin m)) (y₂ : EuclideanSpace ℝ (Fin n)) :
    padmmTerminationCriterion c Q D l u A b ε x w y₁ y₂ =
      (‖c + Q.toEuclideanLin x - Aᵀ.toEuclideanLin y₁ + y₂‖ / (1 + ‖c‖) ≤ ε ∧
        ‖mkPair (A.toEuclideanLin x - b) (w - x)‖ / (1 + ‖b‖) ≤ ε ∧
        ‖w - BoxProjection.extendedEuclideanBoxProj l u (softThreshold D 1 (w + y₂))‖ /
          (1 + ‖w‖ + ‖y₂‖) ≤ ε) := rfl

private lemma padmmWarmStartZ_mem_subdifferential_charIndicator_of_eq
    {D : Matrix (Fin n) (Fin n) ℝ} (hD_psd : D.PosSemidef)
    {l u : Fin n → EReal} (hBox : BoxProjection.IsExtendedBox l u)
    {w y₂ : EuclideanSpace ℝ (Fin n)}
    (hw : w = BoxProjection.extendedEuclideanBoxProj l u (softThreshold D 1 (w + y₂))) :
    padmmWarmStartZ D w y₂ ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u)) w := by
  rw [VariationalAnalysis.mem_subdifferential_charIndicator_iff]
  have hw_box : w ∈ BoxProjection.extendedBox l u := by
    rw [hw]; exact BoxProjection.extendedEuclideanBoxProj_mem hBox _
  refine ⟨hw_box, fun k hk ↦ ?_⟩
  rw [innerₗ_apply_apply, PiLp.inner_apply]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, padmmWarmStartZ_def,
    subdiffL1Proj_apply]
  have hd : 0 ≤ D i i := hD_psd.diag_nonneg
  have hvi := scalar_boxProj_vi (hBox i).1 (hBox i).2.1 (hBox i).2.2
    (softThreshold D 1 (w + y₂) i) (hk i)
  have hwi_eq : BoxProjection.extendedScalarBoxProj (l i) (u i) (softThreshold D 1 (w + y₂) i) =
      w i := by
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hw
    simpa only [BoxProjection.extendedEuclideanBoxProj_apply] using hi.symm
  rw [hwi_eq] at hvi
  simp only [softThreshold_apply, PiLp.add_apply, one_mul] at hvi
  set wi := w i
  set yi := y₂ i
  set di := D i i
  set vi := max (|wi + yi| - di) 0 * Real.sign (wi + yi)
  have hprod : (k i - wi) * (yi - if 0 < wi then di else if wi < 0 then -di else
      max (min yi di) (-di)) ≤ 0 := by
    rcases lt_trichotomy wi 0 with hneg | hzero | hpos
    · have hnot : ¬ 0 < wi := not_lt.mpr hneg.le
      simp only [hnot, ↓reduceIte, hneg, sub_neg_eq_add]
      rcases lt_or_ge (wi + yi) (-di) with hlt | hge
      · have hvi_eq : vi = wi + yi + di := by
          have habs_lt : di < |wi + yi| := by rw [abs_of_neg (by linarith)]; linarith
          dsimp only [vi]
          rw [max_eq_left (sub_nonneg.mpr habs_lt.le), Real.sign_of_neg (by linarith),
            abs_of_neg (by linarith)]
          ring
        rw [hvi_eq, show wi + yi + di - wi = yi + di by ring] at hvi
        linarith
      · have hvi_ge0 : 0 ≤ vi := by
          dsimp only [vi]
          rcases le_or_gt (|wi + yi|) di with hle_abs | hgt_abs
          · rw [max_eq_right (sub_nonpos.mpr hle_abs), zero_mul]
          · have hpos_sum : 0 < wi + yi := by
              by_contra! hnonpos
              rw [abs_of_nonpos hnonpos] at hgt_abs
              linarith
            rw [max_eq_left (sub_nonneg.mpr hgt_abs.le), Real.sign_of_pos hpos_sum, mul_one]
            exact sub_nonneg.mpr hgt_abs.le
        have hv_pos : 0 < vi - wi := by linarith
        have hkw : k i - wi ≤ 0 := nonpos_of_mul_nonpos_right hvi hv_pos
        have hyd_pos : 0 < yi + di := by linarith
        exact mul_nonpos_of_nonpos_of_nonneg hkw hyd_pos.le
    · have hvi_eq : vi = yi - max (min yi di) (-di) := by
        dsimp only [vi]
        rw [hzero, zero_add]
        rcases lt_or_ge di yi with hgt | hle
        · have hy_pos : 0 < yi := by linarith
          rw [abs_of_pos hy_pos, max_eq_left (sub_nonneg.mpr hgt.le), Real.sign_of_pos hy_pos,
            mul_one, min_eq_right hgt.le, max_eq_left (by linarith)]
        · rcases le_or_gt (-di) yi with hge | hlt
          · have habs_le : |yi| ≤ di := abs_le.mpr ⟨hge, hle⟩
            rw [max_eq_right (sub_nonpos.mpr habs_le), zero_mul, min_eq_left hle, max_eq_left hge,
              sub_self]
          · have hy_neg : yi < 0 := by linarith
            rw [abs_of_neg hy_neg, max_eq_left (by linarith), Real.sign_of_neg hy_neg,
              min_eq_left hle, max_eq_right hlt.le]
            ring
      rw [hvi_eq, hzero, sub_zero, sub_zero] at hvi
      have hnot_pos : ¬ 0 < wi := by rw [hzero]; exact lt_irrefl 0
      have hnot_neg : ¬ wi < 0 := by rw [hzero]; exact lt_irrefl 0
      simp only [hnot_pos, ↓reduceIte, hnot_neg]
      rw [hzero, sub_zero]
      linarith
    · simp only [hpos, ↓reduceIte]
      rcases lt_or_ge di (wi + yi) with hgt | hle
      · have hvi_eq : vi = wi + yi - di := by
          have hsum_pos : 0 < wi + yi := by linarith
          dsimp only [vi]
          rw [max_eq_left (sub_nonneg.mpr (by rw [abs_of_pos hsum_pos]; exact hgt.le)),
            Real.sign_of_pos hsum_pos, abs_of_pos hsum_pos, mul_one]
        rw [hvi_eq, show wi + yi - di - wi = yi - di by ring] at hvi
        linarith
      · have hvi_le0 : vi ≤ 0 := by
          dsimp only [vi]
          rcases le_or_gt (|wi + yi|) di with hle_abs | hgt_abs
          · rw [max_eq_right (sub_nonpos.mpr hle_abs), zero_mul]
          · have hneg_sum : wi + yi < 0 := by
              by_contra! hnonneg
              rw [abs_of_nonneg hnonneg] at hgt_abs
              linarith
            rw [max_eq_left (sub_nonneg.mpr hgt_abs.le), Real.sign_of_neg hneg_sum]
            nlinarith [sub_nonneg.mpr hgt_abs.le]
        have hv_neg : vi - wi < 0 := by linarith
        have hkw : 0 ≤ k i - wi := nonneg_of_mul_nonpos_right hvi hv_neg
        have hyd_neg : yi - di < 0 := by linarith
        exact mul_nonpos_of_nonneg_of_nonpos hkw hyd_neg.le
  linarith

/-- **Subdifferential sum equivalence for the `pADMM` $w$-termination residual**: for positive
semidefinite diagonal `D` and nonempty box `IsExtendedBox l u`,
$w = \Pi_{\mathcal{K}}(\mathbf{soft}(w + y_2, D))$ holds if and only if
$y_2 \in \partial g(w) + \partial \delta_{\mathcal{K}}(w)$. -/
theorem eq_boxProj_softThreshold_iff_mem_sum_subdiff {D : Matrix (Fin n) (Fin n) ℝ}
    (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag)
    {l u : Fin n → EReal} (hBox : BoxProjection.IsExtendedBox l u)
    (w y₂ : EuclideanSpace ℝ (Fin n)) :
    w = BoxProjection.extendedEuclideanBoxProj l u (softThreshold D 1 (w + y₂)) ↔
      ∃ s ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (l1RegEReal D) w,
        y₂ - s ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u)) w := by
  constructor
  · intro hw
    exact ⟨subdiffL1Proj D w y₂, subdiffL1Proj_mem_subdifferential hD_psd hD_diag w y₂,
      padmmWarmStartZ_mem_subdifferential_charIndicator_of_eq hD_psd hBox hw⟩
  · rintro ⟨s, hs_g, hy₂_K⟩
    let c₀ : EuclideanSpace ℝ (Fin n) := 0
    let Q₀ : Matrix (Fin n) (Fin n) ℝ := 0
    let A₀ : Matrix (Fin 0) (Fin n) ℝ := 0
    let b₀ : EuclideanSpace ℝ (Fin 0) := 0
    let y₁₀ : EuclideanSpace ℝ (Fin 0) := 0
    have hmin : IsMinOn (fun w' ↦ padmmAugLagrangian c₀ Q₀ D l u A₀ b₀ 1 w w' y₁₀ y₂)
        Set.univ w := by
      have hw_box : w ∈ BoxProjection.extendedBox l u :=
        ((VariationalAnalysis.mem_subdifferential_charIndicator_iff
          (B := innerₗ (EuclideanSpace ℝ (Fin n)))).mp hy₂_K).1
      rw [isMinOn_univ_iff]
      intro w'
      by_cases hw' : w' ∈ BoxProjection.extendedBox l u
      · rw [padmmAugLagrangian_def, padmmAugLagrangian_def,
          VariationalAnalysis.charIndicator_of_mem hw_box,
          VariationalAnalysis.charIndicator_of_mem hw', add_zero, add_zero, EReal.coe_le_coe_iff]
        have hs_ineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
          (innerₗ (EuclideanSpace ℝ (Fin n))) hs_g (EReal.coe_ne_top (l1Reg D w'))
        simp only [l1RegEReal_apply, EReal.toReal_coe, innerₗ_apply_apply] at hs_ineq
        have hK_ineq := ((VariationalAnalysis.mem_subdifferential_charIndicator_iff
          (B := innerₗ (EuclideanSpace ℝ (Fin n)))).mp hy₂_K).2 w' hw'
        rw [innerₗ_apply_apply, inner_sub_left] at hK_ineq
        have hy₂_split : ⟪y₂, w' - w⟫_ℝ = (⟪w', y₂ - s⟫_ℝ - ⟪w, y₂ - s⟫_ℝ) +
            ⟪w' - w, s⟫_ℝ := by
          rw [inner_sub_right, inner_sub_right, inner_sub_right, inner_sub_left,
            real_inner_comm y₂ w', real_inner_comm y₂ w]
          ring
        have hy₂_sub : ⟪y₂, w' - w⟫_ℝ ≤ l1Reg D w' - l1Reg D w := by linarith
        have hsq : 0 ≤ ((1 : ℝ) / 2) * ‖w' - w‖ ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
        simp only [sub_self, inner_zero_right, sub_zero, norm_zero, sq (0 : ℝ), mul_zero,
          add_zero]
        linarith
      · rw [padmmAugLagrangian_def (w := w'), VariationalAnalysis.charIndicator_of_notMem hw',
          EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top
    have hsol := (isMinOn_padmmAugLagrangian_w_iff c₀ Q₀ hD_psd hD_diag hBox A₀ b₀
      zero_lt_one w y₁₀ y₂ w).mp hmin
    simpa only [inv_one, one_smul] using hsol

/-- **Warm-start box-multiplier recovery**: whenever `D` is positive semidefinite and diagonal,
`IsExtendedBox l u`, and $y_2 \in \partial g(w) + \partial \delta_{\mathcal{K}}(w)$, the canonical
projection `subdiffL1Proj D w y₂` lies in $\partial g(w)$ and the warm-start multiplier
`padmmWarmStartZ D w y₂ = y₂ - subdiffL1Proj D w y₂` lies in $\partial \delta_{\mathcal{K}}(w)$.
-/
theorem padmmWarmStartZ_mem_subdifferential_charIndicator {D : Matrix (Fin n) (Fin n) ℝ}
    (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag)
    {l u : Fin n → EReal} (hBox : BoxProjection.IsExtendedBox l u)
    {w y₂ : EuclideanSpace ℝ (Fin n)}
    (hsum : ∃ s ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (l1RegEReal D) w,
      y₂ - s ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u)) w) :
    subdiffL1Proj D w y₂ ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (l1RegEReal D) w ∧
      padmmWarmStartZ D w y₂ ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u)) w :=
  ⟨subdiffL1Proj_mem_subdifferential hD_psd hD_diag w y₂,
    padmmWarmStartZ_mem_subdifferential_charIndicator_of_eq hD_psd hBox
      ((eq_boxProj_softThreshold_iff_mem_sum_subdiff hD_psd hD_diag hBox w y₂).mpr hsum)⟩

private lemma norm_div_le_zero_iff {F : Type*} [NormedAddCommGroup F] (v : F) {d : ℝ}
    (hd : 0 < d) : ‖v‖ / d ≤ 0 ↔ v = 0 := by
  rw [div_le_iff₀ hd, zero_mul, norm_le_zero_iff]

/-- **Exact zero-tolerance equivalence for `(A.3)`**: at tolerance `ε = 0`,
`padmmTerminationCriterion c Q D l u A b 0 x w y₁ y₂` holds if and only if
`w = x`, the primal-dual stationarity balance `c + Q x - Aᵀ y₁ + y₂ = 0` holds, and the
recovered warm-start triple `padmmWarmStartTriple D x w y₁ y₂` lies in
`zeroSet (kktOperator c Q D l u A b)`. -/
theorem padmmTerminationCriterion_zero_iff_warmStart_mem_zeroSet
    (c : EuclideanSpace ℝ (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag)
    {l u : Fin n → EReal} (hBox : BoxProjection.IsExtendedBox l u)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x w : EuclideanSpace ℝ (Fin n)) (y₁ : EuclideanSpace ℝ (Fin m))
    (y₂ : EuclideanSpace ℝ (Fin n)) :
    padmmTerminationCriterion c Q D l u A b 0 x w y₁ y₂ ↔
      w = x ∧ c + Q.toEuclideanLin x - Aᵀ.toEuclideanLin y₁ + y₂ = 0 ∧
        padmmWarmStartTriple D x w y₁ y₂ ∈
          MonotoneOperator.zeroSet (kktOperator c Q D l u A b) := by
  rw [padmmTerminationCriterion_def,
    norm_div_le_zero_iff _ (by positivity : 0 < 1 + ‖c‖),
    norm_div_le_zero_iff _ (by positivity : 0 < 1 + ‖b‖),
    norm_div_le_zero_iff _ (by positivity : 0 < 1 + ‖w‖ + ‖y₂‖), sub_eq_zero]
  have hpair0 : mkPair (A.toEuclideanLin x - b) (w - x) = 0 ↔
      A.toEuclideanLin x = b ∧ w = x := by
    rw [← mkPair_zero, mkPair_inj, sub_eq_zero, sub_eq_zero]
  rw [hpair0]
  constructor
  · rintro ⟨hstat, ⟨hAx, rfl⟩, hprox⟩
    have hz := padmmWarmStartZ_mem_subdifferential_charIndicator_of_eq hD_psd hBox hprox
    have hs := subdiffL1Proj_mem_subdifferential hD_psd hD_diag w y₂
    refine ⟨rfl, hstat, ?_⟩
    rw [padmmWarmStartTriple_def, mem_zeroSet_kktOperator_iff]
    simp only [tripleX_mkTriple, tripleY_mkTriple, tripleZ_mkTriple]
    refine ⟨?_, hAx, hz⟩
    have heq : -(Q.toEuclideanLin w + c - Aᵀ.toEuclideanLin y₁ + padmmWarmStartZ D w y₂) =
        subdiffL1Proj D w y₂ - (c + Q.toEuclideanLin w - Aᵀ.toEuclideanLin y₁ + y₂) := by
      rw [padmmWarmStartZ_def]; abel
    rw [heq, hstat, sub_zero]
    exact hs
  · rintro ⟨rfl, hstat, hkkt⟩
    rw [padmmWarmStartTriple_def, mem_zeroSet_kktOperator_iff] at hkkt
    simp only [tripleX_mkTriple, tripleY_mkTriple, tripleZ_mkTriple] at hkkt
    obtain ⟨-, hAx, hz⟩ := hkkt
    refine ⟨hstat, ⟨hAx, rfl⟩, ?_⟩
    rw [eq_boxProj_softThreshold_iff_mem_sum_subdiff hD_psd hD_diag hBox w y₂]
    exact ⟨subdiffL1Proj D w y₂, subdiffL1Proj_mem_subdifferential hD_psd hD_diag w y₂, hz⟩

/-- Exact forward KKT recovery from `(A.3)` at zero tolerance: if
`padmmTerminationCriterion c Q D l u A b 0 x w y₁ y₂`, then `w = x` and
`padmmWarmStartTriple D x w y₁ y₂ ∈ zeroSet (kktOperator c Q D l u A b)`. -/
theorem padmmTerminationCriterion_zero_imp_warmStart_mem_zeroSet
    (c : EuclideanSpace ℝ (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag)
    {l u : Fin n → EReal} (hBox : BoxProjection.IsExtendedBox l u)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {x w : EuclideanSpace ℝ (Fin n)} {y₁ : EuclideanSpace ℝ (Fin m)}
    {y₂ : EuclideanSpace ℝ (Fin n)}
    (hTerm : padmmTerminationCriterion c Q D l u A b 0 x w y₁ y₂) :
    w = x ∧
      padmmWarmStartTriple D x w y₁ y₂ ∈
        MonotoneOperator.zeroSet (kktOperator c Q D l u A b) := by
  obtain ⟨hw, _, hkkt⟩ := (padmmTerminationCriterion_zero_iff_warmStart_mem_zeroSet c Q
    hD_psd hD_diag hBox A b x w y₁ y₂).mp hTerm
  exact ⟨hw, hkkt⟩

/-- Any KKT solution `mkTriple x y₁ z ∈ zeroSet (kktOperator c Q D l u A b)` induces an exact
zero-tolerance `(A.3)` point `(x, x, y₁, -(c + Q x - Aᵀ y₁))`. -/
theorem padmmTerminationCriterion_zero_of_mem_zeroSet
    (c : EuclideanSpace ℝ (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag)
    {l u : Fin n → EReal} (hBox : BoxProjection.IsExtendedBox l u)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {x : EuclideanSpace ℝ (Fin n)} {y₁ : EuclideanSpace ℝ (Fin m)}
    {z : EuclideanSpace ℝ (Fin n)}
    (hkkt : mkTriple x y₁ z ∈ MonotoneOperator.zeroSet (kktOperator c Q D l u A b)) :
    padmmTerminationCriterion c Q D l u A b 0 x x y₁ (-(c + Q.toEuclideanLin x -
      Aᵀ.toEuclideanLin y₁)) := by
  rw [mem_zeroSet_kktOperator_iff] at hkkt
  simp only [tripleX_mkTriple, tripleY_mkTriple, tripleZ_mkTriple] at hkkt
  obtain ⟨hs_g, hAx, hz_K⟩ := hkkt
  set y₂ := -(c + Q.toEuclideanLin x - Aᵀ.toEuclideanLin y₁)
  rw [padmmTerminationCriterion_def,
    norm_div_le_zero_iff _ (by positivity : 0 < 1 + ‖c‖),
    norm_div_le_zero_iff _ (by positivity : 0 < 1 + ‖b‖),
    norm_div_le_zero_iff _ (by positivity : 0 < 1 + ‖x‖ + ‖y₂‖), sub_eq_zero]
  refine ⟨by dsimp [y₂]; abel, ?_, ?_⟩
  · rw [← mkPair_zero, mkPair_inj, sub_eq_zero, sub_eq_zero]; exact ⟨hAx, rfl⟩
  · rw [eq_boxProj_softThreshold_iff_mem_sum_subdiff hD_psd hD_diag hBox x y₂]
    refine ⟨-(Q.toEuclideanLin x + c - Aᵀ.toEuclideanLin y₁ + z), hs_g, ?_⟩
    have hy₂_sub : y₂ - -(Q.toEuclideanLin x + c - Aᵀ.toEuclideanLin y₁ + z) = z := by
      dsimp [y₂]; abel
    rwa [hy₂_sub]

/-- **Primal-dual optimality from zero-tolerance `pADMM` termination**: for positive semidefinite
`Q`, positive semidefinite diagonal `D`, and nonempty box `IsExtendedBox l u`, if `(x, w, y₁, y₂)`
satisfies `padmmTerminationCriterion c Q D l u A b 0 x w y₁ y₂`, then `w = x`, `x` minimizes `(P)`,
`(x, w)` minimizes the ADMM split reformulation `(P')`, and `padmmWarmStartTriple D x w y₁ y₂`
maximizes `(D)` with zero duality gap. -/
theorem padmm_optimality_of_terminationCriterion_zero (c : EuclideanSpace ℝ (Fin n))
    {Q D : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag)
    {l u : Fin n → EReal} (hBox : BoxProjection.IsExtendedBox l u)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {x w : EuclideanSpace ℝ (Fin n)} {y₁ : EuclideanSpace ℝ (Fin m)}
    {y₂ : EuclideanSpace ℝ (Fin n)}
    (hTerm : padmmTerminationCriterion c Q D l u A b 0 x w y₁ y₂) :
    w = x ∧ IsMinOn (primalObjective c Q D l u A b) Set.univ x ∧
      IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          padmmSplitObj c Q D l u A b p.1 p.2) Set.univ (x, w) ∧
      IsMaxOn (fun p : PrimalDualTriple n m ↦
          dualObjective c Q D l u A b (tripleX p) (tripleY p) (tripleZ p))
        Set.univ (padmmWarmStartTriple D x w y₁ y₂) ∧
      dualObjective c Q D l u A b x y₁ (padmmWarmStartZ D w y₂) =
        primalObjective c Q D l u A b x := by
  obtain ⟨hw, hkkt⟩ :=
    padmmTerminationCriterion_zero_imp_warmStart_mem_zeroSet c Q hD_psd hD_diag hBox A b hTerm
  rw [padmmWarmStartTriple_def] at hkkt
  obtain ⟨hmin_p, hmax_d, hgap⟩ :=
    (mem_zeroSet_kktOperator_iff_primal_dual_opt hQ c D hBox A b x y₁
      (padmmWarmStartZ D w y₂)).mp hkkt
  have hx_lt : primalObjective c Q D l u A b x < ⊤ := by
    by_contra hnot
    have htop : primalObjective c Q D l u A b x = ⊤ := top_unique (not_lt.mp hnot)
    exact dualObjective_ne_top c Q D hBox A b x y₁ (padmmWarmStartZ D w y₂) (hgap.trans htop)
  have hFeas : IsPrimalFeasible l u A b :=
    (isPrimalFeasible_iff_exists_primalObjective_lt_top c Q D l u A b).mpr ⟨x, hx_lt⟩
  have hmin_split : IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      padmmSplitObj c Q D l u A b p.1 p.2) Set.univ (x, w) :=
    (padmmSplitObj_isMinOn_iff c Q D hFeas x w).mpr ⟨hw, hmin_p⟩
  exact ⟨hw, hmin_p, hmin_split, hmax_d, hgap⟩

end WarmStartAndTermination

/-! ### 5. Intended-Domain Non-Vacuity Witness on Non-Diagonal `Fin 2` Data -/

section PADMMNonVacuityWitness

/-- Concrete non-degenerate `Fin 2` `pADMM` witness verifying joint satisfiability of
`IsPADMMStep`, `offDiagProxMatrix` positive definiteness, exact equivalence with the $6 \times 6$
symmetric quasi-definite system, and exact `(A.3)` termination with zero duality gap at a nonzero
primal-dual solution. -/
theorem exists_padmm_nonvacuity_witness :
    ∃ (c : EuclideanSpace ℝ (Fin 2)) (Q D R_x : Matrix (Fin 2) (Fin 2) ℝ)
      (l u : Fin 2 → EReal) (A : Matrix (Fin 1) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 1))
      (σ γ : ℝ) (xStar : EuclideanSpace ℝ (Fin 2)) (y₁Star : EuclideanSpace ℝ (Fin 1))
      (y₂Star : EuclideanSpace ℝ (Fin 2)),
      Q 0 1 ≠ 0 ∧ Q.PosSemidef ∧ D.PosSemidef ∧ D.IsDiag ∧ R_x.PosDef ∧
      BoxProjection.IsExtendedBox l u ∧ 0 < σ ∧ γ ∈ Set.Ioo 0 ((1 + Real.sqrt 5) / 2) ∧
      IsUnit (padmmSystemMatrix Q R_x A σ γ) ∧
      IsPADMMStep c Q D l u A b σ R_x γ xStar y₁Star y₂Star xStar xStar y₁Star y₂Star ∧
      padmmTerminationCriterion c Q D l u A b 0 xStar xStar y₁Star y₂Star ∧
      padmmWarmStartTriple D xStar xStar y₁Star y₂Star ∈
        MonotoneOperator.zeroSet (kktOperator c Q D l u A b) := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 3 else 1
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i ↦ if i = 0 then 1 else 0
  let R_x : Matrix (Fin 2) (Fin 2) ℝ := offDiagProxMatrix Q 2
  let l : Fin 2 → EReal := fun i ↦ if i = 0 then (0 : ℝ) else ⊥
  let u : Fin 2 → EReal := fun i ↦ if i = 0 then (2 : ℝ) else (1 : ℝ)
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let b : EuclideanSpace ℝ (Fin 1) := A.toEuclideanLin xStar
  let c : EuclideanSpace ℝ (Fin 2) :=
    -(Q.toEuclideanLin xStar + WithLp.toLp 2 fun i ↦ if i = 0 then (1 : ℝ) else 0)
  let y₁Star : EuclideanSpace ℝ (Fin 1) := 0
  let y₂Star : EuclideanSpace ℝ (Fin 2) := -(c + Q.toEuclideanLin xStar - Aᵀ.toEuclideanLin y₁Star)
  have hQ01 : Q 0 1 ≠ 0 := by simp [Q]
  have hQ_symm : Q.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hQ_herm : Q.IsHermitian := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hQ_row (i : Fin 2) : Q.offDiagRowSum i = 1 := by
    fin_cases i <;> simp [Q, Matrix.offDiagRowSum_def, Fin.univ_succ]
  have hQ_pos : Q.PosDef := hQ_herm.posDef_of_isStrictlyRowDiagDominant
    (fun i ↦ by fin_cases i <;> simp [Q]) (fun i ↦ by rw [hQ_row i]; fin_cases i <;> simp [Q])
  have hQ_psd : Q.PosSemidef := hQ_pos.posSemidef
  have hD_psd : D.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hD_diag : D.IsDiag := Matrix.isDiag_diagonal _
  have hRx_pos : R_x.PosDef :=
    posDef_offDiagProxMatrix_of_offDiagRowSum_lt hQ_symm fun i ↦ by rw [hQ_row i]; norm_num
  have hBox : BoxProjection.IsExtendedBox l u := fun i ↦ by
    fin_cases i
    · exact ⟨EReal.coe_le_coe_iff.mpr (by norm_num), EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
    · exact ⟨bot_le, by simp [l], EReal.coe_ne_bot _⟩
  have hγ_mem : (1 : ℝ) ∈ Set.Ioo 0 ((1 + Real.sqrt 5) / 2) := by
    have hs : 1 < Real.sqrt 5 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    exact ⟨zero_lt_one, by linarith⟩
  have hx_box : xStar ∈ BoxProjection.extendedBox l u := fun i ↦ by
    fin_cases i
    · exact ⟨EReal.coe_le_coe_iff.mpr (by norm_num), EReal.coe_le_coe_iff.mpr (by norm_num)⟩
    · exact ⟨bot_le, EReal.coe_le_coe_iff.mpr (by norm_num)⟩
  have hy₂_eq : y₂Star = WithLp.toLp 2 fun i ↦ if i = 0 then (1 : ℝ) else 0 := by
    ext i; dsimp [y₂Star, c, y₁Star]; simp
  have hy₂_sub_g : y₂Star ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (l1RegEReal D) xStar := by
    rw [mem_subdifferential_l1RegEReal_iff_cases hD_psd hD_diag]
    intro i
    have hx_pos : (0 : ℝ) < xStar i := by simp [xStar]
    refine ⟨fun _ ↦ by fin_cases i <;> simp [hy₂_eq, D],
      fun h ↦ absurd h (not_lt.mpr hx_pos.le), fun h ↦ absurd h hx_pos.ne'⟩
  have hkkt : mkTriple xStar y₁Star 0 ∈ MonotoneOperator.zeroSet (kktOperator c Q D l u A b) := by
    rw [mem_zeroSet_kktOperator_iff]
    simp only [tripleX_mkTriple, tripleY_mkTriple, tripleZ_mkTriple, add_zero]
    refine ⟨?_, rfl, (VariationalAnalysis.mem_subdifferential_charIndicator_iff
      (B := innerₗ (EuclideanSpace ℝ (Fin 2)))).mpr ⟨hx_box, fun k _ ↦ by simp⟩⟩
    have h1 : -(Q.toEuclideanLin xStar + c - Aᵀ.toEuclideanLin y₁Star) = y₂Star := by
      dsimp [y₂Star]; abel
    rwa [h1]
  have hTerm : padmmTerminationCriterion c Q D l u A b 0 xStar xStar y₁Star y₂Star :=
    padmmTerminationCriterion_zero_of_mem_zeroSet c Q hD_psd hD_diag hBox A b hkkt
  obtain ⟨_, hkkt_warm⟩ :=
    padmmTerminationCriterion_zero_imp_warmStart_mem_zeroSet c Q hD_psd hD_diag hBox A b hTerm
  have hstat_t := (padmmTerminationCriterion_zero_iff_warmStart_mem_zeroSet c Q hD_psd hD_diag
    hBox A b xStar xStar y₁Star y₂Star).mp hTerm
  have hw_min : IsMinOn (fun w ↦ padmmAugLagrangian c Q D l u A b 1 xStar w y₁Star y₂Star)
      Set.univ xStar := by
    rw [isMinOn_padmmAugLagrangian_w_iff c Q hD_psd hD_diag hBox A b zero_lt_one]
    have hproj : xStar = BoxProjection.extendedEuclideanBoxProj l u
        (softThreshold D 1 (xStar + y₂Star)) := by
      have h3 := (padmmTerminationCriterion_def c Q D l u A b 0 xStar xStar y₁Star y₂Star).mp
        hTerm |>.2.2
      rwa [norm_div_le_zero_iff _ (by positivity : 0 < 1 + ‖xStar‖ + ‖y₂Star‖),
        sub_eq_zero] at h3
    simpa only [inv_one, one_smul] using hproj
  have hx_min : IsMinOn (padmmXSubproblemObj c Q D l u A b 1 R_x xStar xStar y₁Star y₂Star)
      Set.univ xStar := by
    rw [isMinOn_padmmXSubproblemObj_iff c hQ_psd D A b zero_le_one hRx_pos xStar hx_box
      y₁Star y₂Star xStar]
    have hAx : A.toEuclideanLin xStar - b = 0 := sub_self _
    have hwx : xStar - xStar = 0 := sub_self _
    rw [hAx, hwx, smul_zero, add_zero]
    simp only [y₁Star, map_zero, smul_zero, add_zero]
    have hQR : (Q + R_x).toEuclideanLin xStar =
        Q.toEuclideanLin xStar + R_x.toEuclideanLin xStar := by
      ext i; simp [Matrix.toLpLin_apply]
    rw [hQR]
    dsimp [y₂Star]
    simp only [y₁Star, map_zero, sub_zero]
    abel
  have hstep : IsPADMMStep c Q D l u A b 1 R_x 1 xStar y₁Star y₂Star xStar xStar y₁Star y₂Star := by
    rw [isPADMMStep_iff]; exact ⟨hw_min, hx_min, by simp [b], by simp⟩
  exact ⟨c, Q, D, R_x, l, u, A, b, 1, 1, xStar, y₁Star, y₂Star,
    hQ01, hQ_psd, hD_psd, hD_diag, hRx_pos, hBox, zero_lt_one, hγ_mem,
    isUnit_padmmSystemMatrix hQ_psd hRx_pos A zero_lt_one zero_lt_one,
    hstep, hTerm, hkkt_warm⟩
end PADMMNonVacuityWitness
end Papers.arxiv_2201_10211
