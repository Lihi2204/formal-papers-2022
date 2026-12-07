module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jingyi Wang and Cosmin G. Petra,
"An optimization algorithm for nonsmooth nonconvex problems with upper-C^2 objective",
arXiv:2204.09631 (arXiv:2204.09631v1), https://arxiv.org/abs/2204.09631. Original paper
copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2204_09631.Problem
import TauCeti.Geometry.Convex.Cone.FiniteDuality

/-!
# Consistency Restoration Penalty Subproblem and Combined Trajectory Semantics

Formalizes the consistency-restoration penalty subproblems (nonsmooth $\ell_1$ and slack-variable
QP formulations), KKT optimality equivalence, residual sign and active/violated constraint sets,
Lagrange multiplier bounds, penalized predicted decrease, restoration line search, and combined
bundle-restoration trajectory semantics from `arXiv:2204.09631v1` under standard Lean axioms.

## Main declarations
- `linConstraintResidual`, `nonsmoothPenaltyModel`, `IsNonsmoothPenaltySubproblemOpt`,
  `penaltyQuadModel`, `IsPenaltySubproblemFeasible`, `IsPenaltySubproblemOpt`,
  `isPenaltySubproblemFeasible_zero`, `IsPenaltySubproblemOpt.nonsmoothOpt_and_slacks`,
  `existsUnique_isPenaltySubproblemOpt`, `IsPenaltySubproblemKKT`,
  `isPenaltySubproblemOpt_iff_exists_kkt`, `isClarkeKKTPoint_of_penaltySubproblemOpt_zero`.
- `penaltySign`, `penaltyActiveSet`, `penaltyViolatedSet`,
  `IsPenaltySubproblemKKT.vk_mul_wk_eq_zero`, `IsPenaltySubproblemKKT.lam_mem_Icc`,
  `IsPenaltySubproblemKKT.lam_eq_penaltySign_mul_of_mem_violatedSet`,
  `IsPenaltySubproblemKKT.violatedSet_nonempty_and_norm_lam_eq_of_inconsistent`,
  `penaltyPredChange`, `penaltyPredChange_nonneg`, `IsPenaltyLineSearchStep`,
  `CombinedBundleThresholds`, `CombinedBundleTrajectory`, `activePenalty`, `IsCombinedBundleRun`,
  `UsesStrictInconsistencyTrigger`, `IsCombinedBundleRun.x_mem_zeroBox`,
  `IsCombinedBundleRun.monotone_activePenalty`, `BundleTrajectory.toCombined`,
  `IsBundleRun.toCombinedBundleRun`.

## Source correspondence
Anchored to `arXiv:2204.09631v1`, `Sections_journal/Algorithm2.tex` (under standard Lean axioms):
Section 3.3, Eq. (3.47), Eq. (3.48), Eq. (3.49), Eq. (3.50), Eq. (3.51), Eq. (3.52), Eq. (3.53),
Lemma 3.10, Eq. (3.54), Eq. (3.55) (via `bundleL1Merit P πk`), Eq. (3.56), and Algorithm 2.

## Formalization notes
None.
-/

public section
open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff NNReal

namespace Papers.arxiv_2204_09631
open Optimization VariationalAnalysis

/-! ### 1. Nonsmooth and Quadratic-Programming Penalty Subproblems -/
section PenaltySubproblem
variable {n m : ℕ}
section PenaltyDefs
variable (P : BoxEqProblem n m) (xk : EuclideanSpace ℝ (Fin n)) (gk : EuclideanSpace ℝ (Fin n))
  (αk πk : ℝ) (d dk : EuclideanSpace ℝ (Fin n)) (v w vk wk : Fin m → ℝ)
/-- Linearized equality-constraint residual vector `j ↦ c_j(xk) + ⟪∇ c_j(xk), d⟫` at `(xk, d)`. -/
noncomputable def linConstraintResidual : Fin m → ℝ :=
  fun j ↦ P.c xk j + ⟪∇ (fun z ↦ P.c z j) xk, d⟫_ℝ
theorem linConstraintResidual_def :
    linConstraintResidual P xk d = fun j ↦ P.c xk j + ⟪∇ (fun z ↦ P.c z j) xk, d⟫_ℝ := by rfl
@[simp, grind =] theorem linConstraintResidual_apply (j : Fin m) :
    linConstraintResidual P xk d j = P.c xk j + ⟪∇ (fun z ↦ P.c z j) xk, d⟫_ℝ := by rfl
@[simp] theorem linConstraintResidual_zero : linConstraintResidual P xk 0 = P.c xk := by ext j; simp
/-- Nonsmooth $\ell_1$-penalized quadratic model of the consistency-restoration subproblem. -/
noncomputable def nonsmoothPenaltyModel : ℝ :=
  bundleQuadModel (P.r xk) gk αk d +
    πk * PaperLib.Matrix.vecL1Norm (linConstraintResidual P xk d)
theorem nonsmoothPenaltyModel_def : nonsmoothPenaltyModel P xk gk αk πk d =
    bundleQuadModel (P.r xk) gk αk d +
      πk * PaperLib.Matrix.vecL1Norm (linConstraintResidual P xk d) := by
  rfl
@[simp, grind =] theorem nonsmoothPenaltyModel_apply : nonsmoothPenaltyModel P xk gk αk πk d =
    bundleQuadModel (P.r xk) gk αk d +
      πk * PaperLib.Matrix.vecL1Norm (linConstraintResidual P xk d) := by
  rfl
theorem nonsmoothPenaltyModel_zero :
    nonsmoothPenaltyModel P xk gk αk πk 0 = bundleL1Merit P πk xk := by simp
/-- Global primal optimality predicate for the nonsmooth $\ell_1$-penalized subproblem. -/
def IsNonsmoothPenaltySubproblemOpt : Prop := (∀ i, -xk i ≤ dk i ∧ dk i ≤ P.xUpper i - xk i) ∧
  ∀ d', (∀ i, -xk i ≤ d' i ∧ d' i ≤ P.xUpper i - xk i) →
    nonsmoothPenaltyModel P xk gk αk πk dk ≤ nonsmoothPenaltyModel P xk gk αk πk d'
theorem isNonsmoothPenaltySubproblemOpt_def : IsNonsmoothPenaltySubproblemOpt P xk gk αk πk dk =
    ((∀ i, -xk i ≤ dk i ∧ dk i ≤ P.xUpper i - xk i) ∧
      ∀ d', (∀ i, -xk i ≤ d' i ∧ d' i ≤ P.xUpper i - xk i) →
        nonsmoothPenaltyModel P xk gk αk πk dk ≤ nonsmoothPenaltyModel P xk gk αk πk d') := by rfl
@[grind =] theorem isNonsmoothPenaltySubproblemOpt_iff :
    IsNonsmoothPenaltySubproblemOpt P xk gk αk πk dk ↔
      (∀ i, -xk i ≤ dk i ∧ dk i ≤ P.xUpper i - xk i) ∧
        ∀ d', (∀ i, -xk i ≤ d' i ∧ d' i ≤ P.xUpper i - xk i) →
          nonsmoothPenaltyModel P xk gk αk πk dk ≤ nonsmoothPenaltyModel P xk gk αk πk d' := by rfl
/-- Smooth slack-variable quadratic penalty objective. -/
noncomputable def penaltyQuadModel : ℝ :=
  bundleQuadModel (P.r xk) gk αk d + πk * ∑ j : Fin m, (v j + w j)
theorem penaltyQuadModel_def : penaltyQuadModel P xk gk αk πk d v w =
    bundleQuadModel (P.r xk) gk αk d + πk * ∑ j : Fin m, (v j + w j) := by rfl
@[simp, grind =] theorem penaltyQuadModel_apply : penaltyQuadModel P xk gk αk πk d v w =
    bundleQuadModel (P.r xk) gk αk d + πk * ∑ j : Fin m, (v j + w j) := by rfl
/-- Primal feasibility predicate for the slack-variable quadratic penalty subproblem. -/
def IsPenaltySubproblemFeasible : Prop := (∀ j, linConstraintResidual P xk d j = v j - w j) ∧
  (∀ i, -xk i ≤ d i ∧ d i ≤ P.xUpper i - xk i) ∧ (∀ j, 0 ≤ v j ∧ 0 ≤ w j)
theorem isPenaltySubproblemFeasible_def : IsPenaltySubproblemFeasible P xk d v w =
    ((∀ j, linConstraintResidual P xk d j = v j - w j) ∧
      (∀ i, -xk i ≤ d i ∧ d i ≤ P.xUpper i - xk i) ∧ (∀ j, 0 ≤ v j ∧ 0 ≤ w j)) := by rfl
@[grind =] theorem isPenaltySubproblemFeasible_iff : IsPenaltySubproblemFeasible P xk d v w ↔
    (∀ j, linConstraintResidual P xk d j = v j - w j) ∧
      (∀ i, -xk i ≤ d i ∧ d i ≤ P.xUpper i - xk i) ∧ (∀ j, 0 ≤ v j ∧ 0 ≤ w j) := by rfl
/-- Global primal optimality predicate for the slack-variable quadratic penalty subproblem. -/
def IsPenaltySubproblemOpt : Prop := IsPenaltySubproblemFeasible P xk dk vk wk ∧ ∀ d' v' w',
  IsPenaltySubproblemFeasible P xk d' v' w' →
    penaltyQuadModel P xk gk αk πk dk vk wk ≤ penaltyQuadModel P xk gk αk πk d' v' w'
theorem isPenaltySubproblemOpt_def : IsPenaltySubproblemOpt P xk gk αk πk dk vk wk =
    (IsPenaltySubproblemFeasible P xk dk vk wk ∧ ∀ d' v' w',
      IsPenaltySubproblemFeasible P xk d' v' w' →
        penaltyQuadModel P xk gk αk πk dk vk wk ≤ penaltyQuadModel P xk gk αk πk d' v' w') := by rfl
@[grind =] theorem isPenaltySubproblemOpt_iff :
    IsPenaltySubproblemOpt P xk gk αk πk dk vk wk ↔ IsPenaltySubproblemFeasible P xk dk vk wk ∧
      ∀ d' v' w', IsPenaltySubproblemFeasible P xk d' v' w' →
        penaltyQuadModel P xk gk αk πk dk vk wk ≤ penaltyQuadModel P xk gk αk πk d' v' w' := by rfl
end PenaltyDefs
private lemma max_zero_decomp (r : ℝ) :
    r = max r 0 - max (-r) 0 ∧ max r 0 + max (-r) 0 = |r| ∧ max r 0 * max (-r) 0 = 0 := by
  rcases le_total 0 r with hr | hr
  · rw [max_eq_left hr, max_eq_right (neg_nonpos.2 hr), abs_of_nonneg hr]
    exact ⟨by ring, by ring, mul_zero _⟩
  · rw [max_eq_right hr, max_eq_left (neg_nonneg.2 hr), abs_of_nonpos hr]
    exact ⟨by ring, by ring, zero_mul _⟩
private lemma abs_le_add_and_eq_max_of_sub_eq {r v w : ℝ} (heq : r = v - w) (hv : 0 ≤ v)
    (hw : 0 ≤ w) : |r| ≤ v + w ∧ (v + w = |r| → v = max r 0 ∧ w = max (-r) 0 ∧ v * w = 0) := by
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, fun hsum ↦ ?_⟩; rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr] at hsum; have hw0 : w = 0 := by linarith
    rw [max_eq_left hr, max_eq_right (neg_nonpos.2 hr), hw0, show v = r by linarith, mul_zero]
    exact ⟨rfl, rfl, rfl⟩
  · rw [abs_of_nonpos hr] at hsum; have hv0 : v = 0 := by linarith
    rw [max_eq_right hr, max_eq_left (neg_nonneg.2 hr), hv0, show w = -r by linarith, zero_mul]
    exact ⟨rfl, rfl, rfl⟩
theorem isPenaltySubproblemFeasible_canonicalSlack (P : BoxEqProblem n m)
    {xk d : EuclideanSpace ℝ (Fin n)} (hd : ∀ i, -xk i ≤ d i ∧ d i ≤ P.xUpper i - xk i) :
    IsPenaltySubproblemFeasible P xk d (fun j ↦ max (linConstraintResidual P xk d j) 0)
      (fun j ↦ max (-linConstraintResidual P xk d j) 0) :=
  ⟨fun _ ↦ (max_zero_decomp _).1, hd, fun _ ↦ ⟨le_max_right _ _, le_max_right _ _⟩⟩
/-- Unconditional feasibility of the penalty QP at `d = 0` when `xk ∈ zeroBox P.xUpper`. -/
theorem isPenaltySubproblemFeasible_zero (P : BoxEqProblem n m) {xk : EuclideanSpace ℝ (Fin n)}
    (hxk : xk ∈ zeroBox P.xUpper) :
    IsPenaltySubproblemFeasible P xk 0 (fun j ↦ max (P.c xk j) 0) (fun j ↦ max (-P.c xk j) 0) := by
  simpa using isPenaltySubproblemFeasible_canonicalSlack P (xk := xk) (d := 0) fun i ↦ by
    have h := (mem_zeroBox_iff.1 hxk) i
    simp only [PiLp.zero_apply]; exact ⟨by linarith, by linarith⟩
section PenaltyOptProps
variable {P : BoxEqProblem n m} {xk gk d₁ d₂ dk : EuclideanSpace ℝ (Fin n)} {αk πk : ℝ}
  {vk wk : Fin m → ℝ}
/-- Equivalence of slack-QP optimality with nonsmooth optimality and canonical slacks (`0 < πk`). -/
theorem IsPenaltySubproblemOpt.nonsmoothOpt_and_slacks
    (hopt : IsPenaltySubproblemOpt P xk gk αk πk dk vk wk) (hπ : 0 < πk) :
    IsNonsmoothPenaltySubproblemOpt P xk gk αk πk dk ∧
      (∀ j, vk j = max (linConstraintResidual P xk dk j) 0) ∧
      (∀ j, wk j = max (-linConstraintResidual P xk dk j) 0) ∧ (∀ j, vk j * wk j = 0) := by
  have hle_sum : ∑ j : Fin m, (vk j + wk j) ≤ ∑ j : Fin m, |linConstraintResidual P xk dk j| := by
    have h1 := hopt.2 dk _ _ (isPenaltySubproblemFeasible_canonicalSlack P hopt.1.2.1)
    simp only [penaltyQuadModel_apply, (max_zero_decomp _).2.1] at h1; nlinarith
  have hge : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      |linConstraintResidual P xk dk j| ≤ vk j + wk j := fun j _ ↦
    (abs_le_add_and_eq_max_of_sub_eq (hopt.1.1 j) (hopt.1.2.2 j).1 (hopt.1.2.2 j).2).1
  have hsum_eq :
      ∑ j : Fin m, (vk j + wk j) = PaperLib.Matrix.vecL1Norm (linConstraintResidual P xk dk) :=
    le_antisymm hle_sum (Finset.sum_le_sum hge)
  have hslack : ∀ j, vk j = max (linConstraintResidual P xk dk j) 0 ∧
      wk j = max (-linConstraintResidual P xk dk j) 0 ∧ vk j * wk j = 0 := fun j ↦
    (abs_le_add_and_eq_max_of_sub_eq (hopt.1.1 j) (hopt.1.2.2 j).1 (hopt.1.2.2 j).2).2
      (((Finset.sum_eq_sum_iff_of_le hge).1 hsum_eq.symm j (Finset.mem_univ j)).symm)
  refine ⟨⟨hopt.1.2.1, fun d hd ↦ ?_⟩, fun j ↦ (hslack j).1, fun j ↦ (hslack j).2.1,
    fun j ↦ (hslack j).2.2⟩
  simpa only [penaltyQuadModel_apply, nonsmoothPenaltyModel_apply, hsum_eq,
    (max_zero_decomp _).2.1, PaperLib.Matrix.vecL1Norm_def] using
      hopt.2 d _ _ (isPenaltySubproblemFeasible_canonicalSlack P hd)
theorem IsPenaltySubproblemOpt.isNonsmoothPenaltySubproblemOpt
    (hopt : IsPenaltySubproblemOpt P xk gk αk πk dk vk wk) (hπ : 0 < πk) :
    IsNonsmoothPenaltySubproblemOpt P xk gk αk πk dk := (hopt.nonsmoothOpt_and_slacks hπ).1
theorem isPenaltySubproblemOpt_of_isNonsmoothPenaltySubproblemOpt
    (hopt : IsNonsmoothPenaltySubproblemOpt P xk gk αk πk dk) (hπ : 0 ≤ πk) :
    IsPenaltySubproblemOpt P xk gk αk πk dk (fun j ↦ max (linConstraintResidual P xk dk j) 0)
      (fun j ↦ max (-linConstraintResidual P xk dk j) 0) := by
  refine ⟨isPenaltySubproblemFeasible_canonicalSlack P hopt.1, fun d v w hfeas ↦ ?_⟩
  have h1 := hopt.2 d hfeas.2.1; simp only [nonsmoothPenaltyModel_apply] at h1
  have h2 : PaperLib.Matrix.vecL1Norm (linConstraintResidual P xk d) ≤ ∑ j : Fin m, (v j + w j) :=
    Finset.sum_le_sum fun j _ ↦
      (abs_le_add_and_eq_max_of_sub_eq (hfeas.1 j) (hfeas.2.2 j).1 (hfeas.2.2 j).2).1
  simp only [penaltyQuadModel_apply, (max_zero_decomp _).2.1, ← PaperLib.Matrix.vecL1Norm_def]
  nlinarith [mul_le_mul_of_nonneg_left h2 hπ]
theorem eq_of_isNonsmoothPenaltySubproblemOpt (hα : 0 < αk) (hπ : 0 ≤ πk)
    (hd₁ : IsNonsmoothPenaltySubproblemOpt P xk gk αk πk d₁)
    (hd₂ : IsNonsmoothPenaltySubproblemOpt P xk gk αk πk d₂) : d₁ = d₂ := by
  by_contra hne; let dm : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • d₁ + (1 / 2 : ℝ) • d₂
  have hdm_box : ∀ i, -xk i ≤ dm i ∧ dm i ≤ P.xUpper i - xk i := fun i ↦ by
    simp only [dm, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by linarith [(hd₁.1 i).1, (hd₂.1 i).1], by linarith [(hd₁.1 i).2, (hd₂.1 i).2]⟩
  have hquad : bundleQuadModel (P.r xk) gk αk dm = (1 / 2 : ℝ) * bundleQuadModel (P.r xk) gk αk d₁ +
      (1 / 2 : ℝ) * bundleQuadModel (P.r xk) gk αk d₂ - (1 / 8 : ℝ) * αk * ‖d₁ - d₂‖ ^ 2 := by
    simp only [bundleQuadModel_apply, dm, inner_add_right, inner_smul_right, ← smul_add, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow, norm_add_sq_real,
      norm_sub_sq_real]; ring
  have hl1 : PaperLib.Matrix.vecL1Norm (linConstraintResidual P xk dm) ≤
      (1 / 2 : ℝ) * PaperLib.Matrix.vecL1Norm (linConstraintResidual P xk d₁) +
        (1 / 2 : ℝ) * PaperLib.Matrix.vecL1Norm (linConstraintResidual P xk d₂) := by
    simp only [PaperLib.Matrix.vecL1Norm_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [show linConstraintResidual P xk dm j = (1 / 2 : ℝ) * linConstraintResidual P xk d₁ j +
        (1 / 2 : ℝ) * linConstraintResidual P xk d₂ j by
      simp only [dm, linConstraintResidual_apply, inner_add_right, inner_smul_right]; ring]
    exact (abs_add_le _ _).trans_eq (by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)])
  have hpos : 0 < (1 / 8 : ℝ) * αk * ‖d₁ - d₂‖ ^ 2 := by
    have : 0 < ‖d₁ - d₂‖ := norm_pos_iff.2 (sub_ne_zero.2 hne); positivity
  have hle₁ := hd₁.2 dm hdm_box; have heq := le_antisymm (hd₁.2 d₂ hd₂.1) (hd₂.2 d₁ hd₁.1)
  simp only [nonsmoothPenaltyModel_apply] at hle₁ heq; nlinarith [mul_le_mul_of_nonneg_left hl1 hπ]
end PenaltyOptProps
/-- Unique solvability of the slack-variable penalty QP for `0 < αk`, `0 < πk`, `xk ∈ zeroBox`. -/
theorem existsUnique_isPenaltySubproblemOpt (P : BoxEqProblem n m)
    (xk gk : EuclideanSpace ℝ (Fin n)) {αk πk : ℝ} (hα : 0 < αk) (hπ : 0 < πk)
    (hxk : xk ∈ zeroBox P.xUpper) :
    ∃! p : EuclideanSpace ℝ (Fin n) × (Fin m → ℝ) × (Fin m → ℝ),
      IsPenaltySubproblemOpt P xk gk αk πk p.1 p.2.1 p.2.2 := by
  let B : Set (EuclideanSpace ℝ (Fin n)) :=
    EuclideanSpace.box (fun i ↦ -xk i) (fun i ↦ P.xUpper i - xk i)
  have h0B : (0 : EuclideanSpace ℝ (Fin n)) ∈ B := EuclideanSpace.mem_box.2 fun i ↦ by
    have h := (mem_zeroBox_iff.1 hxk) i
    simp only [PiLp.zero_apply]; exact ⟨by linarith, by linarith⟩
  have hsum_cont : ∀ s : Finset (Fin m),
      Continuous fun d : EuclideanSpace ℝ (Fin n) ↦ ∑ j ∈ s, |linConstraintResidual P xk d j| :=
    fun s ↦ Finset.induction_on s (by simpa using continuous_const) fun j s hj ih ↦ by
      rw [show (fun d ↦ ∑ k ∈ insert j s, |linConstraintResidual P xk d k|) =
          fun d ↦ |linConstraintResidual P xk d j| + ∑ k ∈ s, |linConstraintResidual P xk d k| from
        funext fun _ ↦ Finset.sum_insert hj]
      exact ((continuous_const.add (continuous_const.inner continuous_id)).abs).add ih
  have hcont : Continuous (nonsmoothPenaltyModel P xk gk αk πk) := by
    have heq : nonsmoothPenaltyModel P xk gk αk πk = fun d ↦
        (P.r xk + ⟪gk, d⟫_ℝ + (1 / 2 : ℝ) * αk * ‖d‖ ^ 2) +
          πk * ∑ j : Fin m, |linConstraintResidual P xk d j| := by
      ext d
      simp [nonsmoothPenaltyModel_apply, bundleQuadModel_apply, PaperLib.Matrix.vecL1Norm_def]
    rw [heq]
    exact ((continuous_const.add (continuous_const.inner continuous_id)).add
      (continuous_const.mul (continuous_norm.pow 2))).add (continuous_const.mul (hsum_cont _))
  obtain ⟨dk, hdkB, hmin⟩ :=
    (EuclideanSpace.isCompact_box (fun i ↦ -xk i) (fun i ↦ P.xUpper i - xk i)).exists_isMinOn
      ⟨0, h0B⟩ hcont.continuousOn
  have hns : IsNonsmoothPenaltySubproblemOpt P xk gk αk πk dk :=
    ⟨fun i ↦ EuclideanSpace.mem_box.1 hdkB i,
      fun d hd ↦ hmin (EuclideanSpace.mem_box.2 fun i ↦ hd i)⟩
  refine ⟨(dk, fun j ↦ max (linConstraintResidual P xk dk j) 0,
      fun j ↦ max (-linConstraintResidual P xk dk j) 0),
    isPenaltySubproblemOpt_of_isNonsmoothPenaltySubproblemOpt hns hπ.le, ?_⟩
  rintro ⟨d', v', w'⟩ hopt'; obtain ⟨hns', hv', hw', _⟩ := hopt'.nonsmoothOpt_and_slacks hπ
  have hd_eq : d' = dk := eq_of_isNonsmoothPenaltySubproblemOpt hα hπ.le hns' hns
  subst hd_eq; exact Prod.ext rfl (Prod.ext (funext hv') (funext hw'))
end PenaltySubproblem

/-! ### 2. Penalty Subproblem KKT System and Exact Optimality Equivalence -/
section PenaltyKKT
variable {n m : ℕ}
section KKTDef
variable (P : BoxEqProblem n m) (xk gk dk : EuclideanSpace ℝ (Fin n)) (vk wk : Fin m → ℝ)
  (αk πk : ℝ) (lam : Fin m → ℝ) (zetaL zetaU : EuclideanSpace ℝ (Fin n)) (p q : Fin m → ℝ)
/-- First-order Karush–Kuhn–Tucker optimality system for the slack-variable penalty subproblem. -/
def IsPenaltySubproblemKKT : Prop :=
  gk + αk • dk + (∑ j : Fin m, lam j • ∇ (fun z ↦ P.c z j) xk) - zetaL + zetaU = 0 ∧
    (∀ j, lam j * (P.c xk j + ⟪∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ - vk j + wk j) = 0) ∧
    (∀ j, P.c xk j + ⟪∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ - vk j + wk j = 0) ∧
    (∀ i, zetaU i * (dk i - (P.xUpper i - xk i)) = 0) ∧ (∀ i, zetaL i * (dk i - (-xk i)) = 0) ∧
    (∀ i, 0 ≤ zetaU i ∧ 0 ≤ zetaL i ∧ 0 ≤ dk i + xk i ∧ 0 ≤ P.xUpper i - xk i - dk i) ∧
    (∀ j, πk - lam j - p j = 0) ∧ (∀ j, πk + lam j - q j = 0) ∧
    (∀ j, p j * vk j = 0 ∧ q j * wk j = 0) ∧ (∀ j, 0 ≤ vk j ∧ 0 ≤ wk j ∧ 0 ≤ p j ∧ 0 ≤ q j)
theorem isPenaltySubproblemKKT_def :
    IsPenaltySubproblemKKT P xk gk dk vk wk αk πk lam zetaL zetaU p q =
      (gk + αk • dk + (∑ j : Fin m, lam j • ∇ (fun z ↦ P.c z j) xk) - zetaL + zetaU = 0 ∧
        (∀ j, lam j * (P.c xk j + ⟪∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ - vk j + wk j) = 0) ∧
        (∀ j, P.c xk j + ⟪∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ - vk j + wk j = 0) ∧
        (∀ i, zetaU i * (dk i - (P.xUpper i - xk i)) = 0) ∧ (∀ i, zetaL i * (dk i - (-xk i)) = 0) ∧
        (∀ i, 0 ≤ zetaU i ∧ 0 ≤ zetaL i ∧ 0 ≤ dk i + xk i ∧ 0 ≤ P.xUpper i - xk i - dk i) ∧
        (∀ j, πk - lam j - p j = 0) ∧ (∀ j, πk + lam j - q j = 0) ∧
        (∀ j, p j * vk j = 0 ∧ q j * wk j = 0) ∧
        (∀ j, 0 ≤ vk j ∧ 0 ≤ wk j ∧ 0 ≤ p j ∧ 0 ≤ q j)) := by rfl
@[grind =] theorem isPenaltySubproblemKKT_iff :
    IsPenaltySubproblemKKT P xk gk dk vk wk αk πk lam zetaL zetaU p q ↔
      gk + αk • dk + (∑ j : Fin m, lam j • ∇ (fun z ↦ P.c z j) xk) - zetaL + zetaU = 0 ∧
        (∀ j, lam j * (P.c xk j + ⟪∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ - vk j + wk j) = 0) ∧
        (∀ j, P.c xk j + ⟪∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ - vk j + wk j = 0) ∧
        (∀ i, zetaU i * (dk i - (P.xUpper i - xk i)) = 0) ∧ (∀ i, zetaL i * (dk i - (-xk i)) = 0) ∧
        (∀ i, 0 ≤ zetaU i ∧ 0 ≤ zetaL i ∧ 0 ≤ dk i + xk i ∧ 0 ≤ P.xUpper i - xk i - dk i) ∧
        (∀ j, πk - lam j - p j = 0) ∧ (∀ j, πk + lam j - q j = 0) ∧
        (∀ j, p j * vk j = 0 ∧ q j * wk j = 0) ∧
        (∀ j, 0 ≤ vk j ∧ 0 ≤ wk j ∧ 0 ≤ p j ∧ 0 ≤ q j) := by rfl
end KKTDef
private lemma exists_pos_step_nonneg {ι : Type*} [Finite ι] {a u : ι → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hu : ∀ k, a k = 0 → 0 ≤ u k) : ∃ t₀ > 0, ∀ t, 0 ≤ t → t ≤ t₀ → ∀ k, 0 ≤ a k + t * u k := by
  let _ := Fintype.ofFinite ι; let s : ι → ℝ := fun k ↦ if a k = 0 then 1 else a k / (|u k| + 1)
  have hs : ∀ k, 0 < s k := fun k ↦ by
    dsimp only [s]; split_ifs with h0
    exacts [one_pos, div_pos (lt_of_le_of_ne (ha k) (Ne.symm h0)) (by positivity)]
  refine ⟨if h : (Finset.univ : Finset ι).Nonempty then Finset.univ.inf' h s else 1,
    by split_ifs with h; exacts [(Finset.lt_inf'_iff _).2 fun k _ ↦ hs k, one_pos],
    fun t ht0 ht k ↦ ?_⟩
  have htk : t ≤ s k := ht.trans (by
    split_ifs with h
    exacts [Finset.inf'_le s (Finset.mem_univ k), absurd ⟨k, Finset.mem_univ k⟩ h])
  dsimp only [s] at htk; split_ifs at htk with h0
  · rw [h0, zero_add]; exact mul_nonneg ht0 (hu k h0)
  · have hpos : 0 < |u k| + 1 := by positivity
    have h1 := (mul_le_mul_of_nonneg_right htk hpos.le).trans_eq (div_mul_cancel₀ _ hpos.ne')
    nlinarith [neg_abs_le (u k)]
section KKTProps
variable {P : BoxEqProblem n m} {xk gk dk : EuclideanSpace ℝ (Fin n)} {vk wk : Fin m → ℝ}
  {αk πk : ℝ} {lam : Fin m → ℝ} {zetaL zetaU : EuclideanSpace ℝ (Fin n)} {p q : Fin m → ℝ}
theorem IsPenaltySubproblemKKT.feasible
    (hkkt : IsPenaltySubproblemKKT P xk gk dk vk wk αk πk lam zetaL zetaU p q) :
    IsPenaltySubproblemFeasible P xk dk vk wk :=
  ⟨fun j ↦ by rw [linConstraintResidual_apply]; linarith [hkkt.2.2.1 j],
    fun i ↦ ⟨by linarith [(hkkt.2.2.2.2.2.1 i).2.2.1], by linarith [(hkkt.2.2.2.2.2.1 i).2.2.2]⟩,
    fun j ↦ ⟨(hkkt.2.2.2.2.2.2.2.2.2 j).1, (hkkt.2.2.2.2.2.2.2.2.2 j).2.1⟩⟩
/-- **KKT sufficiency**: when `0 ≤ αk`, any `IsPenaltySubproblemKKT` tuple is globally optimal. -/
theorem isPenaltySubproblemOpt_of_isPenaltySubproblemKKT (hα : 0 ≤ αk)
    (hkkt : IsPenaltySubproblemKKT P xk gk dk vk wk αk πk lam zetaL zetaU p q) :
    IsPenaltySubproblemOpt P xk gk αk πk dk vk wk := by
  refine ⟨hkkt.feasible, fun d v w hfeas ↦ ?_⟩
  have hstat : gk + αk • dk = -(∑ j : Fin m, lam j • ∇ (fun z ↦ P.c z j) xk) + (zetaL - zetaU) := by
    rw [← sub_eq_zero, ← hkkt.1]; abel
  have hdiff_quad : bundleQuadModel (P.r xk) gk αk d - bundleQuadModel (P.r xk) gk αk dk =
      ⟪gk + αk • dk, d - dk⟫_ℝ + (1 / 2 : ℝ) * αk * ‖d - dk‖ ^ 2 := by
    rw [bundleQuadModel_apply, bundleQuadModel_apply, inner_add_left, inner_sub_right,
      inner_sub_right, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_sub_sq_real, real_inner_comm dk d]; ring
  have hbox : 0 ≤ ⟪zetaL - zetaU, d - dk⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, PiLp.sub_apply]; refine Finset.sum_nonneg fun i _ ↦ ?_
    have hnn := hkkt.2.2.2.2.2.1 i; have hb := hfeas.2.1 i
    have hL0 : 0 ≤ zetaL i * (d i + xk i) := mul_nonneg hnn.2.1 (by linarith [hb.1])
    have hU0 : 0 ≤ zetaU i * (P.xUpper i - xk i - d i) := mul_nonneg hnn.1 (by linarith [hb.2])
    linarith [hkkt.2.2.2.1 i, hkkt.2.2.2.2.1 i]
  have hslack : 0 ≤ πk * (∑ j : Fin m, (v j + w j) - ∑ j : Fin m, (vk j + wk j)) -
      ∑ j : Fin m, lam j * ⟪∇ (fun z ↦ P.c z j) xk, d - dk⟫_ℝ := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have hres : ⟪∇ (fun z ↦ P.c z j) xk, d - dk⟫_ℝ = (v j - vk j) - (w j - wk j) := by
      have h1 := hfeas.1 j; rw [linConstraintResidual_apply] at h1
      rw [inner_sub_right]; linarith [hkkt.2.2.1 j]
    have hnn := hkkt.2.2.2.2.2.2.2.2.2 j
    rw [hres, show πk * (v j + w j - (vk j + wk j)) - lam j * (v j - vk j - (w j - wk j)) =
      (πk - lam j - p j) * (v j - vk j) + (πk + lam j - q j) * (w j - wk j) +
        (p j * v j - p j * vk j) + (q j * w j - q j * wk j) by ring,
      hkkt.2.2.2.2.2.2.1 j, hkkt.2.2.2.2.2.2.2.1 j, zero_mul, zero_mul,
      (hkkt.2.2.2.2.2.2.2.2.1 j).1, (hkkt.2.2.2.2.2.2.2.2.1 j).2]
    linarith [mul_nonneg hnn.2.2.1 (hfeas.2.2 j).1, mul_nonneg hnn.2.2.2 (hfeas.2.2 j).2]
  have hinner : ⟪gk + αk • dk, d - dk⟫_ℝ =
      -(∑ j : Fin m, lam j * ⟪∇ (fun z ↦ P.c z j) xk, d - dk⟫_ℝ) + ⟪zetaL - zetaU, d - dk⟫_ℝ := by
    rw [hstat, inner_add_left, inner_neg_left, sum_inner]; simp only [real_inner_smul_left]
  have hquad_nn : 0 ≤ (1 / 2 : ℝ) * αk * ‖d - dk‖ ^ 2 := by positivity
  simp only [penaltyQuadModel_apply]; linarith
/-- **KKT necessity**: any primal-slack minimizer admits `IsPenaltySubproblemKKT` multipliers. -/
theorem exists_isPenaltySubproblemKKT_of_isPenaltySubproblemOpt
    (hopt : IsPenaltySubproblemOpt P xk gk αk πk dk vk wk) :
    ∃ (lam : Fin m → ℝ) (zetaL zetaU : EuclideanSpace ℝ (Fin n)) (p q : Fin m → ℝ),
      IsPenaltySubproblemKKT P xk gk dk vk wk αk πk lam zetaL zetaU p q := by
  classical
  let gen : ((Fin m ⊕ Fin m) ⊕ (Fin n ⊕ Fin n) ⊕ (Fin m ⊕ Fin m)) →
      EuclideanSpace ℝ (Fin n) × (Fin m → ℝ) × (Fin m → ℝ) := fun
    | .inl (.inl j) => (-∇ (fun z ↦ P.c z j) xk, Pi.single j 1, -Pi.single j 1)
    | .inl (.inr j) => (∇ (fun z ↦ P.c z j) xk, -Pi.single j 1, Pi.single j 1)
    | .inr (.inl (.inl i)) => if dk i = -xk i then (EuclideanSpace.single i 1, 0, 0) else (0, 0, 0)
    | .inr (.inl (.inr i)) =>
        if dk i = P.xUpper i - xk i then (-EuclideanSpace.single i 1, 0, 0) else (0, 0, 0)
    | .inr (.inr (.inl j)) => if vk j = 0 then (0, Pi.single j 1, 0) else (0, 0, 0)
    | .inr (.inr (.inr j)) => if wk j = 0 then (0, 0, Pi.single j 1) else (0, 0, 0)
  have hCFG : (PointedCone.hull ℝ (Set.range gen)).FG := Submodule.fg_span (Set.finite_range gen)
  have hmemC : (gk + αk • dk, fun _ ↦ πk, fun _ ↦ πk) ∈ PointedCone.hull ℝ (Set.range gen) := by
    rw [← hCFG.cone_dual_dual_flip_id]; intro φ hφ
    have hφ_nn : ∀ idx, 0 ≤ φ (gen idx) := fun idx ↦ hφ (PointedCone.subset_hull ⟨idx, rfl⟩)
    let φE := φ.comp (LinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) _)
    let z : EuclideanSpace ℝ (Fin n) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm φE.toContinuousLinearMap
    let zv : Fin m → ℝ := fun j ↦ φ (0, Pi.single j 1, 0)
    let zw : Fin m → ℝ := fun j ↦ φ (0, 0, Pi.single j 1)
    have hφE : ∀ d, φ (d, 0, 0) = ⟪z, d⟫_ℝ := fun d ↦ by
      have h1 : (InnerProductSpace.toDual ℝ _) z d = φE.toContinuousLinearMap d := by simp [z]
      exact h1.symm
    have hφ_eq : ∀ d (v w : Fin m → ℝ),
        φ (d, v, w) = ⟪z, d⟫_ℝ + (∑ j : Fin m, v j * zv j) + ∑ j : Fin m, w j * zw j := by
      intro d v w; let z0 : EuclideanSpace ℝ (Fin n) := 0
      have hsplit : (d, v, w) = (d, 0, 0) +
          (∑ j : Fin m, v j • (z0, Pi.single j (1 : ℝ), (0 : Fin m → ℝ))) +
          ∑ j : Fin m, w j • (z0, (0 : Fin m → ℝ), Pi.single j (1 : ℝ)) := by
        refine Prod.ext (by simp [Prod.fst_sum, z0]) (Prod.ext ?_ ?_) <;>
          (ext k; simp [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Pi.single_apply])
      rw [hsplit, map_add, map_add, hφE, map_sum, map_sum]
      simp only [map_smul, smul_eq_mul, zv, zw, z0]
    have hz_eq : ∀ j : Fin m, ⟪∇ (fun z ↦ P.c z j) xk, z⟫_ℝ = zv j - zw j := fun j ↦ by
      have h1 := hφ_nn (.inl (.inl j)); have h2 := hφ_nn (.inl (.inr j))
      simp only [gen, hφ_eq, inner_neg_right, Pi.neg_apply, Pi.single_apply, ite_mul, one_mul,
        zero_mul, neg_mul, neg_ite, neg_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        at h1 h2; rw [real_inner_comm]; linarith
    obtain ⟨t₀, ht₀_pos, ht₀⟩ := exists_pos_step_nonneg
      (a := Sum.elim (Sum.elim (fun i ↦ dk i + xk i) (fun i ↦ P.xUpper i - xk i - dk i))
        (Sum.elim vk wk))
      (u := Sum.elim (Sum.elim (fun i ↦ z i) (fun i ↦ -z i)) (Sum.elim zv zw))
      (by rintro ((i | i) | (j | j)) <;> simp only [Sum.elim_inl, Sum.elim_inr]
          · linarith [(hopt.1.2.1 i).1]
          · linarith [(hopt.1.2.1 i).2]
          · exact (hopt.1.2.2 j).1
          · exact (hopt.1.2.2 j).2)
      (by rintro ((i | i) | (j | j)) <;> intro h0 <;> simp only [Sum.elim_inl, Sum.elim_inr] at h0
          · have h1 := hφ_nn (.inr (.inl (.inl i))); have hdk : dk i = -xk i := by linarith
            dsimp only [gen] at h1; simp only [hdk, ↓reduceIte, hφE] at h1
            rw [EuclideanSpace.inner_single_right] at h1; simpa using h1
          · have h1 := hφ_nn (.inr (.inl (.inr i)))
            have hdk : dk i = P.xUpper i - xk i := by linarith
            dsimp only [gen] at h1; simp only [hdk, ↓reduceIte, hφE, inner_neg_right] at h1
            rw [EuclideanSpace.inner_single_right] at h1; simpa using h1
          · have h1 := hφ_nn (.inr (.inr (.inl j))); dsimp only [gen] at h1; simpa [h0, zv] using h1
          · have h1 := hφ_nn (.inr (.inr (.inr j))); dsimp only [gen] at h1
            simpa [h0, zw] using h1)
    let D : ℝ := ⟪gk + αk • dk, z⟫_ℝ + πk * ∑ j : Fin m, (zv j + zw j)
    have hD_nn : 0 ≤ D := by
      by_contra! hD_neg
      let Q : ℝ := (1 / 2 : ℝ) * |αk| * ‖z‖ ^ 2 + 1; have hQ_pos : 0 < Q := by positivity
      let t : ℝ := min t₀ ((-D) / (2 * Q))
      have ht_pos : 0 < t := lt_min ht₀_pos (div_pos (neg_pos.2 hD_neg) (by positivity))
      have hstep := ht₀ t ht_pos.le (min_le_left _ _)
      have hmin_t := hopt.2 (dk + t • z) (vk + t • zv) (wk + t • zw) <| by
        refine ⟨fun j ↦ ?_, fun i ↦ ⟨?_, ?_⟩,
          fun j ↦ ⟨hstep (.inr (.inl j)), hstep (.inr (.inr j))⟩⟩
        · simp only [linConstraintResidual_apply, inner_add_right, inner_smul_right, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, hz_eq j]
          have h0 := hopt.1.1 j; rw [linConstraintResidual_apply] at h0; linarith
        · have h1 := hstep (.inl (.inl i)); change -xk.ofLp i ≤ dk.ofLp i + t * z.ofLp i
          simp only [Sum.elim_inl] at h1; linarith
        · have h1 := hstep (.inl (.inr i))
          change dk.ofLp i + t * z.ofLp i ≤ P.xUpper.ofLp i - xk.ofLp i
          simp only [Sum.elim_inl, Sum.elim_inr] at h1; linarith
      have hpoly : penaltyQuadModel P xk gk αk πk (dk + t • z) (vk + t • zv) (wk + t • zw) -
          penaltyQuadModel P xk gk αk πk dk vk wk = t * (D + (1 / 2 : ℝ) * αk * t * ‖z‖ ^ 2) := by
        simp only [penaltyQuadModel_apply, bundleQuadModel_apply, inner_add_right, inner_add_left,
          inner_smul_right, real_inner_smul_left, norm_add_sq_real, real_inner_comm dk, norm_smul,
          Real.norm_of_nonneg ht_pos.le, mul_pow, Pi.add_apply, Pi.smul_apply, smul_eq_mul, D]
        rw [show ∑ j : Fin m, (vk j + t * zv j + (wk j + t * zw j)) =
            (∑ j : Fin m, (vk j + wk j)) + t * ∑ j : Fin m, (zv j + zw j) by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
      have htQ : t * Q ≤ (-D) / 2 :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hQ_pos.le).trans_eq
          (by have := hQ_pos.ne'; field_simp)
      have hcurv : (1 / 2 : ℝ) * αk * t * ‖z‖ ^ 2 ≤ (-D) / 2 := by
        have : 0 ≤ (1 / 2 : ℝ) * t * ‖z‖ ^ 2 := by positivity
        dsimp only [Q] at htQ; nlinarith [le_abs_self αk]
      linarith [mul_neg_of_pos_of_neg ht_pos
        (show D + (1 / 2 : ℝ) * αk * t * ‖z‖ ^ 2 < 0 by linarith)]
    rw [LinearMap.id_apply, hφ_eq, real_inner_comm, add_assoc, ← Finset.mul_sum, ← Finset.mul_sum,
      ← mul_add, ← Finset.sum_add_distrib]; exact hD_nn
  obtain ⟨coeff, hcoeff⟩ := (Submodule.mem_span_range_iff_exists_fun (Nonneg ℝ)).mp hmemC
  have hcoeffR : ∑ idx, (coeff idx : ℝ) • gen idx = (gk + αk • dk, fun _ ↦ πk, fun _ ↦ πk) := hcoeff
  let lam : Fin m → ℝ := fun j ↦ (coeff (.inl (.inl j)) : ℝ) - (coeff (.inl (.inr j)) : ℝ)
  let zetaL : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦
    if dk i = -xk i then (coeff (.inr (.inl (.inl i))) : ℝ) else 0
  let zetaU : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦
    if dk i = P.xUpper i - xk i then (coeff (.inr (.inl (.inr i))) : ℝ) else 0
  let p : Fin m → ℝ := fun j ↦ if vk j = 0 then (coeff (.inr (.inr (.inl j))) : ℝ) else 0
  let q : Fin m → ℝ := fun j ↦ if wk j = 0 then (coeff (.inr (.inr (.inr j))) : ℝ) else 0
  have hsingle_sum : ∀ u : Fin n → ℝ,
      ∑ i : Fin n, u i • EuclideanSpace.single i (1 : ℝ) = WithLp.toLp 2 u := fun u ↦ by
    ext k; change (∑ i : Fin n, u i • EuclideanSpace.single i (1 : ℝ)).ofLp k = u k
    rw [WithLp.ofLp_sum]; simp [Finset.sum_apply, Pi.single_apply]
  have hstat_eq : gk + αk • dk + (∑ j : Fin m, lam j • ∇ (fun z ↦ P.c z j) xk) -
      zetaL + zetaU = 0 := by
    have hfst : ∑ idx, (coeff idx : ℝ) • (gen idx).1 = gk + αk • dk := by
      simpa [Prod.fst_sum] using congr_arg Prod.fst hcoeffR
    simp only [Fintype.sum_sum_type] at hfst
    have hlam : (∑ j : Fin m, (coeff (.inl (.inl j)) : ℝ) • -∇ (fun z ↦ P.c z j) xk) +
        (∑ j : Fin m, (coeff (.inl (.inr j)) : ℝ) • ∇ (fun z ↦ P.c z j) xk) =
        -(∑ j : Fin m, lam j • ∇ (fun z ↦ P.c z j) xk) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [lam, sub_smul, smul_neg]; abel
    have hL : ∑ i : Fin n, (coeff (.inr (.inl (.inl i))) : ℝ) • (gen (.inr (.inl (.inl i)))).1 =
        zetaL := by
      dsimp only [zetaL, gen]; rw [← hsingle_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    have hU : ∑ i : Fin n, (coeff (.inr (.inl (.inr i))) : ℝ) • (gen (.inr (.inl (.inr i)))).1 =
        -zetaU := by
      dsimp only [zetaU, gen]; rw [← hsingle_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp [smul_neg]
    have hV0 : ∑ j : Fin m, (coeff (.inr (.inr (.inl j))) : ℝ) • (gen (.inr (.inr (.inl j)))).1 =
        0 := Finset.sum_eq_zero fun _ _ ↦ by dsimp only [gen]; split_ifs <;> simp
    have hW0 : ∑ j : Fin m, (coeff (.inr (.inr (.inr j))) : ℝ) • (gen (.inr (.inr (.inr j)))).1 =
        0 := Finset.sum_eq_zero fun _ _ ↦ by dsimp only [gen]; split_ifs <;> simp
    rw [hlam, hL, hU, hV0, hW0] at hfst; rw [← hfst]; abel
  have hsm (c : Nonneg ℝ) (r : ℝ) : c • r = (c : ℝ) * r := rfl
  have hite (P Q : Prop) [Decidable P] [Decidable Q] (a : ℝ) :
      (if P then if Q then a else 0 else 0) = if Q then if P then a else 0 else 0 := by
    split_ifs <;> rfl
  refine ⟨lam, zetaL, zetaU, p, q, hstat_eq, fun j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_,
    fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ⟨?_, ?_⟩, fun j ↦ ?_⟩
  · have h := hopt.1.1 j; rw [linConstraintResidual_apply] at h
    rw [show P.c xk j + ⟪∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ - vk j + wk j = 0 by linarith, mul_zero]
  · have h := hopt.1.1 j; rw [linConstraintResidual_apply] at h; linarith
  · dsimp only [zetaU]; split_ifs with hU <;> simp [hU]
  · dsimp only [zetaL]; split_ifs with hL <;> simp [hL]
  · refine ⟨by dsimp only [zetaU]; split_ifs; exacts [(coeff _).2, le_rfl],
      by dsimp only [zetaL]; split_ifs; exacts [(coeff _).2, le_rfl],
      by linarith [(hopt.1.2.1 i).1], by linarith [(hopt.1.2.1 i).2]⟩
  · have hj := congr_fun (congr_arg (fun u ↦ u.2.1) hcoeffR) j
    simp [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Fintype.sum_sum_type, gen,
      apply_ite Prod.snd, apply_ite Prod.fst, ite_apply, Pi.single_apply, hsm, hite] at hj
    dsimp only [lam, p]; linarith
  · have hj := congr_fun (congr_arg (fun u ↦ u.2.2) hcoeffR) j
    simp [Prod.snd_sum, Finset.sum_apply, Fintype.sum_sum_type, gen, apply_ite Prod.snd, ite_apply,
      Pi.single_apply, hsm, hite] at hj; dsimp only [lam, q]; linarith
  · dsimp only [p]; split_ifs with hv <;> simp [hv]
  · dsimp only [q]; split_ifs with hw <;> simp [hw]
  · refine ⟨(hopt.1.2.2 j).1, (hopt.1.2.2 j).2,
      by dsimp only [p]; split_ifs; exacts [(coeff _).2, le_rfl],
      by dsimp only [q]; split_ifs; exacts [(coeff _).2, le_rfl]⟩

/-- Exact KKT equivalence for the slack-variable penalty subproblem when `0 ≤ αk`. -/
theorem isPenaltySubproblemOpt_iff_exists_kkt (hα : 0 ≤ αk) :
    IsPenaltySubproblemOpt P xk gk αk πk dk vk wk ↔
      ∃ (lam : Fin m → ℝ) (zetaL zetaU : EuclideanSpace ℝ (Fin n)) (p q : Fin m → ℝ),
        IsPenaltySubproblemKKT P xk gk dk vk wk αk πk lam zetaL zetaU p q :=
  ⟨exists_isPenaltySubproblemKKT_of_isPenaltySubproblemOpt,
    fun ⟨_, _, _, _, _, hkkt⟩ ↦ isPenaltySubproblemOpt_of_isPenaltySubproblemKKT hα hkkt⟩

/-- Finite-step Clarke KKT termination when `dk = 0` and `P.c xk = 0`. -/
theorem isClarkeKKTAt_of_penaltySubproblemKKT_zero (hgk : gk ∈ clarkeGradSubdiff P.r xk)
    (hc : P.c xk = 0) (hkkt : IsPenaltySubproblemKKT P xk gk 0 vk wk αk πk lam zetaL zetaU p q) :
    P.IsClarkeKKTAt xk lam zetaL zetaU := by
  rw [BoxEqProblem.isClarkeKKTAt_iff]
  refine ⟨⟨gk, hgk, by simpa using hkkt.1⟩,
    fun i ↦ by simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hkkt.2.2.2.1 i,
    fun i ↦ by simpa using hkkt.2.2.2.2.1 i, fun j ↦ congr_fun hc j,
    fun j ↦ by simp [congr_fun hc j], fun i ↦ ?_⟩
  have h := hkkt.2.2.2.2.2.1 i; exact ⟨h.2.1, h.1, by simpa using h.2.2.2, by simpa using h.2.2.1⟩

theorem isClarkeKKTPoint_of_penaltySubproblemOpt_zero (hgk : gk ∈ clarkeGradSubdiff P.r xk)
    (hc : P.c xk = 0) (hopt : IsPenaltySubproblemOpt P xk gk αk πk 0 vk wk) :
    P.IsClarkeKKTPoint xk := by
  obtain ⟨lam, zetaL, zetaU, _, _, hkkt⟩ :=
    exists_isPenaltySubproblemKKT_of_isPenaltySubproblemOpt hopt
  exact (P.isClarkeKKTPoint_iff xk).2
    ⟨lam, zetaL, zetaU, isClarkeKKTAt_of_penaltySubproblemKKT_zero hgk hc hkkt⟩
end KKTProps
end PenaltyKKT

/-! ### 3. Residual Sign, Active/Violated Constraint Sets, and Multiplier Bounds -/
section MultiplierCharacterization
variable {n m : ℕ}
section SignAndSets
variable (P : BoxEqProblem n m) (xk d dk : EuclideanSpace ℝ (Fin n)) (j : Fin m)
/-- Coordinatewise sign $\sigma_j^k(d) \in \{-1, 0, 1\}$ of `linConstraintResidual P xk d j`. -/
noncomputable def penaltySign : ℝ :=
  if linConstraintResidual P xk d j < 0 then -1
  else if linConstraintResidual P xk d j = 0 then 0 else 1
theorem penaltySign_def : penaltySign P xk d j =
    if linConstraintResidual P xk d j < 0 then -1
    else if linConstraintResidual P xk d j = 0 then 0 else 1 := by rfl
theorem penaltySign_mul_linConstraintResidual :
    penaltySign P xk d j * linConstraintResidual P xk d j = |linConstraintResidual P xk d j| := by
  rw [penaltySign_def]; by_cases hlt : linConstraintResidual P xk d j < 0
  · simp only [hlt, ↓reduceIte, abs_of_neg hlt]; ring
  · by_cases heq : linConstraintResidual P xk d j = 0
    · rw [heq]; simp
    · simp only [hlt, heq, ↓reduceIte,
        abs_of_pos (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm heq)), one_mul]
theorem abs_penaltySign_le_one : |penaltySign P xk d j| ≤ 1 := by
  rw [penaltySign_def]; split_ifs <;> norm_num
theorem penaltySign_mul_le_abs (s : ℝ) : penaltySign P xk d j * s ≤ |s| :=
  (le_abs_self _).trans <| by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_right (abs_penaltySign_le_one P xk d j)
      (abs_nonneg s)).trans_eq (one_mul _)
/-- Active linearized constraint index set $\{j \mid c_j(x_k) + \nabla c_j(x_k)^T d_k = 0\}$. -/
noncomputable def penaltyActiveSet : Finset (Fin m) :=
  @Finset.filter (Fin m) (fun j ↦ linConstraintResidual P xk dk j = 0)
    (Classical.decPred _) Finset.univ
/-- Violated linearized constraint set $\{j \mid c_j(x_k) + \nabla c_j(x_k)^T d_k \neq 0\}$. -/
noncomputable def penaltyViolatedSet : Finset (Fin m) :=
  @Finset.filter (Fin m) (fun j ↦ linConstraintResidual P xk dk j ≠ 0)
    (Classical.decPred _) Finset.univ
theorem disjoint_penaltyActiveSet_penaltyViolatedSet :
    Disjoint (penaltyActiveSet P xk dk) (penaltyViolatedSet P xk dk) := by
  refine Finset.disjoint_left.2 ?_; simp [penaltyActiveSet, penaltyViolatedSet]
theorem penaltyActiveSet_union_penaltyViolatedSet :
    penaltyActiveSet P xk dk ∪ penaltyViolatedSet P xk dk = Finset.univ := by
  ext k; simp only [Finset.mem_union, penaltyActiveSet, penaltyViolatedSet, Finset.mem_filter,
    Finset.mem_univ, true_and, iff_true]; exact em _
theorem card_penaltyActiveSet_add_card_penaltyViolatedSet :
    (penaltyActiveSet P xk dk).card + (penaltyViolatedSet P xk dk).card = m := by
  rw [← Finset.card_union_of_disjoint (disjoint_penaltyActiveSet_penaltyViolatedSet P xk dk),
    penaltyActiveSet_union_penaltyViolatedSet, Finset.card_univ, Fintype.card_fin]
theorem sum_penaltyActiveSet_add_sum_penaltyViolatedSet (f : Fin m → ℝ) :
    (∑ k ∈ penaltyActiveSet P xk dk, f k) + (∑ k ∈ penaltyViolatedSet P xk dk, f k) =
      ∑ k : Fin m, f k := by
  rw [← Finset.sum_union (disjoint_penaltyActiveSet_penaltyViolatedSet P xk dk),
    penaltyActiveSet_union_penaltyViolatedSet]
end SignAndSets
@[simp, grind =] theorem mem_penaltyActiveSet_iff {P : BoxEqProblem n m}
    {xk dk : EuclideanSpace ℝ (Fin n)} {j : Fin m} :
    j ∈ penaltyActiveSet P xk dk ↔ linConstraintResidual P xk dk j = 0 := by simp [penaltyActiveSet]
@[simp, grind =] theorem mem_penaltyViolatedSet_iff {P : BoxEqProblem n m}
    {xk dk : EuclideanSpace ℝ (Fin n)} {j : Fin m} :
    j ∈ penaltyViolatedSet P xk dk ↔ linConstraintResidual P xk dk j ≠ 0 := by
  simp [penaltyViolatedSet]
namespace IsPenaltySubproblemKKT
variable {P : BoxEqProblem n m} {xk gk dk : EuclideanSpace ℝ (Fin n)} {vk wk : Fin m → ℝ}
  {αk πk : ℝ} {lam : Fin m → ℝ} {zetaL zetaU : EuclideanSpace ℝ (Fin n)} {p q : Fin m → ℝ}
/-- When `0 < πk`, slack complementarity forces `vk j * wk j = 0` for every `j : Fin m`. -/
theorem vk_mul_wk_eq_zero (hkkt : IsPenaltySubproblemKKT P xk gk dk vk wk αk πk lam zetaL zetaU p q)
    (hπ : 0 < πk) (j : Fin m) : vk j * wk j = 0 := by
  by_cases hp0 : p j = 0
  · have hq_pos : q j ≠ 0 := by linarith [hkkt.2.2.2.2.2.2.1 j, hkkt.2.2.2.2.2.2.2.1 j]
    rw [(mul_eq_zero.1 (hkkt.2.2.2.2.2.2.2.2.1 j).2).resolve_left hq_pos, mul_zero]
  · rw [(mul_eq_zero.1 (hkkt.2.2.2.2.2.2.2.2.1 j).1).resolve_left hp0, zero_mul]
/-- Exact multiplier formula `lam j = penaltySign P xk dk j * πk` on `penaltyViolatedSet`. -/
theorem lam_eq_penaltySign_mul_of_mem_violatedSet
    (hkkt : IsPenaltySubproblemKKT P xk gk dk vk wk αk πk lam zetaL zetaU p q) {j : Fin m}
    (hj : j ∈ penaltyViolatedSet P xk dk) : lam j = penaltySign P xk dk j * πk := by
  have hne : linConstraintResidual P xk dk j ≠ 0 := mem_penaltyViolatedSet_iff.1 hj
  have hres := hkkt.2.2.1 j; have hnn := hkkt.2.2.2.2.2.2.2.2.2 j; rw [penaltySign_def]
  by_cases hlt : linConstraintResidual P xk dk j < 0
  · simp only [hlt, ↓reduceIte]; rw [linConstraintResidual_apply] at hlt
    have hq0 := (mul_eq_zero.1 (hkkt.2.2.2.2.2.2.2.2.1 j).2).resolve_right (by linarith [hnn.1])
    linarith [hkkt.2.2.2.2.2.2.2.1 j]
  · simp only [hlt, hne, ↓reduceIte]
    have hgt : 0 < linConstraintResidual P xk dk j := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne)
    rw [linConstraintResidual_apply] at hgt
    have hp0 := (mul_eq_zero.1 (hkkt.2.2.2.2.2.2.2.2.1 j).1).resolve_right (by linarith [hnn.2.1])
    linarith [hkkt.2.2.2.2.2.2.1 j]
/-- Every multiplier coordinate `lam j` lies in `[-πk, πk]`. -/
theorem lam_mem_Icc (hkkt : IsPenaltySubproblemKKT P xk gk dk vk wk αk πk lam zetaL zetaU p q)
    (j : Fin m) : lam j ∈ Set.Icc (-πk) πk :=
  ⟨by linarith [hkkt.2.2.2.2.2.2.2.1 j, (hkkt.2.2.2.2.2.2.2.2.2 j).2.2.2],
   by linarith [hkkt.2.2.2.2.2.2.1 j, (hkkt.2.2.2.2.2.2.2.2.2 j).2.2.1]⟩
theorem norm_lam_le (hkkt : IsPenaltySubproblemKKT P xk gk dk vk wk αk πk lam zetaL zetaU p q)
    (hπ : 0 ≤ πk) : ‖lam‖ ≤ πk := (pi_norm_le_iff_of_nonneg hπ).2 fun j ↦ by
  rw [Real.norm_eq_abs]; exact abs_le.2 (hkkt.lam_mem_Icc j)
/-- Under linearized inconsistency (`0 < πk`), `penaltyViolatedSet` is nonempty and `‖lam‖ = πk`. -/
theorem violatedSet_nonempty_and_norm_lam_eq_of_inconsistent
    (hkkt : IsPenaltySubproblemKKT P xk gk dk vk wk αk πk lam zetaL zetaU p q)
    (hπ : 0 < πk) (hinc : ¬ ∃ d, IsBundleSubproblemFeasible P xk d) :
    (penaltyViolatedSet P xk dk).Nonempty ∧ ‖lam‖ = πk := by
  have hne : (penaltyViolatedSet P xk dk).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    refine hinc ⟨dk, (isBundleSubproblemFeasible_iff P xk dk).2 ⟨fun j ↦ ?_, hkkt.feasible.2.1⟩⟩
    by_contra hj; exact Finset.notMem_empty j (hemp ▸ mem_penaltyViolatedSet_iff.2 hj)
  obtain ⟨j₀, hj₀⟩ := hne; refine ⟨⟨j₀, hj₀⟩, le_antisymm (hkkt.norm_lam_le hπ.le) ?_⟩
  have hne₀ : linConstraintResidual P xk dk j₀ ≠ 0 := mem_penaltyViolatedSet_iff.1 hj₀
  have habs_sign : |penaltySign P xk dk j₀| = 1 := by
    rw [penaltySign_def]; by_cases hlt : linConstraintResidual P xk dk j₀ < 0
    · simp only [hlt, ↓reduceIte]; norm_num
    · simp only [hlt, hne₀, ↓reduceIte, abs_one]
  have hnorm₀ : ‖lam j₀‖ = πk := by
    rw [Real.norm_eq_abs, hkkt.lam_eq_penaltySign_mul_of_mem_violatedSet hj₀, abs_mul, habs_sign,
      one_mul, abs_of_pos hπ]
  exact hnorm₀ ▸ norm_le_pi_norm lam j₀
theorem sum_lam_inner_grad_le
    (hkkt : IsPenaltySubproblemKKT P xk gk dk vk wk αk πk lam zetaL zetaU p q)
    (hxk : xk ∈ zeroBox P.xUpper) :
    (∑ j : Fin m, lam j * ⟪∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ) ≤ -⟪gk, dk⟫_ℝ - αk * ‖dk‖ ^ 2 := by
  have hstat : gk + αk • dk + (∑ j : Fin m, lam j • ∇ (fun z ↦ P.c z j) xk) = zetaL - zetaU := by
    rw [← sub_eq_zero, ← hkkt.1]; abel
  have hinner := congr_arg (fun u ↦ ⟪u, dk⟫_ℝ) hstat
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, sum_inner] at hinner
  have hbox_le : ⟪zetaL - zetaU, dk⟫_ℝ ≤ 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, PiLp.sub_apply]; refine Finset.sum_nonpos fun i _ ↦ ?_
    have hxi := (mem_zeroBox_iff.1 hxk) i; have hnn := hkkt.2.2.2.2.2.1 i
    linarith [show dk i * zetaL i ≤ 0 by nlinarith [hkkt.2.2.2.2.1 i, hnn.2.1, hxi.1],
      show 0 ≤ dk i * zetaU i by nlinarith [hkkt.2.2.2.1 i, hnn.1, hxi.2]]
  linarith
end IsPenaltySubproblemKKT
section PredChange
variable (P : BoxEqProblem n m) (xk gk : EuclideanSpace ℝ (Fin n)) (αk πk : ℝ)
  (dk : EuclideanSpace ℝ (Fin n))
/-- Predicted change $\delta_k^{\pi_k}$ of the nonsmooth penalty model from `0` to `dk`. -/
noncomputable def penaltyPredChange : ℝ := -⟪gk, dk⟫_ℝ - (1 / 2 : ℝ) * αk * ‖dk‖ ^ 2 +
  πk * PaperLib.Matrix.vecL1Norm (P.c xk) -
    πk * PaperLib.Matrix.vecL1Norm (linConstraintResidual P xk dk)
theorem penaltyPredChange_def : penaltyPredChange P xk gk αk πk dk = -⟪gk, dk⟫_ℝ -
    (1 / 2 : ℝ) * αk * ‖dk‖ ^ 2 + πk * PaperLib.Matrix.vecL1Norm (P.c xk) -
      πk * PaperLib.Matrix.vecL1Norm (linConstraintResidual P xk dk) := by rfl
@[simp, grind =] theorem penaltyPredChange_apply : penaltyPredChange P xk gk αk πk dk =
    -⟪gk, dk⟫_ℝ - (1 / 2 : ℝ) * αk * ‖dk‖ ^ 2 + πk * PaperLib.Matrix.vecL1Norm (P.c xk) -
      πk * PaperLib.Matrix.vecL1Norm (linConstraintResidual P xk dk) := by rfl
theorem nonsmoothPenaltyModel_zero_sub :
    nonsmoothPenaltyModel P xk gk αk πk 0 - nonsmoothPenaltyModel P xk gk αk πk dk =
      penaltyPredChange P xk gk αk πk dk := by
  simp [nonsmoothPenaltyModel_apply, penaltyPredChange_apply]; ring
end PredChange
/-- Nonnegativity `0 ≤ penaltyPredChange P xk gk αk πk dk` for any optimal solution (`0 ≤ πk`). -/
theorem penaltyPredChange_nonneg {P : BoxEqProblem n m} {xk gk dk : EuclideanSpace ℝ (Fin n)}
    {vk wk : Fin m → ℝ} {αk πk : ℝ} (hxk : xk ∈ zeroBox P.xUpper) (hπ : 0 ≤ πk)
    (hopt : IsPenaltySubproblemOpt P xk gk αk πk dk vk wk) :
    0 ≤ penaltyPredChange P xk gk αk πk dk := by
  have h0 := hopt.2 0 _ _ (isPenaltySubproblemFeasible_zero P hxk)
  have hle :
      PaperLib.Matrix.vecL1Norm (linConstraintResidual P xk dk) ≤ ∑ j : Fin m, (vk j + wk j) :=
    Finset.sum_le_sum fun j _ ↦
      (abs_le_add_and_eq_max_of_sub_eq (hopt.1.1 j) (hopt.1.2.2 j).1 (hopt.1.2.2 j).2).1
  simp only [penaltyQuadModel_apply, bundleQuadModel_zero, (max_zero_decomp _).2.1,
    ← PaperLib.Matrix.vecL1Norm_def] at h0
  rw [penaltyPredChange_apply]; rw [bundleQuadModel_apply] at h0
  nlinarith [mul_le_mul_of_nonneg_left hle hπ]
end MultiplierCharacterization

/-! ### 4. Penalty Line Search and Combined Trajectory Semantics -/
section CombinedTrajectory
variable {n m : ℕ}
section LineSearchDef
variable (P : BoxEqProblem n m) (xk dk : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ)
/-- Constraint line-search acceptance condition in consistency restoration along step `dk`. -/
def IsPenaltyLineSearchStep (πk αk βk ηβ : ℝ) : Prop :=
  PaperLib.Matrix.vecL1Norm (P.c xk) +
      (βk / πk) * (∑ j : Fin m, lam j * ⟪∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ) ≥
    PaperLib.Matrix.vecL1Norm (P.c (xk + βk • dk)) -
      (ηβ / πk) * (1 / 2 : ℝ) * αk * βk * ‖dk‖ ^ 2
theorem isPenaltyLineSearchStep_def (πk αk βk ηβ : ℝ) :
    IsPenaltyLineSearchStep P xk dk lam πk αk βk ηβ =
      (PaperLib.Matrix.vecL1Norm (P.c xk) +
          (βk / πk) * (∑ j : Fin m, lam j * ⟪∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ) ≥
        PaperLib.Matrix.vecL1Norm (P.c (xk + βk • dk)) -
          (ηβ / πk) * (1 / 2 : ℝ) * αk * βk * ‖dk‖ ^ 2) := by
  rfl
@[grind =] theorem isPenaltyLineSearchStep_iff (πk αk βk ηβ : ℝ) :
    IsPenaltyLineSearchStep P xk dk lam πk αk βk ηβ ↔
      PaperLib.Matrix.vecL1Norm (P.c xk) +
          (βk / πk) * (∑ j : Fin m, lam j * ⟪∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ) ≥
        PaperLib.Matrix.vecL1Norm (P.c (xk + βk • dk)) -
          (ηβ / πk) * (1 / 2 : ℝ) * αk * βk * ‖dk‖ ^ 2 := by
  rfl
@[simp] theorem isPenaltyLineSearchStep_iff_mul_of_pos {πk : ℝ} (hπ : 0 < πk) (αk βk ηβ : ℝ) :
    IsPenaltyLineSearchStep P xk dk lam πk αk βk ηβ ↔
      πk * PaperLib.Matrix.vecL1Norm (P.c xk) +
          βk * (∑ j : Fin m, lam j * ⟪∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ) ≥
        πk * PaperLib.Matrix.vecL1Norm (P.c (xk + βk • dk)) -
          ηβ * (1 / 2 : ℝ) * αk * βk * ‖dk‖ ^ 2 := by
  rw [isPenaltyLineSearchStep_iff, ge_iff_le, ge_iff_le, ← mul_le_mul_iff_of_pos_left hπ]
  have hne : πk ≠ 0 := hπ.ne'
  rw [show πk * (PaperLib.Matrix.vecL1Norm (P.c (xk + βk • dk)) -
          (ηβ / πk) * (1 / 2 : ℝ) * αk * βk * ‖dk‖ ^ 2) =
      πk * PaperLib.Matrix.vecL1Norm (P.c (xk + βk • dk)) - ηβ * (1 / 2 : ℝ) * αk * βk * ‖dk‖ ^ 2 by
      field_simp [hne],
    show πk * (PaperLib.Matrix.vecL1Norm (P.c xk) +
        (βk / πk) * (∑ j : Fin m, lam j * ⟪∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ)) =
      πk * PaperLib.Matrix.vecL1Norm (P.c xk) +
        βk * (∑ j : Fin m, lam j * ⟪∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ) by
      field_simp [hne]]
end LineSearchDef
/-- Combined scalar configuration pairing `base : BundleThresholds` with `γf > 0`. -/
@[ext] structure CombinedBundleThresholds where
  /-- Base acceptance, proximal-growth, and penalty thresholds. -/ base : BundleThresholds
  /-- Consistency-restoration penalty increment $\gamma_f > 0$. -/ γf : ℝ
  γf_pos : 0 < γf
/-- Execution trace of the combined simplified bundle and consistency-restoration method. -/
structure CombinedBundleTrajectory (n m : ℕ) where
  /-- Serious-point iterate sequence. -/ x : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Clarke generalized gradient sequence. -/ g : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Quadratic proximal parameter sequence. -/ α : ℕ → ℝ
  /-- Normal-mode merit penalty sequence. -/ θ : ℕ → ℝ
  /-- Consistency-restoration penalty sequence. -/ π : ℕ → ℝ
  /-- Subproblem primal step sequence. -/ d : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Positive slack variable sequence. -/ v : ℕ → Fin m → ℝ
  /-- Negative slack variable sequence. -/ w : ℕ → Fin m → ℝ
  /-- Equality-constraint multiplier sequence. -/ lam : ℕ → Fin m → ℝ
  /-- Positive-slack bound multiplier sequence. -/ pSlack : ℕ → Fin m → ℝ
  /-- Negative-slack bound multiplier sequence. -/ qSlack : ℕ → Fin m → ℝ
  /-- Lower box-bound multiplier sequence. -/ zetaL : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Upper box-bound multiplier sequence. -/ zetaU : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Backtracking line-search step-size sequence. -/ β : ℕ → ℝ
  /-- Mode flag (`true` in consistency restoration). -/ inRestoration : ℕ → Bool
  /-- Acceptance flag (`true` for a serious step). -/ isSerious : ℕ → Bool
/-- Active $\ell_1$-merit penalty parameter at iteration `k`. -/
def activePenalty (tr : CombinedBundleTrajectory n m) (k : ℕ) : ℝ :=
  if tr.inRestoration k then tr.π k else tr.θ (k + 1)
theorem activePenalty_def (tr : CombinedBundleTrajectory n m) (k : ℕ) :
    activePenalty tr k = if tr.inRestoration k then tr.π k else tr.θ (k + 1) := by rfl
@[simp, grind =] theorem activePenalty_apply (tr : CombinedBundleTrajectory n m) (k : ℕ) :
    activePenalty tr k = if tr.inRestoration k then tr.π k else tr.θ (k + 1) := by rfl
/-- Infinite-step trajectory validity predicate for the combined bundle-restoration method. -/
def IsCombinedBundleRun (P : BoxEqProblem n m) (cfg : CombinedBundleThresholds)
    (tr : CombinedBundleTrajectory n m) : Prop :=
  0 < tr.α 0 ∧ 0 ≤ tr.θ 0 ∧ 0 < tr.π 0 ∧ tr.θ 0 ≤ tr.π 0 ∧ tr.x 0 ∈ zeroBox P.xUpper ∧ ∀ k : ℕ,
    tr.g k ∈ clarkeGradSubdiff P.r (tr.x k) ∧ 0 < tr.α k ∧ tr.d k ≠ 0 ∧
    ((¬ ∃ d, IsBundleSubproblemFeasible P (tr.x k) d) → tr.inRestoration k = true) ∧
    (tr.inRestoration k = false →
      IsBundleSubproblemKKT P (tr.x k) (tr.g k) (tr.d k) (tr.α k) (tr.lam k) (tr.zetaL k)
        (tr.zetaU k) ∧
      tr.θ (k + 1) = max (if 0 < k ∧ tr.inRestoration (k - 1) = true then tr.π k else tr.θ k)
        (cfg.base.ηgm * ‖tr.lam k‖ + cfg.base.γ) ∧ tr.π (k + 1) = max (tr.π k) (tr.θ (k + 1)) ∧
      (0 < bundleRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) cfg.base.ηlp cfg.base.ηlm →
        ∃ j : ℕ, tr.β k = (1 / 2 : ℝ) ^ j ∧
          IsAltBundleLineSearchStep P (tr.x k) (tr.d k) (tr.lam k) (tr.θ (k + 1)) (tr.α k)
            (tr.β k) cfg.base.ηgm cfg.base.ηβ ∧
          ∀ i < j, ¬ IsAltBundleLineSearchStep P (tr.x k) (tr.d k) (tr.lam k) (tr.θ (k + 1))
            (tr.α k) ((1 / 2 : ℝ) ^ i) cfg.base.ηgm cfg.base.ηβ) ∧
      (tr.isSerious k = true →
        0 < bundleRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) cfg.base.ηlp cfg.base.ηlm ∧
        0 ≤ bundleStepRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) (tr.β k) cfg.base.ηgp
          cfg.base.ηgm ∧ tr.x (k + 1) = tr.x k + tr.β k • tr.d k ∧ tr.α (k + 1) = tr.α k) ∧
      (tr.isSerious k = false →
        (bundleRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) cfg.base.ηlp cfg.base.ηlm ≤ 0 ∨
          (0 < bundleRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) cfg.base.ηlp cfg.base.ηlm ∧
            bundleStepRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) (tr.β k) cfg.base.ηgp
              cfg.base.ηgm < 0)) ∧
        tr.x (k + 1) = tr.x k ∧ tr.α (k + 1) = cfg.base.ηα * tr.α k)) ∧
    (tr.inRestoration k = true →
      IsPenaltySubproblemKKT P (tr.x k) (tr.g k) (tr.d k) (tr.v k) (tr.w k) (tr.α k) (tr.π k)
        (tr.lam k) (tr.zetaL k) (tr.zetaU k) (tr.pSlack k) (tr.qSlack k) ∧
      tr.π (k + 1) = max (tr.π k) (max (tr.θ k) (‖tr.lam k‖ + cfg.γf)) ∧ tr.θ (k + 1) = tr.θ k ∧
      (0 < bundleRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) 1 1 →
        ∃ j : ℕ, tr.β k = (1 / 2 : ℝ) ^ j ∧
          IsPenaltyLineSearchStep P (tr.x k) (tr.d k) (tr.lam k) (tr.π k) (tr.α k) (tr.β k)
            cfg.base.ηβ ∧
          ∀ i < j, ¬ IsPenaltyLineSearchStep P (tr.x k) (tr.d k) (tr.lam k) (tr.π k) (tr.α k)
            ((1 / 2 : ℝ) ^ i) cfg.base.ηβ) ∧
      (tr.isSerious k = true → 0 < bundleRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) 1 1 ∧
        0 ≤ bundleStepRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) (tr.β k) 1 1 ∧
        tr.x (k + 1) = tr.x k + tr.β k • tr.d k ∧ tr.α (k + 1) = tr.α k) ∧
      (tr.isSerious k = false →
        (bundleRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) 1 1 ≤ 0 ∨
          (0 < bundleRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) 1 1 ∧
            bundleStepRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) (tr.β k) 1 1 < 0)) ∧
        tr.x (k + 1) = tr.x k ∧ tr.α (k + 1) = cfg.base.ηα * tr.α k))
theorem isCombinedBundleRun_def (P : BoxEqProblem n m) (cfg : CombinedBundleThresholds)
    (tr : CombinedBundleTrajectory n m) : IsCombinedBundleRun P cfg tr =
      (0 < tr.α 0 ∧ 0 ≤ tr.θ 0 ∧ 0 < tr.π 0 ∧ tr.θ 0 ≤ tr.π 0 ∧ tr.x 0 ∈ zeroBox P.xUpper ∧
      ∀ k : ℕ, tr.g k ∈ clarkeGradSubdiff P.r (tr.x k) ∧ 0 < tr.α k ∧ tr.d k ≠ 0 ∧
        ((¬ ∃ d, IsBundleSubproblemFeasible P (tr.x k) d) → tr.inRestoration k = true) ∧
        (tr.inRestoration k = false →
          IsBundleSubproblemKKT P (tr.x k) (tr.g k) (tr.d k) (tr.α k) (tr.lam k) (tr.zetaL k)
            (tr.zetaU k) ∧
          tr.θ (k + 1) = max (if 0 < k ∧ tr.inRestoration (k - 1) = true then tr.π k else tr.θ k)
            (cfg.base.ηgm * ‖tr.lam k‖ + cfg.base.γ) ∧ tr.π (k + 1) = max (tr.π k) (tr.θ (k + 1)) ∧
          (0 < bundleRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) cfg.base.ηlp cfg.base.ηlm →
            ∃ j : ℕ, tr.β k = (1 / 2 : ℝ) ^ j ∧
              IsAltBundleLineSearchStep P (tr.x k) (tr.d k) (tr.lam k) (tr.θ (k + 1)) (tr.α k)
                (tr.β k) cfg.base.ηgm cfg.base.ηβ ∧
              ∀ i < j, ¬ IsAltBundleLineSearchStep P (tr.x k) (tr.d k) (tr.lam k) (tr.θ (k + 1))
                (tr.α k) ((1 / 2 : ℝ) ^ i) cfg.base.ηgm cfg.base.ηβ) ∧
          (tr.isSerious k = true →
            0 < bundleRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) cfg.base.ηlp cfg.base.ηlm ∧
            0 ≤ bundleStepRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) (tr.β k) cfg.base.ηgp
              cfg.base.ηgm ∧ tr.x (k + 1) = tr.x k + tr.β k • tr.d k ∧ tr.α (k + 1) = tr.α k) ∧
          (tr.isSerious k = false →
            (bundleRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) cfg.base.ηlp cfg.base.ηlm ≤ 0 ∨
              (0 < bundleRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) cfg.base.ηlp cfg.base.ηlm ∧
                bundleStepRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) (tr.β k) cfg.base.ηgp
                  cfg.base.ηgm < 0)) ∧
            tr.x (k + 1) = tr.x k ∧ tr.α (k + 1) = cfg.base.ηα * tr.α k)) ∧
        (tr.inRestoration k = true →
          IsPenaltySubproblemKKT P (tr.x k) (tr.g k) (tr.d k) (tr.v k) (tr.w k) (tr.α k) (tr.π k)
            (tr.lam k) (tr.zetaL k) (tr.zetaU k) (tr.pSlack k) (tr.qSlack k) ∧
          tr.π (k + 1) = max (tr.π k) (max (tr.θ k) (‖tr.lam k‖ + cfg.γf)) ∧ tr.θ (k + 1) = tr.θ k ∧
          (0 < bundleRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) 1 1 →
            ∃ j : ℕ, tr.β k = (1 / 2 : ℝ) ^ j ∧
              IsPenaltyLineSearchStep P (tr.x k) (tr.d k) (tr.lam k) (tr.π k) (tr.α k) (tr.β k)
                cfg.base.ηβ ∧
              ∀ i < j, ¬ IsPenaltyLineSearchStep P (tr.x k) (tr.d k) (tr.lam k) (tr.π k) (tr.α k)
                ((1 / 2 : ℝ) ^ i) cfg.base.ηβ) ∧
          (tr.isSerious k = true → 0 < bundleRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) 1 1 ∧
            0 ≤ bundleStepRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) (tr.β k) 1 1 ∧
            tr.x (k + 1) = tr.x k + tr.β k • tr.d k ∧ tr.α (k + 1) = tr.α k) ∧
          (tr.isSerious k = false →
            (bundleRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) 1 1 ≤ 0 ∨
              (0 < bundleRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) 1 1 ∧
                bundleStepRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) (tr.β k) 1 1 < 0)) ∧
            tr.x (k + 1) = tr.x k ∧ tr.α (k + 1) = cfg.base.ηα * tr.α k))) := by rfl
/-- Exact inconsistency-trigger policy: restoration is entered iff the bundle QP is infeasible. -/
def UsesStrictInconsistencyTrigger (P : BoxEqProblem n m)
    (tr : CombinedBundleTrajectory n m) : Prop :=
  ∀ k : ℕ, tr.inRestoration k = true ↔ ¬ ∃ d, IsBundleSubproblemFeasible P (tr.x k) d
theorem usesStrictInconsistencyTrigger_def (P : BoxEqProblem n m)
    (tr : CombinedBundleTrajectory n m) :
    UsesStrictInconsistencyTrigger P tr = (∀ k : ℕ,
      tr.inRestoration k = true ↔ ¬ ∃ d, IsBundleSubproblemFeasible P (tr.x k) d) := by rfl
@[grind =] theorem usesStrictInconsistencyTrigger_iff (P : BoxEqProblem n m)
    (tr : CombinedBundleTrajectory n m) : UsesStrictInconsistencyTrigger P tr ↔
      ∀ k : ℕ, tr.inRestoration k = true ↔ ¬ ∃ d, IsBundleSubproblemFeasible P (tr.x k) d := by rfl
section RunProperties
variable {P : BoxEqProblem n m} {cfg : CombinedBundleThresholds} {tr : CombinedBundleTrajectory n m}
private lemma serious_step_mem_zeroBox {x d : EuclideanSpace ℝ (Fin n)} {β : ℝ}
    (hx : x ∈ zeroBox P.xUpper) (hd : ∀ i, 0 ≤ d i + x i ∧ 0 ≤ P.xUpper i - x i - d i)
    {j : ℕ} (hβ : β = (1 / 2 : ℝ) ^ j) : x + β • d ∈ zeroBox P.xUpper := by
  have hβ0 : 0 ≤ β := hβ ▸ by positivity
  have hβ1 : β ≤ 1 := hβ ▸ pow_le_one₀ (by positivity) (by norm_num)
  have hxd : x + d ∈ zeroBox P.xUpper := mem_zeroBox_iff.2 fun i ↦ by
    simp only [PiLp.add_apply]
    exact ⟨by linarith [(hd i).1], by linarith [(hd i).2]⟩
  have hcomb : (1 - β) • x + β • (x + d) = x + β • d := by rw [sub_smul, one_smul, smul_add]; abel
  exact hcomb ▸ convex_zeroBox P.xUpper hx hxd (sub_nonneg.2 hβ1) hβ0 (sub_add_cancel 1 β)
/-- Invariance of box membership `tr.x k ∈ zeroBox P.xUpper` along any valid combined trajectory. -/
theorem IsCombinedBundleRun.x_mem_zeroBox (hrun : IsCombinedBundleRun P cfg tr) :
    ∀ k : ℕ, tr.x k ∈ zeroBox P.xUpper
  | 0 => hrun.2.2.2.2.1
  | k + 1 => by
      have ih := hrun.x_mem_zeroBox k; obtain ⟨_, _, _, _, hnorm, hrest⟩ := hrun.2.2.2.2.2 k
      cases hmode : tr.inRestoration k
      · obtain ⟨hkkt, _, _, hls, hser_pos, hser_neg⟩ := hnorm hmode; cases hser : tr.isSerious k
        · exact (hser_neg hser).2.1 ▸ ih
        · obtain ⟨hrho, _, hx_eq, _⟩ := hser_pos hser; obtain ⟨_, hβ_eq, _, _⟩ := hls hrho
          rw [isBundleSubproblemKKT_iff] at hkkt
          exact hx_eq ▸ serious_step_mem_zeroBox ih
            (fun i ↦ ⟨by linarith [(hkkt.2.2.2.2.1 i).2.2.1], (hkkt.2.2.2.2.1 i).2.2.2⟩) hβ_eq
      · obtain ⟨hkkt, _, _, hls, hser_pos, hser_neg⟩ := hrest hmode; cases hser : tr.isSerious k
        · exact (hser_neg hser).2.1 ▸ ih
        · obtain ⟨hrho, _, hx_eq, _⟩ := hser_pos hser; obtain ⟨_, hβ_eq, _, _⟩ := hls hrho
          exact hx_eq ▸ serious_step_mem_zeroBox ih
            (fun i ↦ ⟨(hkkt.2.2.2.2.2.1 i).2.2.1, (hkkt.2.2.2.2.2.1 i).2.2.2⟩) hβ_eq
theorem IsCombinedBundleRun.θ_le_π (hrun : IsCombinedBundleRun P cfg tr) : ∀ k : ℕ, tr.θ k ≤ tr.π k
  | 0 => hrun.2.2.2.1
  | k + 1 => by
      obtain ⟨_, _, _, _, hnorm, hrest⟩ := hrun.2.2.2.2.2 k; cases hmode : tr.inRestoration k
      · rw [(hnorm hmode).2.2.1]; exact le_max_right _ _
      · rw [(hrest hmode).2.2.1, (hrest hmode).2.1]
        exact (le_max_left _ _).trans (le_max_right _ _)
theorem IsCombinedBundleRun.monotone_π (hrun : IsCombinedBundleRun P cfg tr) : Monotone tr.π :=
  monotone_nat_of_le_succ fun k ↦ by
    obtain ⟨_, _, _, _, hnorm, hrest⟩ := hrun.2.2.2.2.2 k; cases hmode : tr.inRestoration k
    · rw [(hnorm hmode).2.2.1]; exact le_max_left _ _
    · rw [(hrest hmode).2.1]; exact le_max_left _ _
theorem IsCombinedBundleRun.π_pos (hrun : IsCombinedBundleRun P cfg tr) (k : ℕ) : 0 < tr.π k :=
  hrun.2.2.1.trans_le (hrun.monotone_π (Nat.zero_le k))
theorem IsCombinedBundleRun.monotone_θ (hrun : IsCombinedBundleRun P cfg tr) : Monotone tr.θ :=
  monotone_nat_of_le_succ fun k ↦ by
    obtain ⟨_, _, _, _, hnorm, hrest⟩ := hrun.2.2.2.2.2 k; cases hmode : tr.inRestoration k
    · rw [(hnorm hmode).2.1]; split_ifs
      exacts [(hrun.θ_le_π k).trans (le_max_left _ _), le_max_left _ _]
    · rw [(hrest hmode).2.2.1]
/-- Monotonicity of `activePenalty tr` across all normal and consistency-restoration transitions. -/
theorem IsCombinedBundleRun.monotone_activePenalty (hrun : IsCombinedBundleRun P cfg tr) :
    Monotone (activePenalty tr) := monotone_nat_of_le_succ fun k ↦ by
  simp only [activePenalty_apply]
  cases hk : tr.inRestoration k <;> cases hk1 : tr.inRestoration (k + 1)
  · simpa using hrun.monotone_θ (Nat.le_succ (k + 1))
  · simpa using hrun.θ_le_π (k + 1)
  · have hθ2 := ((hrun.2.2.2.2.2 (k + 1)).2.2.2.2.1 hk1).2.1
    have hcond : 0 < k + 1 ∧ tr.inRestoration (k + 1 - 1) = true := ⟨Nat.succ_pos k, hk⟩
    simp only [hcond, and_self, ↓reduceIte] at hθ2; simp only [Bool.false_eq_true, ↓reduceIte]
    exact (hrun.monotone_π (Nat.le_succ k)).trans (hθ2.symm ▸ le_max_left _ _)
  · simpa using hrun.monotone_π (Nat.le_succ k)
end RunProperties
/-- Canonical embedding of a pure normal `BundleTrajectory` into `CombinedBundleTrajectory`. -/
def BundleTrajectory.toCombined (tr0 : BundleTrajectory n m) : CombinedBundleTrajectory n m :=
  { x := tr0.x, g := tr0.g, α := tr0.α, θ := tr0.θ,
    π := Nat.rec (tr0.θ 0 + 1) (fun k πk ↦ max πk (tr0.θ (k + 1))),
    d := tr0.d, v := 0, w := 0, lam := tr0.lam, pSlack := 0, qSlack := 0,
    zetaL := tr0.zetaL, zetaU := tr0.zetaU, β := tr0.β,
    inRestoration := fun _ ↦ false, isSerious := tr0.isSerious }
section ToCombinedSimp
variable (tr0 : BundleTrajectory n m)
@[simp] theorem BundleTrajectory.toCombined_x : tr0.toCombined.x = tr0.x := by rfl
@[simp] theorem BundleTrajectory.toCombined_g : tr0.toCombined.g = tr0.g := by rfl
@[simp] theorem BundleTrajectory.toCombined_α : tr0.toCombined.α = tr0.α := by rfl
@[simp] theorem BundleTrajectory.toCombined_θ : tr0.toCombined.θ = tr0.θ := by rfl
@[simp] theorem BundleTrajectory.toCombined_d : tr0.toCombined.d = tr0.d := by rfl
@[simp] theorem BundleTrajectory.toCombined_lam : tr0.toCombined.lam = tr0.lam := by rfl
@[simp] theorem BundleTrajectory.toCombined_zetaL : tr0.toCombined.zetaL = tr0.zetaL := by rfl
@[simp] theorem BundleTrajectory.toCombined_zetaU : tr0.toCombined.zetaU = tr0.zetaU := by rfl
@[simp] theorem BundleTrajectory.toCombined_β : tr0.toCombined.β = tr0.β := by rfl
@[simp] theorem BundleTrajectory.toCombined_inRestoration (k : ℕ) :
    tr0.toCombined.inRestoration k = false := by rfl
@[simp] theorem BundleTrajectory.toCombined_isSerious :
    tr0.toCombined.isSerious = tr0.isSerious := by rfl
end ToCombinedSimp
/-- Any pure normal `IsBundleRun P cfg.base tr0` lifts canonically to `IsCombinedBundleRun`. -/
theorem IsBundleRun.toCombinedBundleRun {P : BoxEqProblem n m} {cfg : CombinedBundleThresholds}
    {tr0 : BundleTrajectory n m} (hrun : IsBundleRun P cfg.base tr0) :
    IsCombinedBundleRun P cfg tr0.toCombined ∧ UsesStrictInconsistencyTrigger P tr0.toCombined := by
  rw [isBundleRun_def] at hrun; obtain ⟨hα0, hθ0, hx0, hstep⟩ := hrun
  have hfeas : ∀ k : ℕ, ∃ d, IsBundleSubproblemFeasible P (tr0.x k) d := fun k ↦
    ⟨tr0.d k, (hstep k).2.2.2.1.feasible⟩
  refine ⟨⟨hα0, hθ0, by change 0 < tr0.θ 0 + 1; linarith, by change tr0.θ 0 ≤ tr0.θ 0 + 1; linarith,
    hx0, fun k ↦ ?_⟩, ?_⟩
  · obtain ⟨hg, hα, hd, hkkt, hθ, hls, hser_pos, hser_neg⟩ := hstep k
    exact ⟨hg, hα, hd, fun hinc ↦ absurd (hfeas k) hinc,
      fun _ ↦ ⟨hkkt, by simpa using hθ, rfl, hls, hser_pos, hser_neg⟩, Bool.noConfusion⟩
  · rw [usesStrictInconsistencyTrigger_iff]; intro k
    simp only [BundleTrajectory.toCombined_inRestoration, BundleTrajectory.toCombined_x,
      Bool.false_eq_true, false_iff, Classical.not_not]; exact hfeas k
end CombinedTrajectory
end Papers.arxiv_2204_09631
