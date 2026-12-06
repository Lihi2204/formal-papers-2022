module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruigang Wang, Armaghan Zafar, Ian R.
   Manchester, "Model Predictive Control of Spreading Processes via Sparse Resource Allocation",
   arXiv:2210.15798v1, https://arxiv.org/abs/2210.15798. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete-Time SIS Spreading Model, Logarithmic Resources, and Dynamic Programming Relaxation

This module formalizes Section I notation (`Introduction.tex:19`), Section II (`problem.tex`),
and the objective/constraint formulations of Section III (`theory.tex`) of Wang, Zafar, and
Manchester (`arXiv:2210.15798v1`), including:

## Main declarations
- `EntrywiseLe`, `EntrywiseLt`, `VecLe`, `VecLt`: elementwise matrix and vector inequalities.
- `sysMatrix`, `nlMatrix`, `nlStep`, `nlTraj`, `linTraj`: Euler-forward discrete-time nonlinear
  and linearized SIS spreading dynamics over a directed network `(ι, E)`.
- `nlTraj_mem_unitCube`, `nlTraj_le_linTraj`: invariance of `[0, 1]^ι` and domination of the
  nonlinear trajectory by the linearized trajectory.
- `risk`, `partialRisk`: discounted infinite-horizon outbreak risk functional.
- `resourceAlloc`, `resourceCost`, `applyResource`: logarithmic resource allocation model and
  exponential inverse map, together with telescoping and semigroup identities.
- `IsOcpFeasible`, `IsBellmanSuperharmonic`, `riskBound`, `regRiskBound`,
  `IsRelaxedOcpFeasible`, `IsRelaxedOcpOptimal`: non-convex optimal control problem and
  dynamic-programming convex relaxation.

## Source correspondence
- `Introduction.tex` (elementwise matrix/vector order `≥` and `\gneqq`, line 19).
- `problem.tex`.
- `theory.tex`.

## Formalization Notes
- In `problem.tex:25`, invariance of `[0, 1]^n` under Euler-forward discretization is stated under
  the column-sum bound `h \sum_{i=1}^n \beta_{ij} < 1`; for asymmetric `\beta`, invariance
  requires the row-sum bound `h \sum_{j=1}^n \beta_{ij} \le 1` used in `IsValidRateBounds`
  (see `Papers/arxiv_2210_15798/Errata.lean` for a three-node counterexample).
-/

public section

namespace Papers.arxiv_2210_15798

section ElementwiseOrder

variable {ι : Type*}

/-- Elementwise weak inequality `A ≤ B` on matrices (`Introduction.tex:19`). -/
@[expose, nolint defsWithUnderscore] def EntrywiseLe (A B : Matrix ι ι ℝ) : Prop :=
  ∀ i j : ι, A i j ≤ B i j

/-- Elementwise strict inequality `A \lneqq B` (`B \gneqq A`) on matrices (`Introduction.tex:19`):
`A i j ≤ B i j` for all `(i, j)` and `A i j < B i j` for at least one `(i, j)`. -/
@[expose, nolint defsWithUnderscore] def EntrywiseLt (A B : Matrix ι ι ℝ) : Prop :=
  EntrywiseLe A B ∧ ∃ i j : ι, A i j < B i j

/-- Elementwise weak inequality `x ≤ y` on vectors (`Introduction.tex:19`). -/
@[expose, nolint defsWithUnderscore] def VecLe (x y : ι → ℝ) : Prop :=
  ∀ i : ι, x i ≤ y i

/-- Elementwise strict inequality `x \lneqq y` (`y \gneqq x`) on vectors (`Introduction.tex:19`). -/
@[expose, nolint defsWithUnderscore] def VecLt (x y : ι → ℝ) : Prop :=
  VecLe x y ∧ ∃ i : ι, x i < y i

/-- Reflexivity of `EntrywiseLe`. -/
lemma EntrywiseLe.refl (A : Matrix ι ι ℝ) : EntrywiseLe A A :=
  fun _ _ ↦ le_rfl

/-- Transitivity of `EntrywiseLe`. -/
lemma EntrywiseLe.trans {A B C : Matrix ι ι ℝ}
    (h1 : EntrywiseLe A B) (h2 : EntrywiseLe B C) : EntrywiseLe A C :=
  fun i j ↦ le_trans (h1 i j) (h2 i j)

/-- Weakening `EntrywiseLt` to `EntrywiseLe`. -/
lemma EntrywiseLt.le {A B : Matrix ι ι ℝ} (h : EntrywiseLt A B) : EntrywiseLe A B :=
  h.1

/-- Transitivity `EntrywiseLe` followed by `EntrywiseLt`. -/
lemma EntrywiseLe.trans_lt {A B C : Matrix ι ι ℝ}
    (h1 : EntrywiseLe A B) (h2 : EntrywiseLt B C) : EntrywiseLt A C :=
  ⟨h1.trans h2.1, let ⟨i, j, hij⟩ := h2.2; ⟨i, j, lt_of_le_of_lt (h1 i j) hij⟩⟩

/-- Transitivity `EntrywiseLt` followed by `EntrywiseLe`. -/
lemma EntrywiseLt.trans_le {A B C : Matrix ι ι ℝ}
    (h1 : EntrywiseLt A B) (h2 : EntrywiseLe B C) : EntrywiseLt A C :=
  ⟨h1.1.trans h2, let ⟨i, j, hij⟩ := h1.2; ⟨i, j, lt_of_lt_of_le hij (h2 i j)⟩⟩

/-- Reflexivity of `VecLe`. -/
lemma VecLe.refl (x : ι → ℝ) : VecLe x x :=
  fun _ ↦ le_rfl

/-- Transitivity of `VecLe`. -/
lemma VecLe.trans {x y z : ι → ℝ} (h1 : VecLe x y) (h2 : VecLe y z) : VecLe x z :=
  fun i ↦ le_trans (h1 i) (h2 i)

/-- Weakening `VecLt` to `VecLe`. -/
lemma VecLt.le {x y : ι → ℝ} (h : VecLt x y) : VecLe x y :=
  h.1

end ElementwiseOrder

section SpreadingDynamics

variable {ι : Type*}

/-- Linearized discrete-time SIS transition matrix `A` from Eq. (3): diagonal entries
`1 - h * δ i` and off-diagonal edge entries `h * β i j` for `(i, j) ∈ E`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def sysMatrix (E : Finset (ι × ι)) (h : ℝ) (β : ι → ι → ℝ) (δ : ι → ℝ) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    @ite _ (i = j) (Classical.propDecidable _) (1 - h * δ i)
      (@ite _ ((i, j) ∈ E) (Classical.propDecidable _) (h * β i j) 0)

/-- Entrywise evaluation of `sysMatrix`. -/
@[simp, grind =]
lemma sysMatrix_apply (E : Finset (ι × ι)) (h : ℝ) (β : ι → ι → ℝ) (δ : ι → ℝ) (i j : ι) :
    sysMatrix E h β δ i j =
      @ite _ (i = j) (Classical.propDecidable _) (1 - h * δ i)
        (@ite _ ((i, j) ∈ E) (Classical.propDecidable _) (h * β i j) 0) := by rfl

/-- State-dependent nonlinear saturation matrix `B(x)` from Eq. (3) with entries
`h * x i * β i j` on edges `(i, j) ∈ E`. -/
@[nolint defsWithUnderscore]
noncomputable def nlMatrix (E : Finset (ι × ι)) (h : ℝ) (β : ι → ι → ℝ) (x : ι → ℝ) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ @ite _ ((i, j) ∈ E) (Classical.propDecidable _) (h * x i * β i j) 0

/-- Entrywise evaluation of `nlMatrix`. -/
@[simp, grind =]
lemma nlMatrix_apply (E : Finset (ι × ι)) (h : ℝ) (β : ι → ι → ℝ) (x : ι → ℝ) (i j : ι) :
    nlMatrix E h β x i j =
      @ite _ ((i, j) ∈ E) (Classical.propDecidable _) (h * x i * β i j) 0 := by rfl

/-- One-step nonlinear Euler-forward update `[A - B(x)] x` from Eq. (2). -/
@[nolint defsWithUnderscore]
noncomputable def nlStep [Fintype ι] (E : Finset (ι × ι)) (h : ℝ) (β : ι → ι → ℝ) (δ : ι → ℝ)
    (x : ι → ℝ) : ι → ℝ :=
  Matrix.mulVec (sysMatrix E h β δ - nlMatrix E h β x) x

/-- Definitional formula for `nlStep`. -/
lemma nlStep_def [Fintype ι] (E : Finset (ι × ι)) (h : ℝ) (β : ι → ι → ℝ) (δ : ι → ℝ)
    (x : ι → ℝ) :
    nlStep E h β δ x = Matrix.mulVec (sysMatrix E h β δ - nlMatrix E h β x) x := by rfl

/-- Coordinatewise formula for `nlStep` on a loopless edge set `E`. -/
lemma nlStep_apply [Fintype ι] {E : Finset (ι × ι)} (hE : ∀ e ∈ E, e.1 ≠ e.2)
    (h : ℝ) (β : ι → ι → ℝ) (δ : ι → ℝ) (x : ι → ℝ) (i : ι) :
    nlStep E h β δ x i =
      (1 - h * δ i) * x i +
        (1 - x i) *
          (h * ∑ j : ι, @ite _ ((i, j) ∈ E) (Classical.propDecidable _) (β i j * x j) 0) := by
  classical
  simp only [nlStep_def, Matrix.mulVec, dotProduct, Matrix.sub_apply, sysMatrix_apply,
    nlMatrix_apply]
  have hii : (i, i) ∉ E := fun hmem ↦ hE (i, i) hmem rfl
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [↓reduceIte, hii, sub_zero]
  have hsum : (∑ j : ι, if (i, j) ∈ E then β i j * x j else 0) =
      ∑ j : ι, @ite _ ((i, j) ∈ E) (Classical.propDecidable _) (β i j * x j) 0 :=
    Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> rfl
  rw [← hsum]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [hii, ↓reduceIte, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  simp only [hij, ↓reduceIte]
  split_ifs <;> ring

/-- Nonlinear discrete-time trajectory `x(k)` starting from `x(0) = x0` under time-varying
rates `(β_seq k, δ_seq k)`. -/
@[nolint defsWithUnderscore]
noncomputable def nlTraj [Fintype ι] (E : Finset (ι × ι)) (h : ℝ) (β_seq : ℕ → ι → ι → ℝ)
    (δ_seq : ℕ → ι → ℝ) (x0 : ι → ℝ) : ℕ → ι → ℝ
  | 0 => x0
  | k + 1 => nlStep E h (β_seq k) (δ_seq k) (nlTraj E h β_seq δ_seq x0 k)

/-- Initial condition of `nlTraj`. -/
@[simp, grind =]
lemma nlTraj_zero [Fintype ι] (E : Finset (ι × ι)) (h : ℝ) (β_seq : ℕ → ι → ι → ℝ)
    (δ_seq : ℕ → ι → ℝ) (x0 : ι → ℝ) : nlTraj E h β_seq δ_seq x0 0 = x0 := by rfl

/-- Step recurrence of `nlTraj`. -/
@[simp, grind =]
lemma nlTraj_succ [Fintype ι] (E : Finset (ι × ι)) (h : ℝ) (β_seq : ℕ → ι → ι → ℝ)
    (δ_seq : ℕ → ι → ℝ) (x0 : ι → ℝ) (k : ℕ) :
    nlTraj E h β_seq δ_seq x0 (k + 1) =
      nlStep E h (β_seq k) (δ_seq k) (nlTraj E h β_seq δ_seq x0 k) := by rfl

/-- Linearized discrete-time trajectory `\hat{x}(k)` (Eq. (11)) starting from `x0`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def linTraj [Fintype ι] (E : Finset (ι × ι)) (h : ℝ) (β_seq : ℕ → ι → ι → ℝ)
    (δ_seq : ℕ → ι → ℝ) (x0 : ι → ℝ) : ℕ → ι → ℝ
  | 0 => x0
  | k + 1 => Matrix.mulVec (sysMatrix E h (β_seq k) (δ_seq k)) (linTraj E h β_seq δ_seq x0 k)

/-- Initial condition of `linTraj`. -/
@[simp, grind =]
lemma linTraj_zero [Fintype ι] (E : Finset (ι × ι)) (h : ℝ) (β_seq : ℕ → ι → ι → ℝ)
    (δ_seq : ℕ → ι → ℝ) (x0 : ι → ℝ) : linTraj E h β_seq δ_seq x0 0 = x0 := by rfl

/-- Step recurrence of `linTraj`. -/
@[simp, grind =]
lemma linTraj_succ [Fintype ι] (E : Finset (ι × ι)) (h : ℝ) (β_seq : ℕ → ι → ι → ℝ)
    (δ_seq : ℕ → ι → ℝ) (x0 : ι → ℝ) (k : ℕ) :
    linTraj E h β_seq δ_seq x0 (k + 1) =
      Matrix.mulVec (sysMatrix E h (β_seq k) (δ_seq k)) (linTraj E h β_seq δ_seq x0 k) := by rfl

/-- Standing admissibility conditions on network rate bounds `(β_low, β_high, δ_low, δ_high)`,
recovery capacity `Δ_bar`, and discretization step `h`. -/
@[expose, nolint defsWithUnderscore]
def IsValidRateBounds [Fintype ι] (E : Finset (ι × ι)) (h : ℝ) (β_low β_high : ι → ι → ℝ)
    (δ_low δ_high Δ_bar : ι → ℝ) : Prop :=
  0 < h ∧
  (∀ e ∈ E, 0 < β_low e.1 e.2 ∧ β_low e.1 e.2 ≤ β_high e.1 e.2) ∧
  (∀ i j, (i, j) ∉ E → β_low i j = 0 ∧ β_high i j = 0) ∧
  (∀ i, 0 < δ_low i ∧ δ_low i ≤ δ_high i ∧ δ_high i < Δ_bar i ∧ h * Δ_bar i ≤ 1) ∧
  (∀ i, h * ∑ j : ι, β_high i j ≤ 1)

/-- Admissibility of a single rate pair `(β, δ)` within `[β_low, β_high] × [δ_low, δ_high]`. -/
@[expose, nolint defsWithUnderscore]
def IsAdmissibleRate (E : Finset (ι × ι)) (β_low β_high : ι → ι → ℝ)
    (δ_low δ_high : ι → ℝ) (β : ι → ι → ℝ) (δ : ι → ℝ) : Prop :=
  (∀ e ∈ E, β_low e.1 e.2 ≤ β e.1 e.2 ∧ β e.1 e.2 ≤ β_high e.1 e.2) ∧
  (∀ i j, (i, j) ∉ E → β i j = 0) ∧
  (∀ i, δ_low i ≤ δ i ∧ δ i ≤ δ_high i)

/-- Lower rate bounds are admissible. -/
lemma isAdmissibleRate_low [Fintype ι] {E : Finset (ι × ι)} {h : ℝ} {β_low β_high : ι → ι → ℝ}
    {δ_low δ_high Δ_bar : ι → ℝ} (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar) :
    IsAdmissibleRate E β_low β_high δ_low δ_high β_low δ_high :=
  ⟨fun e he ↦ ⟨le_rfl, (hb.2.1 e he).2⟩, fun i j hij ↦ (hb.2.2.1 i j hij).1,
   fun i ↦ ⟨(hb.2.2.2.1 i).2.1, le_rfl⟩⟩

/-- Upper rate bounds are admissible. -/
lemma isAdmissibleRate_high [Fintype ι] {E : Finset (ι × ι)} {h : ℝ} {β_low β_high : ι → ι → ℝ}
    {δ_low δ_high Δ_bar : ι → ℝ} (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar) :
    IsAdmissibleRate E β_low β_high δ_low δ_high β_high δ_low :=
  ⟨fun e he ↦ ⟨(hb.2.1 e he).2, le_rfl⟩, fun i j hij ↦ (hb.2.2.1 i j hij).2,
   fun i ↦ ⟨le_rfl, (hb.2.2.2.1 i).2.1⟩⟩

/-- Entrywise nonnegativity of `sysMatrix` for admissible rates. -/
lemma sysMatrix_nonneg [Fintype ι] {E : Finset (ι × ι)} {h : ℝ} {β_low β_high : ι → ι → ℝ}
    {δ_low δ_high Δ_bar : ι → ℝ} (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    {β : ι → ι → ℝ} {δ : ι → ℝ} (hadm : IsAdmissibleRate E β_low β_high δ_low δ_high β δ) :
    EntrywiseLe 0 (sysMatrix E h β δ) := by
  classical
  intro i j
  simp only [Matrix.zero_apply, sysMatrix_apply]
  split_ifs with hij hmem
  · have h1 : h * δ i ≤ 1 := by
      have := (hb.2.2.2.1 i).2.2.1
      have := (hb.2.2.2.1 i).2.2.2
      have := (hadm.2.2 i).2
      nlinarith [hb.1]
    linarith
  · have hβ : 0 ≤ β i j := le_trans (hb.2.1 (i, j) hmem).1.le (hadm.1 (i, j) hmem).1
    exact mul_nonneg hb.1.le hβ
  · exact le_rfl

/-- Strict positivity of diagonal entries of `sysMatrix` for admissible rates. -/
lemma sysMatrix_diag_pos [Fintype ι] {E : Finset (ι × ι)} {h : ℝ} {β_low β_high : ι → ι → ℝ}
    {δ_low δ_high Δ_bar : ι → ℝ} (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    {β : ι → ι → ℝ} {δ : ι → ℝ} (hadm : IsAdmissibleRate E β_low β_high δ_low δ_high β δ)
    (i : ι) : 0 < sysMatrix E h β δ i i := by
  classical
  simp only [sysMatrix_apply, ↓reduceIte]
  have h1 : δ i < Δ_bar i := lt_of_le_of_lt (hadm.2.2 i).2 (hb.2.2.2.1 i).2.2.1
  have h2 : h * δ i < h * Δ_bar i := mul_lt_mul_of_pos_left h1 hb.1
  linarith [(hb.2.2.2.1 i).2.2.2]

/-- Entrywise comparison `EntrywiseLe (sysMatrix E h β₁ δ₁) (sysMatrix E h β₂ δ₂)` iff `β₁ ≤ β₂`
on `E` and `δ₂ ≤ δ₁`. -/
lemma sysMatrix_le_iff {E : Finset (ι × ι)} (hE : ∀ e ∈ E, e.1 ≠ e.2) {h : ℝ} (hh : 0 < h)
    (β₁ β₂ : ι → ι → ℝ) (δ₁ δ₂ : ι → ℝ) :
    EntrywiseLe (sysMatrix E h β₁ δ₁) (sysMatrix E h β₂ δ₂) ↔
      (∀ e ∈ E, β₁ e.1 e.2 ≤ β₂ e.1 e.2) ∧ (∀ i, δ₂ i ≤ δ₁ i) := by
  classical
  constructor
  · intro hle
    refine ⟨fun e he ↦ ?_, fun i ↦ ?_⟩
    · have hne : e.1 ≠ e.2 := hE e he
      have h1 := hle e.1 e.2
      simp only [sysMatrix_apply, hne, ↓reduceIte, he] at h1
      exact le_of_mul_le_mul_left h1 hh
    · have h1 := hle i i
      simp only [sysMatrix_apply, ↓reduceIte] at h1
      exact le_of_mul_le_mul_left (by linarith) hh
  · rintro ⟨hβ, hδ⟩ i j
    simp only [sysMatrix_apply]
    split_ifs with hij hmem
    · subst hij
      have := mul_le_mul_of_nonneg_left (hδ i) hh.le
      linarith
    · exact mul_le_mul_of_nonneg_left (hβ (i, j) hmem) hh.le
    · exact le_rfl

/-- One-step invariance of `[0, 1]^ι` under `nlStep`. -/
lemma nlStep_mem_unitCube [Fintype ι] {E : Finset (ι × ι)} (hE : ∀ e ∈ E, e.1 ≠ e.2)
    {h : ℝ} {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    {β : ι → ι → ℝ} {δ : ι → ℝ} (hadm : IsAdmissibleRate E β_low β_high δ_low δ_high β δ)
    {x : ι → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (i : ι) :
    nlStep E h β δ x i ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  rw [nlStep_apply hE]
  have hdiag_nonneg : 0 ≤ 1 - h * δ i := by
    have := sysMatrix_diag_pos hb hadm i
    simp only [sysMatrix_apply, ↓reduceIte] at this
    exact this.le
  have hdiag_le_one : 1 - h * δ i ≤ 1 := by
    have hδ_pos : 0 < δ i := lt_of_lt_of_le (hb.2.2.2.1 i).1 (hadm.2.2 i).1
    nlinarith [hb.1]
  have hsum_nonneg :
      0 ≤ h * ∑ j : ι, @ite _ ((i, j) ∈ E) (Classical.propDecidable _) (β i j * x j) 0 := by
    refine mul_nonneg hb.1.le (Finset.sum_nonneg fun j _ ↦ ?_)
    split_ifs with hmem
    · have hβ : 0 ≤ β i j := le_trans (hb.2.1 (i, j) hmem).1.le (hadm.1 (i, j) hmem).1
      exact mul_nonneg hβ (hx j).1
    · exact le_rfl
  have hsum_le_one :
      h * ∑ j : ι, (@ite _ ((i, j) ∈ E) (Classical.propDecidable _) (β i j * x j) 0) ≤ 1 := by
    calc
      h * ∑ j : ι, (@ite _ ((i, j) ∈ E) (Classical.propDecidable _) (β i j * x j) 0)
        ≤ h * ∑ j : ι, β_high i j := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hb.1.le
          split_ifs with hmem
          · have hβ_nonneg : 0 ≤ β i j := le_trans (hb.2.1 (i, j) hmem).1.le (hadm.1 (i, j) hmem).1
            calc
              β i j * x j ≤ β i j * 1 := mul_le_mul_of_nonneg_left (hx j).2 hβ_nonneg
              _ = β i j := mul_one _
              _ ≤ β_high i j := (hadm.1 (i, j) hmem).2
          · rw [(hb.2.2.1 i j hmem).2]
      _ ≤ 1 := hb.2.2.2.2 i
  have hxi0 : 0 ≤ x i := (hx i).1
  have hxi1 : 0 ≤ 1 - x i := sub_nonneg.mpr (hx i).2
  constructor
  · have h1 : 0 ≤ (1 - h * δ i) * x i := mul_nonneg hdiag_nonneg hxi0
    have h2 : 0 ≤ (1 - x i) *
        (h * ∑ j : ι, @ite _ ((i, j) ∈ E) (Classical.propDecidable _) (β i j * x j) 0) :=
      mul_nonneg hxi1 hsum_nonneg
    convert add_nonneg h1 h2
  · have h1 : (1 - h * δ i) * x i ≤ 1 * x i := mul_le_mul_of_nonneg_right hdiag_le_one hxi0
    have h2 : (1 - x i) *
        (h * ∑ j : ι, @ite _ ((i, j) ∈ E) (Classical.propDecidable _) (β i j * x j) 0) ≤
        (1 - x i) * 1 := mul_le_mul_of_nonneg_left hsum_le_one hxi1
    have h3 : (1 - h * δ i) * x i + (1 - x i) *
        (h * ∑ j : ι, @ite _ ((i, j) ∈ E) (Classical.propDecidable _) (β i j * x j) 0) ≤ 1 := by
      linarith
    convert h3

/-- Multi-step invariance of `[0, 1]^ι` along `nlTraj`. -/
lemma nlTraj_mem_unitCube [Fintype ι] {E : Finset (ι × ι)} (hE : ∀ e ∈ E, e.1 ≠ e.2)
    {h : ℝ} {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    {β_seq : ℕ → ι → ι → ℝ} {δ_seq : ℕ → ι → ℝ}
    (hadm : ∀ k, IsAdmissibleRate E β_low β_high δ_low δ_high (β_seq k) (δ_seq k))
    {x0 : ι → ℝ} (hx0 : ∀ i, x0 i ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) (i : ι) :
    nlTraj E h β_seq δ_seq x0 k i ∈ Set.Icc (0 : ℝ) 1 := by
  induction k generalizing i with
  | zero => exact hx0 i
  | succ k ih => exact nlStep_mem_unitCube hE hb (hadm k) ih i

/-- Entrywise comparison `VecLe 0 (nlTraj k)` and `VecLe (nlTraj k) (linTraj k)`
(`theory.tex:22`, `proof.tex:21-28`). -/
lemma nlTraj_le_linTraj [Fintype ι] {E : Finset (ι × ι)} (hE : ∀ e ∈ E, e.1 ≠ e.2)
    {h : ℝ} {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    {β_seq : ℕ → ι → ι → ℝ} {δ_seq : ℕ → ι → ℝ}
    (hadm : ∀ k, IsAdmissibleRate E β_low β_high δ_low δ_high (β_seq k) (δ_seq k))
    {x0 : ι → ℝ} (hx0 : ∀ i, x0 i ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    VecLe 0 (nlTraj E h β_seq δ_seq x0 k) ∧
      VecLe (nlTraj E h β_seq δ_seq x0 k) (linTraj E h β_seq δ_seq x0 k) := by
  classical
  induction k with
  | zero => exact ⟨fun i ↦ (hx0 i).1, VecLe.refl x0⟩
  | succ k ih =>
    have hcube := nlTraj_mem_unitCube hE hb hadm hx0 k
    have hcube1 := nlTraj_mem_unitCube hE hb hadm hx0 (k + 1)
    refine ⟨fun i ↦ (hcube1 i).1, fun i ↦ ?_⟩
    rw [nlTraj_succ, linTraj_succ, nlStep_def, Matrix.sub_mulVec]
    have hA_nonneg := sysMatrix_nonneg hb (hadm k)
    have hB_nonneg : ∀ r : ι, 0 ≤ (Matrix.mulVec (nlMatrix E h (β_seq k)
        (nlTraj E h β_seq δ_seq x0 k)) (nlTraj E h β_seq δ_seq x0 k)) r := by
      intro r
      refine Finset.sum_nonneg fun j _ ↦ ?_
      simp only [nlMatrix_apply]
      split_ifs with hmem
      · have hβ : 0 ≤ β_seq k r j :=
          le_trans (hb.2.1 (r, j) hmem).1.le ((hadm k).1 (r, j) hmem).1
        exact mul_nonneg (mul_nonneg (mul_nonneg hb.1.le (hcube r).1) hβ) (hcube j).1
      · simp
    have hmono : Matrix.mulVec (sysMatrix E h (β_seq k) (δ_seq k))
        (nlTraj E h β_seq δ_seq x0 k) i ≤
        Matrix.mulVec (sysMatrix E h (β_seq k) (δ_seq k))
          (linTraj E h β_seq δ_seq x0 k) i := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (ih.2 j) (hA_nonneg i j)
    have hsub := hB_nonneg i
    simp only [Pi.sub_apply]
    linarith

end SpreadingDynamics

section RiskModel

variable {ι : Type*} [Fintype ι]

/-- Finite-horizon discounted cumulative risk `\sum_{k=0}^{T-1} \alpha^k C x(k)`. -/
@[expose, nolint defsWithUnderscore]
def partialRisk (c : ι → ℝ) (α : ℝ) (traj : ℕ → ι → ℝ) (T : ℕ) : ℝ :=
  ∑ k ∈ Finset.range T, α ^ k * (∑ i : ι, c i * traj k i)

/-- Definitional formula for `partialRisk`. -/
lemma partialRisk_def (c : ι → ℝ) (α : ℝ) (traj : ℕ → ι → ℝ) (T : ℕ) :
    partialRisk c α traj T = ∑ k ∈ Finset.range T, α ^ k * (∑ i : ι, c i * traj k i) := by rfl

/-- Infinite-horizon discounted outbreak risk `R(x) = \sum_{k=0}^\infty \alpha^k C x(k)`
(Eq. (4)). -/
@[nolint defsWithUnderscore]
noncomputable def risk (c : ι → ℝ) (α : ℝ) (traj : ℕ → ι → ℝ) : ℝ :=
  ∑' k : ℕ, α ^ k * (∑ i : ι, c i * traj k i)

/-- Definitional formula for `risk`. -/
lemma risk_def (c : ι → ℝ) (α : ℝ) (traj : ℕ → ι → ℝ) :
    risk c α traj = ∑' k : ℕ, α ^ k * (∑ i : ι, c i * traj k i) := by rfl

/-- If `0 ≤ c`, `0 ≤ α`, `0 ≤ traj`, and every finite partial sum `partialRisk c α traj T` is
bounded above by `B`, then the risk series is summable and `risk c α traj ≤ B`. -/
lemma summable_and_risk_le_of_partialRisk_le {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i)
    {α : ℝ} (hα : 0 ≤ α) {traj : ℕ → ι → ℝ} (htraj : ∀ k i, 0 ≤ traj k i)
    {B : ℝ} (hB : ∀ T : ℕ, partialRisk c α traj T ≤ B) :
    Summable (fun k : ℕ ↦ α ^ k * (∑ i : ι, c i * traj k i)) ∧ risk c α traj ≤ B := by
  have hterm_nonneg : ∀ k : ℕ, 0 ≤ α ^ k * (∑ i : ι, c i * traj k i) := fun k ↦
    mul_nonneg (pow_nonneg hα k) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (htraj k i))
  have hsum : Summable (fun k : ℕ ↦ α ^ k * (∑ i : ι, c i * traj k i)) :=
    summable_of_sum_range_le hterm_nonneg hB
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hB⟩

end RiskModel

section ResourceModel

variable {ι : Type*}

/-- Logarithmic resource allocation matrix `U(A^1, A^2)` from Eq. (7). -/
@[nolint defsWithUnderscore]
noncomputable def resourceAlloc (E : Finset (ι × ι)) (Δ_bar : ι → ℝ)
    (β₁ : ι → ι → ℝ) (δ₁ : ι → ℝ) (β₂ : ι → ι → ℝ) (δ₂ : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    @ite _ (i = j) (Classical.propDecidable _)
      (Real.log ((Δ_bar i - δ₁ i) / (Δ_bar i - δ₂ i)))
      (@ite _ ((i, j) ∈ E) (Classical.propDecidable _) (Real.log (β₁ i j / β₂ i j)) 0)

/-- Entrywise evaluation of `resourceAlloc`. -/
@[simp, grind =]
lemma resourceAlloc_apply (E : Finset (ι × ι)) (Δ_bar : ι → ℝ)
    (β₁ : ι → ι → ℝ) (δ₁ : ι → ℝ) (β₂ : ι → ι → ℝ) (δ₂ : ι → ℝ) (i j : ι) :
    resourceAlloc E Δ_bar β₁ δ₁ β₂ δ₂ i j =
      @ite _ (i = j) (Classical.propDecidable _)
        (Real.log ((Δ_bar i - δ₁ i) / (Δ_bar i - δ₂ i)))
        (@ite _ ((i, j) ∈ E) (Classical.propDecidable _) (Real.log (β₁ i j / β₂ i j)) 0) := by rfl

/-- Weighted resource cost `\Gamma(A^1, A^2) = \sum_{ij} W_{ij} U_{ij}(A^1, A^2)` from
Eq. (6). -/
@[expose, nolint defsWithUnderscore]
noncomputable def resourceCost [Fintype ι] (E : Finset (ι × ι)) (W : ι → ι → ℝ) (Δ_bar : ι → ℝ)
    (β₁ : ι → ι → ℝ) (δ₁ : ι → ℝ) (β₂ : ι → ι → ℝ) (δ₂ : ι → ℝ) : ℝ :=
  ∑ i : ι, ∑ j : ι, W i j * resourceAlloc E Δ_bar β₁ δ₁ β₂ δ₂ i j

/-- Definitional formula for `resourceCost`. -/
lemma resourceCost_def [Fintype ι] (E : Finset (ι × ι)) (W : ι → ι → ℝ) (Δ_bar : ι → ℝ)
    (β₁ : ι → ι → ℝ) (δ₁ : ι → ℝ) (β₂ : ι → ι → ℝ) (δ₂ : ι → ℝ) :
    resourceCost E W Δ_bar β₁ δ₁ β₂ δ₂ =
      ∑ i : ι, ∑ j : ι, W i j * resourceAlloc E Δ_bar β₁ δ₁ β₂ δ₂ i j := by rfl

/-- Exponential rate update `f(A^1, U)` from `problem.tex:65-73`: updates `\beta` and `\delta`
from a resource allocation matrix `U`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def applyResource (E : Finset (ι × ι)) (Δ_bar : ι → ℝ)
    (β₁ : ι → ι → ℝ) (δ₁ : ι → ℝ) (U : Matrix ι ι ℝ) : (ι → ι → ℝ) × (ι → ℝ) :=
  (fun i j ↦ @ite _ ((i, j) ∈ E) (Classical.propDecidable _) (β₁ i j * Real.exp (-U i j)) 0,
   fun i ↦ (1 - Real.exp (-U i i)) * Δ_bar i + Real.exp (-U i i) * δ₁ i)

/-- First component (infection-rate update) of `applyResource`. -/
@[simp]
lemma applyResource_fst (E : Finset (ι × ι)) (Δ_bar : ι → ℝ)
    (β₁ : ι → ι → ℝ) (δ₁ : ι → ℝ) (U : Matrix ι ι ℝ) :
    (applyResource E Δ_bar β₁ δ₁ U).1 =
      fun i j ↦ @ite _ ((i, j) ∈ E) (Classical.propDecidable _) (β₁ i j * Real.exp (-U i j)) 0 := by
  rfl

/-- Second component (recovery-rate update) of `applyResource`. -/
@[simp]
lemma applyResource_snd (E : Finset (ι × ι)) (Δ_bar : ι → ℝ)
    (β₁ : ι → ι → ℝ) (δ₁ : ι → ℝ) (U : Matrix ι ι ℝ) :
    (applyResource E Δ_bar β₁ δ₁ U).2 =
      fun i ↦ (1 - Real.exp (-U i i)) * Δ_bar i + Real.exp (-U i i) * δ₁ i := by
  rfl

/-- Left-inverse identity `applyResource ... (resourceAlloc ... β₁ δ₁ β₂ δ₂) = (β₂, δ₂)` for
positive rates below `Δ_bar`. -/
lemma applyResource_resourceAlloc {E : Finset (ι × ι)} (hE : ∀ e ∈ E, e.1 ≠ e.2)
    {Δ_bar : ι → ℝ} {β₁ β₂ : ι → ι → ℝ} {δ₁ δ₂ : ι → ℝ}
    (hβ₁ : ∀ e ∈ E, 0 < β₁ e.1 e.2) (hβ₂ : ∀ e ∈ E, 0 < β₂ e.1 e.2)
    (hβ₂_off : ∀ i j, (i, j) ∉ E → β₂ i j = 0)
    (hδ₁ : ∀ i, δ₁ i < Δ_bar i) (hδ₂ : ∀ i, δ₂ i < Δ_bar i) :
    applyResource E Δ_bar β₁ δ₁ (resourceAlloc E Δ_bar β₁ δ₁ β₂ δ₂) = (β₂, δ₂) := by
  classical
  ext i j
  · simp only [applyResource, resourceAlloc_apply]
    split_ifs with hmem hij
    · exfalso; exact hE (i, j) hmem hij
    · have h1 := hβ₁ (i, j) hmem
      have h2 := hβ₂ (i, j) hmem
      rw [← Real.log_inv, inv_div, Real.exp_log (div_pos h2 h1)]
      field_simp [h1.ne']
    · exact (hβ₂_off i j hmem).symm
  · simp only [applyResource, resourceAlloc_apply, ↓reduceIte]
    have h1 : 0 < Δ_bar i - δ₁ i := sub_pos.mpr (hδ₁ i)
    have h2 : 0 < Δ_bar i - δ₂ i := sub_pos.mpr (hδ₂ i)
    rw [← Real.log_inv, inv_div, Real.exp_log (div_pos h2 h1)]
    field_simp [h1.ne']
    ring

/-- Right-inverse identity `resourceAlloc ... (applyResource ... U) = U` for `U` supported on
`{i = j} ∪ E`. -/
lemma resourceAlloc_applyResource (E : Finset (ι × ι))
    {Δ_bar : ι → ℝ} {β₁ : ι → ι → ℝ} {δ₁ : ι → ℝ}
    (hβ₁ : ∀ e ∈ E, 0 < β₁ e.1 e.2) (hδ₁ : ∀ i, δ₁ i < Δ_bar i)
    {U : Matrix ι ι ℝ} (hU_off : ∀ i j, i ≠ j → (i, j) ∉ E → U i j = 0) :
    let res := applyResource E Δ_bar β₁ δ₁ U
    resourceAlloc E Δ_bar β₁ δ₁ res.1 res.2 = U := by
  classical
  dsimp only [applyResource]
  ext i j
  simp only [resourceAlloc_apply]
  split_ifs with hij hmem
  · subst hij
    have h1 : 0 < Δ_bar i - δ₁ i := sub_pos.mpr (hδ₁ i)
    have hdiff : Δ_bar i - ((1 - Real.exp (-U i i)) * Δ_bar i + Real.exp (-U i i) * δ₁ i) =
        Real.exp (-U i i) * (Δ_bar i - δ₁ i) := by ring
    rw [hdiff, div_mul_cancel_right₀ h1.ne', ← Real.exp_neg, neg_neg, Real.log_exp]
  · have h1 := hβ₁ (i, j) hmem
    rw [mul_comm (β₁ i j), div_mul_cancel_right₀ h1.ne', ← Real.exp_neg, neg_neg, Real.log_exp]
  · exact (hU_off i j hij hmem).symm

/-- Additive semigroup law
`applyResource ... (applyResource ... U₁) U₂ = applyResource ... (U₁ + U₂)`. -/
lemma applyResource_add (E : Finset (ι × ι)) (Δ_bar : ι → ℝ)
    (β₁ : ι → ι → ℝ) (δ₁ : ι → ℝ) (U₁ U₂ : Matrix ι ι ℝ) :
    let r₁ := applyResource E Δ_bar β₁ δ₁ U₁
    applyResource E Δ_bar r₁.1 r₁.2 U₂ = applyResource E Δ_bar β₁ δ₁ (U₁ + U₂) := by
  classical
  dsimp only [applyResource]
  ext i j
  · simp only [Matrix.add_apply]
    split_ifs with hmem
    · rw [neg_add, Real.exp_add, mul_assoc]
    · rfl
  · simp only [Matrix.add_apply]
    rw [neg_add, Real.exp_add]
    ring

/-- Telescoping additivity of `resourceAlloc` across intermediate rate pairs `(β₁, δ₁)`. -/
lemma resourceAlloc_add (E : Finset (ι × ι))
    {Δ_bar : ι → ℝ} {β₀ β₁ β₂ : ι → ι → ℝ} {δ₀ δ₁ δ₂ : ι → ℝ}
    (hβ₀ : ∀ e ∈ E, 0 < β₀ e.1 e.2) (hβ₁ : ∀ e ∈ E, 0 < β₁ e.1 e.2)
    (hβ₂ : ∀ e ∈ E, 0 < β₂ e.1 e.2)
    (hδ₀ : ∀ i, δ₀ i < Δ_bar i) (hδ₁ : ∀ i, δ₁ i < Δ_bar i) (hδ₂ : ∀ i, δ₂ i < Δ_bar i) :
    resourceAlloc E Δ_bar β₀ δ₀ β₁ δ₁ + resourceAlloc E Δ_bar β₁ δ₁ β₂ δ₂ =
      resourceAlloc E Δ_bar β₀ δ₀ β₂ δ₂ := by
  classical
  ext i j
  simp only [Matrix.add_apply, resourceAlloc_apply]
  split_ifs with hij hmem
  · subst hij
    have h0 : 0 < Δ_bar i - δ₀ i := sub_pos.mpr (hδ₀ i)
    have h1 : 0 < Δ_bar i - δ₁ i := sub_pos.mpr (hδ₁ i)
    have h2 : 0 < Δ_bar i - δ₂ i := sub_pos.mpr (hδ₂ i)
    rw [← Real.log_mul (div_pos h0 h1).ne' (div_pos h1 h2).ne', div_mul_div_cancel₀ h1.ne']
  · have h0 := hβ₀ (i, j) hmem
    have h1 := hβ₁ (i, j) hmem
    have h2 := hβ₂ (i, j) hmem
    rw [← Real.log_mul (div_pos h0 h1).ne' (div_pos h1 h2).ne', div_mul_div_cancel₀ h1.ne']
  · exact add_zero 0

/-- Telescoping additivity of `resourceCost` across intermediate rate pairs `(β₁, δ₁)`. -/
lemma resourceCost_add [Fintype ι] (E : Finset (ι × ι))
    (W : ι → ι → ℝ) {Δ_bar : ι → ℝ} {β₀ β₁ β₂ : ι → ι → ℝ} {δ₀ δ₁ δ₂ : ι → ℝ}
    (hβ₀ : ∀ e ∈ E, 0 < β₀ e.1 e.2) (hβ₁ : ∀ e ∈ E, 0 < β₁ e.1 e.2)
    (hβ₂ : ∀ e ∈ E, 0 < β₂ e.1 e.2)
    (hδ₀ : ∀ i, δ₀ i < Δ_bar i) (hδ₁ : ∀ i, δ₁ i < Δ_bar i) (hδ₂ : ∀ i, δ₂ i < Δ_bar i) :
    resourceCost E W Δ_bar β₀ δ₀ β₁ δ₁ + resourceCost E W Δ_bar β₁ δ₁ β₂ δ₂ =
      resourceCost E W Δ_bar β₀ δ₀ β₂ δ₂ := by
  simp only [resourceCost_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hadd := congr_fun (congr_fun (resourceAlloc_add E hβ₀ hβ₁ hβ₂ hδ₀ hδ₁ hδ₂) i) j
  simp only [Matrix.add_apply] at hadd
  rw [← mul_add, hadd]

/-- Nonnegativity of `resourceAlloc` when `β₁ ≥ β₂ > 0` and `δ₁ ≤ δ₂ < Δ_bar`. -/
lemma resourceAlloc_nonneg {E : Finset (ι × ι)} {Δ_bar : ι → ℝ}
    {β₁ β₂ : ι → ι → ℝ} {δ₁ δ₂ : ι → ℝ}
    (hβ : ∀ e ∈ E, 0 < β₂ e.1 e.2 ∧ β₂ e.1 e.2 ≤ β₁ e.1 e.2)
    (hδ : ∀ i, δ₁ i ≤ δ₂ i ∧ δ₂ i < Δ_bar i) :
    EntrywiseLe 0 (resourceAlloc E Δ_bar β₁ δ₁ β₂ δ₂) := by
  classical
  intro i j
  simp only [Matrix.zero_apply, resourceAlloc_apply]
  split_ifs with hij hmem
  · subst hij
    have h2 : 0 < Δ_bar i - δ₂ i := sub_pos.mpr (hδ i).2
    have h12 : Δ_bar i - δ₂ i ≤ Δ_bar i - δ₁ i := sub_le_sub_left (hδ i).1 (Δ_bar i)
    exact Real.log_nonneg ((one_le_div h2).mpr h12)
  · have h2 := (hβ (i, j) hmem).1
    have h12 := (hβ (i, j) hmem).2
    exact Real.log_nonneg ((one_le_div h2).mpr h12)
  · exact le_rfl

/-- Nonnegativity of `resourceCost` when `W ≥ 0`, `β₁ ≥ β₂ > 0`, and `δ₁ ≤ δ₂ < Δ_bar`. -/
lemma resourceCost_nonneg [Fintype ι] {E : Finset (ι × ι)} {W : ι → ι → ℝ} (hW : ∀ i j, 0 ≤ W i j)
    {Δ_bar : ι → ℝ} {β₁ β₂ : ι → ι → ℝ} {δ₁ δ₂ : ι → ℝ}
    (hβ : ∀ e ∈ E, 0 < β₂ e.1 e.2 ∧ β₂ e.1 e.2 ≤ β₁ e.1 e.2)
    (hδ : ∀ i, δ₁ i ≤ δ₂ i ∧ δ₂ i < Δ_bar i) :
    0 ≤ resourceCost E W Δ_bar β₁ δ₁ β₂ δ₂ := by
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  exact mul_nonneg (hW i j) (resourceAlloc_nonneg hβ hδ i j)

/-- Zero-step resource cost `\Gamma(A, A) = 0`. -/
@[simp]
lemma resourceCost_self [Fintype ι] (E : Finset (ι × ι)) (W : ι → ι → ℝ) {Δ_bar : ι → ℝ}
    {β : ι → ι → ℝ} {δ : ι → ℝ} (hβ : ∀ e ∈ E, 0 < β e.1 e.2) (hδ : ∀ i, δ i < Δ_bar i) :
    resourceCost E W Δ_bar β δ β δ = 0 := by
  classical
  simp only [resourceCost_def, resourceAlloc_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs with hij hmem
  · subst hij
    have hpos : 0 < Δ_bar i - δ i := sub_pos.mpr (hδ i)
    simp [div_self hpos.ne']
  · simp [div_self (hβ (i, j) hmem).ne']
  · simp

end ResourceModel

section ProblemFormulations

variable {ι : Type*} [Fintype ι]

/-- Feasibility predicate for the original non-convex optimal control problem Eq. (9) over a
planning horizon `L` starting from previous rates `(β_prev, δ_prev)` and budget `Γ_bar`. -/
@[expose, nolint defsWithUnderscore]
def IsOcpFeasible (E : Finset (ι × ι)) (W : ι → ι → ℝ) (Δ_bar : ι → ℝ)
    (β_low : ι → ι → ℝ) (δ_high : ι → ℝ) (Γ_bar : ℝ) (L : ℕ)
    (β_prev : ι → ι → ℝ) (δ_prev : ι → ℝ)
    (β_plan : ℕ → ι → ι → ℝ) (δ_plan : ℕ → ι → ℝ) : Prop :=
  (∀ ℓ < L, ∀ i j, (i, j) ∉ E → β_plan ℓ i j = 0) ∧
  (∀ ℓ < L, ∀ e ∈ E,
    (if ℓ = 0 then β_prev e.1 e.2 else β_plan (ℓ - 1) e.1 e.2) ≥ β_plan ℓ e.1 e.2 ∧
      β_plan ℓ e.1 e.2 ≥ β_low e.1 e.2) ∧
  (∀ ℓ < L, ∀ i,
    (if ℓ = 0 then δ_prev i else δ_plan (ℓ - 1) i) ≤ δ_plan ℓ i ∧
      δ_plan ℓ i ≤ δ_high i) ∧
  (∀ ℓ < L,
    resourceCost E W Δ_bar
      (if ℓ = 0 then β_prev else β_plan (ℓ - 1))
      (if ℓ = 0 then δ_prev else δ_plan (ℓ - 1))
      (β_plan ℓ) (δ_plan ℓ) ≤ Γ_bar)

/-- Bellman superharmonicity condition Eq. (10) for a sequence of nonnegative priority
vectors `p(0), ..., p(L)` with terminal boundary condition `p(L) = p(L - 1)`. -/
@[expose, nolint defsWithUnderscore]
def IsBellmanSuperharmonic (E : Finset (ι × ι)) (h : ℝ) (c : ι → ℝ) (α : ℝ) (L : ℕ)
    (β_plan : ℕ → ι → ι → ℝ) (δ_plan : ℕ → ι → ℝ) (p : ℕ → ι → ℝ) : Prop :=
  1 ≤ L ∧
  (∀ ℓ ≤ L, ∀ i, 0 ≤ p ℓ i) ∧
  (∀ ℓ < L, ∀ j,
    c j + α * ∑ i : ι, p (ℓ + 1) i * sysMatrix E h (β_plan ℓ) (δ_plan ℓ) i j ≤ p ℓ j) ∧
  p L = p (L - 1)

/-- Linear risk upper bound `\bar{R}(x) = p(0) x` from `theory.tex:16`. -/
@[expose, nolint defsWithUnderscore]
def riskBound (p : ℕ → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i : ι, p 0 i * x i

/-- Definitional formula for `riskBound`. -/
lemma riskBound_def (p : ℕ → ι → ℝ) (x : ι → ℝ) :
    riskBound p x = ∑ i : ι, p 0 i * x i := by rfl

/-- Regularized objective `\bar{R}_\epsilon(p, x) = p(0) x + \epsilon \sum_i p_i(0)` of the
relaxed optimal control problem Eq. (12). -/
@[expose, nolint defsWithUnderscore]
def regRiskBound (ε : ℝ) (p : ℕ → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i : ι, p 0 i * (x i + ε)

/-- Definitional formula for `regRiskBound`. -/
lemma regRiskBound_def (ε : ℝ) (p : ℕ → ι → ℝ) (x : ι → ℝ) :
    regRiskBound ε p x = ∑ i : ι, p 0 i * (x i + ε) := by rfl

/-- Decomposition `regRiskBound ε p x = riskBound p x + ε * ∑ i, p 0 i`. -/
lemma regRiskBound_eq_riskBound_add (ε : ℝ) (p : ℕ → ι → ℝ) (x : ι → ℝ) :
    regRiskBound ε p x = riskBound p x + ε * ∑ i : ι, p 0 i := by
  simp only [regRiskBound_def, riskBound_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Feasibility predicate for the relaxed optimal control problem Eq. (12). -/
@[expose, nolint defsWithUnderscore]
def IsRelaxedOcpFeasible (E : Finset (ι × ι)) (h : ℝ) (W : ι → ι → ℝ)
    (Δ_bar : ι → ℝ) (β_low : ι → ι → ℝ) (δ_high : ι → ℝ) (c : ι → ℝ) (α Γ_bar : ℝ) (L : ℕ)
    (β_prev : ι → ι → ℝ) (δ_prev : ι → ℝ)
    (p : ℕ → ι → ℝ) (β_plan : ℕ → ι → ι → ℝ) (δ_plan : ℕ → ι → ℝ) : Prop :=
  IsOcpFeasible E W Δ_bar β_low δ_high Γ_bar L β_prev δ_prev β_plan δ_plan ∧
  IsBellmanSuperharmonic E h c α L β_plan δ_plan p

/-- Global optimality predicate for `(p_star, β_star, δ_star)` in the relaxed optimal control
problem Eq. (12). -/
@[expose, nolint defsWithUnderscore]
def IsRelaxedOcpOptimal (E : Finset (ι × ι)) (h : ℝ) (W : ι → ι → ℝ)
    (Δ_bar : ι → ℝ) (β_low : ι → ι → ℝ) (δ_high : ι → ℝ) (c : ι → ℝ) (α ε Γ_bar : ℝ) (L : ℕ)
    (β_prev : ι → ι → ℝ) (δ_prev : ι → ℝ) (x : ι → ℝ)
    (p_star : ℕ → ι → ℝ) (β_star : ℕ → ι → ι → ℝ) (δ_star : ℕ → ι → ℝ) : Prop :=
  IsRelaxedOcpFeasible E h W Δ_bar β_low δ_high c α Γ_bar L β_prev δ_prev p_star β_star δ_star ∧
  ∀ (p : ℕ → ι → ℝ) (β_plan : ℕ → ι → ι → ℝ) (δ_plan : ℕ → ι → ℝ),
    IsRelaxedOcpFeasible E h W Δ_bar β_low δ_high c α Γ_bar L β_prev δ_prev p β_plan δ_plan →
      regRiskBound ε p_star x ≤ regRiskBound ε p x

end ProblemFormulations

end Papers.arxiv_2210_15798
