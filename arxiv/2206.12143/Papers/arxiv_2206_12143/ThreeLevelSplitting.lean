module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr N. Vabishchevich, "Subdomain solution
   decomposition method for nonstationary problems", arXiv:2206.12143 (v1),
   https://arxiv.org/abs/2206.12143, DOI: https://doi.org/10.1016/j.jcp.2022.111679. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12143.SubdomainDecomposition
public import PaperLib.NumericalAnalysis.TimeIntegration.SolutionSplitting.SplitSchemes

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Three-Level Weighted and Diagonal Solution Splitting Schemes

This module formalizes the second-order three-level domain decomposition schemes and their
stability and truncation-error analysis from Section 4 of `arXiv:2206.12143v1` (lines 770–958,
Theorems 5 and 6), proved strictly under standard Lean axioms:

- **Three-level weighted vector scheme and Crank–Nicolson initialization (Theorem 5)**:
  `IsGridThreeLevelScheme`, `IsVectorThreeLevelScheme` (`(4.16)–(4.17)`), Crank–Nicolson
  initialization `IsThreeLevelCNInit` with unique solvability and vector/scalar energy estimates,
  Samarskii canonical reduction `vectorThreeLevel_canonical_iff` (`(4.19)`), unconditional
  stability `thm_five_vectorThreeLevel_stability` (`(4.18)`) at $\sigma \ge \tfrac{1}{4}$, unique
  step/trajectory solvability, and $\sigma = \tfrac{1}{4}$ scalar midpoint specialization
  `thm_five_quarter_scalar_midpoint_bound`.
- **Three-level explicit-implicit diagonal splitting scheme (Theorem 6)**:
  `IsDiagThreeLevelScheme` (`(4.20)–(4.21)`), regularizer `threeLevelDiagReg`
  ($\bm C = \sigma \tau^2 \bm A_0 - \tfrac{1}{4} \tau^2 \bm A \ge 0$ for $\sigma \ge p / 4$),
  canonical reduction `diagThreeLevel_canonical_iff` (`(4.23)`), unconditional stability
  `thm_six_diagThreeLevel_stability` (`(4.22)`), midpoint and synthesized scalar corollaries, and
  decoupled subdomain step solvability `existsUnique_diagThreeLevel_step`.
- **Three-level splitting error equation and $O(\tau^2 h^{-3/2})$ truncation analysis**:
  canonical error scheme `diagThreeLevel_error_scheme` (`(4.24)–(4.25)`) driven by
  `diagThreeLevelErrorSource`, midpoint error bound `diagThreeLevel_error_energy_bound`, exact
  splitting into `threeLevelStdResidual` ($\bm\psi_0$) and `threeLevelSplitResidual` ($\bm\psi_1$),
  and explicit non-overlapping square-mesh $O(\tau^2 h^{-3/2})$ bound
  `norm_threeLevel_truncation_residual_rpow_le`.

## Formalization Notes

1. Equation `(4.22)` in Theorem 6 writes $\bm y^{n+1}, \bm y^n$ for the explicit-implicit solution
   $\bm w^{n+1}, \bm w^n$ of `(4.20)–(4.21)`.
2. Equation `(4.24)` lists $n = 0, 1, \dots, N - 1$, whereas $\bm r^n$, $\bm s^n$, and
   $\bm \psi^n = -\bm C (\bm w^{n+1} - 2 \bm w^n + \bm w^{n-1}) / \tau^2$ are indexed over
   $n = 1, 2, \dots, N - 1$.
3. Line 944 writes $\frac{dv}{dt}(t^{n+1})$ for $\frac{d^2 v}{dt^2}(t^n)$, and lines 944, 948, 952
   write $R_\alpha R_\alpha^*$ for $R_\alpha^* R_\alpha$ (with $\|A u\|$ retained universally via
   `norm_diagBlockOp_subdomain_le`).
-/

public section

namespace Papers.arxiv_2206_12143

open scoped InnerProductSpace Papers.arxiv_2206_12143
open PaperLib.NumericalAnalysis.SolutionSplitting

/-! ### 1. Three-Level Weighted Vector Scheme, CN Initialization, and Theorem 5 -/

section ScalarThreeLevel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Scalar three-level weighted scheme on $n = 1, \dots, N - 1$ with $y^0 = v_0, y^1 = v_1$. -/
def IsGridThreeLevelScheme (A : H →L[ℝ] H) (σ τ : ℝ) (N : ℕ) (v₀ v₁ : H) (φ y : ℕ → H) : Prop :=
  y 0 = v₀ ∧ y 1 = v₁ ∧
    ∀ n, 1 ≤ n → n < N → IsThreeLevelWeightedStep A σ τ (y (n - 1)) (y n) (y (n + 1)) (φ n)

theorem isGridThreeLevelScheme_def (A : H →L[ℝ] H) (σ τ : ℝ) (N : ℕ) (v₀ v₁ : H) (φ y : ℕ → H) :
    IsGridThreeLevelScheme A σ τ N v₀ v₁ φ y = (y 0 = v₀ ∧ y 1 = v₁ ∧
      ∀ n, 1 ≤ n → n < N → IsThreeLevelWeightedStep A σ τ (y (n - 1)) (y n) (y (n + 1)) (φ n)) :=
  by rfl

@[simp, grind =]
theorem isGridThreeLevelScheme_iff (A : H →L[ℝ] H) (σ τ : ℝ) (N : ℕ) (v₀ v₁ : H) (φ y : ℕ → H) :
    IsGridThreeLevelScheme A σ τ N v₀ v₁ φ y ↔ y 0 = v₀ ∧ y 1 = v₁ ∧
      ∀ n, 1 ≤ n → n < N → IsThreeLevelWeightedStep A σ τ (y (n - 1)) (y n) (y (n + 1)) (φ n) :=
  by rfl

end ScalarThreeLevel

private lemma existsUnique_threeLevel_trajectory {E : Type*} {Step : E → E → E → ℕ → Prop}
    (v₀ v₁ : E) (hstep_ex : ∀ (n : ℕ) (u₀ u₁ : E), ∃! u₂ : E, Step u₀ u₁ u₂ n) :
    (∃ y : ℕ → E, y 0 = v₀ ∧ y 1 = v₁ ∧ ∀ n, 1 ≤ n → Step (y (n - 1)) (y n) (y (n + 1)) n) ∧
      ∀ N : ℕ, ∀ y₁ y₂ : ℕ → E,
        (y₁ 0 = v₀ ∧ y₁ 1 = v₁ ∧
          ∀ n, 1 ≤ n → n < N → Step (y₁ (n - 1)) (y₁ n) (y₁ (n + 1)) n) →
        (y₂ 0 = v₀ ∧ y₂ 1 = v₁ ∧
          ∀ n, 1 ≤ n → n < N → Step (y₂ (n - 1)) (y₂ n) (y₂ (n + 1)) n) →
        ∀ n ≤ N, y₁ n = y₂ n := by
  classical
  let pairSeq : ℕ → E × E := fun k ↦
    Nat.rec (v₀, v₁) (fun m p ↦ (p.2, (hstep_ex (m + 1) p.1 p.2).choose)) k
  refine ⟨⟨fun k ↦ (pairSeq k).1, rfl, rfl, fun n hn1 ↦ ?_⟩, fun N y₁ y₂ hy₁ hy₂ n hn ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
    simpa only [Nat.add_sub_cancel] using
      (hstep_ex (m + 1) (pairSeq m).1 (pairSeq m).2).choose_spec.1
  · have hboth : ∀ k ≤ N, (k = 0 → y₁ 0 = y₂ 0) ∧
        (1 ≤ k → y₁ (k - 1) = y₂ (k - 1) ∧ y₁ k = y₂ k) := by
      intro k hk
      induction k with
      | zero => exact ⟨fun _ ↦ hy₁.1.trans hy₂.1.symm, fun h ↦ by omega⟩
      | succ m ih =>
        refine ⟨fun h ↦ by omega, fun _ ↦ ?_⟩
        cases m with
        | zero => exact ⟨hy₁.1.trans hy₂.1.symm, hy₁.2.1.trans hy₂.2.1.symm⟩
        | succ r =>
          obtain ⟨heq0, heq1⟩ := (ih (by omega)).2 (by omega)
          have hs1 := hy₁.2.2 (r + 1) (by omega) (by omega)
          have hs2 := hy₂.2.2 (r + 1) (by omega) (by omega)
          simp only [Nat.add_sub_cancel] at heq0 hs1 hs2
          rw [← heq0, ← heq1] at hs2
          exact ⟨heq1, (hstep_ex (r + 1) (y₁ r) (y₁ (r + 1))).unique hs1 hs2⟩
    cases n with
    | zero => exact (hboth 0 hn).1 rfl
    | succ m => exact ((hboth (m + 1) hn).2 (by omega)).2

private lemma secondDiff_eq_diffQuot_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (τ : ℝ) (w₀ w₁ w₂ : E) :
    (1 / τ) • (threeLevelDiffQuot τ w₁ w₂ - threeLevelDiffQuot τ w₀ w₁) =
      (1 / τ ^ 2) • (w₂ - (2 : ℝ) • w₁ + w₀) := by
  rw [threeLevelDiffQuot_def, threeLevelDiffQuot_def, ← smul_sub, smul_smul]
  rw [show 1 / τ * (1 / τ) = 1 / τ ^ 2 by ring]; congr 1; module

section VectorThreeLevel

variable {ι : Type*} [Fintype ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {Hα : ι → Type*} [∀ α, NormedAddCommGroup (Hα α)] [∀ α, InnerProductSpace ℝ (Hα α)]
  [∀ α, CompleteSpace (Hα α)]

/-- Decomposed vector three-level weighted scheme on `PiLp 2 Hα` driven by `liftedBlockOp R A`. -/
def IsVectorThreeLevelScheme (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (σ τ : ℝ) (N : ℕ)
    (v₀_vec v₁_vec : PiLp 2 Hα) (φ_vec y : ℕ → PiLp 2 Hα) : Prop :=
  y 0 = v₀_vec ∧ y 1 = v₁_vec ∧ ∀ n, 1 ≤ n → n < N →
    IsThreeLevelWeightedStep (liftedBlockOp R A) σ τ (y (n - 1)) (y n) (y (n + 1)) (φ_vec n)

theorem isVectorThreeLevelScheme_def (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (σ τ : ℝ) (N : ℕ)
    (v₀_vec v₁_vec : PiLp 2 Hα) (φ_vec y : ℕ → PiLp 2 Hα) :
    IsVectorThreeLevelScheme R A σ τ N v₀_vec v₁_vec φ_vec y =
      (y 0 = v₀_vec ∧ y 1 = v₁_vec ∧ ∀ n, 1 ≤ n → n < N →
        IsThreeLevelWeightedStep (liftedBlockOp R A) σ τ
          (y (n - 1)) (y n) (y (n + 1)) (φ_vec n)) := by rfl

@[simp, grind =]
theorem isVectorThreeLevelScheme_iff (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (σ τ : ℝ) (N : ℕ)
    (v₀_vec v₁_vec : PiLp 2 Hα) (φ_vec y : ℕ → PiLp 2 Hα) :
    IsVectorThreeLevelScheme R A σ τ N v₀_vec v₁_vec φ_vec y ↔
      y 0 = v₀_vec ∧ y 1 = v₁_vec ∧ ∀ n, 1 ≤ n → n < N →
        IsThreeLevelWeightedStep (liftedBlockOp R A) σ τ
          (y (n - 1)) (y n) (y (n + 1)) (φ_vec n) := by rfl

/-- Second-order Crank–Nicolson initialization step computing $\widetilde{\bm v}^1$ from
$\bm v^0$. -/
def IsThreeLevelCNInit (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (τ : ℝ)
    (v₀_vec v₁_vec φ_half : PiLp 2 Hα) : Prop :=
  IsTwoLevelWeightedStep (liftedBlockOp R A) (1 / 2 : ℝ) τ v₀_vec v₁_vec φ_half

theorem isThreeLevelCNInit_def (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (τ : ℝ)
    (v₀_vec v₁_vec φ_half : PiLp 2 Hα) :
    IsThreeLevelCNInit R A τ v₀_vec v₁_vec φ_half =
      IsTwoLevelWeightedStep (liftedBlockOp R A) (1 / 2 : ℝ) τ v₀_vec v₁_vec φ_half := by rfl

@[simp, grind =]
theorem isThreeLevelCNInit_iff (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (τ : ℝ)
    (v₀_vec v₁_vec φ_half : PiLp 2 Hα) :
    IsThreeLevelCNInit R A τ v₀_vec v₁_vec φ_half ↔
      (1 / τ) • (v₁_vec - v₀_vec) +
        liftedBlockOp R A ((1 / 2 : ℝ) • v₁_vec + (1 - 1 / 2 : ℝ) • v₀_vec) = φ_half := by
  rw [isThreeLevelCNInit_def, isTwoLevelWeightedStep_iff]

/-- Midpoint-average form of `IsThreeLevelCNInit`. -/
theorem isThreeLevelCNInit_iff_midpoint (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (τ : ℝ)
    (v₀_vec v₁_vec φ_half : PiLp 2 Hα) :
    IsThreeLevelCNInit R A τ v₀_vec v₁_vec φ_half ↔
      (1 / τ) • (v₁_vec - v₀_vec) +
        liftedBlockOp R A ((1 / 2 : ℝ) • (v₁_vec + v₀_vec)) = φ_half := by
  rw [isThreeLevelCNInit_iff, show (1 / 2 : ℝ) • v₁_vec + (1 - 1 / 2 : ℝ) • v₀_vec =
    (1 / 2 : ℝ) • (v₁_vec + v₀_vec) by module]

private lemma frameSynthesis_liftedBlockOp {R : ∀ α, H →L[ℝ] Hα α} (hR : IsTightFrame R)
    (A : H →L[ℝ] H) (v : PiLp 2 Hα) :
    frameSynthesis R (liftedBlockOp R A v) = A (frameSynthesis R v) := by
  rw [liftedBlockOp_apply]
  exact DFunLike.congr_fun (frameSynthesis_comp_adjoint hR) (A (frameSynthesis R v))

private lemma frameSynthesis_threeLevelAvg (R : ∀ α, H →L[ℝ] Hα α) (u₀ u₁ : PiLp 2 Hα) :
    frameSynthesis R (threeLevelAvg u₀ u₁) =
      threeLevelAvg (frameSynthesis R u₀) (frameSynthesis R u₁) := by
  rw [threeLevelAvg_def, threeLevelAvg_def, map_smul, map_add]

private lemma energyNormSq_liftedBlockOp_eq (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H)
    (v : PiLp 2 Hα) :
    energyNormSq (liftedBlockOp R A) v = energyNormSq A (frameSynthesis R v) := by
  rw [energyNormSq_def, energyNormSq_def, inner_liftedBlockOp]

/-- Unique solvability and energy stability of `IsThreeLevelCNInit` when $0 \le A$ and
$\tau > 0$. -/
theorem existsUnique_threeLevelCNInit (R : ∀ α, H →L[ℝ] Hα α) {A : H →L[ℝ] H} (hA : 0 ≤ A)
    {τ : ℝ} (hτ : 0 < τ) (v₀_vec φ_half : PiLp 2 Hα) :
    (∃! v₁_vec : PiLp 2 Hα, IsThreeLevelCNInit R A τ v₀_vec v₁_vec φ_half) ∧
      ∀ v₁_vec : PiLp 2 Hα, IsThreeLevelCNInit R A τ v₀_vec v₁_vec φ_half →
        energyNormSq (liftedBlockOp R A) v₁_vec ≤
          energyNormSq (liftedBlockOp R A) v₀_vec + (1 / 2 : ℝ) * τ * ‖φ_half‖ ^ 2 := by
  have hL : 0 ≤ liftedBlockOp R A := nonneg_liftedBlockOp (R := R) hA
  have hAsym := (ContinuousLinearMap.nonneg_iff_isPositive.mp hA).isSymmetric
  have hLsym := liftedBlockOp_isSymmetric (R := R) hAsym
  refine ⟨existsUnique_twoLevelWeighted_step hL (by norm_num : (0 : ℝ) ≤ 1 / 2) hτ v₀_vec φ_half,
    fun v₁_vec hinit ↦ ?_⟩
  have hcan := (isTwoLevelCanonicalStep_of_weighted (liftedBlockOp R A) (1 / 2 : ℝ) hτ.ne'
    v₀_vec v₁_vec φ_half).mp hinit
  have hD : 0 ≤ ((1 / 2 : ℝ) - 1 / 2) • liftedBlockOp R A :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr
      ((ContinuousLinearMap.nonneg_iff_isPositive.mp hL).smul_of_nonneg (by norm_num))
  have hbd := twoLevelCanonical_step_bound hLsym hD hτ hcan
  rwa [← energyNormSq_eq_inner_right hLsym v₁_vec,
    ← energyNormSq_eq_inner_right hLsym v₀_vec] at hbd

/-- Scalar step reduction and synthesized $A$-energy estimate for `IsThreeLevelCNInit` on a tight
operator frame when $\bm v^0 = S^* v^0$ and $\bm \varphi^{1/2} = S^* \varphi^{1/2}$. -/
theorem threeLevelCNInit_scalar_energy_bound {R : ∀ α, H →L[ℝ] Hα α} (hR : IsTightFrame R)
    {A : H →L[ℝ] H} (hA : 0 ≤ A) {τ : ℝ} (hτ : 0 < τ)
    {v₀_vec v₁_vec φ_half : PiLp 2 Hα} {v₀ φ_half_H : H}
    (hinit : IsThreeLevelCNInit R A τ v₀_vec v₁_vec φ_half)
    (hv₀ : v₀_vec = (frameSynthesis R).adjoint v₀)
    (hφ : φ_half = (frameSynthesis R).adjoint φ_half_H) :
    IsTwoLevelWeightedStep A (1 / 2 : ℝ) τ v₀ (frameSynthesis R v₁_vec) φ_half_H ∧
      energyNormSq A (frameSynthesis R v₁_vec) ≤
        energyNormSq A v₀ + (1 / 2 : ℝ) * τ * ‖φ_half_H‖ ^ 2 := by
  have hS_adj : ∀ u : H, frameSynthesis R ((frameSynthesis R).adjoint u) = u :=
    fun u ↦ DFunLike.congr_fun (frameSynthesis_comp_adjoint hR) u
  refine ⟨?_, ?_⟩
  · rw [isTwoLevelWeightedStep_iff]
    have happ := congrArg (frameSynthesis R)
      ((isThreeLevelCNInit_iff R A τ v₀_vec v₁_vec φ_half).mp hinit)
    rw [map_add, map_smul, map_sub, frameSynthesis_liftedBlockOp hR,
      map_add (frameSynthesis R), map_smul (frameSynthesis R), map_smul (frameSynthesis R),
      hv₀, hφ, hS_adj v₀, hS_adj φ_half_H] at happ
    exact happ
  · have hvec := (existsUnique_threeLevelCNInit R hA hτ v₀_vec φ_half).2 v₁_vec hinit
    rwa [energyNormSq_liftedBlockOp_eq, energyNormSq_liftedBlockOp_eq, hv₀, hS_adj v₀, hφ,
      frameSynthesis_adjoint_norm hR] at hvec

/-- Equivalence between `IsVectorThreeLevelScheme` and the Samarskii canonical three-level form
with regularizer $\bm D = (\sigma - \tfrac{1}{4}) \tau^2 \bm A$ whenever $\tau \ne 0$. -/
theorem vectorThreeLevel_canonical_iff (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (σ : ℝ)
    {τ : ℝ} (hτ : τ ≠ 0) (N : ℕ) (v₀_vec v₁_vec : PiLp 2 Hα) (φ_vec y : ℕ → PiLp 2 Hα) :
    IsVectorThreeLevelScheme R A σ τ N v₀_vec v₁_vec φ_vec y ↔
      y 0 = v₀_vec ∧ y 1 = v₁_vec ∧ ∀ n, 1 ≤ n → n < N →
        IsThreeLevelCanonicalStep (liftedBlockOp R A)
          (((σ - 1 / 4) * τ ^ 2) • liftedBlockOp R A) τ
          (y (n - 1)) (y n) (y (n + 1)) (φ_vec n) := by
  rw [isVectorThreeLevelScheme_iff]
  refine and_congr_right' (and_congr_right' (forall_congr' fun n ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_))
  exact isThreeLevelCanonicalStep_of_weighted (liftedBlockOp R A) σ hτ _ _ _ _

/-- Unique step solvability of the vector three-level weighted scheme for $0 \le A, \sigma \ge 0,
\tau > 0$. -/
theorem existsUnique_vectorThreeLevel_step (R : ∀ α, H →L[ℝ] Hα α) {A : H →L[ℝ] H} (hA : 0 ≤ A)
    {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 < τ) (y₀ y₁ φ : PiLp 2 Hα) :
    ∃! y₂ : PiLp 2 Hα, IsThreeLevelWeightedStep (liftedBlockOp R A) σ τ y₀ y₁ y₂ φ :=
  existsUnique_threeLevelWeighted_step_of_nonneg (nonneg_liftedBlockOp (R := R) hA) hσ hτ y₀ y₁ φ

/-- Existence and uniqueness on $\{0, \dots, N\}$ for `IsVectorThreeLevelScheme` when
$0 \le A$, $\sigma \ge 0$, and $\tau > 0$. -/
theorem existsUnique_vectorThreeLevelScheme (R : ∀ α, H →L[ℝ] Hα α) {A : H →L[ℝ] H}
    (hA : 0 ≤ A) {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 < τ) (N : ℕ)
    (v₀_vec v₁_vec : PiLp 2 Hα) (φ_vec : ℕ → PiLp 2 Hα) :
    (∃ y : ℕ → PiLp 2 Hα, IsVectorThreeLevelScheme R A σ τ N v₀_vec v₁_vec φ_vec y) ∧
      ∀ y₁ y₂ : ℕ → PiLp 2 Hα,
        IsVectorThreeLevelScheme R A σ τ N v₀_vec v₁_vec φ_vec y₁ →
        IsVectorThreeLevelScheme R A σ τ N v₀_vec v₁_vec φ_vec y₂ →
        ∀ n ≤ N, y₁ n = y₂ n := by
  have hex := existsUnique_threeLevel_trajectory v₀_vec v₁_vec
    (fun m u₀ u₁ ↦ existsUnique_vectorThreeLevel_step R hA hσ hτ u₀ u₁ (φ_vec m))
  rcases hex with ⟨⟨y, hy0, hy1, hstep⟩, huniq⟩
  refine ⟨⟨y, (isVectorThreeLevelScheme_iff R A σ τ N v₀_vec v₁_vec φ_vec y).mpr
    ⟨hy0, hy1, fun n hn1 _ ↦ hstep n hn1⟩⟩, fun y₁ y₂ hy₁ hy₂ n hn ↦ ?_⟩
  exact huniq N y₁ y₂
    ((isVectorThreeLevelScheme_iff R A σ τ N v₀_vec v₁_vec φ_vec y₁).mp hy₁)
    ((isVectorThreeLevelScheme_iff R A σ τ N v₀_vec v₁_vec φ_vec y₂).mp hy₂) n hn

/-- Operator-level canonical energy estimate for `IsVectorThreeLevelScheme` when `A` is symmetric
and $\tau > 0$. -/
theorem vectorThreeLevel_canonical_energy_bound {R : ∀ α, H →L[ℝ] Hα α} {A : H →L[ℝ] H}
    (hA : A.IsSymmetric) (σ : ℝ) {τ : ℝ} (hτ : 0 < τ) {N : ℕ}
    {v₀_vec v₁_vec : PiLp 2 Hα} {φ_vec y : ℕ → PiLp 2 Hα}
    (hscheme : IsVectorThreeLevelScheme R A σ τ N v₀_vec v₁_vec φ_vec y) {n : ℕ} (hn : n < N) :
    ((σ - 1 / 4) * τ ^ 2) *
        energyNormSq (liftedBlockOp R A) (threeLevelDiffQuot τ (y n) (y (n + 1))) +
      energyNormSq (liftedBlockOp R A) (threeLevelAvg (y n) (y (n + 1))) ≤
    ((σ - 1 / 4) * τ ^ 2) *
        energyNormSq (liftedBlockOp R A) (threeLevelDiffQuot τ v₀_vec v₁_vec) +
      energyNormSq (liftedBlockOp R A) (threeLevelAvg v₀_vec v₁_vec) +
      (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc 1 n, τ * ‖φ_vec m‖ ^ 2 := by
  rcases (isVectorThreeLevelScheme_iff R A σ τ N v₀_vec v₁_vec φ_vec y).mp hscheme with
    ⟨hy0, hy1, hstep⟩
  have hLsym := liftedBlockOp_isSymmetric (R := R) hA
  have hbd := threeLevelWeighted_canonical_energy_bound hLsym σ hτ n
    (fun k hk1 hkn ↦ hstep k hk1 (Nat.lt_of_le_of_lt hkn hn))
  rw [hy0, hy1] at hbd
  simpa only [energyNormSq_eq_inner_right hLsym] using hbd

/-- Operator-level midpoint-average energy bound for `IsVectorThreeLevelScheme` when $0 \le A$,
$\sigma \ge \tfrac{1}{4}$, and $\tau > 0$. -/
theorem vectorThreeLevel_midpoint_energy_bound {R : ∀ α, H →L[ℝ] Hα α} {A : H →L[ℝ] H}
    (hA : 0 ≤ A) {σ τ : ℝ} (hσ : 1 / 4 ≤ σ) (hτ : 0 < τ) {N : ℕ}
    {v₀_vec v₁_vec : PiLp 2 Hα} {φ_vec y : ℕ → PiLp 2 Hα}
    (hscheme : IsVectorThreeLevelScheme R A σ τ N v₀_vec v₁_vec φ_vec y) {n : ℕ} (hn : n < N) :
    energyNormSq (liftedBlockOp R A) (threeLevelAvg (y n) (y (n + 1))) ≤
      ((σ - 1 / 4) * τ ^ 2) *
          energyNormSq (liftedBlockOp R A) (threeLevelDiffQuot τ v₀_vec v₁_vec) +
        energyNormSq (liftedBlockOp R A) (threeLevelAvg v₀_vec v₁_vec) +
        (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc 1 n, τ * ‖φ_vec m‖ ^ 2 := by
  have hAsym := (ContinuousLinearMap.nonneg_iff_isPositive.mp hA).isSymmetric
  have hnn : 0 ≤ ((σ - 1 / 4) * τ ^ 2) *
      energyNormSq (liftedBlockOp R A) (threeLevelDiffQuot τ (y n) (y (n + 1))) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hσ) (sq_nonneg τ))
      (energyNormSq_nonneg (nonneg_liftedBlockOp (R := R) hA) _)
  linarith [vectorThreeLevel_canonical_energy_bound hAsym σ hτ hscheme hn]

/-- Synthesizing any trajectory of `IsVectorThreeLevelScheme` on a tight operator frame with
lifted initial states and lifted forcing yields a trajectory of `IsGridThreeLevelScheme`. -/
theorem isGridThreeLevelScheme_frameSynthesis {R : ∀ α, H →L[ℝ] Hα α} (hR : IsTightFrame R)
    {A : H →L[ℝ] H} {σ τ : ℝ} {N : ℕ} {v₀_vec v₁_vec : PiLp 2 Hα} {φ_vec y : ℕ → PiLp 2 Hα}
    {v₀ v₁_tilde : H} {φ : ℕ → H}
    (hscheme : IsVectorThreeLevelScheme R A σ τ N v₀_vec v₁_vec φ_vec y)
    (hv₀ : v₀_vec = (frameSynthesis R).adjoint v₀)
    (hv₁ : v₁_vec = (frameSynthesis R).adjoint v₁_tilde)
    (hφ : ∀ m, 1 ≤ m → m < N → φ_vec m = (frameSynthesis R).adjoint (φ m)) :
    IsGridThreeLevelScheme A σ τ N v₀ v₁_tilde φ (fun k ↦ frameSynthesis R (y k)) := by
  have hS_adj : ∀ u : H, frameSynthesis R ((frameSynthesis R).adjoint u) = u :=
    fun u ↦ DFunLike.congr_fun (frameSynthesis_comp_adjoint hR) u
  rcases (isVectorThreeLevelScheme_iff R A σ τ N v₀_vec v₁_vec φ_vec y).mp hscheme with
    ⟨hy0, hy1, hstep⟩
  rw [isGridThreeLevelScheme_iff]
  refine ⟨by rw [hy0, hv₀, hS_adj], by rw [hy1, hv₁, hS_adj], fun m hm1 hmN ↦ ?_⟩
  rw [isThreeLevelWeightedStep_iff]
  have happ := congrArg (frameSynthesis R)
    ((isThreeLevelWeightedStep_iff _ σ τ _ _ _ _).mp (hstep m hm1 hmN))
  rw [map_add, map_smul, map_sub, frameSynthesis_liftedBlockOp hR,
    map_add (frameSynthesis R), map_add (frameSynthesis R), map_smul (frameSynthesis R),
    map_smul (frameSynthesis R), map_smul (frameSynthesis R), hφ m hm1 hmN, hS_adj] at happ
  exact happ

/-- At $\sigma = \tfrac{1}{4}$ on a tight frame, the synthesized scalar trajectory
$y_{\mathrm{scal}}^k = S \bm y^k$ solves `IsGridThreeLevelScheme` and obeys the semi-integer
midpoint $A$-energy bound. -/
theorem vectorThreeLevel_quarter_scalar_bound {R : ∀ α, H →L[ℝ] Hα α} (hR : IsTightFrame R)
    {A : H →L[ℝ] H} (hA : A.IsSymmetric) {τ : ℝ} (hτ : 0 < τ) {N : ℕ}
    {v₀_vec v₁_vec : PiLp 2 Hα} {φ_vec y : ℕ → PiLp 2 Hα} {v₀ v₁_tilde : H} {φ : ℕ → H}
    (hscheme : IsVectorThreeLevelScheme R A (1 / 4 : ℝ) τ N v₀_vec v₁_vec φ_vec y)
    (hv₀ : v₀_vec = (frameSynthesis R).adjoint v₀)
    (hv₁ : v₁_vec = (frameSynthesis R).adjoint v₁_tilde)
    (hφ : ∀ m, 1 ≤ m → m < N → φ_vec m = (frameSynthesis R).adjoint (φ m)) :
    IsGridThreeLevelScheme A (1 / 4 : ℝ) τ N v₀ v₁_tilde φ (fun k ↦ frameSynthesis R (y k)) ∧
      ∀ n < N,
        energyNormSq A (threeLevelAvg (frameSynthesis R (y n)) (frameSynthesis R (y (n + 1)))) ≤
          energyNormSq A (threeLevelAvg v₀ v₁_tilde) +
            (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc 1 n, τ * ‖φ m‖ ^ 2 := by
  have hS_adj : ∀ u : H, frameSynthesis R ((frameSynthesis R).adjoint u) = u :=
    fun u ↦ DFunLike.congr_fun (frameSynthesis_comp_adjoint hR) u
  refine ⟨isGridThreeLevelScheme_frameSynthesis hR hscheme hv₀ hv₁ hφ, fun n hn ↦ ?_⟩
  have hcan := vectorThreeLevel_canonical_energy_bound hA (1 / 4 : ℝ) hτ hscheme hn
  simp only [sub_self, zero_mul, zero_add] at hcan
  rw [energyNormSq_liftedBlockOp_eq, frameSynthesis_threeLevelAvg,
    energyNormSq_liftedBlockOp_eq, frameSynthesis_threeLevelAvg, hv₀, hv₁,
    hS_adj v₀, hS_adj v₁_tilde] at hcan
  have hsum : ∑ m ∈ Finset.Icc 1 n, τ * ‖φ_vec m‖ ^ 2 =
      ∑ m ∈ Finset.Icc 1 n, τ * ‖φ m‖ ^ 2 :=
    Finset.sum_congr rfl fun m hm ↦ by
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmn⟩
      rw [hφ m hm1 (Nat.lt_of_le_of_lt hmn hn), frameSynthesis_adjoint_norm hR]
  rwa [hsum] at hcan

end VectorThreeLevel

section GridTheoremFive

variable {N₁ N₂ p : ℕ} {h₁ h₂ : ℝ}

/-- Unconditional stability of the three-level weighted subdomain vector scheme on
`DecomposedGridH` with spatial operator `gridEllipticOp` for $\sigma \ge \tfrac{1}{4}$ and
$\tau > 0$. -/
theorem thm_five_vectorThreeLevel_stability {l₁ l₂ k₁ c₁ σ τ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hl₁ : (N₁ : ℝ) * h₁ = l₁) (hl₂ : (N₂ : ℝ) * h₂ = l₂)
    (hk₁ : 0 < k₁) (hc₁ : 0 < c₁) {k c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk : ∀ x ∈ rectDomain l₁ l₂, k₁ ≤ k x) (hc : ∀ x ∈ rectDomain l₁ l₂, c₁ ≤ c x)
    {ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)} (hcov : IsGridCover ω_sub)
    (hσ : 1 / 4 ≤ σ) (hτ : 0 < τ) {N : ℕ}
    {v₀_vec v₁_vec : DecomposedGridH ω_sub h₁ h₂ hh₁ hh₂}
    {φ_vec y : ℕ → DecomposedGridH ω_sub h₁ h₂ hh₁ hh₂}
    (hscheme : IsVectorThreeLevelScheme (subdomainRestrict ω_sub hh₁ hh₂)
      (gridEllipticOp hh₁ hh₂ k c) σ τ N v₀_vec v₁_vec φ_vec y)
    {n : ℕ} (hn : n < N) :
    IsTightFrame (subdomainRestrict ω_sub hh₁ hh₂) ∧
      0 ≤ ((σ - 1 / 4) * τ ^ 2) •
        liftedBlockOp (subdomainRestrict ω_sub hh₁ hh₂) (gridEllipticOp hh₁ hh₂ k c) ∧
      ((σ - 1 / 4) * τ ^ 2) *
          energyNormSq
            (liftedBlockOp (subdomainRestrict ω_sub hh₁ hh₂) (gridEllipticOp hh₁ hh₂ k c))
            (threeLevelDiffQuot τ (y n) (y (n + 1))) +
        energyNormSq
          (liftedBlockOp (subdomainRestrict ω_sub hh₁ hh₂) (gridEllipticOp hh₁ hh₂ k c))
          (threeLevelAvg (y n) (y (n + 1))) ≤
      ((σ - 1 / 4) * τ ^ 2) *
          energyNormSq
            (liftedBlockOp (subdomainRestrict ω_sub hh₁ hh₂) (gridEllipticOp hh₁ hh₂ k c))
            (threeLevelDiffQuot τ v₀_vec v₁_vec) +
        energyNormSq
          (liftedBlockOp (subdomainRestrict ω_sub hh₁ hh₂) (gridEllipticOp hh₁ hh₂ k c))
          (threeLevelAvg v₀_vec v₁_vec) +
        (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc 1 n, τ * ‖φ_vec m‖ ^ 2 := by
  have hk0 : ∀ x ∈ rectDomain l₁ l₂, 0 ≤ k x := fun x hx ↦ hk₁.le.trans (hk x hx)
  have hAnonneg := nonneg_gridEllipticOp hh₁ hh₂ hl₁ hl₂ hc₁.le hk0 hc
  have hLpos := ContinuousLinearMap.nonneg_iff_isPositive.mp
    (nonneg_liftedBlockOp (R := subdomainRestrict ω_sub hh₁ hh₂) hAnonneg)
  have hDnonneg : 0 ≤ ((σ - 1 / 4) * τ ^ 2) •
      liftedBlockOp (subdomainRestrict ω_sub hh₁ hh₂) (gridEllipticOp hh₁ hh₂ k c) :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (hLpos.smul_of_nonneg (mul_nonneg (sub_nonneg.mpr hσ) (sq_nonneg τ)))
  exact ⟨isTightFrame_subdomainRestrict hcov hh₁ hh₂, hDnonneg,
    vectorThreeLevel_canonical_energy_bound (gridEllipticOp_isSymmetric hh₁ hh₂ k c) σ hτ
      hscheme hn⟩

/-- Scalar midpoint specialization at $\sigma = \tfrac{1}{4}$ for the subdomain-decomposed
parabolic grid problem on `GridH`. -/
theorem thm_five_quarter_scalar_midpoint_bound {τ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (k c : EuclideanSpace ℝ (Fin 2) → ℝ)
    {ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)} (hcov : IsGridCover ω_sub)
    (hτ : 0 < τ) {N : ℕ}
    {v₀_vec v₁_vec : DecomposedGridH ω_sub h₁ h₂ hh₁ hh₂}
    {φ_vec y : ℕ → DecomposedGridH ω_sub h₁ h₂ hh₁ hh₂}
    {v₀ v₁_tilde : GridH N₁ N₂ h₁ h₂ hh₁ hh₂} {φ : ℕ → GridH N₁ N₂ h₁ h₂ hh₁ hh₂}
    (hscheme : IsVectorThreeLevelScheme (subdomainRestrict ω_sub hh₁ hh₂)
      (gridEllipticOp hh₁ hh₂ k c) (1 / 4 : ℝ) τ N v₀_vec v₁_vec φ_vec y)
    (hv₀ : v₀_vec = (frameSynthesis (subdomainRestrict ω_sub hh₁ hh₂)).adjoint v₀)
    (hv₁ : v₁_vec = (frameSynthesis (subdomainRestrict ω_sub hh₁ hh₂)).adjoint v₁_tilde)
    (hφ : ∀ m, 1 ≤ m → m < N →
      φ_vec m = (frameSynthesis (subdomainRestrict ω_sub hh₁ hh₂)).adjoint (φ m)) :
    IsGridThreeLevelScheme (gridEllipticOp hh₁ hh₂ k c) (1 / 4 : ℝ) τ N v₀ v₁_tilde φ
        (fun m ↦ frameSynthesis (subdomainRestrict ω_sub hh₁ hh₂) (y m)) ∧
      ∀ n < N,
        energyNormSq (gridEllipticOp hh₁ hh₂ k c)
            (threeLevelAvg (frameSynthesis (subdomainRestrict ω_sub hh₁ hh₂) (y n))
              (frameSynthesis (subdomainRestrict ω_sub hh₁ hh₂) (y (n + 1)))) ≤
          energyNormSq (gridEllipticOp hh₁ hh₂ k c) (threeLevelAvg v₀ v₁_tilde) +
            (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc 1 n, τ * ‖φ m‖ ^ 2 :=
  vectorThreeLevel_quarter_scalar_bound (isTightFrame_subdomainRestrict hcov hh₁ hh₂)
    (gridEllipticOp_isSymmetric hh₁ hh₂ k c) hτ hscheme hv₀ hv₁ hφ

end GridTheoremFive

/-! ### 2. Three-Level Diagonal Explicit-Implicit Scheme and Theorem 6 -/

section DiagThreeLevel

variable {ι : Type*} [Fintype ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {Hα : ι → Type*} [∀ α, NormedAddCommGroup (Hα α)] [∀ α, InnerProductSpace ℝ (Hα α)]
  [∀ α, CompleteSpace (Hα α)]

/-- Three-level explicit-implicit block-diagonal solution splitting scheme on `PiLp 2 Hα`. -/
def IsDiagThreeLevelScheme (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (σ τ : ℝ) (N : ℕ)
    (v₀_vec v₁_vec : PiLp 2 Hα) (φ_vec w : ℕ → PiLp 2 Hα) : Prop :=
  w 0 = v₀_vec ∧ w 1 = v₁_vec ∧ ∀ n, 1 ≤ n → n < N →
    IsThreeLevelDiagSplitStep R A σ τ (w (n - 1)) (w n) (w (n + 1)) (φ_vec n)

theorem isDiagThreeLevelScheme_def (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (σ τ : ℝ) (N : ℕ)
    (v₀_vec v₁_vec : PiLp 2 Hα) (φ_vec w : ℕ → PiLp 2 Hα) :
    IsDiagThreeLevelScheme R A σ τ N v₀_vec v₁_vec φ_vec w =
      (w 0 = v₀_vec ∧ w 1 = v₁_vec ∧ ∀ n, 1 ≤ n → n < N →
        IsThreeLevelDiagSplitStep R A σ τ (w (n - 1)) (w n) (w (n + 1)) (φ_vec n)) := by rfl

@[simp, grind =]
theorem isDiagThreeLevelScheme_iff (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (σ τ : ℝ) (N : ℕ)
    (v₀_vec v₁_vec : PiLp 2 Hα) (φ_vec w : ℕ → PiLp 2 Hα) :
    IsDiagThreeLevelScheme R A σ τ N v₀_vec v₁_vec φ_vec w ↔
      w 0 = v₀_vec ∧ w 1 = v₁_vec ∧ ∀ n, 1 ≤ n → n < N →
        IsThreeLevelDiagSplitStep R A σ τ (w (n - 1)) (w n) (w (n + 1)) (φ_vec n) := by rfl

/-- Three-level diagonal splitting regularizer $\bm C = \tau^2 (\sigma \bm A_0 - \tfrac{1}{4}
\bm A)$. -/
noncomputable def threeLevelDiagReg (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H)
    (σ τ : ℝ) : PiLp 2 Hα →L[ℝ] PiLp 2 Hα :=
  (τ ^ 2) • (σ • diagBlockOp R A - (1 / 4 : ℝ) • liftedBlockOp R A)

theorem threeLevelDiagReg_def (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (σ τ : ℝ) :
    threeLevelDiagReg R A σ τ =
      (τ ^ 2) • (σ • diagBlockOp R A - (1 / 4 : ℝ) • liftedBlockOp R A) := by rfl

@[simp, grind =]
theorem threeLevelDiagReg_apply (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (σ τ : ℝ)
    (v : PiLp 2 Hα) :
    threeLevelDiagReg R A σ τ v =
      (τ ^ 2) • (σ • diagBlockOp R A v - (1 / 4 : ℝ) • liftedBlockOp R A v) := by
  rw [threeLevelDiagReg_def, smul_apply, sub_apply, smul_apply, smul_apply]

/-- Symmetry of `threeLevelDiagReg R A σ τ` when `A` is symmetric. -/
theorem threeLevelDiagReg_isSymmetric (R : ∀ α, H →L[ℝ] Hα α) {A : H →L[ℝ] H}
    (hA : A.IsSymmetric) (σ τ : ℝ) : (threeLevelDiagReg R A σ τ).IsSymmetric := by
  rw [threeLevelDiagReg_def]
  exact (((diagBlockOp_isSymmetric (R := R) hA).smul (by simp)).sub
    ((liftedBlockOp_isSymmetric (R := R) hA).smul (by simp))).smul (by simp)

/-- Positive semidefiniteness `0 ≤ threeLevelDiagReg R A σ τ` when $0 \le A$ and
$|\iota| / 4 \le \sigma$. -/
theorem nonneg_threeLevelDiagReg (R : ∀ α, H →L[ℝ] Hα α) {A : H →L[ℝ] H} (hA : 0 ≤ A)
    {σ : ℝ} (hσ : (Fintype.card ι : ℝ) / 4 ≤ σ) (τ : ℝ) :
    0 ≤ threeLevelDiagReg R A σ τ := by
  rw [threeLevelDiagReg_def]; exact nonneg_threeLevelDiagRegularizer R hA hσ τ

/-- Equivalence between `IsDiagThreeLevelScheme` and the Samarskii canonical three-level form with
regularizer `threeLevelDiagReg R A σ τ` whenever $\tau \ne 0$. -/
theorem diagThreeLevel_canonical_iff (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (σ : ℝ)
    {τ : ℝ} (hτ : τ ≠ 0) (N : ℕ) (v₀_vec v₁_vec : PiLp 2 Hα) (φ_vec w : ℕ → PiLp 2 Hα) :
    IsDiagThreeLevelScheme R A σ τ N v₀_vec v₁_vec φ_vec w ↔
      w 0 = v₀_vec ∧ w 1 = v₁_vec ∧ ∀ n, 1 ≤ n → n < N →
        IsThreeLevelCanonicalStep (liftedBlockOp R A)
          (threeLevelDiagReg R A σ τ) τ (w (n - 1)) (w n) (w (n + 1)) (φ_vec n) := by
  rw [isDiagThreeLevelScheme_iff, threeLevelDiagReg_def]
  refine and_congr_right' (and_congr_right' (forall_congr' fun n ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_))
  exact isThreeLevelDiagSplitStep_iff_canonical R A σ hτ _ _ _ _

/-- Decoupled block-invertibility and unique step solvability for `IsThreeLevelDiagSplitStep` when
$0 \le A$, $\sigma \ge 0$, and $\tau > 0$. -/
theorem existsUnique_diagThreeLevel_step (R : ∀ α, H →L[ℝ] Hα α) {A : H →L[ℝ] H} (hA : 0 ≤ A)
    {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 < τ) (w₀ w₁ φ : PiLp 2 Hα) :
    (∀ α : ι, IsUnit (1 + (2 * σ * τ) • (R α).comp (A.comp (R α).adjoint))) ∧
      ∃! w₂ : PiLp 2 Hα, IsThreeLevelDiagSplitStep R A σ τ w₀ w₁ w₂ φ :=
  ⟨fun α ↦ isUnit_one_add_smul_diagBlock R hA
      (mul_nonneg (mul_nonneg (by norm_num) hσ) hτ.le) α,
    existsUnique_threeLevelDiagSplit_step R hA hσ hτ w₀ w₁ φ⟩

/-- Existence and uniqueness on $\{0, \dots, N\}$ for `IsDiagThreeLevelScheme` when $0 \le A$,
$\sigma \ge 0$, and $\tau > 0$. -/
theorem existsUnique_diagThreeLevelScheme (R : ∀ α, H →L[ℝ] Hα α) {A : H →L[ℝ] H}
    (hA : 0 ≤ A) {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 < τ) (N : ℕ)
    (v₀_vec v₁_vec : PiLp 2 Hα) (φ_vec : ℕ → PiLp 2 Hα) :
    (∃ w : ℕ → PiLp 2 Hα, IsDiagThreeLevelScheme R A σ τ N v₀_vec v₁_vec φ_vec w) ∧
      ∀ w₁ w₂ : ℕ → PiLp 2 Hα,
        IsDiagThreeLevelScheme R A σ τ N v₀_vec v₁_vec φ_vec w₁ →
        IsDiagThreeLevelScheme R A σ τ N v₀_vec v₁_vec φ_vec w₂ →
        ∀ n ≤ N, w₁ n = w₂ n := by
  have hex := existsUnique_threeLevel_trajectory v₀_vec v₁_vec
    (fun m u₀ u₁ ↦ existsUnique_threeLevelDiagSplit_step R hA hσ hτ u₀ u₁ (φ_vec m))
  rcases hex with ⟨⟨w, hw0, hw1, hstep⟩, huniq⟩
  refine ⟨⟨w, (isDiagThreeLevelScheme_iff R A σ τ N v₀_vec v₁_vec φ_vec w).mpr
    ⟨hw0, hw1, fun n hn1 _ ↦ hstep n hn1⟩⟩, fun w₁ w₂ hw₁ hw₂ n hn ↦ ?_⟩
  exact huniq N w₁ w₂
    ((isDiagThreeLevelScheme_iff R A σ τ N v₀_vec v₁_vec φ_vec w₁).mp hw₁)
    ((isDiagThreeLevelScheme_iff R A σ τ N v₀_vec v₁_vec φ_vec w₂).mp hw₂) n hn

/-- Operator-level canonical energy estimate for `IsDiagThreeLevelScheme` when `A` is symmetric
and $\tau > 0$. -/
theorem diagThreeLevel_canonical_energy_bound {R : ∀ α, H →L[ℝ] Hα α} {A : H →L[ℝ] H}
    (hA : A.IsSymmetric) (σ : ℝ) {τ : ℝ} (hτ : 0 < τ) {N : ℕ}
    {v₀_vec v₁_vec : PiLp 2 Hα} {φ_vec w : ℕ → PiLp 2 Hα}
    (hscheme : IsDiagThreeLevelScheme R A σ τ N v₀_vec v₁_vec φ_vec w) {n : ℕ} (hn : n < N) :
    energyNormSq (threeLevelDiagReg R A σ τ) (threeLevelDiffQuot τ (w n) (w (n + 1))) +
        energyNormSq (liftedBlockOp R A) (threeLevelAvg (w n) (w (n + 1))) ≤
      energyNormSq (threeLevelDiagReg R A σ τ) (threeLevelDiffQuot τ v₀_vec v₁_vec) +
        energyNormSq (liftedBlockOp R A) (threeLevelAvg v₀_vec v₁_vec) +
        (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc 1 n, τ * ‖φ_vec m‖ ^ 2 := by
  rcases (diagThreeLevel_canonical_iff R A σ hτ.ne' N v₀_vec v₁_vec φ_vec w).mp hscheme with
    ⟨hw0, hw1, hstep⟩
  have hLsym := liftedBlockOp_isSymmetric (R := R) hA
  have hCsym := threeLevelDiagReg_isSymmetric R hA σ τ
  have hbd := threeLevelCanonical_energy_bound hLsym hCsym hτ n
    (fun k hk1 hkn ↦ hstep k hk1 (Nat.lt_of_le_of_lt hkn hn))
  rw [hw0, hw1] at hbd
  simpa only [energyNormSq_eq_inner_right hLsym, energyNormSq_eq_inner_right hCsym] using hbd

/-- Operator-level midpoint energy bound for `IsDiagThreeLevelScheme` when $0 \le A$,
$|\iota| / 4 \le \sigma$, and $\tau > 0$. -/
theorem diagThreeLevel_midpoint_energy_bound {R : ∀ α, H →L[ℝ] Hα α} {A : H →L[ℝ] H}
    (hA : 0 ≤ A) {σ τ : ℝ} (hσ : (Fintype.card ι : ℝ) / 4 ≤ σ) (hτ : 0 < τ) {N : ℕ}
    {v₀_vec v₁_vec : PiLp 2 Hα} {φ_vec w : ℕ → PiLp 2 Hα}
    (hscheme : IsDiagThreeLevelScheme R A σ τ N v₀_vec v₁_vec φ_vec w) {n : ℕ} (hn : n < N) :
    energyNormSq (liftedBlockOp R A) (threeLevelAvg (w n) (w (n + 1))) ≤
      energyNormSq (threeLevelDiagReg R A σ τ) (threeLevelDiffQuot τ v₀_vec v₁_vec) +
        energyNormSq (liftedBlockOp R A) (threeLevelAvg v₀_vec v₁_vec) +
        (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc 1 n, τ * ‖φ_vec m‖ ^ 2 := by
  have hAsym := (ContinuousLinearMap.nonneg_iff_isPositive.mp hA).isSymmetric
  have hnn : 0 ≤ energyNormSq (threeLevelDiagReg R A σ τ)
      (threeLevelDiffQuot τ (w n) (w (n + 1))) :=
    energyNormSq_nonneg (nonneg_threeLevelDiagReg R hA hσ τ) _
  linarith [diagThreeLevel_canonical_energy_bound hAsym σ hτ hscheme hn]

/-- Synthesized scalar midpoint $A$-energy bound for `IsDiagThreeLevelScheme` on a tight frame. -/
theorem diagThreeLevel_synthesized_midpoint_bound {R : ∀ α, H →L[ℝ] Hα α} (hR : IsTightFrame R)
    {A : H →L[ℝ] H} (hA : 0 ≤ A) {σ τ : ℝ} (hσ : (Fintype.card ι : ℝ) / 4 ≤ σ) (hτ : 0 < τ)
    {N : ℕ} {v₀_vec v₁_vec : PiLp 2 Hα} {φ_vec w : ℕ → PiLp 2 Hα} {v₀ v₁_tilde : H} {φ : ℕ → H}
    (hscheme : IsDiagThreeLevelScheme R A σ τ N v₀_vec v₁_vec φ_vec w)
    (hv₀ : v₀_vec = (frameSynthesis R).adjoint v₀)
    (hv₁ : v₁_vec = (frameSynthesis R).adjoint v₁_tilde)
    (hφ : ∀ m, 1 ≤ m → m < N → φ_vec m = (frameSynthesis R).adjoint (φ m))
    {n : ℕ} (hn : n < N) :
    energyNormSq A (threeLevelAvg (frameSynthesis R (w n)) (frameSynthesis R (w (n + 1)))) ≤
      energyNormSq (threeLevelDiagReg R A σ τ) (threeLevelDiffQuot τ v₀_vec v₁_vec) +
        energyNormSq A (threeLevelAvg v₀ v₁_tilde) +
        (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc 1 n, τ * ‖φ m‖ ^ 2 := by
  have hS_adj : ∀ u : H, frameSynthesis R ((frameSynthesis R).adjoint u) = u :=
    fun u ↦ DFunLike.congr_fun (frameSynthesis_comp_adjoint hR) u
  have hbd := diagThreeLevel_midpoint_energy_bound hA hσ hτ hscheme hn
  rw [energyNormSq_liftedBlockOp_eq, frameSynthesis_threeLevelAvg,
    energyNormSq_liftedBlockOp_eq, frameSynthesis_threeLevelAvg,
    hv₀, hv₁, hS_adj v₀, hS_adj v₁_tilde, ← hv₀, ← hv₁] at hbd
  have hsum : ∑ m ∈ Finset.Icc 1 n, τ * ‖φ_vec m‖ ^ 2 =
      ∑ m ∈ Finset.Icc 1 n, τ * ‖φ m‖ ^ 2 :=
    Finset.sum_congr rfl fun m hm ↦ by
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmn⟩
      rw [hφ m hm1 (Nat.lt_of_le_of_lt hmn hn), frameSynthesis_adjoint_norm hR]
  rwa [hsum] at hbd

/-! ### 3. Three-Level Diagonal Error System and Leading Truncation Decomposition -/

/-- Error forcing $\bm \psi^n = -\bm C \frac{\bm w^{n+1} - 2 \bm w^n + \bm w^{n-1}}{\tau^2}$
driving $\bm z^n = \bm w^n - \bm y^n$. -/
noncomputable def diagThreeLevelErrorSource (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H)
    (σ τ : ℝ) (w : ℕ → PiLp 2 Hα) (n : ℕ) : PiLp 2 Hα :=
  -(threeLevelDiagReg R A σ τ) ((1 / τ ^ 2) • (w (n + 1) - (2 : ℝ) • w n + w (n - 1)))

theorem diagThreeLevelErrorSource_def (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H)
    (σ τ : ℝ) (w : ℕ → PiLp 2 Hα) :
    diagThreeLevelErrorSource R A σ τ w = fun n ↦
      -(threeLevelDiagReg R A σ τ)
        ((1 / τ ^ 2) • (w (n + 1) - (2 : ℝ) • w n + w (n - 1))) := by rfl

@[simp, grind =]
theorem diagThreeLevelErrorSource_apply (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H)
    (σ τ : ℝ) (w : ℕ → PiLp 2 Hα) (n : ℕ) :
    diagThreeLevelErrorSource R A σ τ w n =
      -(threeLevelDiagReg R A σ τ)
        ((1 / τ ^ 2) • (w (n + 1) - (2 : ℝ) • w n + w (n - 1))) := by rfl

/-- Exact canonical error scheme satisfied by $\bm z^n = \bm w^n - \bm y^n$ comparing
`IsDiagThreeLevelScheme` with weight $\sigma$ against `IsVectorThreeLevelScheme` with weight
$\tfrac{1}{4}$ under matching initial data and forcing. -/
theorem diagThreeLevel_error_scheme {R : ∀ α, H →L[ℝ] Hα α} {A : H →L[ℝ] H}
    {σ τ : ℝ} (hτ : τ ≠ 0) {N : ℕ} {v₀_vec v₁_vec : PiLp 2 Hα} {φ_vec w y : ℕ → PiLp 2 Hα}
    (hw : IsDiagThreeLevelScheme R A σ τ N v₀_vec v₁_vec φ_vec w)
    (hy : IsVectorThreeLevelScheme R A (1 / 4 : ℝ) τ N v₀_vec v₁_vec φ_vec y) :
    w 0 - y 0 = 0 ∧ w 1 - y 1 = 0 ∧ ∀ n, 1 ≤ n → n < N →
      IsThreeLevelCanonicalStep (liftedBlockOp R A) 0 τ
        (w (n - 1) - y (n - 1)) (w n - y n) (w (n + 1) - y (n + 1))
        (diagThreeLevelErrorSource R A σ τ w n) := by
  rcases (diagThreeLevel_canonical_iff R A σ hτ N v₀_vec v₁_vec φ_vec w).mp hw with
    ⟨hw0, hw1, hw_step⟩
  rcases (vectorThreeLevel_canonical_iff R A (1 / 4 : ℝ) hτ N v₀_vec v₁_vec φ_vec y).mp hy with
    ⟨hy0, hy1, hy_step⟩
  refine ⟨by rw [hw0, hy0, sub_self], by rw [hw1, hy1, sub_self], fun n hn1 hnN ↦ ?_⟩
  have hy_zero : IsThreeLevelCanonicalStep (liftedBlockOp R A) 0 τ
      (y (n - 1)) (y n) (y (n + 1)) (φ_vec n) := by simpa using hy_step n hn1 hnN
  have hdiff := threeLevelCanonical_diff_step hy_zero (hw_step n hn1 hnN)
  rwa [secondDiff_eq_diffQuot_sub, ← diagThreeLevelErrorSource_apply] at hdiff

/-- Cumulative midpoint energy estimate for the splitting error $\bm z^n = \bm w^n - \bm y^n$ and
its synthesized scalar counterpart $S \bm w^n - S \bm y^n$ when `A` is symmetric and $\tau > 0$. -/
theorem diagThreeLevel_error_energy_bound {R : ∀ α, H →L[ℝ] Hα α} {A : H →L[ℝ] H}
    (hA : A.IsSymmetric) {σ τ : ℝ} (hτ : 0 < τ) {N : ℕ}
    {v₀_vec v₁_vec : PiLp 2 Hα} {φ_vec w y : ℕ → PiLp 2 Hα}
    (hw : IsDiagThreeLevelScheme R A σ τ N v₀_vec v₁_vec φ_vec w)
    (hy : IsVectorThreeLevelScheme R A (1 / 4 : ℝ) τ N v₀_vec v₁_vec φ_vec y)
    {n : ℕ} (hn : n < N) :
    energyNormSq (liftedBlockOp R A) (threeLevelAvg (w n - y n) (w (n + 1) - y (n + 1))) ≤
        (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc 1 n, τ * ‖diagThreeLevelErrorSource R A σ τ w m‖ ^ 2 ∧
      energyNormSq A
          (threeLevelAvg (frameSynthesis R (w n) - frameSynthesis R (y n))
            (frameSynthesis R (w (n + 1)) - frameSynthesis R (y (n + 1)))) ≤
        (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc 1 n, τ * ‖diagThreeLevelErrorSource R A σ τ w m‖ ^ 2 := by
  rcases (diagThreeLevel_canonical_iff R A σ hτ.ne' N v₀_vec v₁_vec φ_vec w).mp hw with
    ⟨hw0, hw1, hw_step⟩
  rcases (vectorThreeLevel_canonical_iff R A (1 / 4 : ℝ) hτ.ne' N v₀_vec v₁_vec φ_vec y).mp hy
    with ⟨hy0, hy1, hy_step⟩
  have hLsym := liftedBlockOp_isSymmetric (R := R) hA
  have hbd := threeLevelCanonical_diff_energy_bound hLsym hτ n
    (hw0.trans hy0.symm) (hw1.trans hy1.symm)
    (fun k hk1 hkn ↦ by simpa using hy_step k hk1 (Nat.lt_of_le_of_lt hkn hn))
    (fun k hk1 hkn ↦ hw_step k hk1 (Nat.lt_of_le_of_lt hkn hn))
  rw [← energyNormSq_eq_inner_right hLsym] at hbd
  have hsum : ∑ k ∈ Finset.Icc 1 n, τ * ‖threeLevelDiagReg R A σ τ ((1 / τ) •
        (threeLevelDiffQuot τ (w k) (w (k + 1)) - threeLevelDiffQuot τ (w (k - 1)) (w k)))‖ ^ 2 =
      ∑ m ∈ Finset.Icc 1 n, τ * ‖diagThreeLevelErrorSource R A σ τ w m‖ ^ 2 :=
    Finset.sum_congr rfl fun m _ ↦ by
      rw [secondDiff_eq_diffQuot_sub, diagThreeLevelErrorSource_apply, norm_neg]
  rw [hsum] at hbd
  refine ⟨hbd, ?_⟩
  rwa [energyNormSq_liftedBlockOp_eq, frameSynthesis_threeLevelAvg, map_sub, map_sub] at hbd

/-- Standard temporal truncation residual component $\bm \psi_0 = \tfrac{1}{4} \tau^2 \bm A
(S^* u)$. -/
noncomputable def threeLevelStdResidual (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H)
    (τ : ℝ) (u : H) : PiLp 2 Hα :=
  ((1 / 4 : ℝ) * τ ^ 2) • liftedBlockOp R A ((frameSynthesis R).adjoint u)

theorem threeLevelStdResidual_def (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (τ : ℝ) :
    threeLevelStdResidual R A τ =
      fun u ↦ ((1 / 4 : ℝ) * τ ^ 2) • liftedBlockOp R A ((frameSynthesis R).adjoint u) := by rfl

@[simp, grind =]
theorem threeLevelStdResidual_apply (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (τ : ℝ) (u : H) :
    threeLevelStdResidual R A τ u =
      ((1 / 4 : ℝ) * τ ^ 2) • liftedBlockOp R A ((frameSynthesis R).adjoint u) := by rfl

/-- Domain-decomposition truncation residual component $\bm \psi_1 = -\sigma \tau^2 \bm A_0
(S^* u)$. -/
noncomputable def threeLevelSplitResidual (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H)
    (σ τ : ℝ) (u : H) : PiLp 2 Hα :=
  (-(σ * τ ^ 2)) • diagBlockOp R A ((frameSynthesis R).adjoint u)

theorem threeLevelSplitResidual_def (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (σ τ : ℝ) :
    threeLevelSplitResidual R A σ τ =
      fun u ↦ (-(σ * τ ^ 2)) • diagBlockOp R A ((frameSynthesis R).adjoint u) := by rfl

@[simp, grind =]
theorem threeLevelSplitResidual_apply (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H)
    (σ τ : ℝ) (u : H) :
    threeLevelSplitResidual R A σ τ u =
      (-(σ * τ ^ 2)) • diagBlockOp R A ((frameSynthesis R).adjoint u) := by rfl

/-- Leading truncation residual decomposition $-\bm C (S^* u) = \bm \psi_0 + \bm \psi_1$, exact
norm $\|\bm \psi_0\| = \tfrac{1}{4} \tau^2 \|A u\|$, synthesized projection formula, and subdomain
norm bound $\|\bm \psi_1\| \le \sigma \tau^2 \sum_\alpha \|A (R_\alpha^* R_\alpha u)\|$. -/
theorem threeLevel_truncation_residual_decomp {R : ∀ α, H →L[ℝ] Hα α} (hR : IsTightFrame R)
    (A : H →L[ℝ] H) {σ : ℝ} (hσ : 0 ≤ σ) (τ : ℝ) (u : H) :
    -(threeLevelDiagReg R A σ τ) ((frameSynthesis R).adjoint u) =
        threeLevelStdResidual R A τ u + threeLevelSplitResidual R A σ τ u ∧
      threeLevelStdResidual R A τ u =
        ((1 / 4 : ℝ) * τ ^ 2) • (frameSynthesis R).adjoint (A u) ∧
      ‖threeLevelStdResidual R A τ u‖ = ((1 / 4 : ℝ) * τ ^ 2) * ‖A u‖ ∧
      frameSynthesis R (threeLevelSplitResidual R A σ τ u) =
        (-(σ * τ ^ 2)) • ∑ α : ι, (R α).adjoint (R α (A ((R α).adjoint (R α u)))) ∧
      ‖threeLevelSplitResidual R A σ τ u‖ ≤
        σ * τ ^ 2 * ∑ α : ι, ‖A ((R α).adjoint (R α u))‖ := by
  have hS_adj : frameSynthesis R ((frameSynthesis R).adjoint u) = u :=
    DFunLike.congr_fun (frameSynthesis_comp_adjoint hR) u
  have hstd_eq : threeLevelStdResidual R A τ u =
      ((1 / 4 : ℝ) * τ ^ 2) • (frameSynthesis R).adjoint (A u) := by
    rw [threeLevelStdResidual_apply, liftedBlockOp_apply, hS_adj]
  refine ⟨?_, hstd_eq, ?_, ?_, ?_⟩
  · rw [threeLevelDiagReg_apply, threeLevelStdResidual_apply, threeLevelSplitResidual_apply]
    module
  · rw [hstd_eq, norm_smul, Real.norm_of_nonneg (by positivity), frameSynthesis_adjoint_norm hR]
  · rw [threeLevelSplitResidual_apply, map_smul, frameSynthesis_apply]
    congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [diagBlockOp_apply, frameSynthesis_adjoint_apply]
  · rw [threeLevelSplitResidual_apply, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (mul_nonneg hσ (sq_nonneg τ))]
    exact mul_le_mul_of_nonneg_left (norm_diagBlockOp_adjoint_le hR A u)
      (mul_nonneg hσ (sq_nonneg τ))

/-- Decomposition of `diagThreeLevelErrorSource` along any lifted trajectory $w^k = S^* v^k$ into
$\bm \psi_0(u^n) + \bm \psi_1(u^n)$ plus the discrete second-difference Taylor remainder. -/
theorem diagThreeLevelErrorSource_lifted_decomp (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H)
    (σ τ : ℝ) (v u : ℕ → H) (n : ℕ) :
    diagThreeLevelErrorSource R A σ τ (fun k ↦ (frameSynthesis R).adjoint (v k)) n =
      threeLevelStdResidual R A τ (u n) + threeLevelSplitResidual R A σ τ (u n) -
        (threeLevelDiagReg R A σ τ) ((frameSynthesis R).adjoint
          ((1 / τ ^ 2) • (v (n + 1) - (2 : ℝ) • v n + v (n - 1)) - u n)) := by
  have hadj : (1 / τ ^ 2) • ((frameSynthesis R).adjoint (v (n + 1)) -
        (2 : ℝ) • (frameSynthesis R).adjoint (v n) + (frameSynthesis R).adjoint (v (n - 1))) =
      (frameSynthesis R).adjoint (u n) + (frameSynthesis R).adjoint
        ((1 / τ ^ 2) • (v (n + 1) - (2 : ℝ) • v n + v (n - 1)) - u n) := by
    rw [← map_add, ← map_smul, ← map_sub, ← map_add, ← map_smul]; congr 1; module
  rw [diagThreeLevelErrorSource_apply, hadj, map_add, threeLevelDiagReg_apply,
    threeLevelStdResidual_apply, threeLevelSplitResidual_apply]
  module

end DiagThreeLevel

/-! ### 4. Grid Specializations of Theorem 6 and $O(\tau^2 h^{-3/2})$ Interface Bounds -/

section GridTheoremSixAndTruncation

variable {N₁ N₂ p : ℕ}

/-- Unconditional stability of the three-level explicit-implicit diagonal subdomain splitting
scheme on `DecomposedGridH` with spatial operator `gridEllipticOp` at $\sigma \ge p / 4$ and
$\tau > 0$, together with the midpoint-average energy bound. -/
theorem thm_six_diagThreeLevel_stability {h₁ h₂ l₁ l₂ k₁ c₁ σ τ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hl₁ : (N₁ : ℝ) * h₁ = l₁) (hl₂ : (N₂ : ℝ) * h₂ = l₂)
    (hk₁ : 0 < k₁) (hc₁ : 0 < c₁) {k c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk : ∀ x ∈ rectDomain l₁ l₂, k₁ ≤ k x) (hc : ∀ x ∈ rectDomain l₁ l₂, c₁ ≤ c x)
    {ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)} (hcov : IsGridCover ω_sub)
    (hσ : (p : ℝ) / 4 ≤ σ) (hτ : 0 < τ) {N : ℕ}
    {v₀_vec v₁_vec : DecomposedGridH ω_sub h₁ h₂ hh₁ hh₂}
    {φ_vec w : ℕ → DecomposedGridH ω_sub h₁ h₂ hh₁ hh₂}
    (hscheme : IsDiagThreeLevelScheme (subdomainRestrict ω_sub hh₁ hh₂)
      (gridEllipticOp hh₁ hh₂ k c) σ τ N v₀_vec v₁_vec φ_vec w) {n : ℕ} (hn : n < N) :
    IsTightFrame (subdomainRestrict ω_sub hh₁ hh₂) ∧
      0 ≤ threeLevelDiagReg (subdomainRestrict ω_sub hh₁ hh₂)
        (gridEllipticOp hh₁ hh₂ k c) σ τ ∧
      energyNormSq (threeLevelDiagReg (subdomainRestrict ω_sub hh₁ hh₂)
          (gridEllipticOp hh₁ hh₂ k c) σ τ) (threeLevelDiffQuot τ (w n) (w (n + 1))) +
        energyNormSq (liftedBlockOp (subdomainRestrict ω_sub hh₁ hh₂)
          (gridEllipticOp hh₁ hh₂ k c)) (threeLevelAvg (w n) (w (n + 1))) ≤
      energyNormSq (threeLevelDiagReg (subdomainRestrict ω_sub hh₁ hh₂)
          (gridEllipticOp hh₁ hh₂ k c) σ τ) (threeLevelDiffQuot τ v₀_vec v₁_vec) +
        energyNormSq (liftedBlockOp (subdomainRestrict ω_sub hh₁ hh₂)
          (gridEllipticOp hh₁ hh₂ k c)) (threeLevelAvg v₀_vec v₁_vec) +
        (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc 1 n, τ * ‖φ_vec m‖ ^ 2 ∧
      energyNormSq (liftedBlockOp (subdomainRestrict ω_sub hh₁ hh₂)
          (gridEllipticOp hh₁ hh₂ k c)) (threeLevelAvg (w n) (w (n + 1))) ≤
      energyNormSq (threeLevelDiagReg (subdomainRestrict ω_sub hh₁ hh₂)
          (gridEllipticOp hh₁ hh₂ k c) σ τ) (threeLevelDiffQuot τ v₀_vec v₁_vec) +
        energyNormSq (liftedBlockOp (subdomainRestrict ω_sub hh₁ hh₂)
          (gridEllipticOp hh₁ hh₂ k c)) (threeLevelAvg v₀_vec v₁_vec) +
        (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc 1 n, τ * ‖φ_vec m‖ ^ 2 := by
  have hk0 : ∀ x ∈ rectDomain l₁ l₂, 0 ≤ k x := fun x hx ↦ hk₁.le.trans (hk x hx)
  have hAnonneg := nonneg_gridEllipticOp hh₁ hh₂ hl₁ hl₂ hc₁.le hk0 hc
  have hσ' : (Fintype.card (Fin p) : ℝ) / 4 ≤ σ := by simpa using hσ
  exact ⟨isTightFrame_subdomainRestrict hcov hh₁ hh₂,
    nonneg_threeLevelDiagReg (subdomainRestrict ω_sub hh₁ hh₂) hAnonneg hσ' τ,
    diagThreeLevel_canonical_energy_bound (gridEllipticOp_isSymmetric hh₁ hh₂ k c) σ hτ hscheme hn,
    diagThreeLevel_midpoint_energy_bound hAnonneg hσ' hτ hscheme hn⟩

/-- Synthesized scalar midpoint energy corollary of `thm_six_diagThreeLevel_stability` on `GridH`
at $\sigma \ge p / 4$. -/
theorem thm_six_diagThreeLevel_scalar_midpoint_bound {h₁ h₂ l₁ l₂ k₁ c₁ σ τ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hl₁ : (N₁ : ℝ) * h₁ = l₁) (hl₂ : (N₂ : ℝ) * h₂ = l₂)
    (hk₁ : 0 < k₁) (hc₁ : 0 < c₁) {k c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk : ∀ x ∈ rectDomain l₁ l₂, k₁ ≤ k x) (hc : ∀ x ∈ rectDomain l₁ l₂, c₁ ≤ c x)
    {ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)} (hcov : IsGridCover ω_sub)
    (hσ : (p : ℝ) / 4 ≤ σ) (hτ : 0 < τ) {N : ℕ}
    {v₀_vec v₁_vec : DecomposedGridH ω_sub h₁ h₂ hh₁ hh₂}
    {φ_vec w : ℕ → DecomposedGridH ω_sub h₁ h₂ hh₁ hh₂}
    {v₀ v₁_tilde : GridH N₁ N₂ h₁ h₂ hh₁ hh₂} {φ : ℕ → GridH N₁ N₂ h₁ h₂ hh₁ hh₂}
    (hscheme : IsDiagThreeLevelScheme (subdomainRestrict ω_sub hh₁ hh₂)
      (gridEllipticOp hh₁ hh₂ k c) σ τ N v₀_vec v₁_vec φ_vec w)
    (hv₀ : v₀_vec = (frameSynthesis (subdomainRestrict ω_sub hh₁ hh₂)).adjoint v₀)
    (hv₁ : v₁_vec = (frameSynthesis (subdomainRestrict ω_sub hh₁ hh₂)).adjoint v₁_tilde)
    (hφ : ∀ m, 1 ≤ m → m < N →
      φ_vec m = (frameSynthesis (subdomainRestrict ω_sub hh₁ hh₂)).adjoint (φ m))
    {n : ℕ} (hn : n < N) :
    energyNormSq (gridEllipticOp hh₁ hh₂ k c)
        (threeLevelAvg (frameSynthesis (subdomainRestrict ω_sub hh₁ hh₂) (w n))
          (frameSynthesis (subdomainRestrict ω_sub hh₁ hh₂) (w (n + 1)))) ≤
      energyNormSq (threeLevelDiagReg (subdomainRestrict ω_sub hh₁ hh₂)
          (gridEllipticOp hh₁ hh₂ k c) σ τ) (threeLevelDiffQuot τ v₀_vec v₁_vec) +
        energyNormSq (gridEllipticOp hh₁ hh₂ k c) (threeLevelAvg v₀ v₁_tilde) +
        (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc 1 n, τ * ‖φ m‖ ^ 2 := by
  have hk0 : ∀ x ∈ rectDomain l₁ l₂, 0 ≤ k x := fun x hx ↦ hk₁.le.trans (hk x hx)
  have hAnonneg := nonneg_gridEllipticOp hh₁ hh₂ hl₁ hl₂ hc₁.le hk0 hc
  have hσ' : (Fintype.card (Fin p) : ℝ) / 4 ≤ σ := by simpa using hσ
  exact diagThreeLevel_synthesized_midpoint_bound (isTightFrame_subdomainRestrict hcov hh₁ hh₂)
    hAnonneg hσ' hτ hscheme hv₀ hv₁ hφ hn

/-- Non-overlapping grid norm bound for `threeLevelSplitResidual`. -/
theorem norm_threeLevelSplitResidual_nonOverlapping_le [NeZero N₁] [NeZero N₂]
    {ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)} (hcov : IsNonOverlappingCover ω_sub)
    {h₁ h₂ l₁ l₂ k₂ σ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (hl₁ : (N₁ : ℝ) * h₁ = l₁) (hl₂ : (N₂ : ℝ) * h₂ = l₂) (hk₂ : 0 ≤ k₂)
    {k c : EuclideanSpace ℝ (Fin 2) → ℝ} (hk : ∀ x ∈ rectDomain l₁ l₂, |k x| ≤ k₂)
    (hσ : 0 ≤ σ) (τ : ℝ) (u : GridH N₁ N₂ h₁ h₂ hh₁ hh₂) :
    ‖threeLevelSplitResidual (subdomainRestrict ω_sub hh₁ hh₂)
        (gridEllipticOp hh₁ hh₂ k c) σ τ u‖ ≤
      σ * τ ^ 2 * ((p : ℝ) * ‖gridEllipticOp hh₁ hh₂ k c u‖ +
        2 * k₂ * (1 / h₁ ^ 2 + 1 / h₂ ^ 2) *
          (∑ α : Fin p, Real.sqrt (((interfaceZone (ω_sub α)).card : ℝ) * (h₁ * h₂))) *
          gridMaxNorm u) := by
  rw [threeLevelSplitResidual_apply, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (mul_nonneg hσ (sq_nonneg τ))]
  exact mul_le_mul_of_nonneg_left
    (norm_diagBlockOp_subdomain_le hcov hh₁ hh₂ hl₁ hl₂ hk₂ hk u) (mul_nonneg hσ (sq_nonneg τ))

/-- Explicit $O(\tau^2 h^{-3/2})$ truncation residual bound on a non-overlapping square grid
($h_1 = h_2 = h_0$, $h = \sqrt{h_0^2 + h_0^2}$) under $|\mathrm{interfaceZone}(\omega_\alpha)| \le
C_{\mathrm{bdry}} / h_0$. -/
theorem norm_threeLevel_truncation_residual_rpow_le [NeZero N₁] [NeZero N₂]
    {ω_sub : Fin p → Finset (Fin N₁ × Fin N₂)} (hcov : IsNonOverlappingCover ω_sub)
    {h₀ h l₁ l₂ k₂ C_bdry σ : ℝ} (hh₀ : 0 < h₀) (hh : h = Real.sqrt (h₀ ^ 2 + h₀ ^ 2))
    (hl₁ : (N₁ : ℝ) * h₀ = l₁) (hl₂ : (N₂ : ℝ) * h₀ = l₂) (hk₂ : 0 ≤ k₂) (hC : 0 ≤ C_bdry)
    (hbdry : ∀ α : Fin p, ((interfaceZone (ω_sub α)).card : ℝ) ≤ C_bdry / h₀)
    {k c : EuclideanSpace ℝ (Fin 2) → ℝ} (hk : ∀ x ∈ rectDomain l₁ l₂, |k x| ≤ k₂)
    (hσ : 0 ≤ σ) (τ : ℝ) (u : GridH N₁ N₂ h₀ h₀ hh₀ hh₀) :
    ‖threeLevelSplitResidual (subdomainRestrict ω_sub hh₀ hh₀)
          (gridEllipticOp hh₀ hh₀ k c) σ τ u‖ ≤
        σ * τ ^ 2 * ((p : ℝ) * ‖gridEllipticOp hh₀ hh₀ k c u‖ +
          (p : ℝ) * (4 * (2 : ℝ) ^ (3 / 4 : ℝ) * k₂ * Real.sqrt C_bdry *
            h ^ (-(3 / 2 : ℝ))) * gridMaxNorm u) ∧
      ‖-(threeLevelDiagReg (subdomainRestrict ω_sub hh₀ hh₀)
          (gridEllipticOp hh₀ hh₀ k c) σ τ)
          ((frameSynthesis (subdomainRestrict ω_sub hh₀ hh₀)).adjoint u)‖ ≤
        τ ^ 2 * ((1 / 4 + σ * (p : ℝ)) * ‖gridEllipticOp hh₀ hh₀ k c u‖ +
          σ * (p : ℝ) * (4 * (2 : ℝ) ^ (3 / 4 : ℝ) * k₂ * Real.sqrt C_bdry *
            h ^ (-(3 / 2 : ℝ))) * gridMaxNorm u) := by
  let R := subdomainRestrict ω_sub hh₀ hh₀
  let A := gridEllipticOp (N₁ := N₁) (N₂ := N₂) hh₀ hh₀ k c
  have hgridCov : IsGridCover ω_sub := ((isNonOverlappingCover_iff ω_sub).mp hcov).1
  have hsum_if :
      2 * k₂ * (1 / h₀ ^ 2 + 1 / h₀ ^ 2) *
          (∑ α : Fin p, Real.sqrt (((interfaceZone (ω_sub α)).card : ℝ) * (h₀ * h₀))) ≤
        (p : ℝ) * (4 * (2 : ℝ) ^ (3 / 4 : ℝ) * k₂ * Real.sqrt C_bdry *
          h ^ (-(3 / 2 : ℝ))) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun α _ ↦
      interface_factor_le_rpow_neg_three_halves hh₀ hh hk₂ hC (hbdry α)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsplit_bd : ‖threeLevelSplitResidual R A σ τ u‖ ≤ σ * τ ^ 2 * ((p : ℝ) * ‖A u‖ +
      (p : ℝ) * (4 * (2 : ℝ) ^ (3 / 4 : ℝ) * k₂ * Real.sqrt C_bdry *
        h ^ (-(3 / 2 : ℝ))) * gridMaxNorm u) :=
    (norm_threeLevelSplitResidual_nonOverlapping_le hcov hh₀ hh₀ hl₁ hl₂ hk₂ hk hσ τ u).trans
      (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hsum_if (gridMaxNorm_nonneg u)))
        (mul_nonneg hσ (sq_nonneg τ)))
  refine ⟨hsplit_bd, ?_⟩
  rcases threeLevel_truncation_residual_decomp (isTightFrame_subdomainRestrict hgridCov hh₀ hh₀)
    A hσ τ u with ⟨hdecomp, _, hnorm_std, _, _⟩
  rw [hdecomp]
  refine (norm_add_le _ _).trans ?_
  rw [hnorm_std]; linarith

/-- Concrete non-vacuity witness on a $2 \times 2$ square grid decomposed into two disjoint
vertical strips ($p = 2, h_0 = \tfrac{1}{2}, \sigma = \tfrac{1}{2}, \tau = \tfrac{1}{10},
N = 3$) instantiating CN initialization, `IsVectorThreeLevelScheme`, and `IsDiagThreeLevelScheme`
from a nonzero initial state. -/
theorem exists_threeLevel_nonOverlapping_witness :
    let h₀ : ℝ := 1 / 2
    let hh₀ : 0 < h₀ := by norm_num
    let A := gridEllipticOp (N₁ := 2) (N₂ := 2) hh₀ hh₀ (fun _ ↦ 1) (fun _ ↦ 1)
    ∃ (ω_sub : Fin 2 → Finset (Fin 2 × Fin 2)) (v₀ : GridH 2 2 h₀ h₀ hh₀ hh₀)
      (v₁_vec : DecomposedGridH ω_sub h₀ h₀ hh₀ hh₀)
      (y w : ℕ → DecomposedGridH ω_sub h₀ h₀ hh₀ hh₀),
      IsNonOverlappingCover ω_sub ∧ v₀ ≠ 0 ∧
      IsThreeLevelCNInit (subdomainRestrict ω_sub hh₀ hh₀) A (1 / 10 : ℝ)
        ((frameSynthesis (subdomainRestrict ω_sub hh₀ hh₀)).adjoint v₀) v₁_vec 0 ∧
      IsVectorThreeLevelScheme (subdomainRestrict ω_sub hh₀ hh₀) A (1 / 4 : ℝ) (1 / 10 : ℝ) 3
        ((frameSynthesis (subdomainRestrict ω_sub hh₀ hh₀)).adjoint v₀) v₁_vec (fun _ ↦ 0) y ∧
      IsDiagThreeLevelScheme (subdomainRestrict ω_sub hh₀ hh₀) A (1 / 2 : ℝ) (1 / 10 : ℝ) 3
        ((frameSynthesis (subdomainRestrict ω_sub hh₀ hh₀)).adjoint v₀) v₁_vec (fun _ ↦ 0) w := by
  intro h₀ hh₀ A
  let ω_sub : Fin 2 → Finset (Fin 2 × Fin 2)
    | ⟨0, _⟩ => Finset.univ.filter fun x ↦ x.1.1 = 0
    | ⟨1, _⟩ => Finset.univ.filter fun x ↦ x.1.1 = 1
  have hcov : IsNonOverlappingCover ω_sub := by
    rw [isNonOverlappingCover_iff, isGridCover_iff]
    refine ⟨fun x ↦ ?_, fun α β hne ↦ ?_⟩
    · have hxlt : x.1.1 < 2 := x.1.2
      by_cases hx : x.1.1 = 0
      · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
      · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
    · fin_cases α <;> fin_cases β <;> first | exact absurd rfl hne | decide
  have hhl : ((2 : ℕ) : ℝ) * h₀ = 1 := by norm_num [h₀]
  have hAnonneg : 0 ≤ A :=
    nonneg_gridEllipticOp hh₀ hh₀ hhl hhl zero_le_one (fun _ _ ↦ by norm_num) (fun _ _ ↦ le_rfl)
  let v₀ : GridH 2 2 h₀ h₀ hh₀ hh₀ := gridFunOf hh₀ hh₀ fun _ ↦ 1
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
    have hp := congrArg (fun z : GridH 2 2 h₀ h₀ hh₀ hh₀ ↦ z (0, 0)) h0; simp [v₀] at hp
  let R := subdomainRestrict ω_sub hh₀ hh₀
  let v₀_vec := (frameSynthesis R).adjoint v₀
  obtain ⟨v₁_vec, hv₁, _⟩ :=
    (existsUnique_threeLevelCNInit R hAnonneg (by norm_num : (0 : ℝ) < 1 / 10) v₀_vec 0).1
  obtain ⟨y, hy⟩ :=
    (existsUnique_vectorThreeLevelScheme R hAnonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (0 : ℝ) < 1 / 10) 3 v₀_vec v₁_vec (fun _ ↦ 0)).1
  obtain ⟨w, hw⟩ :=
    (existsUnique_diagThreeLevelScheme R hAnonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 10) 3 v₀_vec v₁_vec (fun _ ↦ 0)).1
  exact ⟨ω_sub, v₀, v₁_vec, y, w, hcov, hv₀_ne, hv₁, hy, hw⟩

end GridTheoremSixAndTruncation

end Papers.arxiv_2206_12143
