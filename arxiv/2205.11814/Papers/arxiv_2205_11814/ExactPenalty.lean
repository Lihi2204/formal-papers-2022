module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linrui Zhang, Li Shen, Long Yang, Shixiang
   Chen, Bo Yuan, Xueqian Wang, Dacheng Tao, "Penalized Proximal Policy Optimization for Safe
   Reinforcement Learning", arXiv:2205.11814 (v1), https://arxiv.org/abs/2205.11814. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11814.Defs
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Exact $\ell_1$ Penalty Equivalence (Theorem 1) and Geometric Penalty Schedule

Formalization of Lemma 2, Lemma 3, Theorem 1, and the geometric
penalty update schedule in Algorithm 2 of `arXiv:2205.11814v1`.

## Main declarations

- `Papers.arxiv_2205_11814.IsConstrainedFeasible`,
  `Papers.arxiv_2205_11814.IsConstrainedOptimal`,
  `Papers.arxiv_2205_11814.IsPenalizedMinimizer`,
  `Papers.arxiv_2205_11814.IsKKTSaddlePoint`: constrained optimization Problem (P),
  exact $\ell_1$-penalized optimization Problem (Q), and KKT/Lagrangian saddle conditions.
- `Papers.arxiv_2205_11814.isPenalizedMinimizer_of_isKKTSaddlePoint_ge`: Lemma 2 showing that
  for $\kappa \ge \|\bar\lambda\|_\infty$, a constrained KKT optimum $\bar\theta$ minimizes the
  penalized objective in Problem (Q).
- `Papers.arxiv_2205_11814.isConstrainedOptimal_of_isPenalizedMinimizer_gt`: sharp Lemma 3
  showing that for $\kappa > \|\bar\lambda\|_\infty$, any minimizer $\widetilde\theta$ of
  Problem (Q) is feasible and optimal for Problem (P).
- `Papers.arxiv_2205_11814.isPenalizedMinimizer_iff_isConstrainedOptimal`,
  `Papers.arxiv_2205_11814.CMDP.penalizedParamObj_minimizer_iff_constrained_optimal`:
  Theorem 1 exact equivalence of optimal solution sets between Problem (P) and Problem (Q) (and
  between the constrained and penalized CMDP surrogate problems) for $\kappa >
  \|\bar\lambda\|_\infty$.
- `Papers.arxiv_2205_11814.penaltySchedule_monotone`,
  `Papers.arxiv_2205_11814.penaltySchedule_le_κMax`,
  `Papers.arxiv_2205_11814.exists_penaltySchedule_gt`: monotonicity, upper boundedness, and
  finite-step threshold attainment for the geometric schedule $\kappa_{n+1} = \min\{\rho\kappa_n,
  \kappa_{\max}\}$ in Algorithm 2.

## Source correspondence

Corresponds to `arXiv:2205.11814v1`:
- Section 4 (`content/4_methdology.tex:34-54`, Theorem 1, and
  `content/4_methdology.tex:89-106`, Algorithm 2):
  `isPenalizedMinimizer_iff_isConstrainedOptimal`,
  `CMDP.penalizedParamObj_minimizer_iff_constrained_optimal`, `penaltySchedule_monotone`,
  `penaltySchedule_le_κMax`, `exists_penaltySchedule_gt`.
- Appendix Section 2 (`content/7_appendix.tex:88-169`, Problems (P)–(Q),
  Lemma 2, Lemma 3, and the unnumbered appendix restatement of Theorem 1):
  `IsConstrainedFeasible`, `IsConstrainedOptimal`, `IsPenalizedMinimizer`,
  `IsKKTSaddlePoint`, `isPenalizedMinimizer_of_isKKTSaddlePoint_ge`,
  `isConstrainedOptimal_of_isPenalizedMinimizer_gt`,
  `isPenalizedMinimizer_iff_isConstrainedOptimal`.
- Note on boundary threshold: Lemma 3 and Theorem 1 require the strict inequality
  $\kappa > \|\bar\lambda\|_\infty$ rather than $\kappa \ge \|\bar\lambda\|_\infty$; see
  `README.md#formalization-notes` and `Papers/arxiv_2205_11814/Errata.lean`.
-/

public section
noncomputable section
open scoped BigOperators

namespace Papers.arxiv_2205_11814

/-! ### Constrained and $\ell_1$-Penalized Optimization Predicates -/

section ExactPenalty
variable {Θ : Type*} {m : ℕ}

/-- Feasibility predicate $g_i(\theta) \le 0$ for all $i \in \{0, \dots, m - 1\}$ in problem
`\eqref{P}`. -/
def IsConstrainedFeasible (g : Fin m → Θ → ℝ) (θ : Θ) : Prop :=
  ∀ i : Fin m, g i θ ≤ 0

/-- Definitional unfolding of `IsConstrainedFeasible`. -/
lemma isConstrainedFeasible_def (g : Fin m → Θ → ℝ) (θ : Θ) :
    IsConstrainedFeasible g θ = (∀ i : Fin m, g i θ ≤ 0) := (rfl)

/-- Characterization of `IsConstrainedFeasible`. -/
@[simp, grind =] lemma isConstrainedFeasible_iff (g : Fin m → Θ → ℝ) (θ : Θ) :
    IsConstrainedFeasible g θ ↔ ∀ i : Fin m, g i θ ≤ 0 := Iff.rfl

/-- Global optimality in the constrained problem `\eqref{P}`:
$\min_{\theta \in \Theta} f(\theta)$ subject to $g_i(\theta) \le 0$ for all $i$. -/
def IsConstrainedOptimal (f : Θ → ℝ) (g : Fin m → Θ → ℝ) (θBar : Θ) : Prop :=
  IsConstrainedFeasible g θBar ∧
    ∀ θ : Θ, IsConstrainedFeasible g θ → f θBar ≤ f θ

/-- Definitional unfolding of `IsConstrainedOptimal`. -/
lemma isConstrainedOptimal_def (f : Θ → ℝ) (g : Fin m → Θ → ℝ) (θBar : Θ) :
    IsConstrainedOptimal f g θBar =
      (IsConstrainedFeasible g θBar ∧ ∀ θ : Θ, IsConstrainedFeasible g θ → f θBar ≤ f θ) := (rfl)

/-- Characterization of `IsConstrainedOptimal`. -/
@[simp, grind =] lemma isConstrainedOptimal_iff (f : Θ → ℝ) (g : Fin m → Θ → ℝ) (θBar : Θ) :
    IsConstrainedOptimal f g θBar ↔
      IsConstrainedFeasible g θBar ∧ ∀ θ : Θ, IsConstrainedFeasible g θ → f θBar ≤ f θ := Iff.rfl

/-- Global minimizer predicate for the $\ell_1$-penalized problem `\eqref{Q}`:
$\min_{\theta \in \Theta} f(\theta) + \kappa \sum_{i=1}^m \max\{0, g_i(\theta)\}$. -/
def IsPenalizedMinimizer (f : Θ → ℝ) (g : Fin m → Θ → ℝ) (κ : ℝ) (θTilde : Θ) : Prop :=
  ∀ θ : Θ, f θTilde + κ * ∑ i : Fin m, max 0 (g i θTilde) ≤
    f θ + κ * ∑ i : Fin m, max 0 (g i θ)

/-- Definitional unfolding of `IsPenalizedMinimizer`. -/
lemma isPenalizedMinimizer_def (f : Θ → ℝ) (g : Fin m → Θ → ℝ) (κ : ℝ) (θTilde : Θ) :
    IsPenalizedMinimizer f g κ θTilde =
      (∀ θ : Θ, f θTilde + κ * ∑ i : Fin m, max 0 (g i θTilde) ≤
        f θ + κ * ∑ i : Fin m, max 0 (g i θ)) := (rfl)

/-- Characterization of `IsPenalizedMinimizer`. -/
@[simp, grind =] lemma isPenalizedMinimizer_iff (f : Θ → ℝ) (g : Fin m → Θ → ℝ) (κ : ℝ)
    (θTilde : Θ) :
    IsPenalizedMinimizer f g κ θTilde ↔
      ∀ θ : Θ, f θTilde + κ * ∑ i : Fin m, max 0 (g i θTilde) ≤
        f θ + κ * ∑ i : Fin m, max 0 (g i θ) := Iff.rfl

/-- KKT / Lagrangian saddle-point condition at $(\bar\theta, \bar\lambda)$ used in Appendix
Section 2 (`content/7_appendix.tex:120-127`): primal feasibility $g_i(\bar\theta) \le 0$, dual
nonnegativity $\bar\lambda_i \ge 0$, complementary slackness $\bar\lambda_i g_i(\bar\theta) = 0$,
and global minimization of the Lagrangian $f(\theta) + \sum_i \bar\lambda_i g_i(\theta)$ at
$\bar\theta$. -/
def IsKKTSaddlePoint (f : Θ → ℝ) (g : Fin m → Θ → ℝ) (θBar : Θ) (lamBar : Fin m → ℝ) : Prop :=
  IsConstrainedFeasible g θBar ∧
    (∀ i : Fin m, 0 ≤ lamBar i) ∧
    (∀ i : Fin m, lamBar i * g i θBar = 0) ∧
    ∀ θ : Θ, f θBar + ∑ i : Fin m, lamBar i * g i θBar ≤
      f θ + ∑ i : Fin m, lamBar i * g i θ

/-- Definitional unfolding of `IsKKTSaddlePoint`. -/
lemma isKKTSaddlePoint_def (f : Θ → ℝ) (g : Fin m → Θ → ℝ) (θBar : Θ) (lamBar : Fin m → ℝ) :
    IsKKTSaddlePoint f g θBar lamBar =
      (IsConstrainedFeasible g θBar ∧ (∀ i : Fin m, 0 ≤ lamBar i) ∧
        (∀ i : Fin m, lamBar i * g i θBar = 0) ∧
        ∀ θ : Θ, f θBar + ∑ i : Fin m, lamBar i * g i θBar ≤
          f θ + ∑ i : Fin m, lamBar i * g i θ) := (rfl)

/-- Characterization of `IsKKTSaddlePoint`. -/
@[simp, grind =] lemma isKKTSaddlePoint_iff (f : Θ → ℝ) (g : Fin m → Θ → ℝ) (θBar : Θ)
    (lamBar : Fin m → ℝ) :
    IsKKTSaddlePoint f g θBar lamBar ↔
      IsConstrainedFeasible g θBar ∧ (∀ i : Fin m, 0 ≤ lamBar i) ∧
        (∀ i : Fin m, lamBar i * g i θBar = 0) ∧
        ∀ θ : Θ, f θBar + ∑ i : Fin m, lamBar i * g i θBar ≤
          f θ + ∑ i : Fin m, lamBar i * g i θ := Iff.rfl

/-- Every KKT saddle point $(\bar\theta, \bar\lambda)$ is globally optimal for `\eqref{P}`. -/
theorem isConstrainedOptimal_of_isKKTSaddlePoint {f : Θ → ℝ} {g : Fin m → Θ → ℝ}
    {θBar : Θ} {lamBar : Fin m → ℝ} (hkkt : IsKKTSaddlePoint f g θBar lamBar) :
    IsConstrainedOptimal f g θBar := by
  rcases (isKKTSaddlePoint_iff f g θBar lamBar).mp hkkt with ⟨hfeas, hlam0, hcompl, hlag⟩
  refine ⟨hfeas, fun θ hθ ↦ ?_⟩
  have h1 : ∑ i : Fin m, lamBar i * g i θBar = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hcompl i
  have h2 : ∑ i : Fin m, lamBar i * g i θ ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam0 i) (hθ i)
  linarith [hlag θ]

/-- **Lemma 2**: if $\bar\theta$ is a KKT saddle optimum
of `\eqref{P}` with multiplier vector $\bar\lambda$, then for every
$\kappa \ge \|\bar\lambda\|_\infty$ (i.e. $0 \le \kappa$ and
$\forall i,\ \bar\lambda_i \le \kappa$), $\bar\theta$ is also a minimizer of the penalized
problem `\eqref{Q}`. -/
theorem isPenalizedMinimizer_of_isKKTSaddlePoint_ge {f : Θ → ℝ} {g : Fin m → Θ → ℝ}
    {θBar : Θ} {lamBar : Fin m → ℝ} (hkkt : IsKKTSaddlePoint f g θBar lamBar)
    {κ : ℝ} (hκ : ∀ i : Fin m, lamBar i ≤ κ) :
    IsPenalizedMinimizer f g κ θBar := by
  rcases (isKKTSaddlePoint_iff f g θBar lamBar).mp hkkt with ⟨hfeas, hlam0, hcompl, hlag⟩
  intro θ
  have hbar_pos : ∑ i : Fin m, max 0 (g i θBar) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ max_eq_left (hfeas i)
  have hbar_lag : ∑ i : Fin m, lamBar i * g i θBar = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hcompl i
  have htheta_1 : ∑ i : Fin m, lamBar i * g i θ ≤ ∑ i : Fin m, lamBar i * max 0 (g i θ) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (le_max_right 0 (g i θ)) (hlam0 i)
  have htheta_2 : ∑ i : Fin m, lamBar i * max 0 (g i θ) ≤
      κ * ∑ i : Fin m, max 0 (g i θ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hκ i) (le_max_left 0 (g i θ))
  calc
    f θBar + κ * ∑ i : Fin m, max 0 (g i θBar)
      = f θBar + ∑ i : Fin m, lamBar i * g i θBar := by rw [hbar_pos, mul_zero, hbar_lag]
    _ ≤ f θ + ∑ i : Fin m, lamBar i * g i θ := hlag θ
    _ ≤ f θ + ∑ i : Fin m, lamBar i * max 0 (g i θ) := add_le_add_right htheta_1 _
    _ ≤ f θ + κ * ∑ i : Fin m, max 0 (g i θ) := add_le_add_right htheta_2 _

/-- **Lemma 3 (Sharp Repair)**: if $\bar\theta$ is a KKT
saddle optimum of `\eqref{P}` with multiplier vector $\bar\lambda$ and
$\kappa > \|\bar\lambda\|_\infty$ (i.e. $0 < \kappa$ and $\forall i,\ \bar\lambda_i < \kappa$),
then every minimizer $\widetilde\theta$ of the penalized problem `\eqref{Q}` is feasible and
globally optimal for `\eqref{P}`. -/
theorem isConstrainedOptimal_of_isPenalizedMinimizer_gt {f : Θ → ℝ} {g : Fin m → Θ → ℝ}
    {θBar : Θ} {lamBar : Fin m → ℝ} (hkkt : IsKKTSaddlePoint f g θBar lamBar)
    {κ : ℝ} (hκ₀ : 0 < κ) (hκ : ∀ i : Fin m, lamBar i < κ)
    {θTilde : Θ} (hmin : IsPenalizedMinimizer f g κ θTilde) :
    IsConstrainedOptimal f g θTilde := by
  have _ := hκ₀
  rcases (isKKTSaddlePoint_iff f g θBar lamBar).mp hkkt with ⟨hfeasBar, hlam0, hcompl, hlag⟩
  have hfeasTilde : IsConstrainedFeasible g θTilde := by
    by_contra hnot
    rw [isConstrainedFeasible_iff, not_forall] at hnot
    obtain ⟨i₀, hi₀⟩ := hnot
    have hi₀_pos : 0 < g i₀ θTilde := lt_of_not_ge hi₀
    have hmax₀_pos : 0 < max 0 (g i₀ θTilde) := lt_max_of_lt_right hi₀_pos
    have hstrict : lamBar i₀ * max 0 (g i₀ θTilde) < κ * max 0 (g i₀ θTilde) :=
      mul_lt_mul_of_pos_right (hκ i₀) hmax₀_pos
    have hsum_lt : ∑ i : Fin m, lamBar i * max 0 (g i θTilde) <
        κ * ∑ i : Fin m, max 0 (g i θTilde) := by
      rw [Finset.mul_sum]
      exact Finset.sum_lt_sum
        (fun i _ ↦ mul_le_mul_of_nonneg_right (hκ i).le (le_max_left 0 (g i θTilde)))
        ⟨i₀, Finset.mem_univ i₀, hstrict⟩
    have hbar_pos : ∑ i : Fin m, max 0 (g i θBar) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ max_eq_left (hfeasBar i)
    have hbar_lag : ∑ i : Fin m, lamBar i * g i θBar = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hcompl i
    have htilde_1 : ∑ i : Fin m, lamBar i * g i θTilde ≤
        ∑ i : Fin m, lamBar i * max 0 (g i θTilde) :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (le_max_right 0 (g i θTilde)) (hlam0 i)
    have hle_bar : f θTilde + κ * ∑ i : Fin m, max 0 (g i θTilde) ≤
        f θBar + κ * ∑ i : Fin m, max 0 (g i θBar) := hmin θBar
    have hlt_bar : f θBar + κ * ∑ i : Fin m, max 0 (g i θBar) <
        f θTilde + κ * ∑ i : Fin m, max 0 (g i θTilde) := by
      calc
        f θBar + κ * ∑ i : Fin m, max 0 (g i θBar)
          = f θBar + ∑ i : Fin m, lamBar i * g i θBar := by rw [hbar_pos, mul_zero, hbar_lag]
        _ ≤ f θTilde + ∑ i : Fin m, lamBar i * g i θTilde := hlag θTilde
        _ ≤ f θTilde + ∑ i : Fin m, lamBar i * max 0 (g i θTilde) := add_le_add_right htilde_1 _
        _ < f θTilde + κ * ∑ i : Fin m, max 0 (g i θTilde) := add_lt_add_right hsum_lt _
    exact lt_irrefl _ (lt_of_le_of_lt hle_bar hlt_bar)
  refine ⟨hfeasTilde, fun θ hθ ↦ ?_⟩
  have htilde_pos : ∑ i : Fin m, max 0 (g i θTilde) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ max_eq_left (hfeasTilde i)
  have htheta_pos : ∑ i : Fin m, max 0 (g i θ) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ max_eq_left (hθ i)
  have hle := hmin θ
  rw [htilde_pos, htheta_pos, mul_zero, add_zero, add_zero] at hle
  exact hle

/-- **Theorem 1 (Sharp Exact Penalty Equivalence)**:
under the KKT saddle condition at $(\bar\theta, \bar\lambda)$ and $\kappa > \|\bar\lambda\|_\infty$
($0 < \kappa$ and $\forall i,\ \bar\lambda_i < \kappa$), the constrained problem `\eqref{P}` and the
unconstrained penalized problem `\eqref{Q}` share the exact same optimal solution set. -/
theorem isPenalizedMinimizer_iff_isConstrainedOptimal {f : Θ → ℝ} {g : Fin m → Θ → ℝ}
    {θBar : Θ} {lamBar : Fin m → ℝ} (hkkt : IsKKTSaddlePoint f g θBar lamBar)
    {κ : ℝ} (hκ₀ : 0 < κ) (hκ : ∀ i : Fin m, lamBar i < κ) (θ : Θ) :
    IsPenalizedMinimizer f g κ θ ↔ IsConstrainedOptimal f g θ := by
  refine ⟨isConstrainedOptimal_of_isPenalizedMinimizer_gt hkkt hκ₀ hκ, fun hopt ↦ ?_⟩
  have hminBar := isPenalizedMinimizer_of_isKKTSaddlePoint_ge hkkt fun i ↦ (hκ i).le
  have hoptBar := isConstrainedOptimal_of_isKKTSaddlePoint hkkt
  intro θ'
  have hfeas : IsConstrainedFeasible g θ := ((isConstrainedOptimal_iff f g θ).mp hopt).1
  have hfeasBar : IsConstrainedFeasible g θBar :=
    ((isConstrainedOptimal_iff f g θBar).mp hoptBar).1
  have hf_eq : f θ = f θBar := le_antisymm
    (((isConstrainedOptimal_iff f g θ).mp hopt).2 θBar hfeasBar)
    (((isConstrainedOptimal_iff f g θBar).mp hoptBar).2 θ hfeas)
  have hpos1 : ∑ i : Fin m, max 0 (g i θ) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ max_eq_left (hfeas i)
  have hpos2 : ∑ i : Fin m, max 0 (g i θBar) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ max_eq_left (hfeasBar i)
  have hle := hminBar θ'
  rw [hpos1, hf_eq]
  rw [hpos2] at hle
  exact hle

/-- Bridge to `PaperLib`'s Banach-space KKT predicate `Optimization.NonlinearProgram.IsKKTPoint`:
when $f$ and $g_i$ are convex and Fréchet-differentiable on a real normed space $E$, any KKT point
of the nonlinear program minimizing $f$ subject to $-g_i(x) \ge 0$ satisfies `IsKKTSaddlePoint`. -/
theorem isKKTSaddlePoint_of_convex_isKKTPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {g : Fin m → E → ℝ} {xBar : E} {lamBar : Fin m → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ∀ i : Fin m, ConvexOn ℝ Set.univ (g i))
    (hf_diff : DifferentiableAt ℝ f xBar) (hg_diff : ∀ i : Fin m, DifferentiableAt ℝ (g i) xBar)
    (hkkt : (⟨f, Empty.elim, fun i x ↦ -g i x⟩ :
      Optimization.NonlinearProgram E Empty (Fin m)).IsKKTPoint xBar Empty.elim lamBar) :
    IsKKTSaddlePoint f g xBar lamBar := by
  have hfeas : IsConstrainedFeasible g xBar := fun i ↦ by
    have h := hkkt.1.2 i
    dsimp at h
    linarith
  have hlam0 : ∀ i : Fin m, 0 ≤ lamBar i := hkkt.2.1
  have hcompl : ∀ i : Fin m, lamBar i * g i xBar = 0 := fun i ↦ by
    have h := hkkt.compl_slackness i
    dsimp at h
    linarith
  have hstat := hkkt.stationarity
  simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hstat
  have hsum_conv : ConvexOn ℝ Set.univ (fun x : E ↦ ∑ i : Fin m, lamBar i * g i x) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := ((hg_conv i).smul (hlam0 i)).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    dsimp at hi
    linarith
  have hlag_conv : ConvexOn ℝ Set.univ (fun x : E ↦ f x + ∑ i : Fin m, lamBar i * g i x) :=
    hf_conv.add hsum_conv
  have hlag_deriv :
      HasFDerivAt (fun x : E ↦ f x + ∑ i : Fin m, lamBar i * g i x) (0 : E →L[ℝ] ℝ) xBar := by
    have h1 : HasFDerivAt (fun x : E ↦ f x + ∑ i : Fin m, lamBar i * g i x)
        (fderiv ℝ f xBar + ∑ i : Fin m, lamBar i • fderiv ℝ (g i) xBar) xBar :=
      hf_diff.hasFDerivAt.add (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
        (hg_diff i).hasFDerivAt.const_mul (lamBar i))
    have hzero : fderiv ℝ f xBar + ∑ i : Fin m, lamBar i • fderiv ℝ (g i) xBar = 0 := by
      have hneg : ∑ i : Fin m, lamBar i • fderiv ℝ (fun x ↦ -g i x) xBar =
          -(∑ i : Fin m, lamBar i • fderiv ℝ (g i) xBar) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [fderiv_fun_neg, smul_neg]
      rw [hneg, sub_neg_eq_add] at hstat
      exact hstat
    rwa [hzero] at h1
  refine ⟨hfeas, hlam0, hcompl, fun x ↦ ?_⟩
  by_cases hxx : x = xBar
  · subst hxx; exact le_rfl
  · have hpos : 0 < ‖x - xBar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxx)
    by_contra hlt
    push Not at hlt
    set δ : ℝ := (f xBar + ∑ i : Fin m, lamBar i * g i xBar) -
      (f x + ∑ i : Fin m, lamBar i * g i x)
    have hδ : 0 < δ := sub_pos.mpr hlt
    have hlim := hlag_deriv.isLittleO.def (div_pos hδ (by positivity : 0 < 2 * ‖x - xBar‖))
    obtain ⟨ε, hε0, hε⟩ := Metric.eventually_nhds_iff.mp hlim
    set t : ℝ := min (1 / 2) (ε / (2 * ‖x - xBar‖))
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hε0 (by positivity))
    have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hy_ball : dist (xBar + t • (x - xBar)) xBar < ε := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
      have hle : t ≤ ε / (2 * ‖x - xBar‖) := min_le_right _ _
      have hmul : t * ‖x - xBar‖ ≤ ε / 2 := by
        have := (le_div_iff₀ (by positivity)).mp hle
        linarith
      linarith
    have hy := hε hy_ball
    simp only [zero_apply, sub_zero, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht0.le, Real.norm_eq_abs] at hy
    have hcomb := hlag_conv.2 (Set.mem_univ xBar) (Set.mem_univ x)
      (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
    have heq : (1 - t) • xBar + t • x = xBar + t • (x - xBar) := by module
    rw [heq] at hcomb
    simp only [smul_eq_mul] at hcomb
    have hdiff_neg :
        (f (xBar + t • (x - xBar)) + ∑ i : Fin m, lamBar i * g i (xBar + t • (x - xBar))) -
          (f xBar + ∑ i : Fin m, lamBar i * g i xBar) ≤ -t * δ := by
      dsimp [δ]; nlinarith
    have habs : t * δ ≤ |(f (xBar + t • (x - xBar)) +
        ∑ i : Fin m, lamBar i * g i (xBar + t • (x - xBar))) -
        (f xBar + ∑ i : Fin m, lamBar i * g i xBar)| := by
      rw [abs_of_nonpos (by nlinarith)]; linarith
    have hrhs : δ / (2 * ‖x - xBar‖) * (t * ‖x - xBar‖) = t * δ / 2 := by
      field_simp [hpos.ne']
    rw [hrhs] at hy
    have htd : 0 < t * δ := mul_pos ht0 hδ
    linarith

end ExactPenalty

/-! ### Specialization to CMDP Policy Optimization Problems `\eqref{cppo2}` and `\eqref{cppo3}` -/

section CMDPExactPenalty
variable {S A : Type*} [Fintype S] [Fintype A] {m : ℕ} (M : CMDP S A m)

/-- **Theorem 1 applied to CMDP policy search**: for any parameterized policy family
$\pi_\theta : \Theta \to (S \to \mathrm{PMF}(A))$, reference policy $\pi_k$, and KKT saddle
optimum $(\bar\theta, \bar\lambda)$ of `\eqref{cppo2}`, whenever $\kappa > \|\bar\lambda\|_\infty$
($0 < \kappa$ and $\forall i,\ \bar\lambda_i < \kappa$), minimizing the unconstrained penalized
objective `\eqref{cppo3}` over $\theta \in \Theta$ yields the exact same optimal solution set as
the constrained surrogate problem `\eqref{cppo2}`. -/
theorem CMDP.penalizedParamObj_minimizer_iff_constrained_optimal {Θ : Type*}
    (π : Θ → S → PMF A) (πk : S → PMF A) {θBar : Θ} {lamBar : Fin m → ℝ}
    (hkkt : IsKKTSaddlePoint (fun θ ↦ M.paramRewardLoss πk (π θ))
      (fun i θ ↦ M.paramCostConstraint πk (π θ) i) θBar lamBar)
    {κ : ℝ} (hκ₀ : 0 < κ) (hκ : ∀ i : Fin m, lamBar i < κ) (θ : Θ) :
    IsPenalizedMinimizer (fun θ' ↦ M.paramRewardLoss πk (π θ'))
      (fun i θ' ↦ M.paramCostConstraint πk (π θ') i) κ θ ↔
      IsConstrainedOptimal (fun θ' ↦ M.paramRewardLoss πk (π θ'))
        (fun i θ' ↦ M.paramCostConstraint πk (π θ') i) θ := by
  simpa only [IsPenalizedMinimizer, penalizedParamObj_def, stateDistPenalizedObj_def,
    paramRewardLoss_def, paramCostConstraint_def] using
    isPenalizedMinimizer_iff_isConstrainedOptimal hkkt hκ₀ hκ θ

end CMDPExactPenalty

/-! ### Geometric Penalty Schedule in Algorithm 2 -/

section PenaltySchedule

/-- Upper bound $\kappa_n \le \kappa_{\max}$ along the geometric penalty schedule whenever
$\kappa_0 \le \kappa_{\max}$. -/
theorem penaltySchedule_le_κMax {κ₀ ρ κMax : ℝ} (h₀ : κ₀ ≤ κMax) (n : ℕ) :
    penaltySchedule κ₀ ρ κMax n ≤ κMax := by
  cases n with
  | zero =>
    rw [penaltySchedule_zero]
    exact h₀
  | succ n =>
    rw [penaltySchedule_succ, penaltyStep_apply]
    exact min_le_right _ _

/-- Monotonicity $\kappa_n \le \kappa_{n+1}$ of the geometric penalty schedule when $\rho \ge 1$
and $0 \le \kappa_0 \le \kappa_{\max}$. -/
theorem penaltySchedule_step_le {κ₀ ρ κMax : ℝ} (hκ₀ : 0 ≤ κ₀) (hmax : κ₀ ≤ κMax)
    (hρ : 1 ≤ ρ) (n : ℕ) :
    penaltySchedule κ₀ ρ κMax n ≤ penaltySchedule κ₀ ρ κMax (n + 1) := by
  have hnn : ∀ k : ℕ, 0 ≤ penaltySchedule κ₀ ρ κMax k := by
    intro k
    induction k with
    | zero =>
      rw [penaltySchedule_zero]
      exact hκ₀
    | succ k ih =>
      rw [penaltySchedule_succ, penaltyStep_apply]
      exact le_min (mul_nonneg (zero_le_one.trans hρ) ih) (hκ₀.trans hmax)
  rw [penaltySchedule_succ, penaltyStep_apply]
  refine le_min ?_ (penaltySchedule_le_κMax hmax n)
  nlinarith [hnn n]

/-- Monotonicity $n_1 \le n_2 \implies \kappa_{n_1} \le \kappa_{n_2}$ of `penaltySchedule`. -/
theorem penaltySchedule_monotone {κ₀ ρ κMax : ℝ} (hκ₀ : 0 ≤ κ₀) (hmax : κ₀ ≤ κMax)
    (hρ : 1 ≤ ρ) :
    Monotone (penaltySchedule κ₀ ρ κMax) :=
  monotone_nat_of_le_succ (penaltySchedule_step_le hκ₀ hmax hρ)

/-- **Finite-Step Exact Penalty Threshold Attainment (Algorithm `\ref{algo:exact}`)**:
if $0 < \kappa_0$, $0 \le \kappa_{\max}$, $\rho > 1$, and $\kappa_{\max} > L$ (for example
$L = \|\bar\lambda\|_\infty$), then there exists a finite step $N \in \mathbb{N}$ such that
$\kappa_N > L$. -/
theorem exists_penaltySchedule_gt {κ₀ ρ κMax L : ℝ} (hκ₀ : 0 < κ₀) (hmax₀ : 0 ≤ κMax)
    (hρ : 1 < ρ) (hmax : L < κMax) :
    ∃ n : ℕ, L < penaltySchedule κ₀ ρ κMax n := by
  have hρ_sub : 0 < ρ - 1 := sub_pos.mpr hρ
  have hbern : ∀ n : ℕ, 1 + (n : ℝ) * (ρ - 1) ≤ ρ ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep : (1 + (n : ℝ) * (ρ - 1)) * ρ ≤ ρ ^ (n + 1) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right ih (zero_le_one.trans hρ.le)
      have hsq : 0 ≤ (n : ℝ) * (ρ - 1) ^ 2 := by positivity
      push_cast
      nlinarith
  obtain ⟨n, hn⟩ := exists_nat_gt (((L + 1) / κ₀ - 1) / (ρ - 1))
  have hpow_ge : L + 1 ≤ κ₀ * ρ ^ n := by
    have h1 : (L + 1) / κ₀ - 1 < (n : ℝ) * (ρ - 1) := (div_lt_iff₀ hρ_sub).mp hn
    have h2 : (L + 1) / κ₀ ≤ ρ ^ n := by linarith [hbern n]
    have h3 : L + 1 ≤ ρ ^ n * κ₀ := (div_le_iff₀ hκ₀).mp h2
    linarith [mul_comm κ₀ (ρ ^ n)]
  have hnn : ∀ k : ℕ, 0 ≤ penaltySchedule κ₀ ρ κMax k := by
    intro k
    induction k with
    | zero =>
      rw [penaltySchedule_zero]
      exact hκ₀.le
    | succ k ih =>
      rw [penaltySchedule_succ, penaltyStep_apply]
      exact le_min (mul_nonneg (zero_le_one.trans hρ.le) ih) hmax₀
  have hge : ∀ k : ℕ, min (κ₀ * ρ ^ k) κMax ≤ penaltySchedule κ₀ ρ κMax k := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, mul_one, penaltySchedule_zero]
      exact min_le_left _ _
    | succ k ih =>
      rw [penaltySchedule_succ, penaltyStep_apply]
      rcases le_total (κ₀ * ρ ^ k) κMax with hle | hge2
      · rw [min_eq_left hle] at ih
        refine min_le_min ?_ le_rfl
        calc
          κ₀ * ρ ^ (k + 1) = ρ * (κ₀ * ρ ^ k) := by ring
          _ ≤ ρ * penaltySchedule κ₀ ρ κMax k :=
              mul_le_mul_of_nonneg_left ih (zero_le_one.trans hρ.le)
      · rw [min_eq_right hge2] at ih
        have h1 : 1 * penaltySchedule κ₀ ρ κMax k ≤ ρ * penaltySchedule κ₀ ρ κMax k :=
          mul_le_mul_of_nonneg_right hρ.le (hnn k)
        exact le_min (le_trans (min_le_right _ _) (by linarith)) (min_le_right _ _)
  refine ⟨n, ?_⟩
  have hmin_gt : L < min (κ₀ * ρ ^ n) κMax := lt_min (by linarith) hmax
  exact lt_of_lt_of_le hmin_gt (hge n)

end PenaltySchedule

end Papers.arxiv_2205_11814

end
end
