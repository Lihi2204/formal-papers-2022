module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam H Nguyen, Marek Kimmel, "Stochastic
   Models of Stem Cells and Their Descendants under Different Criticality Assumptions",
   arXiv:2204.11941, https://arxiv.org/abs/2204.11941v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.BranchingProcess.Semigroup
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Type Continuous-Time Stem-Cell Branching Model, Generating Functions, and Mean Dynamics

Formalizes the stochastic model setup, progeny probability generating functions, backward
Kolmogorov ODE system (including uniqueness on $[0, \infty)$), and first-moment (expected cell
count) differential equations and closed-form solutions of Nam H. Nguyen and Marek Kimmel,
*Stochastic Models of Stem Cells and Their Descendants under Different Criticality Assumptions*
(`arXiv:2204.11941`).

## Main declarations

- `Papers.arxiv_2204_11941.StemCellParams`, `Papers.arxiv_2204_11941.StemCellParams.ofStrict`,
  `Papers.arxiv_2204_11941.StemCellParams.ofStrict_lamA`,
  `Papers.arxiv_2204_11941.StemCellParams.ofStrict_lamB`,
  `Papers.arxiv_2204_11941.StemCellParams.ofStrict_alpha`,
  `Papers.arxiv_2204_11941.StemCellParams.ofStrict_p`,
  `Papers.arxiv_2204_11941.StemCellParams.ofStrict_q`: parameter bundle
  $(\lambda_A, \lambda_B, \alpha, p)$ with $\lambda_A > 0$, $\lambda_B > 0$, $\alpha \in [0, 1]$,
  $p \in [0, 1]$, $q = 1 - p$, strict interior constructor, and `@[simp]` field accessors.
- `Papers.arxiv_2204_11941.StemCellParams.IsBicritical`,
  `Papers.arxiv_2204_11941.StemCellParams.IsNoncriticalACriticalB`,
  `Papers.arxiv_2204_11941.StemCellParams.IsSupercriticalB`,
  `Papers.arxiv_2204_11941.StemCellParams.IsSubcriticalB`: criticality regime predicates.
- `Papers.arxiv_2204_11941.progenyPGFA`, `Papers.arxiv_2204_11941.progenyPGFB`,
  `Papers.arxiv_2204_11941.progenyMeasureB`,
  `Papers.arxiv_2204_11941.pgf_progenyMeasureB_eq_progenyPGFB`: joint progeny PGFs $h_A(x, y)$
  and $h_B(x, y)$ and bridge to `ProbabilityTheory.binaryOffspringMeasure`.
- `Papers.arxiv_2204_11941.hasDerivAt_progenyPGFA_x_one`,
  `Papers.arxiv_2204_11941.hasDerivAt_progenyPGFA_y_one`,
  `Papers.arxiv_2204_11941.hasDerivAt_progenyPGFB_y_one`,
  `Papers.arxiv_2204_11941.meanDriftA_eq`, `Papers.arxiv_2204_11941.meanDriftB_eq`:
  partial derivatives of $h_A, h_B$ at $(1, 1)$ and resulting exact mean-ODE drift coefficients.
- `Papers.arxiv_2204_11941.SatisfiesBackwardSystem`,
  `Papers.arxiv_2204_11941.satisfiesBackwardSystem_unique_of_Ici`: backward Kolmogorov ODE system
  for $(F_A, F_B)$ and uniqueness of solutions on $[0, \infty)$.
- `Papers.arxiv_2204_11941.meanCellA`, `Papers.arxiv_2204_11941.meanCellBBicritical`,
  `Papers.arxiv_2204_11941.meanCellBGeneral`,
  `Papers.arxiv_2204_11941.hasDerivAt_meanCellA`,
  `Papers.arxiv_2204_11941.hasDerivAt_meanCellBBicritical`,
  `Papers.arxiv_2204_11941.hasDerivAt_meanCellBGeneral`: Section 4.1 expected cell count
  functions and as-written ODE verification.
- `Papers.arxiv_2204_11941.meanCellBExact`, `Papers.arxiv_2204_11941.meanCellBExact_def`,
  `Papers.arxiv_2204_11941.meanCellBExact_zero`,
  `Papers.arxiv_2204_11941.hasDerivAt_meanCellBExact`,
  `Papers.arxiv_2204_11941.meanCellBExactWithConst`,
  `Papers.arxiv_2204_11941.meanCellBExactWithConst_def`,
  `Papers.arxiv_2204_11941.hasDerivAt_meanCellBExactWithConst`,
  `Papers.arxiv_2204_11941.meanCellBResonant`, `Papers.arxiv_2204_11941.meanCellBResonant_def`,
  `Papers.arxiv_2204_11941.meanCellBResonant_zero`,
  `Papers.arxiv_2204_11941.hasDerivAt_meanCellBResonant`,
  `Papers.arxiv_2204_11941.meanCellBResonant_eq_bicritical`: exact repaired solutions of the
  true $E_B$ mean ODE in both non-resonant and resonant regimes.
- `Papers.arxiv_2204_11941.eq_meanCellA_of_hasDerivAt`,
  `Papers.arxiv_2204_11941.eq_meanCellBExact_of_hasDerivAt`,
  `Papers.arxiv_2204_11941.eq_meanCellBResonant_of_hasDerivAt`: first-order linear ODE
  uniqueness theorems on $[0, \infty)$ for $E_A$ and $E_B$ in non-resonant and resonant regimes.
- `Papers.arxiv_2204_11941.erratum_progenyPGFB_ne_dynamics_pgf`: counterexample documenting the
  $p \leftrightarrow q$ swap between `(dynamics)` and `(eq:progeny_B)`.

## Source correspondence

- `arxiv.tex`:
  - Section 1: `StemCellParams`, `StemCellParams.ofStrict`, `progenyMeasureB`.
  - Section 2: `progenyPGFA`, `progenyPGFB`,
    `hasDerivAt_progenyPGFA_x_one`, `hasDerivAt_progenyPGFA_y_one`,
    `hasDerivAt_progenyPGFB_y_one`, `meanDriftA_eq`, `meanDriftB_eq`.
  - Section 4.1: `meanCellA`, `meanCellBBicritical`, `meanCellBGeneral`, `hasDerivAt_meanCellA`,
    `hasDerivAt_meanCellBBicritical`, `hasDerivAt_meanCellBGeneral`, `meanCellBGeneralWithConst`,
    `hasDerivAt_meanCellBGeneralWithConst`, `meanCellBExact`, `hasDerivAt_meanCellBExact`,
    `meanCellBExactWithConst`, `hasDerivAt_meanCellBExactWithConst`, `meanCellBResonant`,
    `hasDerivAt_meanCellBResonant`, `meanCellBResonant_eq_bicritical`,
    `eq_meanCellA_of_hasDerivAt`, `eq_meanCellBExact_of_hasDerivAt`,
    `eq_meanCellBResonant_of_hasDerivAt`.
  - Section 4.2: `SatisfiesBackwardSystem`,
    `satisfiesBackwardSystem_unique_of_Ici`.

## Formalization Notes

- In Section 1, $B \to BB$ is assigned probability $p^2$ and $B \to \emptyset$
  is assigned probability $q^2$, whereas Section 2 defines
  $h_B(x, y) = (p + q y)^2 = p^2 + 2pq y + q^2 y^2$ (swapping $p$ and $q$). All subsequent results
  in the paper use $h_B(x, y) = (p + q y)^2$.
- In Section 4.1, the differential equation for $E_B(t)$ writes the drift forcing term from
  $A$-cells as $2\lambda_A(1 - \alpha) e^{\lambda_A(1 - 2\alpha)t}$ (whereas $\partial_y h_A(1, 1) =
  2\alpha$); `meanCellBGeneral` and `meanCellBBicritical` verify the exact ODE written there,
  while `meanCellBExact` and `meanCellBResonant` give the repaired solutions to the exact ODE
  derived from `hasDerivAt_progenyPGFA_y_one`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2204_11941

/-! ### 1. Model parameters and criticality regimes -/

/-- Parameters of the continuous-time two-type stem-cell ($A$) and committed-cell ($B$) branching
process: exponential lifetime rates `lamA > 0`, `lamB > 0`, differentiation probability
`alpha ∈ [0, 1]`, and `B`-cell division parameter `p ∈ [0, 1]` with `q = 1 - p`. -/
@[ext]
structure StemCellParams where
  /-- Exponential lifetime rate $\lambda_A > 0$ of stem cells ($A$-cells). -/
  lamA : ℝ
  /-- Exponential lifetime rate $\lambda_B > 0$ of committed cells ($B$-cells). -/
  lamB : ℝ
  /-- Differentiation probability $\alpha \in [0, 1]$ per $A$-cell progeny. -/
  alpha : ℝ
  /-- Division parameter $p \in [0, 1]$ for $B$-cells (with $q = 1 - p$). -/
  p : ℝ
  /-- Positivity of $\lambda_A$. -/
  lamA_pos : 0 < lamA
  /-- Positivity of $\lambda_B$. -/
  lamB_pos : 0 < lamB
  /-- Lower bound $0 \le \alpha$. -/
  alpha_nonneg : 0 ≤ alpha
  /-- Upper bound $\alpha \le 1$. -/
  alpha_le_one : alpha ≤ 1
  /-- Lower bound $0 \le p$. -/
  p_nonneg : 0 ≤ p
  /-- Upper bound $p \le 1$. -/
  p_le_one : p ≤ 1

namespace StemCellParams

attribute [nolint defsWithUnderscore] lamA lamB alpha p

/-- Complementary probability $q = 1 - p$. -/
@[expose, nolint defsWithUnderscore] def q (P : StemCellParams) : ℝ := 1 - P.p

/-- Definitional unfolding of `StemCellParams.q`. -/
theorem q_def (P : StemCellParams) : P.q = 1 - P.p := rfl

/-- Sum $p + q = 1$. -/
@[simp, grind =]
theorem p_add_q (P : StemCellParams) : P.p + P.q = 1 := by
  rw [P.q_def]; ring

/-- Nonnegativity $0 \le q$. -/
theorem q_nonneg (P : StemCellParams) : 0 ≤ P.q := by
  rw [q_def]; linarith [P.p_le_one]

/-- Upper bound $q \le 1$. -/
theorem q_le_one (P : StemCellParams) : P.q ≤ 1 := by
  rw [q_def]; linarith [P.p_nonneg]

/-- Bi-criticality regime: both $A$-cells and $B$-cells are critical ($\alpha = 1 / 2$ and
$p = 1 / 2$). -/
@[expose, nolint defsWithUnderscore] def IsBicritical (P : StemCellParams) : Prop :=
  P.alpha = 1 / 2 ∧ P.p = 1 / 2

/-- Characterization of `StemCellParams.IsBicritical`. -/
@[simp, grind =]
theorem isBicritical_iff (P : StemCellParams) :
    P.IsBicritical ↔ P.alpha = 1 / 2 ∧ P.p = 1 / 2 := by rfl

/-- Regime with non-critical $A$-cells ($\alpha \ne 1 / 2$) and critical $B$-cells
($p = 1 / 2$). -/
@[expose, nolint defsWithUnderscore] def IsNoncriticalACriticalB (P : StemCellParams) : Prop :=
  P.alpha ≠ 1 / 2 ∧ P.p = 1 / 2

/-- Characterization of `StemCellParams.IsNoncriticalACriticalB`. -/
@[simp, grind =]
theorem isNoncriticalACriticalB_iff (P : StemCellParams) :
    P.IsNoncriticalACriticalB ↔ P.alpha ≠ 1 / 2 ∧ P.p = 1 / 2 := by rfl

/-- Regime with critical $B$-cells ($p = 1 / 2$). -/
@[expose, nolint defsWithUnderscore] def IsCriticalB (P : StemCellParams) : Prop :=
  P.p = 1 / 2

/-- Characterization of `StemCellParams.IsCriticalB`. -/
@[simp, grind =]
theorem isCriticalB_iff (P : StemCellParams) :
    P.IsCriticalB ↔ P.p = 1 / 2 := by rfl

/-- Regime with non-critical $B$-cells ($p \ne q$, equivalently $p \ne 1 / 2$). -/
@[expose, nolint defsWithUnderscore] def IsNoncriticalB (P : StemCellParams) : Prop :=
  P.p ≠ P.q

/-- Characterization of `StemCellParams.IsNoncriticalB`. -/
@[simp, grind =]
theorem isNoncriticalB_iff (P : StemCellParams) :
    P.IsNoncriticalB ↔ P.p ≠ P.q := by rfl

/-- Regime with supercritical $B$-cells under $h_B(x, y) = (p + q y)^2$ ($p < q$). -/
@[expose, nolint defsWithUnderscore] def IsSupercriticalB (P : StemCellParams) : Prop :=
  P.p < P.q

/-- Characterization of `StemCellParams.IsSupercriticalB`. -/
@[simp, grind =]
theorem isSupercriticalB_iff (P : StemCellParams) :
    P.IsSupercriticalB ↔ P.p < P.q := by rfl

/-- Regime with subcritical $B$-cells under $h_B(x, y) = (p + q y)^2$ ($p > q$). -/
@[expose, nolint defsWithUnderscore] def IsSubcriticalB (P : StemCellParams) : Prop :=
  P.q < P.p

/-- Characterization of `StemCellParams.IsSubcriticalB`. -/
@[simp, grind =]
theorem isSubcriticalB_iff (P : StemCellParams) :
    P.IsSubcriticalB ↔ P.q < P.p := by rfl

/-- Construct a `StemCellParams` from strict interior bounds `0 < lamA`, `0 < lamB`,
`0 < alpha < 1`, and `0 < p < 1`. -/
@[expose, nolint defsWithUnderscore]
def ofStrict (lamA lamB alpha p : ℝ) (hlamA : 0 < lamA) (hlamB : 0 < lamB)
    (hα0 : 0 < alpha) (hα1 : alpha < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    StemCellParams where
  lamA := lamA
  lamB := lamB
  alpha := alpha
  p := p
  lamA_pos := hlamA
  lamB_pos := hlamB
  alpha_nonneg := hα0.le
  alpha_le_one := hα1.le
  p_nonneg := hp0.le
  p_le_one := hp1.le

/-- `lamA` projection of `StemCellParams.ofStrict`. -/
@[simp]
theorem ofStrict_lamA (lamA lamB alpha p : ℝ) (hlamA : 0 < lamA) (hlamB : 0 < lamB)
    (hα0 : 0 < alpha) (hα1 : alpha < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    (ofStrict lamA lamB alpha p hlamA hlamB hα0 hα1 hp0 hp1).lamA = lamA := rfl

/-- `lamB` projection of `StemCellParams.ofStrict`. -/
@[simp]
theorem ofStrict_lamB (lamA lamB alpha p : ℝ) (hlamA : 0 < lamA) (hlamB : 0 < lamB)
    (hα0 : 0 < alpha) (hα1 : alpha < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    (ofStrict lamA lamB alpha p hlamA hlamB hα0 hα1 hp0 hp1).lamB = lamB := rfl

/-- `alpha` projection of `StemCellParams.ofStrict`. -/
@[simp]
theorem ofStrict_alpha (lamA lamB alpha p : ℝ) (hlamA : 0 < lamA) (hlamB : 0 < lamB)
    (hα0 : 0 < alpha) (hα1 : alpha < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    (ofStrict lamA lamB alpha p hlamA hlamB hα0 hα1 hp0 hp1).alpha = alpha := rfl

/-- `p` projection of `StemCellParams.ofStrict`. -/
@[simp]
theorem ofStrict_p (lamA lamB alpha p : ℝ) (hlamA : 0 < lamA) (hlamB : 0 < lamB)
    (hα0 : 0 < alpha) (hα1 : alpha < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    (ofStrict lamA lamB alpha p hlamA hlamB hα0 hα1 hp0 hp1).p = p := rfl

/-- `q` projection of `StemCellParams.ofStrict`. -/
@[simp]
theorem ofStrict_q (lamA lamB alpha p : ℝ) (hlamA : 0 < lamA) (hlamB : 0 < lamB)
    (hα0 : 0 < alpha) (hα1 : alpha < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    (ofStrict lamA lamB alpha p hlamA hlamB hα0 hα1 hp0 hp1).q = 1 - p := rfl

/-- Under `IsBicritical`, `q = 1 / 2`. -/
theorem IsBicritical.q_eq {P : StemCellParams} (h : P.IsBicritical) : P.q = 1 / 2 := by
  rw [q_def, h.2]; norm_num

/-- Under `IsNoncriticalACriticalB`, `q = 1 / 2`. -/
theorem IsNoncriticalACriticalB.q_eq {P : StemCellParams} (h : P.IsNoncriticalACriticalB) :
    P.q = 1 / 2 := by
  rw [q_def, h.2]; norm_num

/-- Under `IsSupercriticalB`, $1 / 2 < q$, so $0 < q$. -/
theorem IsSupercriticalB.q_pos {P : StemCellParams} (h : P.IsSupercriticalB) : 0 < P.q := by
  rw [isSupercriticalB_iff] at h
  have hpq := P.p_add_q
  linarith [P.p_nonneg]

/-- Under `IsSupercriticalB`, $p - q < 0$. -/
theorem IsSupercriticalB.p_sub_q_neg {P : StemCellParams} (h : P.IsSupercriticalB) :
    P.p - P.q < 0 := by
  rw [isSupercriticalB_iff] at h
  linarith

end StemCellParams

/-! ### 2. Progeny PGFs, canonical offspring measure bridge, and backward ODE system -/

/-- Joint progeny probability generating function for $A$-cells (eq. `(eq:progeny_A)`):
$h_A(x, y) = ((1 - \alpha) x + \alpha y)^2$, valid over any commutative ring $R$. -/
@[expose, nolint defsWithUnderscore]
def progenyPGFA {R : Type*} [CommRing R] (alpha x y : R) : R :=
  ((1 - alpha) * x + alpha * y) ^ 2

/-- Definitional unfolding of `progenyPGFA`. -/
theorem progenyPGFA_def {R : Type*} [CommRing R] (alpha x y : R) :
    progenyPGFA alpha x y = ((1 - alpha) * x + alpha * y) ^ 2 := by rfl

/-- Joint progeny probability generating function for $B$-cells (eq. `(eq:progeny_B)`):
$h_B(x, y) = (p + q y)^2$, independent of $x$, valid over any commutative ring $R$. -/
@[expose, nolint defsWithUnderscore]
def progenyPGFB {R : Type*} [CommRing R] (p q _x y : R) : R :=
  (p + q * y) ^ 2

/-- Definitional unfolding of `progenyPGFB`. -/
theorem progenyPGFB_def {R : Type*} [CommRing R] (p q x y : R) :
    progenyPGFB p q x y = (p + q * y) ^ 2 := by rfl

/-- Canonical `Measure ℕ` offspring distribution on $\mathbb{N}$ whose PGF equals `progenyPGFB`
via `ProbabilityTheory.binaryOffspringMeasure`. -/
@[nolint defsWithUnderscore]
def progenyMeasureB (P : StemCellParams) : Measure ℕ :=
  ProbabilityTheory.binaryOffspringMeasure (P.p ^ 2) (2 * P.p * P.q) (P.q ^ 2)

/-- Bridge between `progenyMeasureB` and `progenyPGFB`: the univariate PGF of `progenyMeasureB`
coincides with `progenyPGFB P.p P.q x y` for every $x, y \in \mathbb{R}$. -/
theorem pgf_progenyMeasureB_eq_progenyPGFB (P : StemCellParams) (x y : ℝ) :
    TauCeti.Probability.pgf id (progenyMeasureB P) y = progenyPGFB P.p P.q x y := by
  have hp : 0 ≤ P.p ^ 2 := sq_nonneg P.p
  have hpq : 0 ≤ 2 * P.p * P.q :=
    mul_nonneg (mul_nonneg zero_le_two P.p_nonneg) P.q_nonneg
  have hq : 0 ≤ P.q ^ 2 := sq_nonneg P.q
  rw [progenyMeasureB, ProbabilityTheory.pgf_binaryOffspringMeasure hp hpq hq, progenyPGFB_def]
  ring

/-- Partial derivative of the $A$-cell progeny PGF $h_A(x, 1)$ with respect to $x$ at $x = 1$:
$\partial_x h_A(1, 1) = 2 (1 - \alpha)$. -/
theorem hasDerivAt_progenyPGFA_x_one (P : StemCellParams) :
    HasDerivAt (fun x : ℝ ↦ progenyPGFA P.alpha x 1) (2 * (1 - P.alpha)) 1 := by
  have hlin : HasDerivAt (fun x : ℝ ↦ (1 - P.alpha) * x + P.alpha * 1) (1 - P.alpha) 1 := by
    simpa using ((hasDerivAt_id' (1 : ℝ)).const_mul (1 - P.alpha)).add_const (P.alpha * 1)
  refine (hlin.pow 2).congr_deriv ?_
  ring

/-- Partial derivative of the $A$-cell progeny PGF $h_A(1, y)$ with respect to $y$ at $y = 1$:
$\partial_y h_A(1, 1) = 2 \alpha$. -/
theorem hasDerivAt_progenyPGFA_y_one (P : StemCellParams) :
    HasDerivAt (fun y : ℝ ↦ progenyPGFA P.alpha 1 y) (2 * P.alpha) 1 := by
  have hlin : HasDerivAt (fun y : ℝ ↦ (1 - P.alpha) * 1 + P.alpha * y) P.alpha 1 := by
    simpa using ((hasDerivAt_id' (1 : ℝ)).const_mul P.alpha).const_add ((1 - P.alpha) * 1)
  refine (hlin.pow 2).congr_deriv ?_
  ring

/-- Partial derivative of the $B$-cell progeny PGF $h_B(1, y)$ with respect to $y$ at $y = 1$:
$\partial_y h_B(1, 1) = 2 q$. -/
theorem hasDerivAt_progenyPGFB_y_one (P : StemCellParams) :
    HasDerivAt (fun y : ℝ ↦ progenyPGFB P.p P.q 1 y) (2 * P.q) 1 := by
  have hlin : HasDerivAt (fun y : ℝ ↦ P.p + P.q * y) P.q 1 := by
    simpa using ((hasDerivAt_id' (1 : ℝ)).const_mul P.q).const_add P.p
  refine (hlin.pow 2).congr_deriv ?_
  have hpq : P.p + P.q = 1 := P.p_add_q
  calc
    2 * (P.p + P.q * 1) ^ (2 - 1) * P.q = 2 * (P.p + P.q) * P.q := by ring
    _ = 2 * 1 * P.q := by rw [hpq]
    _ = 2 * P.q := by ring

/-- Exact mean-ODE drift coefficient for $A$-cells obtained from $\partial_x h_A(1, 1) =
2 (1 - \alpha)$: $\lambda_A (2(1 - \alpha) - 1) = \lambda_A (1 - 2\alpha)$. -/
theorem meanDriftA_eq (P : StemCellParams) :
    P.lamA * (2 * (1 - P.alpha) - 1) = P.lamA * (1 - 2 * P.alpha) := by
  rw [show 2 * (1 - P.alpha) - 1 = 1 - 2 * P.alpha by ring]

/-- Exact mean-ODE drift coefficient for $B$-cells obtained from $\partial_y h_B(1, 1) = 2 q$
and $p + q = 1$: $\lambda_B (2 q - 1) = \lambda_B (q^2 - p^2)$. -/
theorem meanDriftB_eq (P : StemCellParams) :
    P.lamB * (2 * P.q - 1) = P.lamB * (P.q ^ 2 - P.p ^ 2) := by
  have hpq : P.p + P.q = 1 := P.p_add_q
  have hp : P.p = 1 - P.q := by linarith
  rw [hp]
  ring

/-- Backward Kolmogorov differential equation system (eqs. `(eq:backward_A)`–`(eq:backward_B)`)
on a time set $S \subseteq \mathbb{R}$ for complex-valued generating functions
$F_A, F_B : \mathbb{R} \to \mathbb{C}$ initialized at $(x, y) \in \mathbb{C}^2$. -/
@[expose, nolint defsWithUnderscore]
def SatisfiesBackwardSystem (P : StemCellParams) (x y : ℂ) (S : Set ℝ)
    (FA FB : ℝ → ℂ) : Prop :=
  FA 0 = x ∧ FB 0 = y ∧
    ∀ t ∈ S,
      HasDerivAt FA (-(P.lamA : ℂ) * FA t +
        (P.lamA : ℂ) * progenyPGFA (P.alpha : ℂ) (FA t) (FB t)) t ∧
      HasDerivAt FB (-(P.lamB : ℂ) * FB t +
        (P.lamB : ℂ) * progenyPGFB (P.p : ℂ) (P.q : ℂ) (FA t) (FB t)) t

/-- Uniqueness of solutions to the backward Kolmogorov ODE system on $[0, \infty)$: any two
solutions $(F_{A,1}, F_{B,1})$ and $(F_{A,2}, F_{B,2})$ with the same initial condition $(x, y)$
coincide at every $t \ge 0$. -/
theorem satisfiesBackwardSystem_unique_of_Ici {P : StemCellParams} {x y : ℂ}
    {FA₁ FB₁ FA₂ FB₂ : ℝ → ℂ}
    (h₁ : SatisfiesBackwardSystem P x y (Ici 0) FA₁ FB₁)
    (h₂ : SatisfiesBackwardSystem P x y (Ici 0) FA₂ FB₂)
    {t : ℝ} (ht : 0 ≤ t) :
    FA₁ t = FA₂ t ∧ FB₁ t = FB₂ t := by
  rcases h₁ with ⟨hA₁0, hB₁0, hderiv₁⟩
  rcases h₂ with ⟨hA₂0, hB₂0, hderiv₂⟩
  have hFA₁c : ContinuousOn FA₁ (Icc 0 t) := fun s hs ↦
    (hderiv₁ s hs.1).1.continuousAt.continuousWithinAt
  have hFB₁c : ContinuousOn FB₁ (Icc 0 t) := fun s hs ↦
    (hderiv₁ s hs.1).2.continuousAt.continuousWithinAt
  have hFA₂c : ContinuousOn FA₂ (Icc 0 t) := fun s hs ↦
    (hderiv₂ s hs.1).1.continuousAt.continuousWithinAt
  have hFB₂c : ContinuousOn FB₂ (Icc 0 t) := fun s hs ↦
    (hderiv₂ s hs.1).2.continuousAt.continuousWithinAt
  let g : ℝ → (ℂ × ℂ) × (ℂ × ℂ) := fun s ↦ ((FA₁ s, FB₁ s), (FA₂ s, FB₂ s))
  have hg : ContinuousOn g (Icc 0 t) :=
    (hFA₁c.prodMk hFB₁c).prodMk (hFA₂c.prodMk hFB₂c)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  set M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hbound_pts : ∀ s ∈ Icc 0 t,
      ‖FA₁ s‖ ≤ M ∧ ‖FB₁ s‖ ≤ M ∧ ‖FA₂ s‖ ≤ M ∧ ‖FB₂ s‖ ≤ M := by
    intro s hs
    have hgs : ‖g s‖ ≤ M := (hM₀ s hs).trans (le_max_left M₀ 0)
    have h1 : ‖(FA₁ s, FB₁ s)‖ ≤ M := (le_max_left _ _).trans hgs
    have h2 : ‖(FA₂ s, FB₂ s)‖ ≤ M := (le_max_right _ _).trans hgs
    exact ⟨(le_max_left _ _).trans h1, (le_max_right _ _).trans h1,
      (le_max_left _ _).trans h2, (le_max_right _ _).trans h2⟩
  let f : ℝ → ℂ × ℂ := fun s ↦ (FA₁ s - FA₂ s, FB₁ s - FB₂ s)
  let f' : ℝ → ℂ × ℂ := fun s ↦
    ((-(P.lamA : ℂ) * FA₁ s + (P.lamA : ℂ) * progenyPGFA (P.alpha : ℂ) (FA₁ s) (FB₁ s)) -
      (-(P.lamA : ℂ) * FA₂ s + (P.lamA : ℂ) * progenyPGFA (P.alpha : ℂ) (FA₂ s) (FB₂ s)),
     (-(P.lamB : ℂ) * FB₁ s + (P.lamB : ℂ) * progenyPGFB (P.p : ℂ) (P.q : ℂ) (FA₁ s) (FB₁ s)) -
      (-(P.lamB : ℂ) * FB₂ s + (P.lamB : ℂ) * progenyPGFB (P.p : ℂ) (P.q : ℂ) (FA₂ s) (FB₂ s)))
  have hf : ContinuousOn f (Icc 0 t) := (hFA₁c.sub hFA₂c).prodMk (hFB₁c.sub hFB₂c)
  have hf' : ∀ s ∈ Ico 0 t, HasDerivWithinAt f (f' s) (Ici s) s := by
    intro s hs
    have hd1 := ((hderiv₁ s hs.1).1.sub (hderiv₂ s hs.1).1).hasDerivWithinAt (s := Ici s)
    have hd2 := ((hderiv₁ s hs.1).2.sub (hderiv₂ s hs.1).2).hasDerivWithinAt (s := Ici s)
    exact hd1.prodMk hd2
  have hf0 : f 0 = 0 := by
    ext <;> simp [f, hA₁0, hA₂0, hB₁0, hB₂0]
  set K : ℝ := (P.lamA + P.lamB) * (3 + 2 * M)
  have hα1 : ‖(1 - (P.alpha : ℂ))‖ = 1 - P.alpha := by
    rw [show (1 - (P.alpha : ℂ)) = ((1 - P.alpha : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [P.alpha_le_one])]
  have hα2 : ‖(P.alpha : ℂ)‖ = P.alpha := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg P.alpha_nonneg]
  have hp_norm : ‖(P.p : ℂ)‖ = P.p := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg P.p_nonneg]
  have hq_norm : ‖(P.q : ℂ)‖ = P.q := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg P.q_nonneg]
  have hlamA_norm : ‖(P.lamA : ℂ)‖ = P.lamA := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg P.lamA_pos.le]
  have hlamB_norm : ‖(P.lamB : ℂ)‖ = P.lamB := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg P.lamB_pos.le]
  have hderiv_bound : ∀ s ∈ Ico 0 t, ‖f' s‖ ≤ K * ‖f s‖ := by
    intro s hs
    obtain ⟨hA1, hB1, hA2, hB2⟩ := hbound_pts s (Ico_subset_Icc_self hs)
    have hdA : ‖FA₁ s - FA₂ s‖ ≤ ‖f s‖ := le_max_left _ _
    have hdB : ‖FB₁ s - FB₂ s‖ ≤ ‖f s‖ := le_max_right _ _
    have hfs_nonneg : 0 ≤ ‖f s‖ := norm_nonneg _
    have hcomp1 : ‖(f' s).1‖ ≤ K * ‖f s‖ := by
      let w₁ : ℂ := (1 - (P.alpha : ℂ)) * FA₁ s + (P.alpha : ℂ) * FB₁ s
      let w₂ : ℂ := (1 - (P.alpha : ℂ)) * FA₂ s + (P.alpha : ℂ) * FB₂ s
      have hw₁ : ‖w₁‖ ≤ M := by
        calc
          ‖w₁‖ ≤ ‖(1 - (P.alpha : ℂ)) * FA₁ s‖ + ‖(P.alpha : ℂ) * FB₁ s‖ := norm_add_le _ _
          _ = (1 - P.alpha) * ‖FA₁ s‖ + P.alpha * ‖FB₁ s‖ := by
            rw [norm_mul, norm_mul, hα1, hα2]
          _ ≤ (1 - P.alpha) * M + P.alpha * M := by
            have h1 : 0 ≤ 1 - P.alpha := by linarith [P.alpha_le_one]
            exact add_le_add (mul_le_mul_of_nonneg_left hA1 h1)
              (mul_le_mul_of_nonneg_left hB1 P.alpha_nonneg)
          _ = M := by ring
      have hw₂ : ‖w₂‖ ≤ M := by
        calc
          ‖w₂‖ ≤ ‖(1 - (P.alpha : ℂ)) * FA₂ s‖ + ‖(P.alpha : ℂ) * FB₂ s‖ := norm_add_le _ _
          _ = (1 - P.alpha) * ‖FA₂ s‖ + P.alpha * ‖FB₂ s‖ := by
            rw [norm_mul, norm_mul, hα1, hα2]
          _ ≤ (1 - P.alpha) * M + P.alpha * M := by
            have h1 : 0 ≤ 1 - P.alpha := by linarith [P.alpha_le_one]
            exact add_le_add (mul_le_mul_of_nonneg_left hA2 h1)
              (mul_le_mul_of_nonneg_left hB2 P.alpha_nonneg)
          _ = M := by ring
      have hw_diff : ‖w₁ - w₂‖ ≤ ‖f s‖ := by
        have hsub : w₁ - w₂ =
            (1 - (P.alpha : ℂ)) * (FA₁ s - FA₂ s) + (P.alpha : ℂ) * (FB₁ s - FB₂ s) := by
          dsimp only [w₁, w₂]; ring
        rw [hsub]
        calc
          ‖(1 - (P.alpha : ℂ)) * (FA₁ s - FA₂ s) + (P.alpha : ℂ) * (FB₁ s - FB₂ s)‖
              ≤ ‖(1 - (P.alpha : ℂ)) * (FA₁ s - FA₂ s)‖ +
                  ‖(P.alpha : ℂ) * (FB₁ s - FB₂ s)‖ := norm_add_le _ _
          _ = (1 - P.alpha) * ‖FA₁ s - FA₂ s‖ + P.alpha * ‖FB₁ s - FB₂ s‖ := by
            rw [norm_mul, norm_mul, hα1, hα2]
          _ ≤ (1 - P.alpha) * ‖f s‖ + P.alpha * ‖f s‖ := by
            have h1 : 0 ≤ 1 - P.alpha := by linarith [P.alpha_le_one]
            exact add_le_add (mul_le_mul_of_nonneg_left hdA h1)
              (mul_le_mul_of_nonneg_left hdB P.alpha_nonneg)
          _ = ‖f s‖ := by ring
      have hpgfa : ‖progenyPGFA (P.alpha : ℂ) (FA₁ s) (FB₁ s) -
          progenyPGFA (P.alpha : ℂ) (FA₂ s) (FB₂ s)‖ ≤ 2 * M * ‖f s‖ := by
        have hfac : progenyPGFA (P.alpha : ℂ) (FA₁ s) (FB₁ s) -
            progenyPGFA (P.alpha : ℂ) (FA₂ s) (FB₂ s) = (w₁ + w₂) * (w₁ - w₂) := by
          dsimp only [progenyPGFA, w₁, w₂]; ring
        rw [hfac, norm_mul]
        have hsum : ‖w₁ + w₂‖ ≤ 2 * M := by
          calc
            ‖w₁ + w₂‖ ≤ ‖w₁‖ + ‖w₂‖ := norm_add_le _ _
            _ ≤ M + M := add_le_add hw₁ hw₂
            _ = 2 * M := by ring
        exact mul_le_mul hsum hw_diff (norm_nonneg _) (by linarith)
      have hrew : (f' s).1 =
          -(P.lamA : ℂ) * (FA₁ s - FA₂ s) +
            (P.lamA : ℂ) * (progenyPGFA (P.alpha : ℂ) (FA₁ s) (FB₁ s) -
              progenyPGFA (P.alpha : ℂ) (FA₂ s) (FB₂ s)) := by
        dsimp only [f']; ring
      rw [hrew]
      calc
        ‖-(P.lamA : ℂ) * (FA₁ s - FA₂ s) +
            (P.lamA : ℂ) * (progenyPGFA (P.alpha : ℂ) (FA₁ s) (FB₁ s) -
              progenyPGFA (P.alpha : ℂ) (FA₂ s) (FB₂ s))‖
            ≤ ‖-(P.lamA : ℂ) * (FA₁ s - FA₂ s)‖ +
                ‖(P.lamA : ℂ) * (progenyPGFA (P.alpha : ℂ) (FA₁ s) (FB₁ s) -
                  progenyPGFA (P.alpha : ℂ) (FA₂ s) (FB₂ s))‖ := norm_add_le _ _
        _ = P.lamA * ‖FA₁ s - FA₂ s‖ +
              P.lamA * ‖progenyPGFA (P.alpha : ℂ) (FA₁ s) (FB₁ s) -
                progenyPGFA (P.alpha : ℂ) (FA₂ s) (FB₂ s)‖ := by
          rw [norm_mul, norm_neg, norm_mul, hlamA_norm]
        _ ≤ P.lamA * ‖f s‖ + P.lamA * (2 * M * ‖f s‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hdA P.lamA_pos.le)
            (mul_le_mul_of_nonneg_left hpgfa P.lamA_pos.le)
        _ = P.lamA * (1 + 2 * M) * ‖f s‖ := by ring
        _ ≤ K * ‖f s‖ := by
          refine mul_le_mul_of_nonneg_right ?_ hfs_nonneg
          dsimp only [K]
          nlinarith [P.lamA_pos, P.lamB_pos]
    have hcomp2 : ‖(f' s).2‖ ≤ K * ‖f s‖ := by
      let z₁ : ℂ := (P.p : ℂ) + (P.q : ℂ) * FB₁ s
      let z₂ : ℂ := (P.p : ℂ) + (P.q : ℂ) * FB₂ s
      have hz₁ : ‖z₁‖ ≤ 1 + M := by
        calc
          ‖z₁‖ ≤ ‖(P.p : ℂ)‖ + ‖(P.q : ℂ) * FB₁ s‖ := norm_add_le _ _
          _ = P.p + P.q * ‖FB₁ s‖ := by rw [norm_mul, hp_norm, hq_norm]
          _ ≤ 1 + 1 * M := by
            refine add_le_add P.p_le_one ?_
            exact mul_le_mul P.q_le_one hB1 (norm_nonneg _) zero_le_one
          _ = 1 + M := by ring
      have hz₂ : ‖z₂‖ ≤ 1 + M := by
        calc
          ‖z₂‖ ≤ ‖(P.p : ℂ)‖ + ‖(P.q : ℂ) * FB₂ s‖ := norm_add_le _ _
          _ = P.p + P.q * ‖FB₂ s‖ := by rw [norm_mul, hp_norm, hq_norm]
          _ ≤ 1 + 1 * M := by
            refine add_le_add P.p_le_one ?_
            exact mul_le_mul P.q_le_one hB2 (norm_nonneg _) zero_le_one
          _ = 1 + M := by ring
      have hz_diff : ‖z₁ - z₂‖ ≤ ‖f s‖ := by
        have hsub : z₁ - z₂ = (P.q : ℂ) * (FB₁ s - FB₂ s) := by
          dsimp only [z₁, z₂]; ring
        rw [hsub, norm_mul, hq_norm]
        calc
          P.q * ‖FB₁ s - FB₂ s‖ ≤ 1 * ‖f s‖ :=
            mul_le_mul P.q_le_one hdB (norm_nonneg _) zero_le_one
          _ = ‖f s‖ := one_mul _
      have hpgfb : ‖progenyPGFB (P.p : ℂ) (P.q : ℂ) (FA₁ s) (FB₁ s) -
          progenyPGFB (P.p : ℂ) (P.q : ℂ) (FA₂ s) (FB₂ s)‖ ≤ 2 * (1 + M) * ‖f s‖ := by
        have hfac : progenyPGFB (P.p : ℂ) (P.q : ℂ) (FA₁ s) (FB₁ s) -
            progenyPGFB (P.p : ℂ) (P.q : ℂ) (FA₂ s) (FB₂ s) = (z₁ + z₂) * (z₁ - z₂) := by
          dsimp only [progenyPGFB, z₁, z₂]; ring
        rw [hfac, norm_mul]
        have hsum : ‖z₁ + z₂‖ ≤ 2 * (1 + M) := by
          calc
            ‖z₁ + z₂‖ ≤ ‖z₁‖ + ‖z₂‖ := norm_add_le _ _
            _ ≤ (1 + M) + (1 + M) := add_le_add hz₁ hz₂
            _ = 2 * (1 + M) := by ring
        exact mul_le_mul hsum hz_diff (norm_nonneg _) (by linarith)
      have hrew : (f' s).2 =
          -(P.lamB : ℂ) * (FB₁ s - FB₂ s) +
            (P.lamB : ℂ) * (progenyPGFB (P.p : ℂ) (P.q : ℂ) (FA₁ s) (FB₁ s) -
              progenyPGFB (P.p : ℂ) (P.q : ℂ) (FA₂ s) (FB₂ s)) := by
        dsimp only [f']; ring
      rw [hrew]
      calc
        ‖-(P.lamB : ℂ) * (FB₁ s - FB₂ s) +
            (P.lamB : ℂ) * (progenyPGFB (P.p : ℂ) (P.q : ℂ) (FA₁ s) (FB₁ s) -
              progenyPGFB (P.p : ℂ) (P.q : ℂ) (FA₂ s) (FB₂ s))‖
            ≤ ‖-(P.lamB : ℂ) * (FB₁ s - FB₂ s)‖ +
                ‖(P.lamB : ℂ) * (progenyPGFB (P.p : ℂ) (P.q : ℂ) (FA₁ s) (FB₁ s) -
                  progenyPGFB (P.p : ℂ) (P.q : ℂ) (FA₂ s) (FB₂ s))‖ := norm_add_le _ _
        _ = P.lamB * ‖FB₁ s - FB₂ s‖ +
              P.lamB * ‖progenyPGFB (P.p : ℂ) (P.q : ℂ) (FA₁ s) (FB₁ s) -
                progenyPGFB (P.p : ℂ) (P.q : ℂ) (FA₂ s) (FB₂ s)‖ := by
          rw [norm_mul, norm_neg, norm_mul, hlamB_norm]
        _ ≤ P.lamB * ‖f s‖ + P.lamB * (2 * (1 + M) * ‖f s‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hdB P.lamB_pos.le)
            (mul_le_mul_of_nonneg_left hpgfb P.lamB_pos.le)
        _ = P.lamB * (3 + 2 * M) * ‖f s‖ := by ring
        _ ≤ K * ‖f s‖ := by
          refine mul_le_mul_of_nonneg_right ?_ hfs_nonneg
          dsimp only [K]
          nlinarith [P.lamA_pos, P.lamB_pos]
    exact max_le hcomp1 hcomp2
  have hzero :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hf hf' hf0 hderiv_bound t ⟨ht, le_rfl⟩
  have h1 : FA₁ t - FA₂ t = 0 := congrArg Prod.fst hzero
  have h2 : FB₁ t - FB₂ t = 0 := congrArg Prod.snd hzero
  exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩

/-! ### 3. Section 4.1: Expected cell count trajectories -/

/-- Expected number of $A$-cells at time $t$ starting from one $A$-cell (Section 4.1):
$E_A(t) = \exp(\lambda_A (1 - 2\alpha) t)$. -/
@[nolint defsWithUnderscore]
def meanCellA (P : StemCellParams) (t : ℝ) : ℝ :=
  Real.exp (P.lamA * (1 - 2 * P.alpha) * t)

/-- Initial condition $E_A(0) = 1$. -/
@[simp, grind =]
theorem meanCellA_zero (P : StemCellParams) : meanCellA P 0 = 1 := by
  simp [meanCellA]

/-- In the critical $A$-cell case $\alpha = 1 / 2$, $E_A(t) = 1$ identically. -/
theorem meanCellA_of_alpha_eq_half {P : StemCellParams} (hα : P.alpha = 1 / 2) (t : ℝ) :
    meanCellA P t = 1 := by
  simp [meanCellA, hα]

/-- Differential equation $E_A'(t) = \lambda_A (1 - 2\alpha) E_A(t)$ (Section 4.1). -/
theorem hasDerivAt_meanCellA (P : StemCellParams) (t : ℝ) :
    HasDerivAt (meanCellA P) (P.lamA * (1 - 2 * P.alpha) * meanCellA P t) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ P.lamA * (1 - 2 * P.alpha) * s)
      (P.lamA * (1 - 2 * P.alpha)) t :=
    ((hasDerivAt_id' t).const_mul (P.lamA * (1 - 2 * P.alpha))).congr_deriv (mul_one _)
  exact hd.exp.congr_deriv (by dsimp only [meanCellA]; ring)

/-- Expected number of $B$-cells at time $t$ in the bi-critical case $\alpha = 1 / 2$,
$p = q = 1 / 2$ (Section 4.1): $E_B(t) = \lambda_A t$. -/
@[nolint defsWithUnderscore]
def meanCellBBicritical (P : StemCellParams) (t : ℝ) : ℝ :=
  P.lamA * t

/-- Initial condition $E_B(0) = 0$ in the bi-critical case. -/
@[simp, grind =]
theorem meanCellBBicritical_zero (P : StemCellParams) : meanCellBBicritical P 0 = 0 := by
  simp [meanCellBBicritical]

/-- Differential equation $E_B'(t) = 2\lambda_A(1 - \alpha) e^{\lambda_A(1 - 2\alpha)t} +
\lambda_B(q^2 - p^2) E_B(t)$ in the bi-critical case $\alpha = 1 / 2, p = 1 / 2$. -/
theorem hasDerivAt_meanCellBBicritical {P : StemCellParams} (h : P.IsBicritical) (t : ℝ) :
    HasDerivAt (meanCellBBicritical P)
      (2 * P.lamA * (1 - P.alpha) * Real.exp (P.lamA * (1 - 2 * P.alpha) * t) +
        P.lamB * (P.q ^ 2 - P.p ^ 2) * meanCellBBicritical P t) t := by
  have hd : HasDerivAt (meanCellBBicritical P) P.lamA t :=
    ((hasDerivAt_id' t).const_mul P.lamA).congr_deriv (mul_one _)
  have hq : P.q = 1 / 2 := h.q_eq
  refine hd.congr_deriv ?_
  rw [h.1, h.2, hq]
  simp; ring

/-- Expected number of $B$-cells at time $t$ in the non-degenerate case
$\lambda_A (1 - 2\alpha) \ne \lambda_B (q^2 - p^2)$ (Section 4.1):
$E_B(t) = \frac{2\lambda_A(1 - \alpha)}{\lambda_A(1 - 2\alpha) - \lambda_B(q^2 - p^2)}
(e^{\lambda_A(1 - 2\alpha)t} - e^{\lambda_B(q^2 - p^2)t})$. -/
@[expose, nolint defsWithUnderscore]
def meanCellBGeneral (P : StemCellParams) (t : ℝ) : ℝ :=
  (2 * P.lamA * (1 - P.alpha) / (P.lamA * (1 - 2 * P.alpha) - P.lamB * (P.q ^ 2 - P.p ^ 2))) *
    (Real.exp (P.lamA * (1 - 2 * P.alpha) * t) - Real.exp (P.lamB * (P.q ^ 2 - P.p ^ 2) * t))

/-- Initial condition $E_B(0) = 0$ in the general non-degenerate case. -/
@[simp, grind =]
theorem meanCellBGeneral_zero (P : StemCellParams) : meanCellBGeneral P 0 = 0 := by
  simp [meanCellBGeneral]

/-- Differential equation $E_B'(t) = 2\lambda_A(1 - \alpha) e^{\lambda_A(1 - 2\alpha)t} +
\lambda_B(q^2 - p^2) E_B(t)$ for `meanCellBGeneral` when
$\lambda_A(1 - 2\alpha) \ne \lambda_B(q^2 - p^2)$ (Section 4.1). -/
theorem hasDerivAt_meanCellBGeneral {P : StemCellParams}
    (hne : P.lamA * (1 - 2 * P.alpha) - P.lamB * (P.q ^ 2 - P.p ^ 2) ≠ 0) (t : ℝ) :
    HasDerivAt (meanCellBGeneral P)
      (2 * P.lamA * (1 - P.alpha) * Real.exp (P.lamA * (1 - 2 * P.alpha) * t) +
        P.lamB * (P.q ^ 2 - P.p ^ 2) * meanCellBGeneral P t) t := by
  set rA := P.lamA * (1 - 2 * P.alpha)
  set rB := P.lamB * (P.q ^ 2 - P.p ^ 2)
  set c := 2 * P.lamA * (1 - P.alpha) / (rA - rB)
  have hdA : HasDerivAt (fun s : ℝ ↦ Real.exp (rA * s)) (rA * Real.exp (rA * t)) t :=
    (((hasDerivAt_id' t).const_mul rA).congr_deriv (mul_one _)).exp.congr_deriv (by ring)
  have hdB : HasDerivAt (fun s : ℝ ↦ Real.exp (rB * s)) (rB * Real.exp (rB * t)) t :=
    (((hasDerivAt_id' t).const_mul rB).congr_deriv (mul_one _)).exp.congr_deriv (by ring)
  have hd := (hdA.sub hdB).const_mul c
  refine hd.congr_deriv ?_
  dsimp only [meanCellBGeneral, c]
  change c * (rA * Real.exp (rA * t) - rB * Real.exp (rB * t)) =
    2 * P.lamA * (1 - P.alpha) * Real.exp (rA * t) +
      rB * (c * (Real.exp (rA * t) - Real.exp (rB * t)))
  dsimp only [c]
  set eA := Real.exp (rA * t)
  set eB := Real.exp (rB * t)
  field_simp [hne]
  ring

/-- General solution with arbitrary homogeneous constant $C$ as printed in Section 4.1
(`arxiv.tex:148`):
$E_B(t) = \frac{2\lambda_A(1 - \alpha)}{\lambda_A(1 - 2\alpha) - \lambda_B(q^2 - p^2)}
e^{\lambda_A(1 - 2\alpha)t} + C e^{\lambda_B(q^2 - p^2)t}$. -/
@[nolint defsWithUnderscore]
def meanCellBGeneralWithConst (P : StemCellParams) (C t : ℝ) : ℝ :=
  ((2 * P.lamA * (1 - P.alpha)) /
      (P.lamA * (1 - 2 * P.alpha) - P.lamB * (P.q ^ 2 - P.p ^ 2))) *
    Real.exp (P.lamA * (1 - 2 * P.alpha) * t) +
    C * Real.exp (P.lamB * (P.q ^ 2 - P.p ^ 2) * t)

/-- Definitional unfolding of `meanCellBGeneralWithConst`. -/
theorem meanCellBGeneralWithConst_def (P : StemCellParams) (C t : ℝ) :
    meanCellBGeneralWithConst P C t =
      ((2 * P.lamA * (1 - P.alpha)) /
        (P.lamA * (1 - 2 * P.alpha) - P.lamB * (P.q ^ 2 - P.p ^ 2))) *
        Real.exp (P.lamA * (1 - 2 * P.alpha) * t) +
        C * Real.exp (P.lamB * (P.q ^ 2 - P.p ^ 2) * t) := by rfl

/-- Differential equation $E_B'(t) = 2\lambda_A(1 - \alpha) e^{\lambda_A(1 - 2\alpha)t} +
\lambda_B(q^2 - p^2) E_B(t)$ for `meanCellBGeneralWithConst` when
$\lambda_A(1 - 2\alpha) \ne \lambda_B(q^2 - p^2)$ (Section 4.1, `arxiv.tex:148`). -/
theorem hasDerivAt_meanCellBGeneralWithConst {P : StemCellParams}
    (hne : P.lamA * (1 - 2 * P.alpha) - P.lamB * (P.q ^ 2 - P.p ^ 2) ≠ 0) (C t : ℝ) :
    HasDerivAt (meanCellBGeneralWithConst P C)
      (2 * P.lamA * (1 - P.alpha) * Real.exp (P.lamA * (1 - 2 * P.alpha) * t) +
        P.lamB * (P.q ^ 2 - P.p ^ 2) * meanCellBGeneralWithConst P C t) t := by
  set rA := P.lamA * (1 - 2 * P.alpha)
  set rB := P.lamB * (P.q ^ 2 - P.p ^ 2)
  set c := (2 * P.lamA * (1 - P.alpha)) / (rA - rB)
  have hdA : HasDerivAt (fun s : ℝ ↦ Real.exp (rA * s)) (rA * Real.exp (rA * t)) t :=
    (((hasDerivAt_id' t).const_mul rA).congr_deriv (mul_one _)).exp.congr_deriv (by ring)
  have hdB : HasDerivAt (fun s : ℝ ↦ Real.exp (rB * s)) (rB * Real.exp (rB * t)) t :=
    (((hasDerivAt_id' t).const_mul rB).congr_deriv (mul_one _)).exp.congr_deriv (by ring)
  have hd := (hdA.const_mul c).add (hdB.const_mul C)
  refine hd.congr_deriv ?_
  dsimp only [meanCellBGeneralWithConst, c]
  change c * (rA * Real.exp (rA * t)) + C * (rB * Real.exp (rB * t)) =
    2 * P.lamA * (1 - P.alpha) * Real.exp (rA * t) +
      rB * (c * Real.exp (rA * t) + C * Real.exp (rB * t))
  dsimp only [c]
  set eA := Real.exp (rA * t)
  set eB := Real.exp (rB * t)
  field_simp [hne]
  ring

/-- Repaired expected number of $B$-cells at time $t$ in the non-resonant case
$\lambda_A (1 - 2\alpha) \ne \lambda_B (q^2 - p^2)$:
$E_B^{\mathrm{exact}}(t) = \frac{2\lambda_A \alpha}{\lambda_A(1 - 2\alpha) - \lambda_B(q^2 - p^2)}
(e^{\lambda_A(1 - 2\alpha)t} - e^{\lambda_B(q^2 - p^2)t})$. -/
@[nolint defsWithUnderscore]
def meanCellBExact (P : StemCellParams) (t : ℝ) : ℝ :=
  (2 * P.lamA * P.alpha / (P.lamA * (1 - 2 * P.alpha) - P.lamB * (P.q ^ 2 - P.p ^ 2))) *
    (Real.exp (P.lamA * (1 - 2 * P.alpha) * t) - Real.exp (P.lamB * (P.q ^ 2 - P.p ^ 2) * t))

/-- Definitional unfolding of `meanCellBExact`. -/
theorem meanCellBExact_def (P : StemCellParams) (t : ℝ) :
    meanCellBExact P t =
      (2 * P.lamA * P.alpha / (P.lamA * (1 - 2 * P.alpha) - P.lamB * (P.q ^ 2 - P.p ^ 2))) *
        (Real.exp (P.lamA * (1 - 2 * P.alpha) * t) -
          Real.exp (P.lamB * (P.q ^ 2 - P.p ^ 2) * t)) := by rfl

/-- Initial condition $E_B^{\mathrm{exact}}(0) = 0$. -/
@[simp, grind =]
theorem meanCellBExact_zero (P : StemCellParams) : meanCellBExact P 0 = 0 := by
  simp [meanCellBExact]

/-- True mean-ODE verification for `meanCellBExact`:
$E_B'(t) = 2\lambda_A \alpha E_A(t) + \lambda_B(q^2 - p^2) E_B(t)$ when
$\lambda_A(1 - 2\alpha) \ne \lambda_B(q^2 - p^2)$. -/
theorem hasDerivAt_meanCellBExact {P : StemCellParams}
    (hne : P.lamA * (1 - 2 * P.alpha) - P.lamB * (P.q ^ 2 - P.p ^ 2) ≠ 0) (t : ℝ) :
    HasDerivAt (meanCellBExact P)
      (2 * P.lamA * P.alpha * meanCellA P t +
        P.lamB * (P.q ^ 2 - P.p ^ 2) * meanCellBExact P t) t := by
  set rA := P.lamA * (1 - 2 * P.alpha)
  set rB := P.lamB * (P.q ^ 2 - P.p ^ 2)
  set c := 2 * P.lamA * P.alpha / (rA - rB)
  have hdA : HasDerivAt (fun s : ℝ ↦ Real.exp (rA * s)) (rA * Real.exp (rA * t)) t :=
    (((hasDerivAt_id' t).const_mul rA).congr_deriv (mul_one _)).exp.congr_deriv (by ring)
  have hdB : HasDerivAt (fun s : ℝ ↦ Real.exp (rB * s)) (rB * Real.exp (rB * t)) t :=
    (((hasDerivAt_id' t).const_mul rB).congr_deriv (mul_one _)).exp.congr_deriv (by ring)
  have hd := (hdA.sub hdB).const_mul c
  refine hd.congr_deriv ?_
  dsimp only [meanCellBExact, meanCellA, c]
  change c * (rA * Real.exp (rA * t) - rB * Real.exp (rB * t)) =
    2 * P.lamA * P.alpha * Real.exp (rA * t) +
      rB * (c * (Real.exp (rA * t) - Real.exp (rB * t)))
  dsimp only [c]
  set eA := Real.exp (rA * t)
  set eB := Real.exp (rB * t)
  field_simp [hne]
  ring

/-- Repaired expected number of $B$-cells at time $t$ in the resonant case
$\lambda_A (1 - 2\alpha) = \lambda_B (q^2 - p^2)$:
$E_B^{\mathrm{res}}(t) = 2\lambda_A \alpha t e^{\lambda_A(1 - 2\alpha)t}$. -/
@[nolint defsWithUnderscore]
def meanCellBResonant (P : StemCellParams) (t : ℝ) : ℝ :=
  2 * P.lamA * P.alpha * t * Real.exp (P.lamA * (1 - 2 * P.alpha) * t)

/-- Definitional unfolding of `meanCellBResonant`. -/
theorem meanCellBResonant_def (P : StemCellParams) (t : ℝ) :
    meanCellBResonant P t =
      2 * P.lamA * P.alpha * t * Real.exp (P.lamA * (1 - 2 * P.alpha) * t) := by rfl

/-- Initial condition $E_B^{\mathrm{res}}(0) = 0$. -/
@[simp, grind =]
theorem meanCellBResonant_zero (P : StemCellParams) : meanCellBResonant P 0 = 0 := by
  simp [meanCellBResonant]

/-- True mean-ODE verification for `meanCellBResonant`:
$E_B'(t) = 2\lambda_A \alpha E_A(t) + \lambda_B(q^2 - p^2) E_B(t)$ when
$\lambda_A(1 - 2\alpha) = \lambda_B(q^2 - p^2)$. -/
theorem hasDerivAt_meanCellBResonant {P : StemCellParams}
    (heq : P.lamA * (1 - 2 * P.alpha) = P.lamB * (P.q ^ 2 - P.p ^ 2)) (t : ℝ) :
    HasDerivAt (meanCellBResonant P)
      (2 * P.lamA * P.alpha * meanCellA P t +
        P.lamB * (P.q ^ 2 - P.p ^ 2) * meanCellBResonant P t) t := by
  set rA := P.lamA * (1 - 2 * P.alpha)
  have hd_lin : HasDerivAt (fun s : ℝ ↦ 2 * P.lamA * P.alpha * s) (2 * P.lamA * P.alpha) t :=
    ((hasDerivAt_id' t).const_mul (2 * P.lamA * P.alpha)).congr_deriv (mul_one _)
  have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (rA * s)) (rA * Real.exp (rA * t)) t :=
    (((hasDerivAt_id' t).const_mul rA).congr_deriv (mul_one _)).exp.congr_deriv (by ring)
  have hd := hd_lin.mul hd_exp
  refine hd.congr_deriv ?_
  dsimp only [meanCellBResonant, meanCellA]
  rw [← heq]
  dsimp only [rA]
  ring

/-- In the bi-critical case ($\alpha = 1 / 2$, $p = q = 1 / 2$), `meanCellBResonant` coincides
identically with `meanCellBBicritical`. -/
theorem meanCellBResonant_eq_bicritical {P : StemCellParams} (h : P.IsBicritical) (t : ℝ) :
    meanCellBResonant P t = meanCellBBicritical P t := by
  rw [meanCellBResonant_def, meanCellBBicritical, h.1]
  have h0 : (1 : ℝ) - 2 * (1 / 2) = 0 := by norm_num
  rw [h0, mul_zero, zero_mul, Real.exp_zero]
  ring

/-- General solution with arbitrary homogeneous constant $C$ to the repaired $E_B$ mean ODE
$E_B'(t) = 2\lambda_A \alpha E_A(t) + \lambda_B(q^2 - p^2) E_B(t)$ when
$\lambda_A(1 - 2\alpha) \ne \lambda_B(q^2 - p^2)$ (cf. Section 4.1):
$E_B(t) = \frac{2\lambda_A \alpha}{\lambda_A(1 - 2\alpha) - \lambda_B(q^2 - p^2)}
e^{\lambda_A(1 - 2\alpha)t} + C e^{\lambda_B(q^2 - p^2)t}$. -/
@[nolint defsWithUnderscore]
def meanCellBExactWithConst (P : StemCellParams) (C t : ℝ) : ℝ :=
  ((2 * P.lamA * P.alpha) / (P.lamA * (1 - 2 * P.alpha) - P.lamB * (P.q ^ 2 - P.p ^ 2))) *
    Real.exp (P.lamA * (1 - 2 * P.alpha) * t) +
    C * Real.exp (P.lamB * (P.q ^ 2 - P.p ^ 2) * t)

/-- Definitional unfolding of `meanCellBExactWithConst`. -/
theorem meanCellBExactWithConst_def (P : StemCellParams) (C t : ℝ) :
    meanCellBExactWithConst P C t =
      ((2 * P.lamA * P.alpha) /
        (P.lamA * (1 - 2 * P.alpha) - P.lamB * (P.q ^ 2 - P.p ^ 2))) *
        Real.exp (P.lamA * (1 - 2 * P.alpha) * t) +
        C * Real.exp (P.lamB * (P.q ^ 2 - P.p ^ 2) * t) := by rfl

/-- True mean-ODE verification for `meanCellBExactWithConst`:
$E_B'(t) = 2\lambda_A \alpha E_A(t) + \lambda_B(q^2 - p^2) E_B(t)$ for any constant $C$ when
$\lambda_A(1 - 2\alpha) \ne \lambda_B(q^2 - p^2)$. -/
theorem hasDerivAt_meanCellBExactWithConst {P : StemCellParams}
    (hne : P.lamA * (1 - 2 * P.alpha) - P.lamB * (P.q ^ 2 - P.p ^ 2) ≠ 0) (C t : ℝ) :
    HasDerivAt (meanCellBExactWithConst P C)
      (2 * P.lamA * P.alpha * meanCellA P t +
        P.lamB * (P.q ^ 2 - P.p ^ 2) * meanCellBExactWithConst P C t) t := by
  set rA := P.lamA * (1 - 2 * P.alpha)
  set rB := P.lamB * (P.q ^ 2 - P.p ^ 2)
  set c := (2 * P.lamA * P.alpha) / (rA - rB)
  have hdA : HasDerivAt (fun s : ℝ ↦ Real.exp (rA * s)) (rA * Real.exp (rA * t)) t :=
    (((hasDerivAt_id' t).const_mul rA).congr_deriv (mul_one _)).exp.congr_deriv (by ring)
  have hdB : HasDerivAt (fun s : ℝ ↦ Real.exp (rB * s)) (rB * Real.exp (rB * t)) t :=
    (((hasDerivAt_id' t).const_mul rB).congr_deriv (mul_one _)).exp.congr_deriv (by ring)
  have hd := (hdA.const_mul c).add (hdB.const_mul C)
  refine hd.congr_deriv ?_
  dsimp only [meanCellBExactWithConst, meanCellA, c]
  change c * (rA * Real.exp (rA * t)) + C * (rB * Real.exp (rB * t)) =
    2 * P.lamA * P.alpha * Real.exp (rA * t) +
      rB * (c * Real.exp (rA * t) + C * Real.exp (rB * t))
  dsimp only [c]
  set eA := Real.exp (rA * t)
  set eB := Real.exp (rB * t)
  field_simp [hne]
  ring

private lemma eq_of_hasDerivAt_linear_on_Ici {r : ℝ} {f E₁ E₂ : ℝ → ℝ}
    (h0₁ : E₁ 0 = E₂ 0)
    (hd₁ : ∀ s ∈ Ici (0 : ℝ), HasDerivAt E₁ (f s + r * E₁ s) s)
    (hd₂ : ∀ s ∈ Ici (0 : ℝ), HasDerivAt E₂ (f s + r * E₂ s) s)
    {t : ℝ} (ht : 0 ≤ t) : E₁ t = E₂ t := by
  let E : ℝ → ℝ := fun s ↦ E₁ s - E₂ s
  let g : ℝ → ℝ := fun s ↦ E s * Real.exp (-r * s)
  have hg0 : g 0 = 0 := by
    simp [g, E, h0₁]
  have hg' : ∀ s ∈ Ici (0 : ℝ), HasDerivAt g 0 s := by
    intro s hs
    have hdE : HasDerivAt E (r * E s) s := by
      refine ((hd₁ s hs).sub (hd₂ s hs)).congr_deriv ?_
      dsimp only [E]
      ring
    have hdExp : HasDerivAt (fun u : ℝ ↦ Real.exp (-r * u)) (-r * Real.exp (-r * s)) s :=
      (((hasDerivAt_id' s).const_mul (-r)).congr_deriv (mul_one _)).exp.congr_deriv (by ring)
    refine (hdE.mul hdExp).congr_deriv ?_
    ring
  have hcont : ContinuousOn g (Icc 0 t) := fun s hs ↦
    (hg' s hs.1).continuousAt.continuousWithinAt
  have hderiv : ∀ s ∈ Ico 0 t, HasDerivWithinAt g (0 : ℝ) (Ici s) s := fun s hs ↦
    (hg' s hs.1).hasDerivWithinAt (s := Ici s)
  have hbound : ∀ s ∈ Ico 0 t, ‖(0 : ℝ)‖ ≤ (1 : ℝ) * ‖g s‖ := fun _ _ ↦ by simp
  have hgt : g t = 0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hcont hderiv hg0 hbound t ⟨ht, le_rfl⟩
  have hEt : E t = 0 := (mul_eq_zero.mp hgt).resolve_right (Real.exp_pos (-r * t)).ne'
  exact sub_eq_zero.mp hEt

/-- Uniqueness of solutions to the $E_A$ linear differential equation
$E_A'(t) = \lambda_A (1 - 2\alpha) E_A(t)$ on $[0, \infty)$ with initial condition
$E_A(0) = 1$ (Section 4.1). -/
theorem eq_meanCellA_of_hasDerivAt {P : StemCellParams} {EA : ℝ → ℝ} (h0 : EA 0 = 1)
    (hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt EA (P.lamA * (1 - 2 * P.alpha) * EA t) t)
    {t : ℝ} (ht : 0 ≤ t) : EA t = meanCellA P t :=
  eq_of_hasDerivAt_linear_on_Ici (r := P.lamA * (1 - 2 * P.alpha)) (f := fun _ ↦ 0)
    (by rw [h0, meanCellA_zero])
    (fun s hs ↦ (hd s hs).congr_deriv (zero_add _).symm)
    (fun s _ ↦ (hasDerivAt_meanCellA P s).congr_deriv (zero_add _).symm) ht

/-- Uniqueness of solutions to the repaired $E_B$ linear differential equation
$E_B'(t) = 2\lambda_A \alpha E_A(t) + \lambda_B(q^2 - p^2) E_B(t)$ on $[0, \infty)$ with initial
condition $E_B(0) = 0$ in the non-resonant regime
$\lambda_A(1 - 2\alpha) \ne \lambda_B(q^2 - p^2)$ (Section 4.1). -/
theorem eq_meanCellBExact_of_hasDerivAt {P : StemCellParams}
    (hne : P.lamA * (1 - 2 * P.alpha) - P.lamB * (P.q ^ 2 - P.p ^ 2) ≠ 0)
    {EB : ℝ → ℝ} (h0 : EB 0 = 0)
    (hd : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt EB (2 * P.lamA * P.alpha * meanCellA P t +
        P.lamB * (P.q ^ 2 - P.p ^ 2) * EB t) t)
    {t : ℝ} (ht : 0 ≤ t) : EB t = meanCellBExact P t :=
  eq_of_hasDerivAt_linear_on_Ici (by rw [h0, meanCellBExact_zero]) hd
    (fun s _ ↦ hasDerivAt_meanCellBExact hne s) ht

/-- Uniqueness of solutions to the repaired $E_B$ linear differential equation
$E_B'(t) = 2\lambda_A \alpha E_A(t) + \lambda_B(q^2 - p^2) E_B(t)$ on $[0, \infty)$ with initial
condition $E_B(0) = 0$ in the resonant regime
$\lambda_A(1 - 2\alpha) = \lambda_B(q^2 - p^2)$ (Section 4.1). -/
theorem eq_meanCellBResonant_of_hasDerivAt {P : StemCellParams}
    (heq : P.lamA * (1 - 2 * P.alpha) = P.lamB * (P.q ^ 2 - P.p ^ 2))
    {EB : ℝ → ℝ} (h0 : EB 0 = 0)
    (hd : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt EB (2 * P.lamA * P.alpha * meanCellA P t +
        P.lamB * (P.q ^ 2 - P.p ^ 2) * EB t) t)
    {t : ℝ} (ht : 0 ≤ t) : EB t = meanCellBResonant P t :=
  eq_of_hasDerivAt_linear_on_Ici (by rw [h0, meanCellBResonant_zero]) hd
    (fun s _ ↦ hasDerivAt_meanCellBResonant heq s) ht

/-! ### 4. Source erratum counterexample: `(dynamics)` vs. `(eq:progeny_B)` -/

/-- Counterexample showing that if $B \to BB$ has probability $p^2$, $B \to B$ has probability
$2pq$, and $B \to \emptyset$ has probability $q^2$ as stated in Section 1,
the resulting progeny PGF $(q + p y)^2$ disagrees with $h_B(x, y) = (p + q y)^2$ from Section 2
whenever $p \ne q$ and $y \ne 1$ (e.g. $p = 1/4, q = 3/4, y = 0$). -/
theorem erratum_progenyPGFB_ne_dynamics_pgf :
    let p : ℝ := 1 / 4
    let q : ℝ := 1 - p
    let y : ℝ := 0
    TauCeti.Probability.pgf id
        (ProbabilityTheory.binaryOffspringMeasure (q ^ 2) (2 * p * q) (p ^ 2)) y ≠
      progenyPGFB p q 0 y := by
  intro p q y
  have hq : 0 ≤ q ^ 2 := sq_nonneg q
  have hpq : 0 ≤ 2 * p * q := by norm_num [p, q]
  have hp : 0 ≤ p ^ 2 := sq_nonneg p
  rw [ProbabilityTheory.pgf_binaryOffspringMeasure hq hpq hp, progenyPGFB_def]
  norm_num [p, q, y]

end Papers.arxiv_2204_11941
