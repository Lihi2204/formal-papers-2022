module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. A. Rozikov, I. A. Sattarov, and
   A. M. Tukhtabaev, "Periodic points of a p-adic operator and their p-adic Gibbs measures",
   arXiv:2207.04379 (v1), https://arxiv.org/abs/2207.04379. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2207_04379.PadicPrelims
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# The $p$-adic Hard-Core Operator on $C_0(\mathbb{N}, \mathbb{Q}_p)$ and Scalar Reductions

This module formalizes §3, §3.1 (`\eqref{o1}`–`\eqref{eqt}` and Remark 1 `\label{ab=0}`), and
the general algebraic reduction of §3.2 (`\eqref{subs}`–`\eqref{pernottrinv}`) from
`arXiv:2207.04379v1`:

1. **The $p$-adic Hard-Core operator on $c_0 = C_0(\mathbb{N}, \mathbb{Q}_p)$**:
   unconditional coordinate summation `hcSum` and the rational operator
   $(F_\lambda(x))_n = \lambda_n / (1 + \sum_m x_m)^2$ (`hcOperator`).
2. **Fixed-point reduction and depressed cubic substitution $z = t - 2/3$**:
   `IsOperatorFixedPoint`, `fixedPointSet`, `fixedPointEquiv`,
   `mul_one_add_sq_eq_iff_depressed_cubic`, `fixedPointSumEquivDepressedCubic`,
   `fixedPointEquivDepressedCubic`, the $\theta = 0$ singularity analysis
   (`fixedPointSet_of_hcSum_eq_zero`, `depressedCubicSet_zero`), and Remark 1 at $\theta = -2/27$
   (`depressed_cubic_zero_at_neg_two_div_twenty_seven`,
   `isOperatorFixedPoint_nine_smul_of_hcSum_eq_neg_two_div_twenty_seven`).
3. **$2$-periodic point reduction and discriminant quadratic $z^2 + (2 - \theta) z + 1 = 0$**:
   `hcScalarMap`, `IsOperatorTwoPeriodicPoint`, `twoPeriodicPointSet`,
   `twoPeriodic_numer_sub_eq_neg_mul`, `twoPeriodic_root_fixedPoint_obstruction`,
   `twoPeriodicPointSet_eq_empty_of_eq_zero_or_eq_four`, `twoPeriodicPointEquiv`,
   `twoPeriodicQuadraticEquivSq`, and `natCard_twoPeriodicPointSet`.

## Main declarations

- `Papers.arxiv_2207_04379.hcSum`, `Papers.arxiv_2207_04379.hcOperator`,
  `Papers.arxiv_2207_04379.IsOperatorFixedPoint`, `Papers.arxiv_2207_04379.fixedPointSet`,
  `Papers.arxiv_2207_04379.fixedPointEquiv`,
  `Papers.arxiv_2207_04379.fixedPointSumEquivDepressedCubic`,
  `Papers.arxiv_2207_04379.fixedPointEquivDepressedCubic`.
- `Papers.arxiv_2207_04379.hcScalarMap`,
  `Papers.arxiv_2207_04379.IsOperatorTwoPeriodicPoint`,
  `Papers.arxiv_2207_04379.twoPeriodicPointSet`,
  `Papers.arxiv_2207_04379.twoPeriodicPointEquiv`,
  `Papers.arxiv_2207_04379.twoPeriodicQuadraticEquivSq`,
  `Papers.arxiv_2207_04379.natCard_twoPeriodicPointSet`.

## Source correspondence

- `main.tex` (`arXiv:2207.04379v1`):
  - §3 and §3.1, and Remark 1
    (`\label{ab=0}`, lines 256–300): `hcSum`, `hcOperator`, `IsOperatorFixedPoint`,
    `fixedPointSet`, `fixedPointEquiv`, `natCard_fixedPointSet`,
    `mul_one_add_sq_eq_iff_depressed_cubic`, `sub_two_div_three_eq_neg_one_iff`,
    `fixedPointSumEquivDepressedCubic`, `fixedPointEquivDepressedCubic`, `fixedPointSumSet_zero`,
    `depressedCubicSet_zero`, `depressed_cubic_zero_at_neg_two_div_twenty_seven`,
    `neg_two_div_three_valid_fixedPointSum`,
    `isOperatorFixedPoint_nine_smul_of_hcSum_eq_neg_two_div_twenty_seven`.
  - §3.2, `\label{pernottrinv}` (lines 396–441): `hcScalarMap`,
    `hcScalarMap_hcScalarMap`, `IsOperatorTwoPeriodicPoint`, `twoPeriodicPointSet`,
    `twoPeriodic_numer_sub_eq_neg_mul`, `twoPeriodic_root_fixedPoint_obstruction`,
    `twoPeriodicPointSet_eq_empty_of_eq_zero_or_eq_four`, `twoPeriodicPointEquiv`,
    `twoPeriodicQuadraticEquivSq`, `natCard_twoPeriodicPointSet`.

## Source formalization notes

- In §3.1 (`\label{fix1}`–`\label{eqt}`), the substitution $z = t - 2/3$ transforms the scalar
  equation $z(1 + z)^2 = \theta$ into the depressed cubic $t^3 - t/3 - (\theta + 2/27) = 0$. When
  $\theta \neq 0$, the domain condition $z \neq -1$ (i.e. $t \neq -1/3$) holds automatically for
  every root of the depressed cubic (`fixedPointSumEquivDepressedCubic`). At the special
  parameter value $\theta = 0$, however, $t = -1/3$ is a root of $t^3 - t/3 = 2/27$ corresponding
  to the excluded pole $z = -1$ of $1/(1 + z)^2$, so `fixedPointSet` has cardinality $1$
  (`natCard_fixedPointSet_of_hcSum_eq_zero`) whereas $t^3 - t/3 = 2/27$ has $2$ roots in
  $\mathbb{Q}_p$ (`natCard_depressedCubicSet_zero`).
-/

public section

namespace Papers.arxiv_2207_04379

open scoped ZeroAtInfty

section OperatorAndPeriodicPoints

variable {p : ℕ} [Fact p.Prime]

/-- Unconditional coordinate sum $\sum_{n=0}^{\infty} x_n \in \mathbb{Q}_p$ of a $p$-adic null
sequence $x \in C_0(\mathbb{N}, \mathbb{Q}_p)$. -/
noncomputable def hcSum (x : C₀(ℕ, ℚ_[p])) : ℚ_[p] :=
  ∑' n : ℕ, x n

/-- Definitional unfolding of `hcSum`. -/
theorem hcSum_def (x : C₀(ℕ, ℚ_[p])) : hcSum x = ∑' n : ℕ, x n := by rfl

private lemma summable_coe (x : C₀(ℕ, ℚ_[p])) : Summable (fun n : ℕ ↦ x n) :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero x.tendsto_cofinite

@[simp, grind =]
theorem hcSum_zero : hcSum (0 : C₀(ℕ, ℚ_[p])) = 0 := by
  simp [hcSum_def]

/-- Coordinate summation on $C_0(\mathbb{N}, \mathbb{Q}_p)$ is additive. -/
@[simp, grind =]
theorem hcSum_add (x y : C₀(ℕ, ℚ_[p])) : hcSum (x + y) = hcSum x + hcSum y := by
  simpa [hcSum_def] using (summable_coe x).tsum_add (summable_coe y)

@[simp, grind =]
theorem hcSum_neg (x : C₀(ℕ, ℚ_[p])) : hcSum (-x) = -hcSum x := by
  simpa [hcSum_def] using tsum_neg (f := fun n ↦ x n)

@[simp, grind =]
theorem hcSum_sub (x y : C₀(ℕ, ℚ_[p])) : hcSum (x - y) = hcSum x - hcSum y := by
  simpa [hcSum_def] using (summable_coe x).tsum_sub (summable_coe y)

/-- Coordinate summation on $C_0(\mathbb{N}, \mathbb{Q}_p)$ is $\mathbb{Q}_p$-linear. -/
@[simp, grind =]
theorem hcSum_smul (c : ℚ_[p]) (x : C₀(ℕ, ℚ_[p])) : hcSum (c • x) = c * hcSum x := by
  simpa [hcSum_def] using (summable_coe x).tsum_mul_left c

/-- Coordinate summation sends a single-coordinate sequence `single n a` to $a$. -/
@[simp, grind =]
theorem hcSum_single (n : ℕ) (a : ℚ_[p]) :
    hcSum (ZeroAtInftyContinuousMap.single n a) = a := by
  rw [hcSum_def, tsum_eq_single n (fun m hm ↦ by simp [hm])]
  simp

/-- The nonlinear $p$-adic Hard-Core operator $F_\lambda : C_0(\mathbb{N}, \mathbb{Q}_p) \to
C_0(\mathbb{N}, \mathbb{Q}_p)$ given coordinatewise by
$(F_\lambda(x))_n = \lambda_n / (1 + \sum_m x_m)^2$. -/
noncomputable def hcOperator (lam x : C₀(ℕ, ℚ_[p])) : C₀(ℕ, ℚ_[p]) :=
  ((1 + hcSum x) ^ 2)⁻¹ • lam

/-- Definitional unfolding of `hcOperator`. -/
theorem hcOperator_def (lam x : C₀(ℕ, ℚ_[p])) :
    hcOperator lam x = ((1 + hcSum x) ^ 2)⁻¹ • lam := by rfl

@[simp, grind =]
theorem hcOperator_apply (lam x : C₀(ℕ, ℚ_[p])) (n : ℕ) :
    hcOperator lam x n = lam n / (1 + hcSum x) ^ 2 := by
  rw [hcOperator_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]

@[simp, grind =]
theorem hcSum_hcOperator (lam x : C₀(ℕ, ℚ_[p])) :
    hcSum (hcOperator lam x) = hcSum lam / (1 + hcSum x) ^ 2 := by
  rw [hcOperator_def, hcSum_smul, inv_mul_eq_div]

/-- Non-singular fixed-point predicate for `hcOperator`: $x \in C_0(\mathbb{N}, \mathbb{Q}_p)$
has non-zero denominator $1 + \sum_n x_n \neq 0$ (i.e. $\sum_n x_n \neq -1$) and satisfies
$F_\lambda(x) = x$. -/
def IsOperatorFixedPoint (lam x : C₀(ℕ, ℚ_[p])) : Prop :=
  hcSum x ≠ -1 ∧ hcOperator lam x = x

/-- Definitional unfolding of `IsOperatorFixedPoint`. -/
theorem isOperatorFixedPoint_def (lam x : C₀(ℕ, ℚ_[p])) :
    IsOperatorFixedPoint lam x ↔ hcSum x ≠ -1 ∧ hcOperator lam x = x := by rfl

@[simp, grind =]
theorem isOperatorFixedPoint_iff {lam x : C₀(ℕ, ℚ_[p])} :
    IsOperatorFixedPoint lam x ↔ hcSum x ≠ -1 ∧ hcOperator lam x = x := by rfl

/-- Set of non-singular fixed points of `hcOperator lam` in $C_0(\mathbb{N}, \mathbb{Q}_p)$. -/
def fixedPointSet (lam : C₀(ℕ, ℚ_[p])) : Set C₀(ℕ, ℚ_[p]) :=
  {x | IsOperatorFixedPoint lam x}

/-- Definitional unfolding of `fixedPointSet`. -/
theorem fixedPointSet_def (lam : C₀(ℕ, ℚ_[p])) :
    fixedPointSet lam = {x | IsOperatorFixedPoint lam x} := by rfl

@[simp, grind =]
theorem mem_fixedPointSet_iff {lam x : C₀(ℕ, ℚ_[p])} :
    x ∈ fixedPointSet lam ↔ IsOperatorFixedPoint lam x := by rfl

private lemma one_add_ne_zero_of_ne_neg_one {z : ℚ_[p]} (hz : z ≠ -1) : 1 + z ≠ 0 :=
  fun h ↦ hz (by linear_combination h)

private lemma sq_one_add_ne_zero_of_ne_neg_one {z : ℚ_[p]} (hz : z ≠ -1) :
    (1 + z) ^ 2 ≠ 0 :=
  pow_ne_zero 2 (one_add_ne_zero_of_ne_neg_one hz)

/-- Explicit bijection between domain-valid fixed points of `hcOperator lam` and scalar
solutions $z \in \mathbb{Q}_p \setminus \{-1\}$ of $z (1 + z)^2 = \sum_n \lambda_n$. -/
noncomputable def fixedPointEquiv (lam : C₀(ℕ, ℚ_[p])) :
    fixedPointSet lam ≃ {z : ℚ_[p] // z ≠ -1 ∧ z * (1 + z) ^ 2 = hcSum lam} where
  toFun x :=
    ⟨hcSum x.1, x.2.1, by
      have hsum := congrArg hcSum x.2.2
      rw [hcSum_hcOperator] at hsum
      exact ((div_eq_iff (sq_one_add_ne_zero_of_ne_neg_one x.2.1)).mp hsum).symm⟩
  invFun := fun ⟨z, hz1, hz2⟩ ↦
    ⟨((1 + z) ^ 2)⁻¹ • lam, by
      have hsum : hcSum (((1 + z) ^ 2)⁻¹ • lam) = z := by
        rw [hcSum_smul, ← hz2, mul_comm z,
          inv_mul_cancel_left₀ (sq_one_add_ne_zero_of_ne_neg_one hz1)]
      exact ⟨hsum.symm ▸ hz1, by rw [hcOperator_def, hsum]⟩⟩
  left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext hx.2
  right_inv := fun ⟨z, hz1, hz2⟩ ↦ Subtype.ext <| by
    dsimp only
    rw [hcSum_smul, ← hz2, mul_comm z,
      inv_mul_cancel_left₀ (sq_one_add_ne_zero_of_ne_neg_one hz1)]

@[simp]
theorem coe_fixedPointEquiv_apply (lam : C₀(ℕ, ℚ_[p])) (x : fixedPointSet lam) :
    (fixedPointEquiv lam x : ℚ_[p]) = hcSum x.1 := by rfl

@[simp]
theorem coe_fixedPointEquiv_symm_apply (lam : C₀(ℕ, ℚ_[p]))
    (z : {z : ℚ_[p] // z ≠ -1 ∧ z * (1 + z) ^ 2 = hcSum lam}) :
    ((fixedPointEquiv lam).symm z : C₀(ℕ, ℚ_[p])) = ((1 + z.1) ^ 2)⁻¹ • lam := by rfl

/-- The cardinality of `fixedPointSet lam` equals the number of scalar solutions
$z \neq -1$ to $z (1 + z)^2 = \sum_n \lambda_n$ in $\mathbb{Q}_p$. -/
theorem natCard_fixedPointSet (lam : C₀(ℕ, ℚ_[p])) :
    Nat.card (fixedPointSet lam) =
      Nat.card {z : ℚ_[p] | z ≠ -1 ∧ z * (1 + z) ^ 2 = hcSum lam} :=
  Nat.card_congr (fixedPointEquiv lam)

private lemma mul_one_add_sub_two_div_three_sq (θ t : ℚ_[p]) :
    (t - 2 / 3) * (1 + (t - 2 / 3)) ^ 2 - θ = t ^ 3 - t / 3 - (θ + 2 / 27) := by
  have h3 : (3 : ℚ_[p]) ≠ 0 := by norm_num
  have h27 : (27 : ℚ_[p]) ≠ 0 := by norm_num
  field_simp
  ring

/-- Depressed-cubic substitution $z = t - 2/3$ in $\mathbb{Q}_p$: for every prime $p$,
$(t - 2/3)(1 + (t - 2/3))^2 = \theta$ holds if and only if
$t^3 - t/3 - (\theta + 2/27) = 0$. -/
theorem mul_one_add_sq_eq_iff_depressed_cubic (θ t : ℚ_[p]) :
    (t - 2 / 3) * (1 + (t - 2 / 3)) ^ 2 = θ ↔ t ^ 3 - t / 3 - (θ + 2 / 27) = 0 := by
  rw [← sub_eq_zero, mul_one_add_sub_two_div_three_sq]

/-- Under $z = t - 2/3$ in $\mathbb{Q}_p$, the excluded pole $z = -1$ corresponds to $t = -1/3$. -/
theorem sub_two_div_three_eq_neg_one_iff (t : ℚ_[p]) :
    t - 2 / 3 = -1 ↔ t = -1 / 3 := by
  have h3 : (3 : ℚ_[p]) ≠ 0 := by norm_num
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · apply mul_left_cancel₀ h3
    have h' := congrArg (3 * ·) h
    field_simp at h' ⊢
    linear_combination h'
  · rw [h]
    field_simp
    ring

/-- When $\theta \neq 0$, the shift $z \mapsto z + 2/3$ identifies valid fixed-point sums
$\{z \in \mathbb{Q}_p \mid z \neq -1 \wedge z(1 + z)^2 = \theta\}$ bijectively with all solutions of
the depressed cubic $t^3 - t/3 = \theta + 2/27$. -/
noncomputable def fixedPointSumEquivDepressedCubic {θ : ℚ_[p]} (hθ : θ ≠ 0) :
    {z : ℚ_[p] // z ≠ -1 ∧ z * (1 + z) ^ 2 = θ} ≃
      {t : ℚ_[p] // t ^ 3 - t / 3 = θ + 2 / 27} where
  toFun z :=
    ⟨z.1 + 2 / 3, sub_eq_zero.mp <|
      (mul_one_add_sq_eq_iff_depressed_cubic θ (z.1 + 2 / 3)).mp (by simpa using z.2.2)⟩
  invFun t :=
    ⟨t.1 - 2 / 3, by
      have heq : (t.1 - 2 / 3) * (1 + (t.1 - 2 / 3)) ^ 2 = θ :=
        (mul_one_add_sq_eq_iff_depressed_cubic θ t.1).mpr (sub_eq_zero.mpr t.2)
      refine ⟨fun hneg ↦ hθ ?_, heq⟩
      rw [← heq, hneg]
      ring⟩
  left_inv z := Subtype.ext (add_sub_cancel_right z.1 (2 / 3))
  right_inv t := Subtype.ext (sub_add_cancel t.1 (2 / 3))

@[simp]
theorem coe_fixedPointSumEquivDepressedCubic_apply {θ : ℚ_[p]} (hθ : θ ≠ 0)
    (z : {z : ℚ_[p] // z ≠ -1 ∧ z * (1 + z) ^ 2 = θ}) :
    (fixedPointSumEquivDepressedCubic hθ z : ℚ_[p]) = z.1 + 2 / 3 := by rfl

@[simp]
theorem coe_fixedPointSumEquivDepressedCubic_symm_apply {θ : ℚ_[p]} (hθ : θ ≠ 0)
    (t : {t : ℚ_[p] // t ^ 3 - t / 3 = θ + 2 / 27}) :
    ((fixedPointSumEquivDepressedCubic hθ).symm t : ℚ_[p]) = t.1 - 2 / 3 := by rfl

/-- When $\sum_n \lambda_n \neq 0$, `fixedPointSet lam` is in bijection with the roots in
$\mathbb{Q}_p$ of the depressed cubic $t^3 - t/3 = \sum_n \lambda_n + 2/27$. -/
noncomputable def fixedPointEquivDepressedCubic {lam : C₀(ℕ, ℚ_[p])} (hθ : hcSum lam ≠ 0) :
    fixedPointSet lam ≃ {t : ℚ_[p] // t ^ 3 - t / 3 = hcSum lam + 2 / 27} :=
  (fixedPointEquiv lam).trans (fixedPointSumEquivDepressedCubic hθ)

/-- When $\sum_n \lambda_n \neq 0$, `Nat.card (fixedPointSet lam)` equals the number of roots in
$\mathbb{Q}_p$ of $t^3 - t/3 = \sum_n \lambda_n + 2/27$. -/
theorem natCard_fixedPointSet_eq_depressedCubic_of_ne_zero {lam : C₀(ℕ, ℚ_[p])}
    (hθ : hcSum lam ≠ 0) :
    Nat.card (fixedPointSet lam) =
      Nat.card {t : ℚ_[p] | t ^ 3 - t / 3 = hcSum lam + 2 / 27} :=
  Nat.card_congr (fixedPointEquivDepressedCubic hθ)

/-- At $\theta = 0$, the set of valid fixed-point sums $\{z \in \mathbb{Q}_p \mid z \neq -1 \wedge
z(1 + z)^2 = 0\}$ is the singleton $\{0\}$. -/
theorem fixedPointSumSet_zero :
    {z : ℚ_[p] | z ≠ -1 ∧ z * (1 + z) ^ 2 = 0} = {0} := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, mul_eq_zero, sq_eq_zero_iff]
  refine ⟨fun ⟨hne, h⟩ ↦ h.resolve_right (one_add_ne_zero_of_ne_neg_one hne), ?_⟩
  rintro rfl
  exact ⟨by norm_num, Or.inl rfl⟩

/-- When $\sum_n \lambda_n = 0$, the unique valid fixed point of `hcOperator lam` is `lam`
itself. -/
theorem fixedPointSet_of_hcSum_eq_zero {lam : C₀(ℕ, ℚ_[p])} (hθ : hcSum lam = 0) :
    fixedPointSet lam = {lam} := by
  ext x
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have hz : (fixedPointEquiv lam ⟨x, hx⟩ : ℚ_[p]) ∈
        {z : ℚ_[p] | z ≠ -1 ∧ z * (1 + z) ^ 2 = 0} := by
      simpa [hθ] using (fixedPointEquiv lam ⟨x, hx⟩).2
    rw [fixedPointSumSet_zero, Set.mem_singleton_iff, coe_fixedPointEquiv_apply] at hz
    rw [Set.mem_singleton_iff, ← hx.2, hcOperator_def, hz, add_zero, one_pow, inv_one, one_smul]
  · rintro rfl
    exact ⟨by rw [hθ]; norm_num, by rw [hcOperator_def, hθ, add_zero, one_pow, inv_one, one_smul]⟩

/-- When $\sum_n \lambda_n = 0$, `fixedPointSet lam` has cardinality $1$. -/
theorem natCard_fixedPointSet_of_hcSum_eq_zero {lam : C₀(ℕ, ℚ_[p])} (hθ : hcSum lam = 0) :
    Nat.card (fixedPointSet lam) = 1 := by
  rw [fixedPointSet_of_hcSum_eq_zero hθ, Nat.card_unique]

/-- At $\theta = 0$, the depressed cubic $t^3 - t/3 = 2/27$ has solution set $\{-1/3, 2/3\}$ in
$\mathbb{Q}_p$, including the spurious root $t = -1/3$ corresponding to $z = -1$. -/
theorem depressedCubicSet_zero :
    {t : ℚ_[p] | t ^ 3 - t / 3 = 2 / 27} = {-1 / 3, 2 / 3} := by
  have hfac (t : ℚ_[p]) : t ^ 3 - t / 3 - 2 / 27 = (t + 1 / 3) ^ 2 * (t - 2 / 3) := by
    have h3 : (3 : ℚ_[p]) ≠ 0 := by norm_num
    have h27 : (27 : ℚ_[p]) ≠ 0 := by norm_num
    field_simp
    ring
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [← sub_eq_zero, hfac, mul_eq_zero, sq_eq_zero_iff]
  refine ⟨fun h ↦ h.imp (fun h1 ↦ by linear_combination h1) (fun h2 ↦ by linear_combination h2),
    fun h ↦ h.imp (fun h1 ↦ by linear_combination h1) (fun h2 ↦ by linear_combination h2)⟩

/-- At $\theta = 0$, the depressed cubic $t^3 - t/3 = 2/27$ has exactly $2$ solutions in
$\mathbb{Q}_p$. -/
theorem natCard_depressedCubicSet_zero :
    Nat.card {t : ℚ_[p] | t ^ 3 - t / 3 = 2 / 27} = 2 := by
  classical
  have hne : (-1 / 3 : ℚ_[p]) ≠ 2 / 3 := by
    intro h
    have h3 : (3 : ℚ_[p]) ≠ 0 := by norm_num
    have h' := congrArg (3 * ·) h
    field_simp at h'
    norm_num at h'
  have hset : {t : ℚ_[p] | t ^ 3 - t / 3 = 2 / 27} =
      (({-1 / 3, 2 / 3} : Finset ℚ_[p]) : Set ℚ_[p]) := by
    rw [depressedCubicSet_zero]
    simp
  rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_pair hne]

/-- At $\theta = -2/27$, $t = 0$ satisfies the depressed cubic equation
$t^3 - t/3 - (\theta + 2/27) = 0$ in $\mathbb{Q}_p$. -/
theorem depressed_cubic_zero_at_neg_two_div_twenty_seven :
    (0 : ℚ_[p]) ^ 3 - (0 : ℚ_[p]) / 3 - ((-2 / 27 : ℚ_[p]) + 2 / 27) = 0 := by
  ring

/-- At $\theta = -2/27$, $z = -2/3$ is a valid fixed-point sum satisfying $z \neq -1$ and
$z(1 + z)^2 = -2/27$. -/
theorem neg_two_div_three_valid_fixedPointSum :
    (-2 / 3 : ℚ_[p]) ≠ -1 ∧ (-2 / 3 : ℚ_[p]) * (1 + (-2 / 3 : ℚ_[p])) ^ 2 = -2 / 27 := by
  have h3 : (3 : ℚ_[p]) ≠ 0 := by norm_num
  have h27 : (27 : ℚ_[p]) ≠ 0 := by norm_num
  refine ⟨fun h ↦ ?_, by field_simp; ring⟩
  have h' := congrArg (3 * ·) h
  field_simp at h'
  norm_num at h'

/-- When $\sum_n \lambda_n = -2/27$, the vector $9 \lambda \in C_0(\mathbb{N}, \mathbb{Q}_p)$ is a
non-singular fixed point of `hcOperator lam` (corresponding to $t = 0$, $z = -2/3$). -/
theorem isOperatorFixedPoint_nine_smul_of_hcSum_eq_neg_two_div_twenty_seven {lam : C₀(ℕ, ℚ_[p])}
    (hθ : hcSum lam = -2 / 27) :
    IsOperatorFixedPoint lam ((9 : ℚ_[p]) • lam) := by
  have h3 : (3 : ℚ_[p]) ≠ 0 := by norm_num
  have h27 : (27 : ℚ_[p]) ≠ 0 := by norm_num
  have hsum : hcSum ((9 : ℚ_[p]) • lam) = -2 / 3 := by
    rw [hcSum_smul, hθ]
    field_simp
    ring
  refine ⟨hsum ▸ neg_two_div_three_valid_fixedPointSum.1, ?_⟩
  rw [hcOperator_def, hsum]
  congr 1
  field_simp
  ring

/-- The scalar rational map $f_\theta(z) = \theta / (1 + z)^2$ governing coordinate sums under
`hcOperator`. -/
noncomputable def hcScalarMap (θ z : ℚ_[p]) : ℚ_[p] :=
  θ / (1 + z) ^ 2

/-- Definitional unfolding of `hcScalarMap`. -/
theorem hcScalarMap_def (θ z : ℚ_[p]) : hcScalarMap θ z = θ / (1 + z) ^ 2 := by rfl

/-- Coordinate summation intertwines `hcOperator lam` with `hcScalarMap (hcSum lam)`. -/
theorem hcSum_hcOperator_eq_hcScalarMap (lam x : C₀(ℕ, ℚ_[p])) :
    hcSum (hcOperator lam x) = hcScalarMap (hcSum lam) (hcSum x) := by
  rw [hcSum_hcOperator, hcScalarMap_def]

/-- For $z \neq -1$, the second iterate of `hcScalarMap θ` evaluates to
$\theta (1 + z)^4 / ((1 + z)^2 + \theta)^2$. -/
theorem hcScalarMap_hcScalarMap {θ z : ℚ_[p]} (hz : z ≠ -1) :
    hcScalarMap θ (hcScalarMap θ z) = θ * (1 + z) ^ 4 / ((1 + z) ^ 2 + θ) ^ 2 := by
  have hz2 : (1 + z) ^ 2 ≠ 0 := sq_one_add_ne_zero_of_ne_neg_one hz
  rw [hcScalarMap_def, hcScalarMap_def, one_add_div hz2, div_pow, div_div_eq_mul_div,
    ← pow_mul]

/-- Non-singular minimal $2$-periodic point predicate for `hcOperator`: both $x$ and
$F_\lambda(x)$ avoid the singular hyperplane $\sum_n y_n = -1$, $F_\lambda(F_\lambda(x)) = x$, and
$F_\lambda(x) \neq x$. -/
def IsOperatorTwoPeriodicPoint (lam x : C₀(ℕ, ℚ_[p])) : Prop :=
  hcSum x ≠ -1 ∧ hcSum (hcOperator lam x) ≠ -1 ∧
    hcOperator lam (hcOperator lam x) = x ∧ hcOperator lam x ≠ x

/-- Definitional unfolding of `IsOperatorTwoPeriodicPoint`. -/
theorem isOperatorTwoPeriodicPoint_def (lam x : C₀(ℕ, ℚ_[p])) :
    IsOperatorTwoPeriodicPoint lam x ↔
      hcSum x ≠ -1 ∧ hcSum (hcOperator lam x) ≠ -1 ∧
        hcOperator lam (hcOperator lam x) = x ∧ hcOperator lam x ≠ x := by rfl

@[simp, grind =]
theorem isOperatorTwoPeriodicPoint_iff {lam x : C₀(ℕ, ℚ_[p])} :
    IsOperatorTwoPeriodicPoint lam x ↔
      hcSum x ≠ -1 ∧ hcSum (hcOperator lam x) ≠ -1 ∧
        hcOperator lam (hcOperator lam x) = x ∧ hcOperator lam x ≠ x := by rfl

/-- Set of non-singular minimal $2$-periodic points of `hcOperator lam` in
$C_0(\mathbb{N}, \mathbb{Q}_p)$. -/
def twoPeriodicPointSet (lam : C₀(ℕ, ℚ_[p])) : Set C₀(ℕ, ℚ_[p]) :=
  {x | IsOperatorTwoPeriodicPoint lam x}

/-- Definitional unfolding of `twoPeriodicPointSet`. -/
theorem twoPeriodicPointSet_def (lam : C₀(ℕ, ℚ_[p])) :
    twoPeriodicPointSet lam = {x | IsOperatorTwoPeriodicPoint lam x} := by rfl

@[simp, grind =]
theorem mem_twoPeriodicPointSet_iff {lam x : C₀(ℕ, ℚ_[p])} :
    x ∈ twoPeriodicPointSet lam ↔ IsOperatorTwoPeriodicPoint lam x := by rfl

/-- Exact polynomial factorization of the $2$-periodic numerator difference into the fixed-point
factor and the quadratic $2$-periodic factor $z^2 + (2 - \theta) z + 1$. -/
theorem twoPeriodic_numer_sub_eq_neg_mul (θ z : ℚ_[p]) :
    θ * (1 + z) ^ 4 - z * ((1 + z) ^ 2 + θ) ^ 2 =
      -(z * (1 + z) ^ 2 - θ) * (z ^ 2 + (2 - θ) * z + 1) := by
  ring

/-- Evaluating the fixed-point residual $z(1 + z)^2 - \theta$ at a quadratic root
$z = (\theta - 2 + w)/2$ with $w^2 = \theta^2 - 4\theta$ gives
$\theta w (w + (\theta - 2)) / 2$, showing why $\theta \notin \{0, 4\}$ prevents $z$ from being a
fixed-point sum. -/
theorem twoPeriodic_root_fixedPoint_obstruction {θ w : ℚ_[p]} (hw : w ^ 2 = θ ^ 2 - 4 * θ) :
    ((θ - 2 + w) / 2) * (1 + (θ - 2 + w) / 2) ^ 2 - θ = θ * w * (w + (θ - 2)) / 2 := by
  have h2 : (2 : ℚ_[p]) ≠ 0 := by norm_num
  have h8 : (8 : ℚ_[p]) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h8
  calc 8 * (((θ - 2 + w) / 2) * (1 + (θ - 2 + w) / 2) ^ 2 - θ)
      = (θ - 2 + w) * (θ + w) ^ 2 - 8 * θ := by field_simp; ring
    _ = 4 * θ * w * (w + (θ - 2)) := by
          linear_combination (w - θ - 2) * hw
    _ = 8 * (θ * w * (w + (θ - 2)) / 2) := by field_simp; ring

private lemma quadratic_of_isOperatorTwoPeriodicPoint {lam x : C₀(ℕ, ℚ_[p])}
    (hx : IsOperatorTwoPeriodicPoint lam x) :
    (hcSum x) ^ 2 + (2 - hcSum lam) * hcSum x + 1 = 0 ∧
      (hcSum x) * (1 + hcSum x) ^ 2 ≠ hcSum lam := by
  rcases hx with ⟨hz_ne, hw_ne, hffx, hfx_ne⟩
  set θ := hcSum lam
  set z := hcSum x
  have hz2 : (1 + z) ^ 2 ≠ 0 := sq_one_add_ne_zero_of_ne_neg_one hz_ne
  have hden_ne : (1 + z) ^ 2 + θ ≠ 0 := by
    intro h0
    apply one_add_ne_zero_of_ne_neg_one hw_ne
    rw [hcSum_hcOperator, one_add_div hz2]
    change ((1 + z) ^ 2 + θ) / (1 + z) ^ 2 = 0
    rw [h0, zero_div]
  have hff_sum : hcScalarMap θ (hcScalarMap θ z) = z := by
    have hs := congrArg hcSum hffx
    rwa [hcSum_hcOperator_eq_hcScalarMap, hcSum_hcOperator_eq_hcScalarMap] at hs
  rw [hcScalarMap_hcScalarMap hz_ne, div_eq_iff (pow_ne_zero 2 hden_ne)] at hff_sum
  have hprod : -(z * (1 + z) ^ 2 - θ) * (z ^ 2 + (2 - θ) * z + 1) = 0 := by
    rw [← twoPeriodic_numer_sub_eq_neg_mul, sub_eq_zero]
    exact hff_sum
  have hnot_fix : z * (1 + z) ^ 2 ≠ θ := by
    intro hfix
    have hw_eq_z : hcSum (hcOperator lam x) = z := by
      rw [hcSum_hcOperator]
      change θ / (1 + z) ^ 2 = z
      rw [← hfix, mul_div_cancel_right₀ z hz2]
    have hx_eq : hcOperator lam x = x := by
      calc hcOperator lam x = ((1 + z) ^ 2)⁻¹ • lam := by rfl
        _ = ((1 + hcSum (hcOperator lam x)) ^ 2)⁻¹ • lam := by rw [hw_eq_z]
        _ = x := hffx
    exact hfx_ne hx_eq
  exact ⟨(mul_eq_zero.mp hprod).resolve_left (neg_ne_zero.mpr (sub_ne_zero.mpr hnot_fix)),
    hnot_fix⟩

/-- When $\sum_n \lambda_n = 0$, `hcOperator lam` has no valid $2$-periodic points. -/
theorem twoPeriodicPointSet_eq_empty_of_hcSum_eq_zero {lam : C₀(ℕ, ℚ_[p])}
    (h0 : hcSum lam = 0) :
    twoPeriodicPointSet lam = ∅ := by
  ext x
  simp only [mem_twoPeriodicPointSet_iff, Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨hquad, -⟩ := quadratic_of_isOperatorTwoPeriodicPoint hx
  rw [h0, sub_zero, show (hcSum x) ^ 2 + 2 * hcSum x + 1 = (1 + hcSum x) ^ 2 by ring,
    sq_eq_zero_iff] at hquad
  exact one_add_ne_zero_of_ne_neg_one hx.1 hquad

/-- When $\sum_n \lambda_n = 4$, `hcOperator lam` has no valid $2$-periodic points. -/
theorem twoPeriodicPointSet_eq_empty_of_hcSum_eq_four {lam : C₀(ℕ, ℚ_[p])}
    (h4 : hcSum lam = 4) :
    twoPeriodicPointSet lam = ∅ := by
  ext x
  simp only [mem_twoPeriodicPointSet_iff, Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨hquad, hnot_fix⟩ := quadratic_of_isOperatorTwoPeriodicPoint hx
  rw [h4] at hquad hnot_fix
  have hz1 : hcSum x = 1 := by
    have hsq : (hcSum x - 1) ^ 2 = 0 := by linear_combination hquad
    linear_combination sq_eq_zero_iff.mp hsq
  exact hnot_fix (by rw [hz1]; norm_num)

/-- When $\sum_n \lambda_n = 0$ or $\sum_n \lambda_n = 4$, `twoPeriodicPointSet lam` is empty. -/
theorem twoPeriodicPointSet_eq_empty_of_eq_zero_or_eq_four {lam : C₀(ℕ, ℚ_[p])}
    (h : hcSum lam = 0 ∨ hcSum lam = 4) :
    twoPeriodicPointSet lam = ∅ :=
  h.elim twoPeriodicPointSet_eq_empty_of_hcSum_eq_zero
    twoPeriodicPointSet_eq_empty_of_hcSum_eq_four

/-- When $\sum_n \lambda_n = 0$ or $\sum_n \lambda_n = 4$, `twoPeriodicPointSet lam` has
cardinality $0$. -/
theorem natCard_twoPeriodicPointSet_of_eq_zero_or_eq_four {lam : C₀(ℕ, ℚ_[p])}
    (h : hcSum lam = 0 ∨ hcSum lam = 4) :
    Nat.card (twoPeriodicPointSet lam) = 0 := by
  rw [twoPeriodicPointSet_eq_empty_of_eq_zero_or_eq_four h]
  simp

private lemma isOperatorTwoPeriodicPoint_smul_of_quadratic {lam : C₀(ℕ, ℚ_[p])}
    (h0 : hcSum lam ≠ 0) (h4 : hcSum lam ≠ 4) {z : ℚ_[p]}
    (hz : z ^ 2 + (2 - hcSum lam) * z + 1 = 0) :
    IsOperatorTwoPeriodicPoint lam ((z / hcSum lam) • lam) := by
  set θ := hcSum lam
  have hz0 : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  have hz_ne_neg1 : z ≠ -1 := by
    rintro rfl
    exact h0 (by linear_combination hz)
  have hz_ne_1 : z ≠ 1 := by
    rintro rfl
    exact h4 (by linear_combination -hz)
  have h1z_sq : (1 + z) ^ 2 = θ * z := by linear_combination hz
  have hsum_x : hcSum ((z / θ) • lam) = z := by
    rw [hcSum_smul, div_mul_cancel₀ _ h0]
  have hfx_eq : hcOperator lam ((z / θ) • lam) = (z⁻¹ / θ) • lam := by
    rw [hcOperator_def, hsum_x, h1z_sq, mul_inv, mul_comm θ⁻¹, ← div_eq_mul_inv]
  have hsum_fx : hcSum (hcOperator lam ((z / θ) • lam)) = z⁻¹ := by
    rw [hfx_eq, hcSum_smul, div_mul_cancel₀ _ h0]
  have hfx_ne_neg1 : z⁻¹ ≠ -1 := fun hinv ↦ hz_ne_neg1 <| by
    simpa using congrArg Inv.inv hinv
  have h1zinv_sq : (1 + z⁻¹) ^ 2 = θ * z⁻¹ := by
    have hmul : z ^ 2 * (1 + z⁻¹) ^ 2 = z ^ 2 * (θ * z⁻¹) := by
      calc z ^ 2 * (1 + z⁻¹) ^ 2 = (z * (1 + z⁻¹)) ^ 2 := (mul_pow _ _ _).symm
        _ = (z + 1) ^ 2 := by rw [mul_add, mul_one, mul_inv_cancel₀ hz0]
        _ = θ * z := by rw [add_comm, h1z_sq]
        _ = z ^ 2 * (θ * z⁻¹) := by
              rw [sq, mul_assoc, mul_left_comm z θ, mul_inv_cancel₀ hz0, mul_one, mul_comm]
    exact mul_left_cancel₀ (pow_ne_zero 2 hz0) hmul
  have hffx_eq : hcOperator lam (hcOperator lam ((z / θ) • lam)) = (z / θ) • lam := by
    rw [hcOperator_def, hsum_fx, h1zinv_sq, mul_inv, inv_inv, mul_comm θ⁻¹, ← div_eq_mul_inv]
  have hfx_ne_x : hcOperator lam ((z / θ) • lam) ≠ (z / θ) • lam := by
    intro heq
    have hs := congrArg hcSum heq
    rw [hsum_fx, hsum_x] at hs
    have hsq1 : z ^ 2 = 1 := calc
      z ^ 2 = z * z := sq z
      _ = z * z⁻¹ := by rw [hs]
      _ = 1 := mul_inv_cancel₀ hz0
    rcases sq_eq_one_iff.mp hsq1 with rfl | rfl
    · exact hz_ne_1 rfl
    · exact hz_ne_neg1 rfl
  exact ⟨hsum_x.symm ▸ hz_ne_neg1, hsum_fx.symm ▸ hfx_ne_neg1, hffx_eq, hfx_ne_x⟩

/-- When $\sum_n \lambda_n \notin \{0, 4\}$, coordinate summation gives a bijection between
`twoPeriodicPointSet lam` and the roots in $\mathbb{Q}_p$ of
$z^2 + (2 - \sum_n \lambda_n) z + 1 = 0$. -/
noncomputable def twoPeriodicPointEquiv {lam : C₀(ℕ, ℚ_[p])} (h0 : hcSum lam ≠ 0)
    (h4 : hcSum lam ≠ 4) :
    twoPeriodicPointSet lam ≃ {z : ℚ_[p] // z ^ 2 + (2 - hcSum lam) * z + 1 = 0} where
  toFun := fun ⟨x, hx⟩ ↦ ⟨hcSum x, (quadratic_of_isOperatorTwoPeriodicPoint hx).1⟩
  invFun := fun ⟨z, hz⟩ ↦
    ⟨(z / hcSum lam) • lam, isOperatorTwoPeriodicPoint_smul_of_quadratic h0 h4 hz⟩
  left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
    dsimp only
    have hffx := hx.2.2.1
    rw [hcOperator_def] at hffx
    have hc : hcSum x = ((1 + hcSum (hcOperator lam x)) ^ 2)⁻¹ * hcSum lam := by
      simpa only [hcSum_smul] using (congrArg hcSum hffx).symm
    rw [hc, mul_div_cancel_right₀ _ h0, hffx]
  right_inv := fun ⟨z, _⟩ ↦ Subtype.ext <| by
    dsimp only
    rw [hcSum_smul, div_mul_cancel₀ _ h0]

@[simp]
theorem coe_twoPeriodicPointEquiv_apply {lam : C₀(ℕ, ℚ_[p])} (h0 : hcSum lam ≠ 0)
    (h4 : hcSum lam ≠ 4) (x : twoPeriodicPointSet lam) :
    (twoPeriodicPointEquiv h0 h4 x : ℚ_[p]) = hcSum x.1 := by rfl

@[simp]
theorem coe_twoPeriodicPointEquiv_symm_apply {lam : C₀(ℕ, ℚ_[p])} (h0 : hcSum lam ≠ 0)
    (h4 : hcSum lam ≠ 4) (z : {z : ℚ_[p] // z ^ 2 + (2 - hcSum lam) * z + 1 = 0}) :
    ((twoPeriodicPointEquiv h0 h4).symm z : C₀(ℕ, ℚ_[p])) = (z.1 / hcSum lam) • lam := by rfl

/-- Completing the square $w = 2 z + (2 - \theta)$ identifies solutions of
$z^2 + (2 - \theta) z + 1 = 0$ in $\mathbb{Q}_p$ bijectively with square roots $w^2 = \theta^2 -
4\theta$ in $\mathbb{Q}_p$ (for all primes $p$, including $p = 2$, since $\mathbb{Q}_p$ has
characteristic zero). -/
noncomputable def twoPeriodicQuadraticEquivSq (θ : ℚ_[p]) :
    {z : ℚ_[p] // z ^ 2 + (2 - θ) * z + 1 = 0} ≃
      {w : ℚ_[p] // w ^ 2 = θ ^ 2 - 4 * θ} where
  toFun z := ⟨2 * z.1 + (2 - θ), by linear_combination 4 * z.2⟩
  invFun w :=
    ⟨(w.1 - (2 - θ)) / 2, by
      have h4 : (4 : ℚ_[p]) ≠ 0 := by norm_num
      have h2 : (2 : ℚ_[p]) ≠ 0 := by norm_num
      apply mul_left_cancel₀ h4
      calc 4 * (((w.1 - (2 - θ)) / 2) ^ 2 + (2 - θ) * ((w.1 - (2 - θ)) / 2) + 1)
          = w.1 ^ 2 - (θ ^ 2 - 4 * θ) := by field_simp; ring
        _ = 4 * 0 := by rw [w.2, sub_self, mul_zero]⟩
  left_inv z := Subtype.ext <| by
    have h2 : (2 : ℚ_[p]) ≠ 0 := by norm_num
    field_simp
    ring
  right_inv w := Subtype.ext <| by
    have h2 : (2 : ℚ_[p]) ≠ 0 := by norm_num
    field_simp
    ring

@[simp]
theorem coe_twoPeriodicQuadraticEquivSq_apply (θ : ℚ_[p])
    (z : {z : ℚ_[p] // z ^ 2 + (2 - θ) * z + 1 = 0}) :
    (twoPeriodicQuadraticEquivSq θ z : ℚ_[p]) = 2 * z.1 + (2 - θ) := by rfl

@[simp]
theorem coe_twoPeriodicQuadraticEquivSq_symm_apply (θ : ℚ_[p])
    (w : {w : ℚ_[p] // w ^ 2 = θ ^ 2 - 4 * θ}) :
    ((twoPeriodicQuadraticEquivSq θ).symm w : ℚ_[p]) = (w.1 - (2 - θ)) / 2 := by rfl

/-- When $\theta = \sum_n \lambda_n \notin \{0, 4\}$ and $\theta^2 - 4\theta$ is a square in
$\mathbb{Q}_p$, `hcOperator lam` has exactly $2$ valid $2$-periodic points. -/
theorem natCard_twoPeriodicPointSet_of_exists_sq {lam : C₀(ℕ, ℚ_[p])} (h0 : hcSum lam ≠ 0)
    (h4 : hcSum lam ≠ 4) (hsq : ∃ w : ℚ_[p], w ^ 2 = (hcSum lam) ^ 2 - 4 * hcSum lam) :
    Nat.card (twoPeriodicPointSet lam) = 2 := by
  have hdisc : (hcSum lam) ^ 2 - 4 * hcSum lam ≠ 0 := by
    rw [show (hcSum lam) ^ 2 - 4 * hcSum lam = hcSum lam * (hcSum lam - 4) by ring]
    exact mul_ne_zero h0 (sub_ne_zero.mpr h4)
  rw [Nat.card_congr ((twoPeriodicPointEquiv h0 h4).trans
    (twoPeriodicQuadraticEquivSq (hcSum lam)))]
  exact natCard_sq_eq_of_exists hdisc hsq

/-- When $\theta = \sum_n \lambda_n \notin \{0, 4\}$ and $\theta^2 - 4\theta$ is not a square in
$\mathbb{Q}_p$, `hcOperator lam` has $0$ valid $2$-periodic points. -/
theorem natCard_twoPeriodicPointSet_of_not_exists_sq {lam : C₀(ℕ, ℚ_[p])} (h0 : hcSum lam ≠ 0)
    (h4 : hcSum lam ≠ 4) (hsq : ¬ ∃ w : ℚ_[p], w ^ 2 = (hcSum lam) ^ 2 - 4 * hcSum lam) :
    Nat.card (twoPeriodicPointSet lam) = 0 := by
  rw [Nat.card_congr ((twoPeriodicPointEquiv h0 h4).trans
    (twoPeriodicQuadraticEquivSq (hcSum lam)))]
  exact natCard_sq_eq_of_not_exists hsq

/-- When $\theta = \sum_n \lambda_n \notin \{0, 4\}$, `Nat.card (twoPeriodicPointSet lam)` equals
$2$ if $\theta^2 - 4\theta$ is a square in $\mathbb{Q}_p$ and $0$ otherwise. -/
theorem natCard_twoPeriodicPointSet {lam : C₀(ℕ, ℚ_[p])} (h0 : hcSum lam ≠ 0)
    (h4 : hcSum lam ≠ 4) :
    Nat.card (twoPeriodicPointSet lam) =
      @ite ℕ (∃ w : ℚ_[p], w ^ 2 = (hcSum lam) ^ 2 - 4 * hcSum lam)
        (Classical.propDecidable _) 2 0 := by
  classical
  split_ifs with hsq
  · exact natCard_twoPeriodicPointSet_of_exists_sq h0 h4 hsq
  · exact natCard_twoPeriodicPointSet_of_not_exists_sq h0 h4 hsq

end OperatorAndPeriodicPoints

end Papers.arxiv_2207_04379
