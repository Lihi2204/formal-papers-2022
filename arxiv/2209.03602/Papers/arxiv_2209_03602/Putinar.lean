module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Kafshdar Goharshady, S. Hitarth,
   Fatemeh Mohammadi, Harshit J Motwani, "Template-based Program Synthesis using Stellensätze",
   arXiv:2209.03602, https://arxiv.org/abs/2209.03602. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Ring.SumsOfSquares
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Papers.arxiv_2209_03602.Farkas
public import Papers.arxiv_2209_03602.RealNullstellensatz
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2209_03602.PutinarGNS

/-!
# Putinar's Positivstellensatz (Theorem 3), Corollary 3, and Theorem 5

This module formalizes Section 3.2 (`main.tex:782-862`) of *Template-based Program Synthesis using
Stellensätze* (`arXiv:2209.03602`) unconditionally under standard Lean axioms:

- **Theorem 3 (`putinar_positivstellensatz`, `putinar_unsat_iff`, `main.tex:782-792`)**:
  Putinar's Positivstellensatz assuming `∃ i₀, IsCompact {x | 0 ≤ eval x (g i₀)}`, proved via
  Schmüdgen Archimedianity for a single compact generator (`schmudgen_isArchimedean_of_isCompact`),
  M. Riesz order-unit cone separation, and our GNS–Gelfand positivity theorem
  (`Papers.arxiv_2209_03602.gns_positivity_of_pos_on_semialgebraic`).
- **Corollary 3 (`thm_pos_put_2`, `main.tex:797-807`)**:
  - `compact_ge_not_iff_bounded_gt`: disproof of the parenthetical equivalence between compactness
    of `SAT(gᵢ ≥ 0)` and boundedness of `SAT(gᵢ > 0)` (via `g₁(x, y) = (1 - x² - y²)(x - y)² > 0`).
  - `putinar_strict_counterexample`: disproof of the literal forward implication of Corollary 3
    (via `Φ = {4 - x² ≥ 0, x²(x - 1) > 0}` and `g(x) = x - 1/2`).
  - `putinar_strict_sound` and `putinar_strict_repaired`: unconditional soundness and the sharp
    repaired equivalence adding `closure Φ.sat = Φ.closureSystem.sat`.
- **Theorem 5 (`technical_tool_1`, `main.tex:821-862`)**:
  - `unsat_criterion_counterexample`: disproof of the literal forward implication of Theorem 5
    even under compactness of `SAT(g₁ ≥ 0)`, boundedness, and allowing `h₀ ∈ Σ(ℝ[x, w])`
    (via `Φ = {9 - x² ≥ 0, x²(x - 1) > 0, (x - 2)²(1/2 - x) > 0}`).
  - `unsat_criterion_sound` and `unsat_criterion_repaired`: unconditional soundness of the literal
    conditions and the sharp repaired equivalence replacing a single `wⱼ^(4α)` by the product
    `(∏_{⋈ⱼ = (>)} wⱼ)^(2α)` with `h₀ ∈ Σ(ℝ[x, w])`.

## Main definitions

* `Papers.arxiv_2209_03602.QuadraticModule`: the quadratic module `M(g₁, …, gₖ)`.
* `Papers.arxiv_2209_03602.IsArchimedean`: Archimedean condition `∃ N, C N - ∑ Xⱼ² ∈ M(g)`.

## Main results

* `Papers.arxiv_2209_03602.putinar_positivstellensatz` & `putinar_unsat_iff`: **Theorem 3**.
* `Papers.arxiv_2209_03602.compact_ge_not_iff_bounded_gt`,
  `Papers.arxiv_2209_03602.putinar_strict_counterexample`,
  `Papers.arxiv_2209_03602.putinar_strict_repaired`: **Corollary 3** analysis and repair.
* `Papers.arxiv_2209_03602.unsat_criterion_counterexample`,
  `Papers.arxiv_2209_03602.unsat_criterion_repaired`: **Theorem 5** analysis and repair.
-/

namespace Papers.arxiv_2209_03602

open MvPolynomial

public section

/-! ### Part 1: Quadratic Modules, SOS Bounds, and Archimedean Putinar -/

section QuadraticModuleSection

/-- The quadratic module `M(g₁, …, gₖ) = { h₀ + ∑ i, hᵢ gᵢ | h₀, hᵢ sums of squares }`. -/
def QuadraticModule {n k : ℕ} (g : Fin k → MvPolynomial (Fin n) ℝ) :
    Set (MvPolynomial (Fin n) ℝ) :=
  { p | ∃ (h₀ : MvPolynomial (Fin n) ℝ) (h : Fin k → MvPolynomial (Fin n) ℝ),
    IsSumSq h₀ ∧ (∀ i, IsSumSq (h i)) ∧ p = h₀ + ∑ i, h i * g i }

/-- A quadratic module `M(g₁, …, gₖ)` is Archimedean if `N - ∑ xⱼ² ∈ M(g)` for some `N : ℝ`. -/
def IsArchimedean {n k : ℕ} (g : Fin k → MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ N : ℝ, C N - ∑ j : Fin n, (X j) ^ 2 ∈ QuadraticModule g

theorem mem_quadraticModule_iff {n k : ℕ} (g : Fin k → MvPolynomial (Fin n) ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    p ∈ QuadraticModule g ↔
      ∃ (h₀ : MvPolynomial (Fin n) ℝ) (h : Fin k → MvPolynomial (Fin n) ℝ),
        IsSumSq h₀ ∧ (∀ i, IsSumSq (h i)) ∧ p = h₀ + ∑ i, h i * g i :=
  Iff.rfl

theorem isArchimedean_iff {n k : ℕ} (g : Fin k → MvPolynomial (Fin n) ℝ) :
    IsArchimedean g ↔ ∃ N : ℝ, C N - ∑ j : Fin n, (X j) ^ 2 ∈ QuadraticModule g :=
  Iff.rfl

theorem isSumSq_C_of_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    IsSumSq (C c : MvPolynomial (Fin n) ℝ) := by
  have hsq : (C c : MvPolynomial (Fin n) ℝ) = C (Real.sqrt c) * C (Real.sqrt c) := by
    rw [← map_mul, Real.mul_self_sqrt hc]
  rw [hsq]
  exact IsSumSq.mul_self _

theorem isSumSq_mem_quadraticModule {n k : ℕ} (g : Fin k → MvPolynomial (Fin n) ℝ)
    {s : MvPolynomial (Fin n) ℝ} (hs : IsSumSq s) : s ∈ QuadraticModule g :=
  ⟨s, fun _ ↦ 0, hs, fun _ ↦ IsSumSq.zero, by simp⟩

theorem gen_mem_quadraticModule {n k : ℕ} (g : Fin k → MvPolynomial (Fin n) ℝ) (i : Fin k) :
    g i ∈ QuadraticModule g := by
  classical
  refine ⟨0, fun j ↦ if j = i then 1 else 0, IsSumSq.zero, fun j ↦ ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact IsSumSq.one
    · exact IsSumSq.zero
  · simp

theorem zero_mem_quadraticModule {n k : ℕ} (g : Fin k → MvPolynomial (Fin n) ℝ) :
    (0 : MvPolynomial (Fin n) ℝ) ∈ QuadraticModule g :=
  isSumSq_mem_quadraticModule g IsSumSq.zero

theorem one_mem_quadraticModule {n k : ℕ} (g : Fin k → MvPolynomial (Fin n) ℝ) :
    (1 : MvPolynomial (Fin n) ℝ) ∈ QuadraticModule g :=
  isSumSq_mem_quadraticModule g IsSumSq.one

theorem add_mem_quadraticModule {n k : ℕ} {g : Fin k → MvPolynomial (Fin n) ℝ}
    {p q : MvPolynomial (Fin n) ℝ} (hp : p ∈ QuadraticModule g) (hq : q ∈ QuadraticModule g) :
    p + q ∈ QuadraticModule g := by
  rcases hp with ⟨a₀, a, ha₀, ha, rfl⟩
  rcases hq with ⟨b₀, b, hb₀, hb, rfl⟩
  refine ⟨a₀ + b₀, fun i ↦ a i + b i, ha₀.add hb₀, fun i ↦ (ha i).add (hb i), ?_⟩
  simp only [add_mul, Finset.sum_add_distrib]
  abel

theorem isSumSq_mul_mem_quadraticModule {n k : ℕ} {g : Fin k → MvPolynomial (Fin n) ℝ}
    {s p : MvPolynomial (Fin n) ℝ} (hs : IsSumSq s) (hp : p ∈ QuadraticModule g) :
    s * p ∈ QuadraticModule g := by
  rcases hp with ⟨h₀, h, hh₀, hh, rfl⟩
  refine ⟨s * h₀, fun i ↦ s * h i, hs.mul hh₀, fun i ↦ hs.mul (hh i), ?_⟩
  rw [mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ (mul_assoc s (h i) (g i)).symm

theorem smul_mem_quadraticModule {n k : ℕ} {g : Fin k → MvPolynomial (Fin n) ℝ}
    {c : ℝ} (hc : 0 ≤ c) {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ QuadraticModule g) :
    c • p ∈ QuadraticModule g := by
  rw [MvPolynomial.smul_eq_C_mul]
  exact isSumSq_mul_mem_quadraticModule (isSumSq_C_of_nonneg hc) hp

theorem eval_nonneg_of_mem_quadraticModule {n k : ℕ} {g : Fin k → MvPolynomial (Fin n) ℝ}
    {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ QuadraticModule g)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ eval x (g i)) : 0 ≤ eval x p := by
  rcases hp with ⟨h₀, h, hh₀, hh, rfl⟩
  simp only [map_add, map_sum, map_mul]
  exact add_nonneg (eval_nonneg_of_isSumSq hh₀ x)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (eval_nonneg_of_isSumSq (hh i) x) (hx i))

/-- View `QuadraticModule g` as a `PointedCone ℝ (MvPolynomial (Fin n) ℝ)`. -/
private noncomputable def quadraticModuleCone {n k : ℕ} (g : Fin k → MvPolynomial (Fin n) ℝ) :
    PointedCone ℝ (MvPolynomial (Fin n) ℝ) :=
  { carrier := QuadraticModule g
    add_mem' := fun hp hq ↦ add_mem_quadraticModule hp hq
    zero_mem' := zero_mem_quadraticModule g
    smul_mem' := fun c _ hp ↦ smul_mem_quadraticModule c.2 hp }

/-- View `polyPreordering g` as a `PointedCone ℝ (MvPolynomial (Fin n) ℝ)`. -/
private noncomputable def polyPreorderingCone {n k : ℕ} (g : Fin k → MvPolynomial (Fin n) ℝ) :
    PointedCone ℝ (MvPolynomial (Fin n) ℝ) :=
  { carrier := (polyPreordering g : Set (MvPolynomial (Fin n) ℝ))
    add_mem' := fun hp hq ↦ (polyPreordering g).add_mem hp hq
    zero_mem' := (polyPreordering g).zero_mem
    smul_mem' := fun c _ hp ↦ by
      change (c : ℝ) • _ ∈ polyPreordering g
      rw [MvPolynomial.smul_eq_C_mul]
      exact (polyPreordering g).mul_mem (C_nonneg_mem_polyPreordering g c.2) hp }

private theorem mem_quadraticModuleCone {n k : ℕ} {g : Fin k → MvPolynomial (Fin n) ℝ}
    {p : MvPolynomial (Fin n) ℝ} :
    p ∈ quadraticModuleCone g ↔ p ∈ QuadraticModule g := Iff.rfl

private theorem mem_polyPreorderingCone {n k : ℕ} {g : Fin k → MvPolynomial (Fin n) ℝ}
    {p : MvPolynomial (Fin n) ℝ} :
    p ∈ polyPreorderingCone g ↔ p ∈ polyPreordering g := Iff.rfl

private theorem isSumSq_sq {n : ℕ} (a : MvPolynomial (Fin n) ℝ) : IsSumSq (a ^ 2) := by
  rw [sq]; exact IsSumSq.mul_self a

private theorem continuous_eval_mvPoly {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Continuous (fun x : Fin n → ℝ ↦ eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using continuous_const
  | add p q hp hq =>
    have heq : (fun x : Fin n → ℝ ↦ eval x (p + q)) = fun x ↦ eval x p + eval x q :=
      funext fun x ↦ map_add _ _ _
    rw [heq]; exact hp.add hq
  | mul_X p j hp =>
    have heq : (fun x : Fin n → ℝ ↦ eval x (p * X j)) = fun x ↦ eval x p * x j :=
      funext fun x ↦ by rw [map_mul, eval_X]
    rw [heq]; exact hp.mul (continuous_apply j)

/-- Elementary SOS bound: with `w = 1 + ∑ xⱼ²`, every polynomial `p` satisfies
`C c * w^d + p ∈ Σ` for some `d : ℕ` and `c ≥ 0`. -/
private theorem exists_sos_add_ge_poly {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    ∃ (d : ℕ) (c : ℝ), 0 ≤ c ∧
      IsSumSq (C c * (1 + ∑ j : Fin n, (X j) ^ 2) ^ d + p) := by
  classical
  let w : MvPolynomial (Fin n) ℝ := 1 + ∑ j : Fin n, (X j) ^ 2
  have hw_sos : IsSumSq w :=
    IsSumSq.one.add (IsSumSq.sum_sq Finset.univ (fun j : Fin n ↦ X j))
  have hw_pow_sos : ∀ d : ℕ, IsSumSq (w ^ d) := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih => rw [pow_succ]; exact ih.mul hw_sos
  have hw_sub_one : IsSumSq (w - 1) := by
    have : w - 1 = ∑ j : Fin n, (X j) ^ 2 := by simp [w]
    rw [this]; exact IsSumSq.sum_sq Finset.univ (fun j : Fin n ↦ X j)
  have hw_pow_mono : ∀ {a b : ℕ}, a ≤ b → IsSumSq (w ^ b - w ^ a) := by
    intro a b hab
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction m with
    | zero => simp
    | succ m ih =>
      have hid : w ^ (a + (m + 1)) - w ^ a = w ^ (a + m) * (w - 1) + (w ^ (a + m) - w ^ a) := by
        rw [← add_assoc, pow_succ]; ring
      rw [hid]
      exact ((hw_pow_sos _).mul hw_sub_one).add ih
  have hw_sub_Xsq : ∀ i : Fin n, IsSumSq (w - (X i) ^ 2) := by
    intro i
    have hid : w - (X i) ^ 2 = 1 + ∑ j ∈ Finset.univ.erase i, (X j) ^ 2 := by
      simp only [w]
      have hsum := Finset.add_sum_erase Finset.univ
        (fun j : Fin n ↦ (X j : MvPolynomial (Fin n) ℝ) ^ 2) (Finset.mem_univ i)
      rw [← hsum]; ring
    rw [hid]
    exact IsSumSq.one.add
      (IsSumSq.sum_sq (Finset.univ.erase i) (fun j : Fin n ↦ (X j : MvPolynomial (Fin n) ℝ)))
  -- Every monomial square `(monomial α 1)^2` is bounded by `w ^ α.degree` in the SOS cone.
  have hmono_sq : ∀ α : Fin n →₀ ℕ,
      IsSumSq (w ^ α.degree - (MvPolynomial.monomial α (1 : ℝ)) ^ 2) := by
    intro α
    induction α using Finsupp.induction with
    | zero => simp
    | single_add i k β hi hk ih =>
      have hdeg_eq : (Finsupp.single i k + β).degree = k + β.degree := by
        rw [map_add, Finsupp.degree_single]
      have hmon_eq : MvPolynomial.monomial (Finsupp.single i k + β) (1 : ℝ) =
          (X i) ^ k * MvPolynomial.monomial β 1 := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hdeg_eq, hmon_eq, pow_add, mul_pow]
      have hX_pow : ∀ m : ℕ, IsSumSq (w ^ m - (X i ^ m) ^ 2) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          have hid : w ^ (m + 1) - (X i ^ (m + 1)) ^ 2 =
              w * (w ^ m - (X i ^ m) ^ 2) + (w - (X i) ^ 2) * (X i ^ m) ^ 2 := by
            rw [pow_succ, pow_succ]; ring
          rw [hid]
          exact (hw_sos.mul ihm).add ((hw_sub_Xsq i).mul (isSumSq_sq _))
      have hid : w ^ k * w ^ β.degree - (X i ^ k) ^ 2 * (MvPolynomial.monomial β 1) ^ 2 =
          w ^ k * (w ^ β.degree - (MvPolynomial.monomial β 1) ^ 2) +
            (w ^ k - (X i ^ k) ^ 2) * (MvPolynomial.monomial β 1) ^ 2 := by ring
      rw [hid]
      exact ((hw_pow_sos k).mul ih).add ((hX_pow k).mul (isSumSq_sq _))
  -- For any `c : ℝ` and monomial `m`, `C |c| * (1 + m^2) + C c * m` is a sum of squares!
  have hterm : ∀ (c : ℝ) (α : Fin n →₀ ℕ),
      IsSumSq (C (2 * |c|) * w ^ α.degree + C c * MvPolynomial.monomial α 1) := by
    intro c α
    set m : MvPolynomial (Fin n) ℝ := MvPolynomial.monomial α 1
    have h1 : IsSumSq (C |c| * (1 + m ^ 2) + C c * m) := by
      by_cases hc : 0 ≤ c
      · have hid : C |c| * (1 + m ^ 2) + C c * m =
            C (c / 2) * (1 + m) ^ 2 + C (c / 2) + C (c / 2) * m ^ 2 := by
          rw [abs_of_nonneg hc]
          have : (C c : MvPolynomial (Fin n) ℝ) = C (c / 2) + C (c / 2) := by
            rw [← map_add]; ring_nf
          rw [this]; ring
        rw [hid]
        exact (((isSumSq_C_of_nonneg (by linarith)).mul (isSumSq_sq _)).add
          (isSumSq_C_of_nonneg (by linarith))).add
          ((isSumSq_C_of_nonneg (by linarith)).mul (isSumSq_sq _))
      · push Not at hc
        have hpos : 0 ≤ -c / 2 := by linarith
        have hid : C |c| * (1 + m ^ 2) + C c * m =
            C (-c / 2) * (1 - m) ^ 2 + C (-c / 2) + C (-c / 2) * m ^ 2 := by
          rw [abs_of_neg hc]
          have h1' : (C (-c) : MvPolynomial (Fin n) ℝ) = C (-c / 2) + C (-c / 2) := by
            rw [← map_add]; ring_nf
          have h2' : (C c : MvPolynomial (Fin n) ℝ) = -(C (-c / 2) + C (-c / 2)) := by
            rw [← map_add, ← map_neg]; ring_nf
          rw [h1', h2']; ring
        rw [hid]
        exact (((isSumSq_C_of_nonneg hpos).mul (isSumSq_sq _)).add
          (isSumSq_C_of_nonneg hpos)).add
          ((isSumSq_C_of_nonneg hpos).mul (isSumSq_sq _))
    have h2 : IsSumSq (C |c| * (w ^ α.degree - 1) + C |c| * (w ^ α.degree - m ^ 2)) :=
      ((isSumSq_C_of_nonneg (abs_nonneg c)).mul (hw_pow_mono (Nat.zero_le _))).add
        ((isSumSq_C_of_nonneg (abs_nonneg c)).mul (hmono_sq α))
    have hsum : C (2 * |c|) * w ^ α.degree + C c * m =
        (C |c| * (1 + m ^ 2) + C c * m) +
        (C |c| * (w ^ α.degree - 1) + C |c| * (w ^ α.degree - m ^ 2)) := by
      have : (C (2 * |c|) : MvPolynomial (Fin n) ℝ) = 2 * C |c| := by rw [map_mul, map_ofNat]
      rw [this]; ring
    rw [hsum]
    exact h1.add h2
  -- Sum over `α ∈ p.support` with uniform degree `D = p.totalDegree`.
  let D := p.totalDegree
  let cSum : ℝ := ∑ α ∈ p.support, 2 * |p.coeff α|
  refine ⟨D, cSum, Finset.sum_nonneg fun α _ ↦ by positivity, ?_⟩
  have hid : C cSum * w ^ D + p =
      ∑ α ∈ p.support,
        ((C (2 * |p.coeff α|) * (w ^ D - w ^ α.degree)) +
          (C (2 * |p.coeff α|) * w ^ α.degree + C (p.coeff α) * MvPolynomial.monomial α 1)) := by
    conv_lhs => rw [p.as_sum]
    simp only [cSum, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro α _
    rw [MvPolynomial.C_mul_monomial, mul_one]
    ring
  rw [hid]
  have hsum_sos : ∀ (s : Finset (Fin n →₀ ℕ)) (F : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ),
      (∀ α ∈ s, IsSumSq (F α)) → IsSumSq (∑ α ∈ s, F α) := by
    intro s F hF
    induction s using Finset.induction_on with
    | empty => simp [IsSumSq.zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hF a (Finset.mem_insert_self a s)).add
        (ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb))
  apply hsum_sos
  intro α hα
  have hdeg_le : α.degree ≤ D := by
    rw [Finsupp.degree_apply]
    exact MvPolynomial.le_totalDegree hα
  exact ((isSumSq_C_of_nonneg (by positivity)).mul (hw_pow_mono hdeg_le)).add
    (hterm (p.coeff α) α)

/-- If `M(g)` is Archimedean, then `1` is an algebraic order unit of `M(g)` on all of `ℝ[x]`. -/
private theorem archimedean_order_unit {n k : ℕ} {g : Fin k → MvPolynomial (Fin n) ℝ}
    (harch : IsArchimedean g) :
    ∀ p : MvPolynomial (Fin n) ℝ, ∃ c : ℝ, C c + p ∈ QuadraticModule g := by
  rcases harch with ⟨N, hN⟩
  let R : ℝ := max N 0 + 1
  have hRpos : 0 < R := by positivity
  let w : MvPolynomial (Fin n) ℝ := 1 + ∑ j : Fin n, (X j) ^ 2
  have hw_sos : IsSumSq w :=
    IsSumSq.one.add (IsSumSq.sum_sq Finset.univ (fun j : Fin n ↦ X j))
  have hw_pow_sos : ∀ d : ℕ, IsSumSq (w ^ d) := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih => rw [pow_succ]; exact ih.mul hw_sos
  have hRw : C R - w ∈ QuadraticModule g := by
    have hid : C R - w = C (max N 0 - N) + (C N - ∑ j : Fin n, (X j) ^ 2) := by
      simp only [R, w, map_add, map_sub, map_one]; ring
    rw [hid]
    exact add_mem_quadraticModule
      (isSumSq_mem_quadraticModule g (isSumSq_C_of_nonneg (sub_nonneg.2 (le_max_left N 0)))) hN
  have hRpow : ∀ d : ℕ, C (R ^ d) - w ^ d ∈ QuadraticModule g := by
    intro d
    induction d with
    | zero => simpa using zero_mem_quadraticModule g
    | succ d ih =>
      have hid : C (R ^ (d + 1)) - w ^ (d + 1) =
          C R * (C (R ^ d) - w ^ d) + w ^ d * (C R - w) := by
        rw [pow_succ, pow_succ, map_mul]; ring
      rw [hid]
      exact add_mem_quadraticModule
        (isSumSq_mul_mem_quadraticModule (isSumSq_C_of_nonneg (le_of_lt hRpos)) ih)
        (isSumSq_mul_mem_quadraticModule (hw_pow_sos d) hRw)
  intro p
  obtain ⟨d, c, hc, hsos⟩ := exists_sos_add_ge_poly p
  refine ⟨c * R ^ d, ?_⟩
  have hid : C (c * R ^ d) + p = C c * (C (R ^ d) - w ^ d) + (C c * w ^ d + p) := by
    rw [map_mul]; ring
  rw [hid]
  exact add_mem_quadraticModule
    (isSumSq_mul_mem_quadraticModule (isSumSq_C_of_nonneg hc) (hRpow d))
    (isSumSq_mem_quadraticModule g hsos)

/-- **Archimedean Putinar Positivstellensatz**: if `M(g)` is Archimedean and `f > 0` on
`{x ∈ ℝⁿ | ∀ i, gᵢ(x) ≥ 0}`, then `f ∈ QuadraticModule g`. -/
theorem putinar_of_isArchimedean {n k : ℕ} (g : Fin k → MvPolynomial (Fin n) ℝ)
    (f : MvPolynomial (Fin n) ℝ) (harch : IsArchimedean g)
    (hpos : ∀ x : Fin n → ℝ, (∀ i, 0 ≤ eval x (g i)) → 0 < eval x f) :
    f ∈ QuadraticModule g := by
  classical
  rcases harch with ⟨N, hN⟩
  have harch' : IsArchimedean g := ⟨N, hN⟩
  let K : Set (Fin n → ℝ) := { x | ∀ i, 0 ≤ eval x (g i) }
  -- Step 1: `K` is compact, so `f` has a positive lower bound `ε > 0` on `K`.
  have hK_closed : IsClosed K := by
    have hKeq : K = ⋂ i : Fin k, { x | 0 ≤ eval x (g i) } := by ext x; simp [K]
    rw [hKeq]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_eval_mvPoly (g i))
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨Real.sqrt (max N 0), fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro j
    have hNx : 0 ≤ eval x (C N - ∑ m : Fin n, (X m) ^ 2) :=
      eval_nonneg_of_mem_quadraticModule hN hx
    simp only [map_sub, eval_C, map_sum, map_pow, eval_X] at hNx
    have hle_sum : (x j) ^ 2 ≤ ∑ m : Fin n, (x m) ^ 2 :=
      Finset.single_le_sum (f := fun m : Fin n ↦ (x m) ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ j)
    have hsq_le : (x j) ^ 2 ≤ max N 0 := le_trans hle_sum (le_trans (by linarith) (le_max_left N 0))
    have hnorm : ‖x j‖ = |x j| := Real.norm_eq_abs _
    rw [hnorm, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq_le
  have hK_compact : IsCompact K := Metric.isCompact_iff_isClosed_bounded.2 ⟨hK_closed, hK_bdd⟩
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, ε < eval x f := by
    by_cases hne : K.Nonempty
    · obtain ⟨x₀, hx₀, hmin⟩ :=
        hK_compact.exists_isMinOn hne (continuous_eval_mvPoly f).continuousOn
      have hpos0 : 0 < eval x₀ f := hpos x₀ hx₀
      refine ⟨eval x₀ f / 2, by linarith, fun x hx ↦ ?_⟩
      have hle : eval x₀ f ≤ eval x f := hmin hx
      linarith
    · refine ⟨1, zero_lt_one, fun x hx ↦ False.elim (hne ⟨x, hx⟩)⟩
  obtain ⟨ε, hε, hf_eps⟩ := hex_eps
  -- Step 2: Suppose `f ∉ QuadraticModule g`; separate `f - C ε` via M. Riesz extension.
  by_contra hnot
  have hnot_neg1 : (-1 : MvPolynomial (Fin n) ℝ) ∉ QuadraticModule g := by
    intro hneg1
    obtain ⟨c, hc⟩ := archimedean_order_unit harch' f
    have hce : C (max c 0) + f ∈ QuadraticModule g := by
      have hid : C (max c 0) + f = C (max c 0 - c) + (C c + f) := by rw [map_sub]; ring
      rw [hid]
      exact add_mem_quadraticModule
        (isSumSq_mem_quadraticModule g (isSumSq_C_of_nonneg (sub_nonneg.2 (le_max_left c 0)))) hc
    have hfeq : f = (C (max c 0) + f) + (max c 0) • (-1 : MvPolynomial (Fin n) ℝ) := by
      rw [MvPolynomial.smul_eq_C_mul]; ring
    exact hnot (hfeq ▸ add_mem_quadraticModule hce
      (smul_mem_quadraticModule (le_max_right c 0) hneg1))
  have hunit : ∀ y : MvPolynomial (Fin n) ℝ,
      ∃ c : ℝ, c • (1 : MvPolynomial (Fin n) ℝ) + y ∈ quadraticModuleCone g := by
    intro y
    obtain ⟨c, hc⟩ := archimedean_order_unit harch' y
    refine ⟨c, ?_⟩
    rw [mem_quadraticModuleCone, MvPolynomial.smul_eq_C_mul, mul_one]
    exact hc
  have hnot_shift : (f - C ε) + ε • (1 : MvPolynomial (Fin n) ℝ) ∉ quadraticModuleCone g := by
    rw [mem_quadraticModuleCone, MvPolynomial.smul_eq_C_mul, mul_one, sub_add_cancel]
    exact hnot
  obtain ⟨L, hL1, hLh, hLM⟩ := exists_linear_sep_of_order_unit (quadraticModuleCone g)
    1 (f - C ε) (mem_quadraticModuleCone.2 (one_mem_quadraticModule g)) hunit
    (fun h ↦ hnot_neg1 (mem_quadraticModuleCone.1 h)) hnot_shift
  -- Step 3: Verify coordinate boundedness for `L` and apply GNS–Gelfand positivity.
  have hsqL : ∀ p, 0 ≤ L (p * p) := fun p ↦
    hLM _ (mem_quadraticModuleCone.2 (isSumSq_mem_quadraticModule g (IsSumSq.mul_self p)))
  have hgL : ∀ (i : Fin k) (p : MvPolynomial (Fin n) ℝ), 0 ≤ L (g i * (p * p)) := fun i p ↦ by
    rw [mul_comm]
    exact hLM _ (mem_quadraticModuleCone.2
      (isSumSq_mul_mem_quadraticModule (IsSumSq.mul_self p) (gen_mem_quadraticModule g i)))
  have hbddL : ∀ (j : Fin n) (p : MvPolynomial (Fin n) ℝ),
      L ((X j * p) * (X j * p)) ≤ max N 0 * L (p * p) := by
    intro j p
    have hdiff : C (max N 0) - (X j) ^ 2 ∈ QuadraticModule g := by
      have hsum : ∑ m : Fin n, (X m : MvPolynomial (Fin n) ℝ) ^ 2 =
          (X j) ^ 2 + ∑ m ∈ Finset.univ.erase j, (X m) ^ 2 :=
        (Finset.add_sum_erase Finset.univ
          (fun m : Fin n ↦ (X m : MvPolynomial (Fin n) ℝ) ^ 2) (Finset.mem_univ j)).symm
      have hid : C (max N 0) - (X j) ^ 2 =
          C (max N 0 - N) + (C N - ∑ m : Fin n, (X m) ^ 2) +
            ∑ m ∈ Finset.univ.erase j, (X m) ^ 2 := by
        rw [hsum, map_sub]; ring
      rw [hid]
      exact add_mem_quadraticModule
        (add_mem_quadraticModule
          (isSumSq_mem_quadraticModule g (isSumSq_C_of_nonneg (sub_nonneg.2 (le_max_left N 0)))) hN)
        (isSumSq_mem_quadraticModule g
          (IsSumSq.sum_sq (Finset.univ.erase j) (fun m : Fin n ↦ (X m : MvPolynomial (Fin n) ℝ))))
    have hmul := isSumSq_mul_mem_quadraticModule (IsSumSq.mul_self p) hdiff
    have hnn := hLM _ (mem_quadraticModuleCone.2 hmul)
    have hid : (p * p) * (C (max N 0) - (X j) ^ 2) =
        (max N 0) • (p * p) - (X j * p) * (X j * p) := by
      rw [MvPolynomial.smul_eq_C_mul]; ring
    rw [hid, map_sub, map_smul, smul_eq_mul] at hnn
    linarith
  have hpos_h : 0 < L (f - C ε) :=
    gns_positivity_of_pos_on_semialgebraic L hsqL (by linarith) (le_max_right N 0)
      hbddL g hgL (f - C ε) (fun x hx ↦ by simp only [map_sub, eval_C]; linarith [hf_eps x hx])
  linarith

end QuadraticModuleSection

/-! ### Part 2: Schmüdgen Archimedianity for a Single Compact Generator and Theorem 3 -/

section SchmudgenAndPutinar

/-- **Schmüdgen Archimedianity for a single compact generator**: if `SAT(g i₀ ≥ 0)` is compact
for some `i₀ : Fin k`, then the quadratic module `M(g₁, …, gₖ)` is Archimedean. -/
theorem schmudgen_isArchimedean_of_isCompact {n k : ℕ} (g : Fin k → MvPolynomial (Fin n) ℝ)
    {i₀ : Fin k} (hcomp : IsCompact { x : Fin n → ℝ | 0 ≤ eval x (g i₀) }) :
    IsArchimedean g := by
  classical
  let g₀ : MvPolynomial (Fin n) ℝ := g i₀
  let g1 : Fin 1 → MvPolynomial (Fin n) ℝ := fun _ ↦ g₀
  let K : Set (Fin n → ℝ) := { x | 0 ≤ eval x g₀ }
  let T := polyPreordering g1
  -- Step 1: Bound `K` by `∑ (x j)^2 < R`, apply Krivine–Stengle to get `q * s = 1 + t`.
  obtain ⟨R₀, hR₀⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.1 hcomp.isBounded
  let R : ℝ := (n : ℝ) * (max R₀ 0) ^ 2 + 1
  have hRpos : 0 < R := by positivity
  let q : MvPolynomial (Fin n) ℝ := C R - ∑ j : Fin n, (X j) ^ 2
  have hq_pos : ∀ x : Fin n → ℝ, (∀ i : Fin 1, 0 ≤ eval x (g1 i)) → 0 < eval x q := by
    intro x hx
    have hxK : x ∈ K := hx 0
    have hball : ‖x‖ ≤ max R₀ 0 := le_trans (by simpa [Metric.mem_closedBall] using hR₀ hxK)
      (le_max_left R₀ 0)
    have hsum_le : ∑ j : Fin n, (x j) ^ 2 ≤ (n : ℝ) * (max R₀ 0) ^ 2 := by
      calc ∑ j : Fin n, (x j) ^ 2
          ≤ ∑ _j : Fin n, (max R₀ 0) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            have hj : |x j| ≤ max R₀ 0 := le_trans (norm_le_pi_norm x j) hball
            exact sq_le_sq.2 (by rw [abs_of_nonneg (le_max_right R₀ 0)]; exact hj)
        _ = (n : ℝ) * (max R₀ 0) ^ 2 := by simp
    simp only [q, map_sub, eval_C, map_sum, map_pow, eval_X, R]
    linarith
  obtain ⟨s, t, hsT, htT, hqs⟩ := stengle_pos_of_forall_pos g1 q hq_pos
  -- Step 2: Prove `s` is an algebraic order unit of `T = polyPreordering g1` on all of `ℝ[x]`.
  let w : MvPolynomial (Fin n) ℝ := 1 + ∑ j : Fin n, (X j) ^ 2
  have hw_sos : IsSumSq w :=
    IsSumSq.one.add (IsSumSq.sum_sq Finset.univ (fun j : Fin n ↦ X j))
  have hw_pow_T : ∀ d : ℕ, w ^ d ∈ T := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih => rw [pow_succ]; exact T.mul_mem ih (isSumSq_mem_polyPreordering g1 hw_sos)
  have hRs_ge1 : C R * s - 1 ∈ T := by
    have hid : C R * s - 1 = t + (∑ j : Fin n, (X j) ^ 2) * s := by
      have : C R * s - (∑ j : Fin n, (X j) ^ 2) * s = 1 + t := by
        simpa [q, sub_mul] using hqs
      linear_combination this
    rw [hid]
    exact T.add_mem htT (T.mul_mem
      (isSumSq_mem_polyPreordering g1 (IsSumSq.sum_sq Finset.univ (fun j : Fin n ↦ X j))) hsT)
  have hwd_s : ∀ d : ℕ, (C ((R + 1) ^ d) - w ^ d) * s ∈ T := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have hqw : (C (R + 1) - w) * s = 1 + t := by
        have : C (R + 1) - w = q := by simp [w, q, map_add, map_one]; ring
        rw [this, hqs]
      have hid : (C ((R + 1) ^ (d + 1)) - w ^ (d + 1)) * s =
          C (R + 1) * ((C ((R + 1) ^ d) - w ^ d) * s) + w ^ d * (1 + t) := by
        rw [← hqw, pow_succ, pow_succ, map_mul]; ring
      rw [hid]
      exact T.add_mem
        (T.mul_mem (C_nonneg_mem_polyPreordering g1 (by linarith)) ih)
        (T.mul_mem (hw_pow_T d) (T.add_mem T.one_mem htT))
  have hwd_bound : ∀ d : ℕ, C (R * (R + 1) ^ d) * s - w ^ d ∈ T := by
    intro d
    have hid : C (R * (R + 1) ^ d) * s - w ^ d =
        C R * ((C ((R + 1) ^ d) - w ^ d) * s) + w ^ d * (C R * s - 1) := by
      rw [map_mul]; ring
    rw [hid]
    exact T.add_mem
      (T.mul_mem (C_nonneg_mem_polyPreordering g1 (le_of_lt hRpos)) (hwd_s d))
      (T.mul_mem (hw_pow_T d) hRs_ge1)
  have hs_unit : ∀ a : MvPolynomial (Fin n) ℝ, ∃ c : ℝ, c • s + a ∈ polyPreorderingCone g1 := by
    intro a
    obtain ⟨d, ca, hca, hsos⟩ := exists_sos_add_ge_poly a
    refine ⟨ca * (R * (R + 1) ^ d), ?_⟩
    rw [mem_polyPreorderingCone, MvPolynomial.smul_eq_C_mul]
    have hid : C (ca * (R * (R + 1) ^ d)) * s + a =
        C ca * (C (R * (R + 1) ^ d) * s - w ^ d) + (C ca * w ^ d + a) := by
      rw [map_mul]; ring
    rw [hid]
    exact T.add_mem
      (T.mul_mem (C_nonneg_mem_polyPreordering g1 hca) (hwd_bound d))
      (isSumSq_mem_polyPreordering g1 hsos)
  -- Step 3: Bound `s` above on compact `K` by `M_s > 0`, and prove `C (2 * M_s) - s ∈ T`.
  have hex_Ms : ∃ Ms : ℝ, 0 < Ms ∧ ∀ x ∈ K, eval x s < Ms := by
    by_cases hne : K.Nonempty
    · obtain ⟨x₀, _, hmax⟩ := hcomp.exists_isMaxOn hne (continuous_eval_mvPoly s).continuousOn
      refine ⟨max (eval x₀ s) 0 + 1, by positivity, fun x hx ↦ ?_⟩
      have hle : eval x s ≤ eval x₀ s := hmax hx
      linarith [le_max_left (eval x₀ s) 0]
    · exact ⟨1, zero_lt_one, fun x hx ↦ False.elim (hne ⟨x, hx⟩)⟩
  obtain ⟨Ms, hMspos, hMs⟩ := hex_Ms
  have hs_le_2Ms : C (2 * Ms) - s ∈ T := by
    by_contra hnot
    have hnot_negs : -s ∉ polyPreorderingCone g1 := by
      intro hnegs
      have hmem : C (2 * Ms) + (-s) ∈ T :=
        T.add_mem (C_nonneg_mem_polyPreordering g1 (by linarith)) (mem_polyPreorderingCone.1 hnegs)
      rw [← sub_eq_add_neg] at hmem
      exact hnot hmem
    let h : MvPolynomial (Fin n) ℝ := C (2 * Ms) - (2 : ℝ) • s
    have hnot_h : h + (1 : ℝ) • s ∉ polyPreorderingCone g1 := by
      rw [mem_polyPreorderingCone]
      have heq : (C (2 * Ms) - (2 : ℝ) • s) + (1 : ℝ) • s = C (2 * Ms) - s := by
        rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_ofNat, map_one]; ring
      change (C (2 * Ms) - (2 : ℝ) • s) + (1 : ℝ) • s ∉ T
      rw [heq]; exact hnot
    obtain ⟨L, hLs, hLh, hLT⟩ := exists_linear_sep_of_order_unit (polyPreorderingCone g1)
      s h (mem_polyPreorderingCone.2 hsT) hs_unit hnot_negs hnot_h
    have hLT' : ∀ p ∈ T, 0 ≤ L p := fun p hp ↦ hLT p (mem_polyPreorderingCone.2 hp)
    have hL1_le : 2 * Ms * L 1 ≤ 1 := by
      have h1 : L h = 2 * Ms * L 1 - 2 * L s := by
        simp only [h, map_sub, map_smul, smul_eq_mul]
        have : (C (2 * Ms) : MvPolynomial (Fin n) ℝ) = (2 * Ms) • 1 := by
          rw [MvPolynomial.smul_eq_C_mul, mul_one]
        rw [this, map_smul, smul_eq_mul]
      linarith
    -- Define `L̃(a) = L(s * a)` and apply `gns_positivity_of_pos_on_semialgebraic` to `C Ms - s`.
    let Ltilde : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun a ↦ L (s * a)
        map_add' := fun a b ↦ by rw [mul_add, map_add]
        map_smul' := fun c a ↦ by rw [mul_smul_comm, map_smul]; rfl }
    have hLtilde_sq : ∀ p, 0 ≤ Ltilde (p * p) := fun p ↦
      hLT' _ (T.mul_mem hsT (mul_self_mem_polyPreordering g1 p))
    have hLtilde_1 : 0 < Ltilde 1 := by change 0 < L (s * 1); rw [mul_one, hLs]; exact zero_lt_one
    have hLtilde_g1 : ∀ (i : Fin 1) (p : MvPolynomial (Fin n) ℝ), 0 ≤ Ltilde (g1 i * (p * p)) :=
      fun i p ↦ hLT' _ (T.mul_mem hsT
        (T.mul_mem (gen_mem_polyPreordering g1 i) (mul_self_mem_polyPreordering g1 p)))
    have hLtilde_bdd : ∀ (j : Fin n) (p : MvPolynomial (Fin n) ℝ),
        Ltilde ((X j * p) * (X j * p)) ≤ R * Ltilde (p * p) := by
      intro j p
      have hdiff : C R * s - s * (X j) ^ 2 ∈ T := by
        have hsum : ∑ m : Fin n, (X m : MvPolynomial (Fin n) ℝ) ^ 2 =
            (X j) ^ 2 + ∑ m ∈ Finset.univ.erase j, (X m) ^ 2 :=
          (Finset.add_sum_erase Finset.univ
            (fun m : Fin n ↦ (X m : MvPolynomial (Fin n) ℝ) ^ 2) (Finset.mem_univ j)).symm
        have hid : C R * s - s * (X j) ^ 2 =
            (1 + t) + s * ∑ m ∈ Finset.univ.erase j, (X m) ^ 2 := by
          rw [← hqs]; simp only [q, hsum]; ring
        rw [hid]
        exact T.add_mem (T.add_mem T.one_mem htT) (T.mul_mem hsT
          (isSumSq_mem_polyPreordering g1
            (IsSumSq.sum_sq (Finset.univ.erase j)
              (fun m : Fin n ↦ (X m : MvPolynomial (Fin n) ℝ)))))
      have hnn := hLT' _ (T.mul_mem hdiff (mul_self_mem_polyPreordering g1 p))
      have hid : (C R * s - s * (X j) ^ 2) * (p * p) =
          R • (s * (p * p)) - s * ((X j * p) * (X j * p)) := by
        rw [MvPolynomial.smul_eq_C_mul]; ring
      rw [hid, map_sub, map_smul, smul_eq_mul] at hnn
      change L (s * ((X j * p) * (X j * p))) ≤ R * L (s * (p * p))
      linarith
    have hpos_Ms : 0 < Ltilde (C Ms - s) :=
      gns_positivity_of_pos_on_semialgebraic Ltilde hLtilde_sq hLtilde_1 (le_of_lt hRpos)
        hLtilde_bdd g1 hLtilde_g1 (C Ms - s) (fun x hx ↦ by
          simp only [map_sub, eval_C]; linarith [hMs x (hx 0)])
    have hLs2 : L (s * s) < Ms := by
      have heq : Ltilde (C Ms - s) = Ms * L s - L (s * s) := by
        change L (s * (C Ms - s)) = _
        have : s * (C Ms - s) = Ms • s - s * s := by rw [MvPolynomial.smul_eq_C_mul]; ring
        rw [this, map_sub, map_smul, smul_eq_mul]
      rw [heq, hLs, mul_one] at hpos_Ms
      linarith
    -- Cauchy–Schwarz for `L`: `1 = L(s)^2 ≤ L(1) * L(s^2) < L(1) * Ms`.
    have hcs : ∀ lam : ℝ, 0 ≤ L (s * s) - 2 * lam * L s + lam ^ 2 * L 1 := by
      intro lam
      have hnn := hLT' _ (mul_self_mem_polyPreordering g1 (s - C lam))
      have hid : (s - C lam) * (s - C lam) =
          s * s - (2 * lam) • s + (lam ^ 2) • (1 : MvPolynomial (Fin n) ℝ) := by
        rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_mul, map_ofNat, map_pow]
        ring
      rw [hid, map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hnn
      exact hnn
    have hL1_nn : 0 ≤ L 1 := hLT' _ T.one_mem
    have hLs2_nn : 0 ≤ L (s * s) := hLT' _ (mul_self_mem_polyPreordering g1 s)
    rcases eq_or_lt_of_le hL1_nn with hL1_0 | hL1_pos
    · have h0 := hcs (L (s * s) + 1)
      rw [← hL1_0, hLs] at h0
      linarith
    · have h0 := hcs (1 / L 1)
      rw [hLs] at h0
      have hmul := mul_le_mul_of_nonneg_left h0 (le_of_lt hL1_pos)
      have hsimp : L 1 * (L (s * s) - 2 * (1 / L 1) * 1 + (1 / L 1) ^ 2 * L 1) =
          L 1 * L (s * s) - 1 := by field_simp; ring
      rw [mul_zero, hsimp] at hmul
      have hlt : L 1 * L (s * s) < L 1 * Ms := mul_lt_mul_of_pos_left hLs2 hL1_pos
      linarith
  -- Step 4: Combine `C (2 * Ms) - s ∈ T` and `C (R * (R + 1)) * s - w ∈ T` into `M(g)`.
  have harch_T : C (2 * Ms * R * (R + 1) - 1) - ∑ j : Fin n, (X j) ^ 2 ∈ T := by
    have h1 := hwd_bound 1
    simp only [pow_one] at h1
    have hid : C (2 * Ms * R * (R + 1) - 1) - ∑ j : Fin n, (X j) ^ 2 =
        C (R * (R + 1)) * (C (2 * Ms) - s) + (C (R * (R + 1)) * s - w) := by
      simp only [w, map_sub, map_mul, map_one]; ring
    rw [hid]
    exact T.add_mem (T.mul_mem (C_nonneg_mem_polyPreordering g1 (by positivity)) hs_le_2Ms) h1
  obtain ⟨s₀, s₁, hs₀, hs₁, heq⟩ := (polyPreordering_singleton_eq g₀ _).1 harch_T
  refine ⟨2 * Ms * R * (R + 1) - 1, s₀, fun i ↦ if i = i₀ then s₁ else 0, hs₀, fun i ↦ ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact hs₁
    · exact IsSumSq.zero
  · rw [heq]
    congr 1
    simp [g₀]

/-- **Theorem 3 (`theorem_put_pos`, `main.tex:782-792`, Putinar's Positivstellensatz)**:
if `Φ = {g₁ ≥ 0, …, gₖ ≥ 0}` entails `f > 0` and `SAT(g i₀ ≥ 0)` is compact for some `i₀`,
then `f = h₀ + ∑ i, hᵢ gᵢ` for sum-of-squares polynomials `h₀, h₁, …, hₖ`. -/
theorem putinar_positivstellensatz {n k : ℕ} (g : Fin k → MvPolynomial (Fin n) ℝ)
    (f : MvPolynomial (Fin n) ℝ)
    (hcomp : ∃ i₀ : Fin k, IsCompact { x : Fin n → ℝ | 0 ≤ eval x (g i₀) })
    (hpos : ∀ x : Fin n → ℝ, (∀ i, 0 ≤ eval x (g i)) → 0 < eval x f) :
    ∃ (h₀ : MvPolynomial (Fin n) ℝ) (h : Fin k → MvPolynomial (Fin n) ℝ),
      IsSumSq h₀ ∧ (∀ i, IsSumSq (h i)) ∧ f = h₀ + ∑ i, h i * g i := by
  rcases hcomp with ⟨i₀, hi₀⟩
  exact putinar_of_isArchimedean g f (schmudgen_isArchimedean_of_isCompact g hi₀) hpos

/-- **Theorem 3 (unsatisfiability characterization, `main.tex:791`)**:
under the compactness hypothesis `∃ i₀, IsCompact {x | 0 ≤ g_{i₀}(x)}`, the non-strict system
`{g₁ ≥ 0, …, gₖ ≥ 0}` is unsatisfiable if and only if `-1 = h₀ + ∑ i, hᵢ gᵢ` for sums of
squares `h₀, h₁, …, hₖ`. -/
theorem putinar_unsat_iff {n k : ℕ} (g : Fin k → MvPolynomial (Fin n) ℝ)
    (hcomp : ∃ i₀ : Fin k, IsCompact { x : Fin n → ℝ | 0 ≤ eval x (g i₀) }) :
    (∀ x : Fin n → ℝ, ¬ ∀ i, 0 ≤ eval x (g i)) ↔
      ∃ (h₀ : MvPolynomial (Fin n) ℝ) (h : Fin k → MvPolynomial (Fin n) ℝ),
        IsSumSq h₀ ∧ (∀ i, IsSumSq (h i)) ∧
          (-1 : MvPolynomial (Fin n) ℝ) = h₀ + ∑ i, h i * g i := by
  constructor
  · intro hunsat
    exact putinar_positivstellensatz g (-1) hcomp fun x hx ↦ False.elim (hunsat x hx)
  · rintro ⟨h₀, h, hh₀, hh, heq⟩ x hx
    have hnn := eval_nonneg_of_mem_quadraticModule ⟨h₀, h, hh₀, hh, heq⟩ hx
    simp at hnn
    linarith

end SchmudgenAndPutinar

/-! ### Part 3: Corollary 3 (`thm_pos_put_2`) — Disproofs and Sharp Repair -/

section Corollary3

/-- **Disproof of the parenthetical equivalence in Corollary 3 (`main.tex:802`)**:
compactness of `SAT(g₁ ≥ 0)` is NOT equivalent to boundedness of `SAT(g₁ > 0)`.
Witness: `g₁(x, y) = (1 - x² - y²)(x - y)²` has nonempty bounded `{g₁ > 0}` (contained in the
open unit disk) while `{g₁ ≥ 0}` contains the entire unbounded diagonal `{(t, t) | t ∈ ℝ}`. -/
theorem compact_ge_not_iff_bounded_gt :
    ∃ g₁ : MvPolynomial (Fin 2) ℝ,
      ({ x : Fin 2 → ℝ | 0 < eval x g₁ }).Nonempty ∧
      Bornology.IsBounded { x : Fin 2 → ℝ | 0 < eval x g₁ } ∧
      ¬ IsCompact { x : Fin 2 → ℝ | 0 ≤ eval x g₁ } := by
  let g₁ : MvPolynomial (Fin 2) ℝ :=
    (1 - (X 0) ^ 2 - (X 1) ^ 2) * (X 0 - X 1) ^ 2
  refine ⟨g₁, ?_, ?_, ?_⟩
  · refine ⟨![1 / 2, 0], ?_⟩
    simp only [Set.mem_ofPred_eq, g₁, map_mul, map_sub, map_one, map_pow, eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun x hx ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, g₁, map_mul, map_sub, map_one, map_pow, eval_X] at hx
    have hsq_nn : 0 ≤ (x 0 - x 1) ^ 2 := sq_nonneg _
    have hdisk : 0 < 1 - (x 0) ^ 2 - (x 1) ^ 2 := by
      by_contra hle
      push Not at hle
      have : (1 - (x 0) ^ 2 - (x 1) ^ 2) * (x 0 - x 1) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hle hsq_nn
      linarith
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    rw [Real.norm_eq_abs]
    fin_cases j
    · have hsq : (x 0) ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 1)]
      exact (sq_le_sq.1 hsq).trans_eq (by norm_num)
    · have hsq : (x 1) ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 0)]
      exact (sq_le_sq.1 hsq).trans_eq (by norm_num)
  · intro hcomp
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.1 hcomp.isBounded
    let t : ℝ := max R 0 + 1
    have ht_mem : (![t, t] : Fin 2 → ℝ) ∈ { x : Fin 2 → ℝ | 0 ≤ eval x g₁ } := by
      simp [g₁]
    have hball := hR ht_mem
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    have h0 : ‖(![t, t] : Fin 2 → ℝ) 0‖ ≤ R := le_trans (norm_le_pi_norm _ 0) hball
    simp only [Matrix.cons_val_zero, Real.norm_eq_abs] at h0
    have hpos : 0 < t := by positivity
    rw [abs_of_pos hpos] at h0
    linarith [le_max_left R 0]

/-- **Disproof of the literal forward implication of Corollary 3 (`thm_pos_put_2`,
`main.tex:797-807`)**: on `Φ = {4 - x² ≥ 0, x²(x - 1) > 0}` and `g(x) = x - 1/2`, `SAT(Φ) = (1, 2]`
is nonempty and bounded, `SAT(4 - x² ≥ 0) = [-2, 2]` is compact, and `Φ` strongly entails
`g ≫ 0` (with margin `1/2`), yet NO Putinar certificate `g = C y₀ + h₀ + ∑ hᵢ gᵢ` with `y₀ > 0`
and `h₀, h₁, h₂` sums of squares exists (evaluating at `x = 0` gives `-1/2 ≥ y₀ > 0`). -/
theorem putinar_strict_counterexample :
    ∃ (Φ : PolySystem 1 2) (g : MvPolynomial (Fin 1) ℝ),
      (∃ i : Fin 2, IsCompact { x : Fin 1 → ℝ | 0 ≤ eval x (Φ i).poly }) ∧
      Bornology.IsBounded Φ.sat ∧
      Φ.sat.Nonempty ∧
      StrongPos Φ.sat g ∧
      ¬ ∃ (y₀ : ℝ) (h₀ : MvPolynomial (Fin 1) ℝ) (h : Fin 2 → MvPolynomial (Fin 1) ℝ),
        0 < y₀ ∧ IsSumSq h₀ ∧ (∀ i, IsSumSq (h i)) ∧
          g = C y₀ + h₀ + ∑ i, h i * (Φ i).poly := by
  let Φ : PolySystem 1 2 := ![⟨4 - (X 0) ^ 2, .ge⟩, ⟨(X 0) ^ 2 * (X 0 - 1), .gt⟩]
  let g : MvPolynomial (Fin 1) ℝ := X 0 - C (1 / 2)
  have hcomp0 : IsCompact { x : Fin 1 → ℝ | 0 ≤ eval x (Φ 0).poly } := by
    apply Metric.isCompact_iff_isClosed_bounded.2
    refine ⟨isClosed_le continuous_const (continuous_eval_mvPoly _), ?_⟩
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨2, fun x hx ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, Φ, Matrix.cons_val_zero, map_sub, map_ofNat, map_pow,
      eval_X] at hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro j; fin_cases j
    rw [Real.norm_eq_abs]
    have hsq : (x 0) ^ 2 ≤ (2 : ℝ) ^ 2 := by nlinarith
    exact (sq_le_sq.1 hsq).trans_eq (by norm_num)
  refine ⟨Φ, g, ⟨0, hcomp0⟩, ?_, ?_, ?_, ?_⟩
  · exact hcomp0.isBounded.subset fun x hx ↦ by
      have h0 := (PolySystem.mem_sat_iff Φ x).1 hx 0
      simpa [Φ] using h0
  · refine ⟨fun _ ↦ 3 / 2, ?_⟩
    rw [PolySystem.mem_sat_iff]
    intro i; fin_cases i <;> simp [Φ] <;> norm_num
  · rw [strongPos_iff]
    refine ⟨1 / 2, by norm_num, fun x hx ↦ ?_⟩
    have h1 := (PolySystem.mem_sat_iff Φ x).1 hx 1
    simp only [Φ, Matrix.cons_val_one, Matrix.cons_val_fin_one, CmpOp.holds_gt, map_mul, map_pow,
      map_sub, eval_X, map_one] at h1
    have hxgt : 1 < x 0 := by
      by_contra hle
      push Not at hle
      have : (x 0) ^ 2 * (x 0 - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
      linarith
    simp only [g, map_sub, eval_X, eval_C]
    linarith
  · rintro ⟨y₀, h₀, h, hy₀, hh₀, hh, heq⟩
    have hev := congrArg (eval (fun _ : Fin 1 ↦ (0 : ℝ))) heq
    simp only [g, Φ, map_add, map_sub, map_mul, eval_X, eval_C, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_ofNat, map_pow,
      map_one] at hev
    have hh₀_nn := eval_nonneg_of_isSumSq hh₀ (fun _ ↦ 0)
    have hh0_nn := eval_nonneg_of_isSumSq (hh 0) (fun _ ↦ 0)
    have hh1_nn := eval_nonneg_of_isSumSq (hh 1) (fun _ ↦ 0)
    ring_nf at hev
    linarith

/-- Unconditional soundness direction of Corollary 3 (`main.tex:797-807`): any Putinar certificate
with `y₀ > 0` implies `StrongPos Φ g` (no compactness or closure assumption needed). -/
theorem putinar_strict_sound {n k : ℕ} (Φ : PolySystem n k) (g : MvPolynomial (Fin n) ℝ)
    (hcert : ∃ (y₀ : ℝ) (h₀ : MvPolynomial (Fin n) ℝ) (h : Fin k → MvPolynomial (Fin n) ℝ),
      0 < y₀ ∧ IsSumSq h₀ ∧ (∀ i, IsSumSq (h i)) ∧ g = C y₀ + h₀ + ∑ i, h i * (Φ i).poly) :
    StrongPos Φ.sat g := by
  rcases hcert with ⟨y₀, h₀, h, hy₀, hh₀, hh, rfl⟩
  rw [strongPos_iff]
  refine ⟨y₀, hy₀, fun x hx ↦ ?_⟩
  rw [PolySystem.mem_sat_iff] at hx
  simp only [map_add, eval_C, map_sum, map_mul]
  have h1 := eval_nonneg_of_isSumSq hh₀ x
  have h2 : 0 ≤ ∑ i : Fin k, eval x (h i) * eval x (Φ i).poly :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (eval_nonneg_of_isSumSq (hh i) x) (CmpOp.holds_nonneg (hx i))
  linarith

/-- **Sharp Repair of Corollary 3 (`thm_pos_put_2`, `main.tex:797-807`)**:
assuming `∃ i₀, IsCompact {x | 0 ≤ (Φ i₀).poly (x)}`, `Φ.sat.Nonempty`, and the regular-closure
condition `closure Φ.sat = Φ.closureSystem.sat`, `StrongPos Φ g` holds if and only if
`g = C y₀ + h₀ + ∑ i, hᵢ gᵢ` for some `y₀ > 0` and sums of squares `h₀, h₁, …, hₖ`. -/
theorem putinar_strict_repaired {n k : ℕ} (Φ : PolySystem n k) (g : MvPolynomial (Fin n) ℝ)
    (hcomp : ∃ i₀ : Fin k, IsCompact { x : Fin n → ℝ | 0 ≤ eval x (Φ i₀).poly })
    (hclos : closure Φ.sat = Φ.closureSystem.sat) :
    StrongPos Φ.sat g ↔
      ∃ (y₀ : ℝ) (h₀ : MvPolynomial (Fin n) ℝ) (h : Fin k → MvPolynomial (Fin n) ℝ),
        0 < y₀ ∧ IsSumSq h₀ ∧ (∀ i, IsSumSq (h i)) ∧ g = C y₀ + h₀ + ∑ i, h i * (Φ i).poly := by
  constructor
  · intro hsp
    rcases (strongPos_iff Φ.sat g).1 hsp with ⟨δ, hδ, hge⟩
    have hpos_clos : ∀ x : Fin n → ℝ, (∀ i, 0 ≤ eval x (Φ i).poly) →
        0 < eval x (g - C (δ / 2)) := by
      intro x hx
      have hx_clos : x ∈ closure Φ.sat := by
        rw [hclos, PolySystem.mem_closureSystem_sat_iff]
        exact hx
      have hclosed_ge : IsClosed { y : Fin n → ℝ | δ ≤ eval y g } :=
        isClosed_le continuous_const (continuous_eval_mvPoly g)
      have hx_ge : δ ≤ eval x g := closure_minimal (fun y hy ↦ hge y hy) hclosed_ge hx_clos
      simp only [map_sub, eval_C]
      linarith
    obtain ⟨h₀, h, hh₀, hh, heq⟩ :=
      putinar_positivstellensatz (fun i ↦ (Φ i).poly) (g - C (δ / 2)) hcomp hpos_clos
    refine ⟨δ / 2, h₀, h, by linarith, hh₀, hh, ?_⟩
    linear_combination heq
  · exact putinar_strict_sound Φ g

end Corollary3

/-! ### Part 4: Theorem 5 (`technical_tool_1`) — Disproof and Sharp Repair -/

section Theorem5

/-- Unconditional soundness of literal Theorem 5 (`main.tex:821-862`): if either Putinar
certificate (`-1 = y₀ + h₀ + ∑ hᵢ gᵢ`) or single-strict-variable slack certificate
(`wⱼ^(4α) = ∑ hᵢ (gᵢ - wᵢ²) - h₀`) holds, then `Φ` is unsatisfiable. -/
theorem unsat_criterion_sound {n k : ℕ} (Φ : PolySystem n k)
    (hcert :
      (∃ (y₀ : ℝ) (h₀ : MvPolynomial (Fin n) ℝ) (h : Fin k → MvPolynomial (Fin n) ℝ),
        0 < y₀ ∧ IsSumSq h₀ ∧ (∀ i, IsSumSq (h i)) ∧
          (-1 : MvPolynomial (Fin n) ℝ) = C y₀ + h₀ + ∑ i, h i * (Φ i).poly) ∨
      (∃ (j : Fin k) (α : ℕ) (h₀ : MvPolynomial (Fin (n + k)) ℝ)
          (h : Fin k → MvPolynomial (Fin (n + k)) ℝ),
        (Φ j).op = .gt ∧ IsSumSq h₀ ∧
          (MvPolynomial.X (Fin.natAdd n j)) ^ (4 * α) =
            ∑ i, h i * slackPoly Φ i - h₀)) :
    Φ.sat = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  rw [PolySystem.mem_sat_iff] at hx
  rcases hcert with ⟨y₀, h₀, h, hy₀, hh₀, hh, heq⟩ | ⟨j, α, h₀, h, hjgt, hh₀, heq⟩
  · have hev := congrArg (eval x) heq
    simp only [map_neg, map_one, map_add, eval_C, map_sum, map_mul] at hev
    have h1 := eval_nonneg_of_isSumSq hh₀ x
    have h2 : 0 ≤ ∑ i : Fin k, eval x (h i) * eval x (Φ i).poly :=
      Finset.sum_nonneg fun i _ ↦
        mul_nonneg (eval_nonneg_of_isSumSq (hh i) x) (CmpOp.holds_nonneg (hx i))
    linarith
  · let z : Fin (n + k) → ℝ := Fin.append x (fun i ↦ Real.sqrt (eval x (Φ i).poly))
    have hz_slack : ∀ i : Fin k, eval z (slackPoly Φ i) = 0 := by
      intro i
      simp only [slackPoly_eq, map_sub, eval_liftToSlack, map_pow, eval_X]
      have hcomp : (fun l : Fin n ↦ z (Fin.castAdd k l)) = x := by
        ext l; simp [z, Fin.append_left]
      have hright : z (Fin.natAdd n i) = Real.sqrt (eval x (Φ i).poly) := by
        simp [z, Fin.append_right]
      rw [hcomp, hright, Real.sq_sqrt (CmpOp.holds_nonneg (hx i)), sub_self]
    have hev := congrArg (eval z) heq
    simp only [map_pow, eval_X, map_sub, map_sum, map_mul] at hev
    have hsum0 : ∑ i : Fin k, eval z (h i) * eval z (slackPoly Φ i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hz_slack i, mul_zero]
    rw [hsum0, zero_sub] at hev
    have hgt : 0 < eval x (Φ j).poly := by
      have := hx j; simp only [hjgt, CmpOp.holds_gt] at this; exact this
    have hz_pos : 0 < z (Fin.natAdd n j) := by
      simpa [z, Fin.append_right] using Real.sqrt_pos.2 hgt
    have hlhs_pos : 0 < (z (Fin.natAdd n j)) ^ (4 * α) := pow_pos hz_pos _
    have hh₀_nn := eval_nonneg_of_isSumSq hh₀ z
    linarith

/-- **Disproof of the literal forward implication of Theorem 5 (`technical_tool_1`,
`main.tex:821-862`)**: on `Φ = {9 - x² ≥ 0, x²(x - 1) > 0, (x - 2)²(1/2 - x) > 0}`, `Φ` is
unsatisfiable and `SAT(9 - x² ≥ 0) = [-3, 3]` is compact, yet NEITHER Branch 1 (`-1 = y₀ + h₀ +
∑ hᵢ gᵢ`) NOR Branch 2 (`wⱼ^(4α) = ∑ hᵢ (gᵢ - wᵢ²) - h₀` for any single strict `j`, even with
`h₀ ∈ Σ(ℝ[x, w])`) holds! -/
theorem unsat_criterion_counterexample :
    ∃ Φ : PolySystem 1 3,
      (∃ i : Fin 3, IsCompact { x : Fin 1 → ℝ | 0 ≤ eval x (Φ i).poly }) ∧
      Φ.sat = ∅ ∧
      ¬ (∃ (y₀ : ℝ) (h₀ : MvPolynomial (Fin 1) ℝ) (h : Fin 3 → MvPolynomial (Fin 1) ℝ),
          0 < y₀ ∧ IsSumSq h₀ ∧ (∀ i, IsSumSq (h i)) ∧
            (-1 : MvPolynomial (Fin 1) ℝ) = C y₀ + h₀ + ∑ i, h i * (Φ i).poly) ∧
      ¬ (∃ (j : Fin 3) (α : ℕ) (h₀ : MvPolynomial (Fin (1 + 3)) ℝ)
            (h : Fin 3 → MvPolynomial (Fin (1 + 3)) ℝ),
          (Φ j).op = .gt ∧ IsSumSq h₀ ∧
            (MvPolynomial.X (Fin.natAdd 1 j)) ^ (4 * α) =
              ∑ i, h i * slackPoly Φ i - h₀) := by
  let Φ : PolySystem 1 3 :=
    ![⟨9 - (X 0) ^ 2, .ge⟩,
      ⟨(X 0) ^ 2 * (X 0 - 1), .gt⟩,
      ⟨(X 0 - 2) ^ 2 * (C (1 / 2) - X 0), .gt⟩]
  have hcomp0 : IsCompact { x : Fin 1 → ℝ | 0 ≤ eval x (Φ 0).poly } := by
    apply Metric.isCompact_iff_isClosed_bounded.2
    refine ⟨isClosed_le continuous_const (continuous_eval_mvPoly _), ?_⟩
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨3, fun x hx ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, Φ, Matrix.cons_val_zero, map_sub, map_ofNat, map_pow,
      eval_X] at hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro j; fin_cases j
    rw [Real.norm_eq_abs]
    have hsq : (x 0) ^ 2 ≤ (3 : ℝ) ^ 2 := by nlinarith
    exact (sq_le_sq.1 hsq).trans_eq (by norm_num)
  refine ⟨Φ, ⟨0, hcomp0⟩, ?_, ?_, ?_⟩
  · -- `Φ.sat = ∅`: `x²(x-1) > 0` forces `x > 1`, contradicting `(x-2)²(1/2 - x) > 0`.
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    rw [PolySystem.mem_sat_iff] at hx
    have h1 : 0 < eval x ((X 0) ^ 2 * (X 0 - 1)) := hx 1
    have h2 : 0 < eval x ((X 0 - 2) ^ 2 * (C (1 / 2) - X 0)) := hx 2
    simp only [map_mul, map_pow, map_sub, eval_X, map_one, map_ofNat, eval_C] at h1 h2
    have hx1 : 1 < x 0 := by
      by_contra hle; push Not at hle
      have : (x 0) ^ 2 * (x 0 - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
      linarith
    have hx2 : x 0 < 1 / 2 := by
      by_contra hle; push Not at hle
      have : (x 0 - 2) ^ 2 * (1 / 2 - x 0) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
      linarith
    linarith
  · -- Branch 1 fails at `x = 0`, where `g₀(0) = 9, g₁(0) = 0, g₂(0) = 2` are all `≥ 0`.
    rintro ⟨y₀, h₀, h, hy₀, hh₀, hh, heq⟩
    have hev := congrArg (eval (fun _ : Fin 1 ↦ (0 : ℝ))) heq
    rw [Fin.sum_univ_three] at hev
    have hΦ0 : eval (fun _ : Fin 1 ↦ (0 : ℝ)) (Φ 0).poly = 9 := by
      change eval (fun _ : Fin 1 ↦ (0 : ℝ)) (9 - (X 0) ^ 2) = 9; simp [map_ofNat]
    have hΦ1 : eval (fun _ : Fin 1 ↦ (0 : ℝ)) (Φ 1).poly = 0 := by
      change eval (fun _ : Fin 1 ↦ (0 : ℝ)) ((X 0) ^ 2 * (X 0 - 1)) = 0; simp
    have hΦ2 : eval (fun _ : Fin 1 ↦ (0 : ℝ)) (Φ 2).poly = 2 := by
      change eval (fun _ : Fin 1 ↦ (0 : ℝ)) ((X 0 - 2) ^ 2 * (C (1 / 2) - X 0)) = 2
      simp [map_ofNat]; norm_num
    simp only [map_neg, map_one, map_add, eval_C, map_mul, hΦ0, hΦ1, hΦ2] at hev
    have hh₀_nn := eval_nonneg_of_isSumSq hh₀ (fun _ ↦ 0)
    have hh0_nn := eval_nonneg_of_isSumSq (hh 0) (fun _ ↦ 0)
    have hh2_nn := eval_nonneg_of_isSumSq (hh 2) (fun _ ↦ 0)
    linarith
  · -- Branch 2 fails for `j = 1` at `(2, √5, 2, 0)` and for `j = 2` at `(0, 3, 0, √2)`.
    rintro ⟨j, α, h₀, h, hjgt, hh₀, heq⟩
    fin_cases j
    · simp [Φ] at hjgt
    · let z : Fin (1 + 3) → ℝ := ![2, Real.sqrt 5, 2, 0]
      have hz_slack : ∀ i : Fin 3, eval z (slackPoly Φ i) = 0 := by
        intro i
        fin_cases i
        · change eval z (liftToSlack (9 - (X 0) ^ 2) - (X 1) ^ 2) = 0
          simp [liftToSlack_eq_rename, z, map_ofNat, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
          norm_num
        · change eval z (liftToSlack ((X 0) ^ 2 * (X 0 - 1)) - (X 2) ^ 2) = 0
          simp [liftToSlack_eq_rename, z]; norm_num
        · change eval z (liftToSlack ((X 0 - 2) ^ 2 * (C (1 / 2) - X 0)) - (X 3) ^ 2) = 0
          simp [liftToSlack_eq_rename, z, map_ofNat]
      have hev := congrArg (eval z) heq
      simp only [map_pow, eval_X, map_sub, map_sum, map_mul] at hev
      have hsum0 : ∑ i : Fin 3, eval z (h i) * eval z (slackPoly Φ i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hz_slack i, mul_zero]
      rw [hsum0, zero_sub] at hev
      have hz_val : z (Fin.natAdd 1 ⟨1, by decide⟩) = 2 := rfl
      rw [hz_val] at hev
      have hlhs : (0 : ℝ) < 2 ^ (4 * α) := by positivity
      have hrhs := eval_nonneg_of_isSumSq hh₀ z
      linarith
    · let z : Fin (1 + 3) → ℝ := ![0, 3, 0, Real.sqrt 2]
      have hz_slack : ∀ i : Fin 3, eval z (slackPoly Φ i) = 0 := by
        intro i
        fin_cases i
        · change eval z (liftToSlack (9 - (X 0) ^ 2) - (X 1) ^ 2) = 0
          simp [liftToSlack_eq_rename, z, map_ofNat]; norm_num
        · change eval z (liftToSlack ((X 0) ^ 2 * (X 0 - 1)) - (X 2) ^ 2) = 0
          simp [liftToSlack_eq_rename, z]
        · change eval z (liftToSlack ((X 0 - 2) ^ 2 * (C (1 / 2) - X 0)) - (X 3) ^ 2) = 0
          simp [liftToSlack_eq_rename, z, map_ofNat, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
      have hev := congrArg (eval z) heq
      simp only [map_pow, eval_X, map_sub, map_sum, map_mul] at hev
      have hsum0 : ∑ i : Fin 3, eval z (h i) * eval z (slackPoly Φ i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hz_slack i, mul_zero]
      rw [hsum0, zero_sub] at hev
      have hz_val : z (Fin.natAdd 1 ⟨2, by decide⟩) = Real.sqrt 2 := rfl
      rw [hz_val] at hev
      have hlhs : (0 : ℝ) < (Real.sqrt 2) ^ (4 * α) := pow_pos (Real.sqrt_pos.2 (by norm_num)) _
      have hrhs := eval_nonneg_of_isSumSq hh₀ z
      linarith

/-- **Sharp Repair of Theorem 5 (`technical_tool_1`, `main.tex:821-862`)**:
a mixed strict/non-strict polynomial inequality system `Φ` is unsatisfiable over `ℝⁿ` (with NO
compactness needed!) if and only if either:
1. `-1 = C y₀ + h₀ + ∑ i, hᵢ gᵢ` for `y₀ > 0` and sums of squares `h₀, h₁, …, hₖ ∈ ℝ[x]`; or
2. `(∏_{⋈ⱼ = (>)} wⱼ)^(2α) = ∑ i, hᵢ (gᵢ - wᵢ²) - h₀` for some `α : ℕ`, `h₀ ∈ Σ(ℝ[x, w])`,
   and `h₁, …, hₖ ∈ ℝ[x, w]`. -/
theorem unsat_criterion_repaired {n k : ℕ} (Φ : PolySystem n k) :
    Φ.sat = ∅ ↔
      (∃ (y₀ : ℝ) (h₀ : MvPolynomial (Fin n) ℝ) (h : Fin k → MvPolynomial (Fin n) ℝ),
        0 < y₀ ∧ IsSumSq h₀ ∧ (∀ i, IsSumSq (h i)) ∧
          (-1 : MvPolynomial (Fin n) ℝ) = C y₀ + h₀ + ∑ i, h i * (Φ i).poly) ∨
      (∃ (α : ℕ) (h₀ : MvPolynomial (Fin (n + k)) ℝ)
          (h : Fin k → MvPolynomial (Fin (n + k)) ℝ),
        IsSumSq h₀ ∧
          (strictSlackProd Φ) ^ (2 * α) = ∑ i, h i * slackPoly Φ i - h₀) := by
  constructor
  · intro hempty
    exact Or.inr ((unsat_product_nullstellensatz_iff Φ).1 hempty)
  · rintro (h1 | h2)
    · exact unsat_criterion_sound Φ (Or.inl h1)
    · exact (unsat_product_nullstellensatz_iff Φ).2 h2

end Theorem5

end

end Papers.arxiv_2209_03602
