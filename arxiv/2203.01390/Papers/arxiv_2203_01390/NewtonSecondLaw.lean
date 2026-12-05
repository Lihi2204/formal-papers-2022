module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Farida Kachapova and Ilias Kachapov, "Formalizing Elements of Probabilistic Mechanics",
arXiv:2203.01390 (v1, 2022-03-02), https://arxiv.org/abs/2203.01390. Original paper copyright (c)
2022 Farida Kachapova and Ilias Kachapov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2203_01390.RandomWalk

/-!
# Accelerated Motion (Analogue of Newton's Second Law and Parabolic Motion)

This module formalizes Section 5 of `arXiv:2203.01390v1`
(`Ilias12.tex`): the second-difference recurrence relation for the
expected particle walk, Axiom 2 relating step-probability increments to directional forces, the
proportionality $\mathbf{F}(n) = \beta \mathbf{a}(n)$ (`newton_second_law`, analogue of Newton's
second law of motion), and the parabolic trajectory formula under constant directional forces
(`parabolic_motion_of_const_force`).

## Main declarations

- `Papers.arxiv_2203_01390.integral_particleWalk_recurrence`: expected-position recurrence
  $E[\mathbf{R}_{n+2}] = 2 E[\mathbf{R}_{n+1}] - E[\mathbf{R}_n] + \tau^2 \mathbf{a}(n)$.
- `Papers.arxiv_2203_01390.resultantForce`: resultant force vector
  $\mathbf{F}(n) = \sum_{i=1}^3 (f_n(\mathbf{e}_i) - f_n(-\mathbf{e}_i)) \mathbf{e}_i$.
- `Papers.arxiv_2203_01390.ProbIncrementPropToForce`: Axiom 2 condition
  $p_{n+1}(j) - p_n(j) = \gamma f_n(j)$ for $j \in \{1, \ldots, 6\}$ and $n \le N$.
- `Papers.arxiv_2203_01390.newton_second_law`: existence of $\beta > 0$ (with explicit formula
  $\beta = \tau^2 / (c \tau \gamma)$) such that $\mathbf{F}(n) = \beta \mathbf{a}(n)$ for all
  $n \le N$.
- `Papers.arxiv_2203_01390.parabolic_motion_of_const_force`: under constant directional forces on
  $n \le N$, $E[\mathbf{R}_n] = \varepsilon n (\frac{n - 1}{2}\mathbf{a} + \mathbf{b})$.
- `Papers.arxiv_2203_01390.nonVacuity_newtonSecondLaw`: non-degenerate concrete witness with
  strictly positive $\gamma$, nonzero constant force, nonzero acceleration, and nontrivial
  parabolic trajectory.

## Source correspondence

Formalized from `arXiv:2203.01390v1` (`Ilias12.tex`, Section 5):

- Proposition 5.1 (Recurrence relation, lines 787–808): `integral_particleWalk_recurrence`.
- Axiom 2 (lines 812–818): `resultantForce`, `ProbIncrementPropToForce`,
  `probIncrementPropToForce_def`, `probIncrementPropToForce_iff`.
- Theorem 5.2 (, lines 822–856): `resultantForce_eq_mass_smul_acceleration`,
  `newton_second_law`.
-  (lines 858–935): `netDrift_eq_linear_of_const_force`,
  `parabolic_motion_of_const_force_explicit`, `parabolic_motion_of_const_force`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2203_01390

/-! ### Recurrence relation for the expected walk -/

/-- Second-difference recurrence relation (Proposition 5.1): for any `n : ℕ` and `τ ≠ 0`,
`E[R_{n+2}] = 2 • E[R_{n+1}] - E[R_n] + (τ ^ 2) • a(n)`. -/
theorem integral_particleWalk_recurrence (p : ℕ → Fin 7 → ℝ)
    (hp_nonneg : ∀ n i, 0 ≤ p n i) (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1)
    (c : ℝ) {τ : ℝ} (hτ : τ ≠ 0) (n : ℕ) :
    (∫ ω, particleWalk c τ (n + 2) ω ∂(trajProbMeasure p hp_nonneg hp_sum)) =
      (2 : ℝ) • (∫ ω, particleWalk c τ (n + 1) ω ∂(trajProbMeasure p hp_nonneg hp_sum)) -
        (∫ ω, particleWalk c τ n ω ∂(trajProbMeasure p hp_nonneg hp_sum)) +
        (τ ^ 2) • acceleration p hp_nonneg hp_sum c τ n := by
  let P := trajProbMeasure p hp_nonneg hp_sum
  have hwalk : ∀ m : ℕ,
      (∫ ω, particleWalk c τ (m + 1) ω ∂P) - (∫ ω, particleWalk c τ m ω ∂P) =
        τ • velocity p hp_nonneg hp_sum c τ m := fun m ↦ by
    have hsucc : (fun ω ↦ particleWalk c τ (m + 1) ω) =
        fun ω ↦ particleWalk c τ m ω + stepRV c τ m ω :=
      funext fun ω ↦ particleWalk_succ c τ m ω
    have hintR : Integrable (particleWalk c τ m) P := integrable_particleWalk c τ m P
    have hintS : Integrable (stepRV c τ m) P := integrable_stepRV c τ m P
    change (∫ ω, particleWalk c τ (m + 1) ω ∂P) - (∫ ω, particleWalk c τ m ω ∂P) = _
    rw [hsucc, integral_add hintR hintS, add_sub_cancel_left]
    exact integral_stepRV_eq_tau_smul_velocity p hp_nonneg hp_sum c hτ m
  have hvn : τ • velocity p hp_nonneg hp_sum c τ n =
      (∫ ω, particleWalk c τ (n + 1) ω ∂P) - (∫ ω, particleWalk c τ n ω ∂P) :=
    (hwalk n).symm
  have hvn1 : τ • velocity p hp_nonneg hp_sum c τ (n + 1) =
      (∫ ω, particleWalk c τ (n + 2) ω ∂P) - (∫ ω, particleWalk c τ (n + 1) ω ∂P) :=
    (hwalk (n + 1)).symm
  have ha : (τ ^ 2) • acceleration p hp_nonneg hp_sum c τ n =
      τ • velocity p hp_nonneg hp_sum c τ (n + 1) - τ • velocity p hp_nonneg hp_sum c τ n := by
    rw [acceleration_def, smul_smul]
    have hmul : τ ^ 2 * (1 / τ) = τ := by
      field_simp [hτ]
    rw [hmul, smul_sub]
  rw [ha, hvn1, hvn, two_smul]
  abel

/-! ### Resultant force, Axiom 2, and analogue of Newton's second law -/

/-- Resultant force vector `F(n) = ∑ i : Fin 3, (f n (posDir i) - f n (negDir i)) • e_i` built
from the six directional forces `f n (posDir i)` and `f n (negDir i)`. -/
noncomputable def resultantForce (f : ℕ → Fin 7 → ℝ) (n : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  ∑ i : Fin 3, (f n (posDir i) - f n (negDir i)) • stdBasis3 i

/-- Definitional unfolding of `resultantForce`. -/
theorem resultantForce_def (f : ℕ → Fin 7 → ℝ) (n : ℕ) :
    resultantForce f n = ∑ i : Fin 3, (f n (posDir i) - f n (negDir i)) • stdBasis3 i :=
  rfl

@[simp, grind =]
theorem resultantForce_apply (f : ℕ → Fin 7 → ℝ) (n : ℕ) (k : Fin 3) :
    resultantForce f n k = f n (posDir k) - f n (negDir k) := by
  fin_cases k <;>
    simp [resultantForce_def, Fin.sum_univ_three, stdBasis3_apply]

/-- Axiom 2 condition on horizon `N` with proportionality constant `γ`: for every `n ≤ N` and
every nonzero step direction `j ≠ 0` (`j ∈ {1, ..., 6}`), `p (n + 1) j - p n j = γ * f n j`. -/
def ProbIncrementPropToForce (p f : ℕ → Fin 7 → ℝ) (γ : ℝ) (N : ℕ) : Prop :=
  ∀ n ≤ N, ∀ j : Fin 7, j ≠ 0 → p (n + 1) j - p n j = γ * f n j

/-- Definitional unfolding of `ProbIncrementPropToForce`. -/
theorem probIncrementPropToForce_def (p f : ℕ → Fin 7 → ℝ) (γ : ℝ) (N : ℕ) :
    ProbIncrementPropToForce p f γ N ↔
      ∀ n ≤ N, ∀ j : Fin 7, j ≠ 0 → p (n + 1) j - p n j = γ * f n j :=
  Iff.rfl

@[simp, grind =]
theorem probIncrementPropToForce_iff (p f : ℕ → Fin 7 → ℝ) (γ : ℝ) (N : ℕ) :
    ProbIncrementPropToForce p f γ N ↔
      ∀ n ≤ N, ∀ j : Fin 7, j ≠ 0 → p (n + 1) j - p n j = γ * f n j :=
  Iff.rfl

/-- Explicit proportionality formula for Theorem 5.2: under Axiom 2,
`F(n) = (τ ^ 2 / ((c * τ) * γ)) • a(n)` for all `n ≤ N`. -/
theorem resultantForce_eq_mass_smul_acceleration (p f : ℕ → Fin 7 → ℝ)
    (hp_nonneg : ∀ n i, 0 ≤ p n i) (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1)
    {c τ γ : ℝ} (hc : 0 < c) (hτ : 0 < τ) (hγ : 0 < γ) {N : ℕ}
    (hax2 : ProbIncrementPropToForce p f γ N) {n : ℕ} (hn : n ≤ N) :
    resultantForce f n =
      (τ ^ 2 / ((c * τ) * γ)) • acceleration p hp_nonneg hp_sum c τ n := by
  have hF : resultantForce f n =
      (1 / γ) • ∑ i : Fin 3,
        ((p (n + 1) (posDir i) - p (n + 1) (negDir i)) -
          (p n (posDir i) - p n (negDir i))) • stdBasis3 i := by
    rw [resultantForce_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]
    congr 1
    have hpos := hax2 n hn (posDir i) (posDir_ne_zero i)
    have hneg := hax2 n hn (negDir i) (negDir_ne_zero i)
    have hdiff :
        (p (n + 1) (posDir i) - p (n + 1) (negDir i)) -
          (p n (posDir i) - p n (negDir i)) =
          γ * (f n (posDir i) - f n (negDir i)) := by
      linarith
    rw [hdiff]
    field_simp [hγ.ne']
  have hva :
      acceleration p hp_nonneg hp_sum c τ n =
        (c / τ) • ∑ i : Fin 3,
          ((p (n + 1) (posDir i) - p (n + 1) (negDir i)) -
            (p n (posDir i) - p n (negDir i))) • stdBasis3 i := by
    rw [acceleration_def, velocity_eq_c_smul p hp_nonneg hp_sum c hτ.ne',
      velocity_eq_c_smul p hp_nonneg hp_sum c hτ.ne', ← smul_sub, smul_smul,
      ← Finset.sum_sub_distrib]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← sub_smul]
  rw [hF, hva, smul_smul]
  congr 1
  field_simp [hc.ne', hτ.ne', hγ.ne']

/-- Analogue of Newton's second law of motion (Theorem 5.2): under Axiom 2 with `c > 0`, `τ > 0`,
and `γ > 0`, there exists a mass constant `β > 0` such that `F(n) = β • a(n)` for all `n ≤ N`. -/
theorem newton_second_law (p f : ℕ → Fin 7 → ℝ)
    (hp_nonneg : ∀ n i, 0 ≤ p n i) (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1)
    {c τ γ : ℝ} (hc : 0 < c) (hτ : 0 < τ) (hγ : 0 < γ) {N : ℕ}
    (hax2 : ProbIncrementPropToForce p f γ N) :
    ∃ β : ℝ, 0 < β ∧ ∀ n ≤ N,
      resultantForce f n = β • acceleration p hp_nonneg hp_sum c τ n := by
  refine ⟨τ ^ 2 / ((c * τ) * γ), div_pos (sq_pos_of_pos hτ) (mul_pos (mul_pos hc hτ) hγ), ?_⟩
  intro n hn
  exact resultantForce_eq_mass_smul_acceleration p f hp_nonneg hp_sum hc hτ hγ hax2 hn

/-! ### Motion under constant forces -/

/-- Under Axiom 2 with constant directional forces `f n j = f₀ j` for `n ≤ N`, the axial
probability difference grows linearly:
`p n (posDir i) - p n (negDir i) = γ * (f₀ (posDir i) - f₀ (negDir i)) * n +
(p 0 (posDir i) - p 0 (negDir i))` for all `n ≤ N` (even `n ≤ N + 1`). -/
theorem netDrift_eq_linear_of_const_force (p f : ℕ → Fin 7 → ℝ) {γ : ℝ} {N : ℕ}
    (hax2 : ProbIncrementPropToForce p f γ N) (f₀ : Fin 7 → ℝ)
    (hf : ∀ n ≤ N, ∀ j : Fin 7, j ≠ 0 → f n j = f₀ j) {n : ℕ} (hn : n ≤ N + 1)
    (i : Fin 3) :
    p n (posDir i) - p n (negDir i) =
      (γ * (f₀ (posDir i) - f₀ (negDir i))) * (n : ℝ) +
        (p 0 (posDir i) - p 0 (negDir i)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk : k ≤ N := Nat.lt_succ_iff.mp hn
    have hpos := hax2 k hk (posDir i) (posDir_ne_zero i)
    have hneg := hax2 k hk (negDir i) (negDir_ne_zero i)
    rw [hf k hk (posDir i) (posDir_ne_zero i)] at hpos
    rw [hf k hk (negDir i) (negDir_ne_zero i)] at hneg
    have hih := ih (Nat.le_trans hk (Nat.le_succ N))
    push_cast
    linarith

/-- Explicit parabolic trajectory formula for Proposition 5.3 with concrete drift vectors
`a = ∑ i, (γ * (f₀ (posDir i) - f₀ (negDir i))) • e_i` and
`b = ∑ i, (p 0 (posDir i) - p 0 (negDir i)) • e_i`. -/
theorem parabolic_motion_of_const_force_explicit (p f : ℕ → Fin 7 → ℝ)
    (hp_nonneg : ∀ n i, 0 ≤ p n i) (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1)
    (c τ : ℝ) {γ : ℝ} {N : ℕ} (hax2 : ProbIncrementPropToForce p f γ N) (f₀ : Fin 7 → ℝ)
    (hf : ∀ n ≤ N, ∀ j : Fin 7, j ≠ 0 → f n j = f₀ j) {n : ℕ} (hn : n ≤ N) :
    let a : EuclideanSpace ℝ (Fin 3) :=
      ∑ i : Fin 3, (γ * (f₀ (posDir i) - f₀ (negDir i))) • stdBasis3 i
    let b : EuclideanSpace ℝ (Fin 3) :=
      ∑ i : Fin 3, (p 0 (posDir i) - p 0 (negDir i)) • stdBasis3 i
    (∫ ω, particleWalk c τ n ω ∂(trajProbMeasure p hp_nonneg hp_sum)) =
      ((c * τ) * (n : ℝ)) • ((((n : ℝ) - 1) / 2) • a + b) := by
  intro a b
  rw [integral_particleWalk_eq_sum]
  have hstep : ∀ k ∈ Finset.range n,
      (∫ ω, stepRV c τ k ω ∂(trajProbMeasure p hp_nonneg hp_sum)) =
        (c * τ) • ((k : ℝ) • a + b) := fun k hk ↦ by
    have hkN : k ≤ N + 1 :=
      (Finset.mem_range.mp hk).le.trans (hn.trans (Nat.le_succ N))
    rw [integral_stepRV_eq_sum]
    congr 1
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [netDrift_eq_linear_of_const_force p f hax2 f₀ hf hkN i, mul_comm _ (k : ℝ), smul_smul,
      ← add_smul]
  rw [Finset.sum_congr rfl hstep, ← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.sum_smul,
    Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ]
  have hnat : (∑ k ∈ Finset.range n, (k : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    clear hstep hn
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [hnat, smul_add, smul_smul, smul_smul, smul_add, smul_smul]
  congr 1
  · congr 1
    ring

/-- Parabolic motion under constant directional forces (Proposition 5.3): if the directional
forces `f n j` are constant over `n ≤ N`, then there exist constant vectors `a, b` in
`EuclideanSpace ℝ (Fin 3)` such that for every `n ≤ N`,
`E[R_n] = (ε * n) • (((n - 1) / 2) • a + b)` where `ε = c * τ`. -/
theorem parabolic_motion_of_const_force (p f : ℕ → Fin 7 → ℝ)
    (hp_nonneg : ∀ n i, 0 ≤ p n i) (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1)
    (c τ : ℝ) {γ : ℝ} {N : ℕ} (hax2 : ProbIncrementPropToForce p f γ N) (f₀ : Fin 7 → ℝ)
    (hf : ∀ n ≤ N, ∀ j : Fin 7, j ≠ 0 → f n j = f₀ j) :
    ∃ a b : EuclideanSpace ℝ (Fin 3), ∀ n ≤ N,
      (∫ ω, particleWalk c τ n ω ∂(trajProbMeasure p hp_nonneg hp_sum)) =
        ((c * τ) * (n : ℝ)) • ((((n : ℝ) - 1) / 2) • a + b) := by
  refine ⟨∑ i : Fin 3, (γ * (f₀ (posDir i) - f₀ (negDir i))) • stdBasis3 i,
    ∑ i : Fin 3, (p 0 (posDir i) - p 0 (negDir i)) • stdBasis3 i, ?_⟩
  intro n hn
  exact parabolic_motion_of_const_force_explicit p f hp_nonneg hp_sum c τ hax2 f₀ hf hn

/-! ### Non-vacuity witness -/

private noncomputable def accTestProb (n : ℕ) (j : Fin 7) : ℝ :=
  let m : ℕ := min n 5
  if j = 0 then 1 / 7 - (m : ℝ) / 100
  else if j = 1 then 1 / 7 + (m : ℝ) / 100
  else 1 / 7

private noncomputable def accTestForce (n : ℕ) (j : Fin 7) : ℝ :=
  if n ≤ 4 ∧ j = 1 then 1 else 0

private lemma accTestProb_nonneg (n : ℕ) (j : Fin 7) : 0 ≤ accTestProb n j := by
  have hm_nonneg : (0 : ℝ) ≤ ((min n 5 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm_le : ((min n 5 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast Nat.min_le_right n 5
  fin_cases j
  · change 0 ≤ 1 / 7 - ((min n 5 : ℕ) : ℝ) / 100
    linarith
  · change 0 ≤ 1 / 7 + ((min n 5 : ℕ) : ℝ) / 100
    linarith
  all_goals
    change (0 : ℝ) ≤ 1 / 7
    norm_num

private lemma accTestProb_sum (n : ℕ) : ∑ j : Fin 7, accTestProb n j = 1 := by
  simp [Fin.sum_univ_seven, accTestProb]
  ring

/-- Non-degenerate concrete witness verifying joint consistency of Axiom 2 (`γ = 1 / 100 > 0`),
Theorem 5.2 (`newton_second_law`), and Proposition 5.3 (`parabolic_motion_of_const_force`) on a
4-step horizon with nonzero constant force and nonzero acceleration. -/
theorem nonVacuity_newtonSecondLaw :
    ∃ (p f : ℕ → Fin 7 → ℝ) (hp_nonneg : ∀ n i, 0 ≤ p n i)
      (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1) (f₀ : Fin 7 → ℝ),
      ProbIncrementPropToForce p f (1 / 100) 4 ∧
      (∀ n ≤ 4, ∀ j : Fin 7, j ≠ 0 → f n j = f₀ j) ∧
      (∀ n ≤ 4, resultantForce f n ≠ 0) ∧
      (∀ n ≤ 4, acceleration p hp_nonneg hp_sum 1 1 n ≠ 0) ∧
      (∃ β : ℝ, 0 < β ∧ ∀ n ≤ 4,
        resultantForce f n = β • acceleration p hp_nonneg hp_sum 1 1 n) ∧
      (∃ a b : EuclideanSpace ℝ (Fin 3), a ≠ 0 ∧ ∀ n ≤ 4,
        (∫ ω, particleWalk 1 1 n ω ∂(trajProbMeasure p hp_nonneg hp_sum)) =
          ((1 * 1) * (n : ℝ)) • ((((n : ℝ) - 1) / 2) • a + b)) := by
  let f₀ : Fin 7 → ℝ := fun j ↦ if j = 1 then 1 else 0
  have hax2 : ProbIncrementPropToForce accTestProb accTestForce (1 / 100) 4 := by
    intro n hn j hj
    have hm1 : min n 5 = n := Nat.min_eq_left (hn.trans (by decide))
    have hm2 : min (n + 1) 5 = n + 1 := Nat.min_eq_left (Nat.succ_le_succ hn)
    fin_cases j
    · exact absurd rfl hj
    · change (1 / 7 + ((min (n + 1) 5 : ℕ) : ℝ) / 100) - (1 / 7 + ((min n 5 : ℕ) : ℝ) / 100) =
          1 / 100 * (if n ≤ 4 ∧ (1 : Fin 7) = 1 then 1 else 0)
      rw [hm1, hm2, ite_eq_left ⟨hn, rfl⟩]
      push_cast
      ring
    all_goals
      simp [accTestProb, accTestForce, hn]
  have hconst : ∀ n ≤ 4, ∀ j : Fin 7, j ≠ 0 → accTestForce n j = f₀ j := by
    intro n hn j _hj
    simp [accTestForce, f₀, hn]
  have hFne : ∀ n ≤ 4, resultantForce accTestForce n ≠ 0 := by
    intro n hn h0
    have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h0
    have hp0 : posDir 0 = 1 := rfl
    have hn0 : negDir 0 = 4 := rfl
    rw [resultantForce_apply, hp0, hn0] at hcoord
    simp [accTestForce, hn] at hcoord
  obtain ⟨β, hβpos, hlaw⟩ := newton_second_law accTestProb accTestForce accTestProb_nonneg
    accTestProb_sum zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 1 / 100) hax2
  have hane : ∀ n ≤ 4, acceleration accTestProb accTestProb_nonneg accTestProb_sum 1 1 n ≠ 0 := by
    intro n hn h0
    have hF0 := hlaw n hn
    rw [h0, smul_zero] at hF0
    exact hFne n hn hF0
  refine ⟨accTestProb, accTestForce, accTestProb_nonneg, accTestProb_sum, f₀, hax2, hconst,
    hFne, hane, ⟨β, hβpos, hlaw⟩, ?_⟩
  let a : EuclideanSpace ℝ (Fin 3) :=
    ∑ i : Fin 3, ((1 / 100 : ℝ) * (f₀ (posDir i) - f₀ (negDir i))) • stdBasis3 i
  let b : EuclideanSpace ℝ (Fin 3) :=
    ∑ i : Fin 3, (accTestProb 0 (posDir i) - accTestProb 0 (negDir i)) • stdBasis3 i
  refine ⟨a, b, ?_, fun n hn ↦ parabolic_motion_of_const_force_explicit accTestProb accTestForce
    accTestProb_nonneg accTestProb_sum 1 1 hax2 f₀ hconst hn⟩
  intro ha0
  have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) ha0
  have hp0 : posDir 0 = 1 := rfl
  have hn0 : negDir 0 = 4 := rfl
  simp only [a, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, stdBasis3_apply,
    Fin.isValue, ite_true, smul_eq_mul, mul_one, PiLp.zero_apply] at hcoord
  rw [hp0, hn0] at hcoord
  simp [f₀] at hcoord

end Papers.arxiv_2203_01390
