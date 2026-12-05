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

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Motion with Constant Velocity (Analogue of Newton's First Law)

This module formalizes Section 4 of `arXiv:2203.01390v1`
(`Ilias12.tex`): Axiom 1 (constant step probabilities under no
force), Axiom 1* (constant directional probability differences under zero resultant force), the
implication from Axiom 1 to Axiom 1*, and the three parts of Theorem 4.1 (`newton_first_law`):
constant velocity over $[0, N\tau]$, linear expected trajectory $E[\mathbf{R}_n] = n\tau\mathbf{v}$,
and vanishing trace variance $Tr(\mathbf{R}_N) \to 0$ as $N \to \infty$ with $N\tau = C$ fixed.

## Main declarations

- `Papers.arxiv_2203_01390.StepProbConstantOn`: Axiom 1 condition that all seven step
  probabilities stay constant on steps $k < N$.
- `Papers.arxiv_2203_01390.NetDriftConstantOn`: Axiom 1* condition that the net axial probability
  differences $p_k(\mathbf{e}_i) - p_k(-\mathbf{e}_i)$ stay constant on steps $k < N$.
- `Papers.arxiv_2203_01390.netDriftConstantOn_of_stepProbConstantOn`: Axiom 1 implies Axiom 1*.
- `Papers.arxiv_2203_01390.velocity_eq_of_netDriftConstantOn`: constant velocity along
  $[0, N\tau]$.
- `Papers.arxiv_2203_01390.integral_particleWalk_eq_of_netDriftConstantOn`: expected linear motion
  $E[\mathbf{R}_n] = (n \tau) \mathbf{v}(0)$ for $n \le N$.
- `Papers.arxiv_2203_01390.tendsto_traceVar_particleWalk_zero`: convergence
  $Tr(\mathbf{R}_N) \to 0$ as $N \to \infty$ with $N\tau = C$ fixed.
- `Papers.arxiv_2203_01390.newton_first_law`: bundled analogue of Newton's first law of motion
  combining parts (1), (2), and (3).
- `Papers.arxiv_2203_01390.nonVacuity_newtonFirstLaw`: non-degenerate concrete witness with
  non-zero velocity and strictly positive pre-limit variance.

## Source correspondence

Formalized from `arXiv:2203.01390v1` (`Ilias12.tex`, Section 4):

- Axiom 1 (lines 709–710): `StepProbConstantOn`, `stepProbConstantOn_def`,
  `stepProbConstantOn_iff`, `stepProbConstantOn_eq_zero`.
- Axiom 1* (lines 718–719): `NetDriftConstantOn`, `netDriftConstantOn_def`,
  `netDriftConstantOn_iff`, `netDriftConstantOn_eq_zero`,
  `netDriftConstantOn_of_stepProbConstantOn`.
-  (lines 724–781): `velocity_eq_of_netDriftConstantOn`,
  `integral_particleWalk_eq_of_netDriftConstantOn`, `traceVar_particleWalk_le_div`,
  `tendsto_traceVar_particleWalk_zero`, `newton_first_law`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2203_01390

/-! ### Axioms 1 and 1* (no force / zero resultant force) -/

/-- Axiom 1 condition on `[0, N * τ]`: for every `n < N` and direction `j : Fin 7`,
`p (n + 1) j = p n j` (no force acting over the interval `[n * τ, (n + 1) * τ]`). -/
def StepProbConstantOn (p : ℕ → Fin 7 → ℝ) (N : ℕ) : Prop :=
  ∀ n < N, ∀ j : Fin 7, p (n + 1) j = p n j

/-- Definitional unfolding of `StepProbConstantOn`. -/
theorem stepProbConstantOn_def (p : ℕ → Fin 7 → ℝ) (N : ℕ) :
    StepProbConstantOn p N ↔ ∀ n < N, ∀ j : Fin 7, p (n + 1) j = p n j :=
  Iff.rfl

@[simp, grind =]
theorem stepProbConstantOn_iff (p : ℕ → Fin 7 → ℝ) (N : ℕ) :
    StepProbConstantOn p N ↔ ∀ n < N, ∀ j : Fin 7, p (n + 1) j = p n j :=
  Iff.rfl

/-- Under `StepProbConstantOn p N`, all step probabilities up to `N` equal those at step `0`. -/
theorem stepProbConstantOn_eq_zero {p : ℕ → Fin 7 → ℝ} {N : ℕ}
    (hp : StepProbConstantOn p N) {n : ℕ} (hn : n ≤ N) (j : Fin 7) :
    p n j = p 0 j := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hk : k < N := Nat.lt_of_succ_le hn
    rw [hp k hk j, ih hk.le]

/-- Axiom 1* condition on `[0, N * τ]`: for every `n < N` and axis `i : Fin 3`,
`p (n + 1) (posDir i) - p (n + 1) (negDir i) = p n (posDir i) - p n (negDir i)` (zero resultant
force over `[n * τ, (n + 1) * τ]`). -/
def NetDriftConstantOn (p : ℕ → Fin 7 → ℝ) (N : ℕ) : Prop :=
  ∀ n < N, ∀ i : Fin 3,
    p (n + 1) (posDir i) - p (n + 1) (negDir i) = p n (posDir i) - p n (negDir i)

/-- Definitional unfolding of `NetDriftConstantOn`. -/
theorem netDriftConstantOn_def (p : ℕ → Fin 7 → ℝ) (N : ℕ) :
    NetDriftConstantOn p N ↔
      ∀ n < N, ∀ i : Fin 3,
        p (n + 1) (posDir i) - p (n + 1) (negDir i) = p n (posDir i) - p n (negDir i) :=
  Iff.rfl

@[simp, grind =]
theorem netDriftConstantOn_iff (p : ℕ → Fin 7 → ℝ) (N : ℕ) :
    NetDriftConstantOn p N ↔
      ∀ n < N, ∀ i : Fin 3,
        p (n + 1) (posDir i) - p (n + 1) (negDir i) = p n (posDir i) - p n (negDir i) :=
  Iff.rfl

/-- Axiom 1 implies Axiom 1*: constant step probabilities imply constant axial probability
differences. -/
theorem netDriftConstantOn_of_stepProbConstantOn {p : ℕ → Fin 7 → ℝ} {N : ℕ}
    (hp : StepProbConstantOn p N) : NetDriftConstantOn p N := fun n hn i ↦ by
  rw [hp n hn (posDir i), hp n hn (negDir i)]

/-- Under `NetDriftConstantOn p N`, axial probability differences at any `n ≤ N` equal those at
step `0`. -/
theorem netDriftConstantOn_eq_zero {p : ℕ → Fin 7 → ℝ} {N : ℕ}
    (hp : NetDriftConstantOn p N) {n : ℕ} (hn : n ≤ N) (i : Fin 3) :
    p n (posDir i) - p n (negDir i) = p 0 (posDir i) - p 0 (negDir i) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hk : k < N := Nat.lt_of_succ_le hn
    rw [hp k hk i, ih hk.le]

/-! ### Analogue of Newton's first law of motion -/

/-- Part (1) of Theorem 4.1: under zero resultant force over `[0, N * τ]` (Axiom 1*), the particle's
velocity `v(n)` is constant and equals `v(0)` for all `n ≤ N`. -/
theorem velocity_eq_of_netDriftConstantOn (p : ℕ → Fin 7 → ℝ)
    (hp_nonneg : ∀ n i, 0 ≤ p n i) (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1)
    {N : ℕ} (hdrift : NetDriftConstantOn p N) (c τ : ℝ) {n : ℕ} (hn : n ≤ N) :
    velocity p hp_nonneg hp_sum c τ n = velocity p hp_nonneg hp_sum c τ 0 := by
  rw [velocity_eq_sum, velocity_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [netDriftConstantOn_eq_zero hdrift hn i]

/-- Part (2) of Theorem 4.1: under zero resultant force over `[0, N * τ]` (Axiom 1*), the expected
position at time `n * τ` is `E[R_n] = (n * τ) • v(0)` for all `n ≤ N`. -/
theorem integral_particleWalk_eq_of_netDriftConstantOn (p : ℕ → Fin 7 → ℝ)
    (hp_nonneg : ∀ n i, 0 ≤ p n i) (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1)
    {N : ℕ} (hdrift : NetDriftConstantOn p N) (c : ℝ) {τ : ℝ} (hτ : τ ≠ 0)
    {n : ℕ} (hn : n ≤ N) :
    (∫ ω, particleWalk c τ n ω ∂(trajProbMeasure p hp_nonneg hp_sum)) =
      ((n : ℝ) * τ) • velocity p hp_nonneg hp_sum c τ 0 := by
  rw [integral_particleWalk_eq_sum]
  have hterm : ∀ k ∈ Finset.range n,
      (∫ ω, stepRV c τ k ω ∂(trajProbMeasure p hp_nonneg hp_sum)) =
        τ • velocity p hp_nonneg hp_sum c τ 0 := fun k hk ↦ by
    have hkn : k ≤ N := (Finset.mem_range.mp hk).le.trans hn
    rw [integral_stepRV_eq_tau_smul_velocity p hp_nonneg hp_sum c hτ k,
      velocity_eq_of_netDriftConstantOn p hp_nonneg hp_sum hdrift c τ hkn]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul]

/-- Explicit variance decay bound for a fixed time horizon `N * τ = C`: for `N > 0`,
`Tr(R_N) ≤ (c * C)^2 / N`. -/
theorem traceVar_particleWalk_le_div (p : ℕ → Fin 7 → ℝ)
    (hp_nonneg : ∀ n i, 0 ≤ p n i) (hp_sum : ∀ n, ∑ i : Fin 7, p n i = 1)
    (c C : ℝ) {N : ℕ} (hN : 0 < N) :
    traceVar (particleWalk c (C / N) N) (trajProbMeasure p hp_nonneg hp_sum) ≤
      (c * C) ^ 2 / (N : ℝ) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  calc
    traceVar (particleWalk c (C / N) N) (trajProbMeasure p hp_nonneg hp_sum)
      ≤ (N : ℝ) * (c * (C / N)) ^ 2 := traceVar_particleWalk_le p hp_nonneg hp_sum c (C / N) N
    _ = (c * C) ^ 2 / (N : ℝ) := by
        field_simp [hN_ne]

/-- Part (3) of Theorem 4.1: as `N → ∞` with `N * τ = C` held fixed (allowing the transition law
`p N` to vary with the time-step refinement `N`), `Tr(R_N) → 0`. -/
theorem tendsto_traceVar_particleWalk_zero (p : ℕ → ℕ → Fin 7 → ℝ)
    (hp_nonneg : ∀ N n i, 0 ≤ p N n i) (hp_sum : ∀ N n, ∑ i : Fin 7, p N n i = 1)
    (c C : ℝ) :
    Tendsto
      (fun N : ℕ ↦
        traceVar (particleWalk c (C / N) N)
          (trajProbMeasure (p N) (hp_nonneg N) (hp_sum N)))
      atTop (𝓝 0) := by
  have hupper : Tendsto (fun N : ℕ ↦ (c * C) ^ 2 / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Eventually.of_forall fun N ↦ traceVar_nonneg _ _
  · filter_upwards [eventually_gt_atTop 0] with N hN
    exact traceVar_particleWalk_le_div (p N) (hp_nonneg N) (hp_sum N) c C hN

/-- Analogue of Newton's first law of motion (Theorem 4.1):
1. Under zero resultant force over `[0, N * τ]` (Axiom 1*), the velocity `v(n)` is constant
   (`= v(0)`) for all `n ≤ N`.
2. For all `n ≤ N`, the expected position satisfies `E[R_n] = (n * τ) • v(0)`.
3. As `N → ∞` with fixed horizon `N * τ = C` and `τ_N = C / N`, `Tr(R_N) → 0`. -/
theorem newton_first_law (p : ℕ → ℕ → Fin 7 → ℝ)
    (hp_nonneg : ∀ N n i, 0 ≤ p N n i) (hp_sum : ∀ N n, ∑ i : Fin 7, p N n i = 1)
    (c C : ℝ) :
    (∀ N, ∀ {τ : ℝ}, NetDriftConstantOn (p N) N →
      ∀ {n : ℕ}, n ≤ N →
        velocity (p N) (hp_nonneg N) (hp_sum N) c τ n =
          velocity (p N) (hp_nonneg N) (hp_sum N) c τ 0) ∧
    (∀ N, ∀ {τ : ℝ}, τ ≠ 0 → NetDriftConstantOn (p N) N →
      ∀ {n : ℕ}, n ≤ N →
        (∫ ω, particleWalk c τ n ω
            ∂(trajProbMeasure (p N) (hp_nonneg N) (hp_sum N))) =
          ((n : ℝ) * τ) • velocity (p N) (hp_nonneg N) (hp_sum N) c τ 0) ∧
    Tendsto
      (fun N : ℕ ↦
        traceVar (particleWalk c (C / N) N)
          (trajProbMeasure (p N) (hp_nonneg N) (hp_sum N)))
      atTop (𝓝 0) :=
  ⟨fun N _τ hdrift _n hn ↦
      velocity_eq_of_netDriftConstantOn (p N) (hp_nonneg N) (hp_sum N) hdrift c _τ hn,
    fun N _τ hτ hdrift _n hn ↦
      integral_particleWalk_eq_of_netDriftConstantOn (p N) (hp_nonneg N) (hp_sum N)
        hdrift c hτ hn,
    tendsto_traceVar_particleWalk_zero p hp_nonneg hp_sum c C⟩

/-! ### Non-vacuity witness -/

private noncomputable def constDriftProb (_N _n : ℕ) (j : Fin 7) : ℝ :=
  if j = 0 then 1 / 2 else if j = 1 then 1 / 2 else 0

private lemma constDriftProb_nonneg (N n : ℕ) (j : Fin 7) : 0 ≤ constDriftProb N n j := by
  fin_cases j <;> simp [constDriftProb]

private lemma constDriftProb_sum (N n : ℕ) : ∑ j : Fin 7, constDriftProb N n j = 1 := by
  simp [Fin.sum_univ_seven, constDriftProb]
  norm_num

/-- Non-degenerate concrete witness verifying joint consistency of `newton_first_law`, Axiom 1,
Axiom 1*, nonzero constant velocity along `e_1`, linear expected trajectory, and positive
pre-limit trace variance decaying to `0` as `N → ∞`. -/
theorem nonVacuity_newtonFirstLaw :
    ∃ (p : ℕ → ℕ → Fin 7 → ℝ) (hp_nonneg : ∀ N n i, 0 ≤ p N n i)
      (hp_sum : ∀ N n, ∑ i : Fin 7, p N n i = 1),
      (∀ N, StepProbConstantOn (p N) N) ∧
      (∀ N, NetDriftConstantOn (p N) N) ∧
      (velocity (p 4) (hp_nonneg 4) (hp_sum 4) 2 (1 / 4) 0 ≠ 0) ∧
      (0 < traceVar (particleWalk 2 (1 / 4) 4)
        (trajProbMeasure (p 4) (hp_nonneg 4) (hp_sum 4))) ∧
      Tendsto
        (fun N : ℕ ↦
          traceVar (particleWalk 2 (1 / N) N)
            (trajProbMeasure (p N) (hp_nonneg N) (hp_sum N)))
        atTop (𝓝 0) := by
  refine ⟨constDriftProb, constDriftProb_nonneg, constDriftProb_sum, ?_, ?_, ?_, ?_, ?_⟩
  · intro N n _hn j
    rfl
  · intro N
    exact netDriftConstantOn_of_stepProbConstantOn fun n _hn j ↦ rfl
  · intro h0
    have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h0
    have hvel := velocity_eq_c_smul (constDriftProb 4) (constDriftProb_nonneg 4)
      (constDriftProb_sum 4) 2 (by norm_num : (1 / 4 : ℝ) ≠ 0) 0
    have hp0 : posDir 0 = 1 := rfl
    have hn0 : negDir 0 = 4 := rfl
    rw [hvel] at hcoord
    simp only [PiLp.smul_apply, Fin.sum_univ_three, PiLp.add_apply, stdBasis3_apply,
      Fin.isValue, ite_true, smul_eq_mul, mul_one, PiLp.zero_apply] at hcoord
    rw [hp0, hn0] at hcoord
    simp [constDriftProb] at hcoord
  · let P := trajProbMeasure (constDriftProb 4) (constDriftProb_nonneg 4) (constDriftProb_sum 4)
    have hwalk : particleWalk 2 (1 / 4) 4 = fun ω ↦ ∑ k ∈ Finset.range 4, stepRV 2 (1 / 4) k ω := by
      ext ω
      rw [particleWalk_def]
    have hsum := traceVar_sum_of_iIndepFun (fun k ↦ memLp_stepRV 2 (1 / 4) k P)
      (iIndepFun_stepRV (constDriftProb 4) (constDriftProb_nonneg 4) (constDriftProb_sum 4)
        2 (1 / 4)) 4
    have hstep_pos : ∀ k : ℕ, 0 < traceVar (stepRV 2 (1 / 4) k) P := fun k ↦ by
      have hdecomp := traceVar_eq_integral_norm_sq_sub (memLp_stepRV 2 (1 / 4) k P)
      have hmean : (∫ ω, stepRV 2 (1 / 4) k ω ∂P) = (1 / 4 : ℝ) • stdBasis3 0 := by
        rw [integral_stepRV_eq_sum (constDriftProb 4) (constDriftProb_nonneg 4)
          (constDriftProb_sum 4) 2 (1 / 4) k]
        have hp0 : posDir 0 = 1 := rfl
        have hp1 : posDir 1 = 2 := rfl
        have hp2 : posDir 2 = 3 := rfl
        have hn0 : negDir 0 = 4 := rfl
        have hn1 : negDir 1 = 5 := rfl
        have hn2 : negDir 2 = 6 := rfl
        ext m
        fin_cases m <;>
          simp only [PiLp.smul_apply, Fin.sum_univ_three, stdBasis3_apply, Fin.isValue,
            smul_eq_mul]
        · rw [hp0, hn0]
          simp [constDriftProb]
          norm_num
        · rw [hp1, hn1]
          simp [constDriftProb]
        · rw [hp2, hn2]
          simp [constDriftProb]
      have hnorm_mean : ‖∫ ω, stepRV 2 (1 / 4) k ω ∂P‖ ^ 2 = 1 / 16 := by
        rw [hmean, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_stdBasis3]
        norm_num
      have hsq : (∫ ω, ‖stepRV 2 (1 / 4) k ω‖ ^ 2 ∂P) = 1 / 8 := by
        let g : Fin 7 → ℝ := fun j ↦ ‖stepVec 2 (1 / 4) j‖ ^ 2
        have hm : Measurable (fun ω : ℕ → Fin 7 ↦ ω k) := measurable_pi_apply k
        have hgm : AEStronglyMeasurable g (P.map (fun ω : ℕ → Fin 7 ↦ ω k)) :=
          (Measurable.of_discrete (f := g)).aestronglyMeasurable
        have hmap :
            (∫ ω, ‖stepRV 2 (1 / 4) k ω‖ ^ 2 ∂P) =
              ∑ j : Fin 7, constDriftProb 4 k j * ‖stepVec 2 (1 / 4) j‖ ^ 2 := by
          change (∫ ω, g (ω k) ∂P) = _
          rw [← integral_map hm.aemeasurable hgm]
          change (∫ j, g j ∂((trajProbMeasure (constDriftProb 4) (constDriftProb_nonneg 4)
            (constDriftProb_sum 4)).map fun ω ↦ ω k)) = _
          rw [trajProbMeasure_def, Measure.infinitePi_map_eval, PMF.integral_eq_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [toReal_stepPMF, smul_eq_mul]
        have h1 : (1 : Fin 7) = posDir 0 := rfl
        have hnorm1 : ‖stepVec 2 (1 / 4) 1‖ ^ 2 = 1 / 4 := by
          rw [h1, stepVec_posDir, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_stdBasis3]
          norm_num
        rw [hmap, Fin.sum_univ_seven]
        simp only [constDriftProb, Fin.isValue, ite_true, Fin.reduceEq, ite_false, zero_mul,
          add_zero]
        rw [hnorm1]
        norm_num
      rw [hdecomp, hsq, hnorm_mean]
      norm_num
    rw [hwalk, hsum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    linarith [hstep_pos 0, hstep_pos 1, hstep_pos 2, hstep_pos 3]
  · exact tendsto_traceVar_particleWalk_zero constDriftProb constDriftProb_nonneg
      constDriftProb_sum 2 1

end Papers.arxiv_2203_01390
