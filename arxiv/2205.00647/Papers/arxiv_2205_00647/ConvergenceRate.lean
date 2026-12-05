module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin Verma, Marcos M. Vasconcelos,
   Urbashi Mitra, Behrouz Touri, "Maximal Dissent: a State-Dependent Way to Agree in Distributed
   Convex Optimization", arXiv:2205.00647, https://arxiv.org/abs/2205.00647. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00647.ProblemAndLyapunov
public import Papers.arxiv_2205_00647.SubgradientConvergence

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence Rate of State-Dependent Distributed Subgradient Methods

This module formalizes Section 6 (`convergence_rate.tex`) of Verma–Vasconcelos–Mitra–Touri
(`arXiv:2205.00647`), proving explicit $O(\ln t / \sqrt{t})$ finite-time convergence rate bounds
for time-averaged mean and per-agent iterates under step size $\alpha(t) = 1 / \sqrt{t}$
(`t ≥ 1`), together with explicit upper bounds on the consensus rate constant
$K = \sqrt{\lambda} / (1 - \sqrt{\lambda})$ for Randomized Gossip, Local Max-Gossip, Global
Max-Gossip, and Load Balancing, using only standard Lean axioms.

## Main declarations

* `rateConst`, `sqrtStepSize`, `stepSum`, `timeAvgMean`, `timeAvgAgent`: rate constant,
  square-root step-size schedule, step-size partial sums, and time-averaged iterates.
* `sum_inv_range_le_one_add_log`, `sum_inv_le_one_add_log`, `sqrt_le_stepSum_sqrtStepSize`,
  `sum_geom_le`: elementary harmonic, square-root, and geometric series bounds.
* `integral_sqrt_lyapunovV_W_le`, `convergence_rate_frobenius_sum`,
  `convergence_rate_consensus_error_sum`, `convergence_rate_consensus_error_avg`:
  accumulated consensus error bounds.
* `convergence_rate_mean_obj`, `convergence_rate_mean_obj_det`,
  `integral_totalObj_timeAvgMean_sub_nonneg`: convergence rate for the time-averaged mean iterate.
* `convergence_rate_agent_obj`, `convergence_rate_agent_obj_det`,
  `integral_totalObj_timeAvgAgent_sub_nonneg`: convergence rate for each agent's time-averaged
  iterate.
* `rateConst_le_of_contraction`, `constantsRate_randomizedGossip_general`,
  `constantsRate_randomizedGossip_of_ge_inv`, `constantsRate_localMaxGossip`,
  `constantsRate_globalMaxGossip`, `constantsRate_loadBalancing`: explicit rate-constant bounds
  for the four averaging schemes.

## Source correspondence

*  (`convergence_rate.tex:17-68`):
  `integral_sqrt_lyapunovV_W_le`, `convergence_rate_frobenius_sum`,
  `convergence_rate_consensus_error_sum`, `convergence_rate_consensus_error_avg`.
*  (`convergence_rate.tex:71-110`):
  `convergence_rate_mean_obj`, `convergence_rate_mean_obj_det`.
*  (`convergence_rate.tex:112-135`):
  `convergence_rate_agent_obj`, `convergence_rate_agent_obj_det`.
*  (`convergence_rate.tex:148-155`):
  `rateConst_le_of_contraction`, `constantsRate_randomizedGossip_general`,
  `constantsRate_randomizedGossip_of_ge_inv`, `constantsRate_localMaxGossip`,
  `constantsRate_globalMaxGossip`, `constantsRate_loadBalancing`.

## Formalization Notes

* In  and
  (`convergence_rate.tex:75,115`), the stated first term writes `‖x̄(0) - w*‖` (exponent `1`),
  whereas the proof (`convergence_rate.tex:83,90,103`) establishes the squared initial distance
  `‖x̄(0) - w*‖ ^ 2` (exponent `2`). `convergence_rate_mean_obj` and `convergence_rate_agent_obj`
  formalize the repaired bound with `∫ ω, ‖meanState (X 0 ω) - wStar‖ ^ 2 ∂μ`.
* In  (`convergence_rate.tex:148-155`), the Load Balancing upper bound
  `(n - 1) ^ 3 * diam(G) ^ 2` omits a factor of `2` (sharp bound `2 * (n - 1) ^ 3 * diam(G) ^ 2`
  from `δ = 1 / (2 * (n - 1) ^ 2)`), and the Randomized Gossip bound `n ^ 2 * (n - 1) * diam(G) ^ 2`
  requires `1 / n ≤ P_*` (general bound `n * (n - 1) * diam(G) ^ 2 / P_*`).
-/

public section

open Filter Finset Matrix MeasureTheory Optimization Set
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2205_00647

/-! ### 1. Elementary Step-Size and Series Bounds -/

section ElementaryBounds

/-- Consensus rate constant `K = √lam / (1 - √lam)` appearing in the convergence rate bounds. -/
noncomputable def rateConst (lam : ℝ) : ℝ :=
  Real.sqrt lam / (1 - Real.sqrt lam)

/-- Definitional expansion of `rateConst`. -/
theorem rateConst_def (lam : ℝ) :
    rateConst lam = Real.sqrt lam / (1 - Real.sqrt lam) := by rfl

/-- For `lam < 1` (in particular `lam ∈ [0, 1)`), the rate constant `rateConst lam` is
nonnegative. -/
theorem rateConst_nonneg {lam : ℝ} (h1 : lam < 1) :
    0 ≤ rateConst lam := by
  rw [rateConst_def]
  have hlt : Real.sqrt lam < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  exact div_nonneg (Real.sqrt_nonneg lam) (by linarith)

/-- Square-root diminishing step-size schedule `α(t) = 1 / √t`. -/
noncomputable def sqrtStepSize (t : ℕ) : ℝ :=
  1 / Real.sqrt (t : ℝ)

/-- Definitional expansion of `sqrtStepSize`. -/
theorem sqrtStepSize_def :
    sqrtStepSize = fun t : ℕ ↦ 1 / Real.sqrt (t : ℝ) := by rfl

/-- Evaluation formula for `sqrtStepSize`. -/
@[simp, grind =]
theorem sqrtStepSize_apply (t : ℕ) :
    sqrtStepSize t = 1 / Real.sqrt (t : ℝ) := by rfl

/-- Partial sum `S(t + 1) = ∑_{k=0}^t α(k + 1)` of step sizes. -/
def stepSum (α : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (t + 1), α (k + 1)

/-- Definitional expansion of `stepSum`. -/
theorem stepSum_def (α : ℕ → ℝ) (t : ℕ) :
    stepSum α t = ∑ k ∈ Finset.range (t + 1), α (k + 1) := by rfl

/-- Step-size weighted time average of the empirical mean state `x̄(k)` over `k = 0, ..., t`. -/
noncomputable def timeAvgMean {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (α : ℕ → ℝ) (X : ℕ → PiLp 2 (fun _ : Fin n ↦ E)) (t : ℕ) : E :=
  (stepSum α t)⁻¹ • ∑ k ∈ Finset.range (t + 1), α (k + 1) • meanState (X k)

/-- Definitional expansion of `timeAvgMean`. -/
theorem timeAvgMean_def {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (α : ℕ → ℝ) (X : ℕ → PiLp 2 (fun _ : Fin n ↦ E)) (t : ℕ) :
    timeAvgMean α X t =
      (stepSum α t)⁻¹ • ∑ k ∈ Finset.range (t + 1), α (k + 1) • meanState (X k) := by rfl

/-- Step-size weighted time average of agent `i`'s estimate `w_i(k + 1)` over `k = 0, ..., t`. -/
noncomputable def timeAvgAgent {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (α : ℕ → ℝ) (W : ℕ → PiLp 2 (fun _ : Fin n ↦ E)) (i : Fin n) (t : ℕ) : E :=
  (stepSum α t)⁻¹ • ∑ k ∈ Finset.range (t + 1), α (k + 1) • W (k + 1) i

/-- Definitional expansion of `timeAvgAgent`. -/
theorem timeAvgAgent_def {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (α : ℕ → ℝ) (W : ℕ → PiLp 2 (fun _ : Fin n ↦ E)) (i : Fin n) (t : ℕ) :
    timeAvgAgent α W i t =
      (stepSum α t)⁻¹ • ∑ k ∈ Finset.range (t + 1), α (k + 1) • W (k + 1) i := by rfl

/-- Elementary harmonic bound on `Finset.range (t + 1)`:
`∑_{k=0}^t 1 / (k + 1) ≤ 1 + log (t + 1)`. -/
theorem sum_inv_range_le_one_add_log (t : ℕ) :
    ∑ k ∈ Finset.range (t + 1), (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 + Real.log ((t : ℝ) + 1) := by
  induction t with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2_pos : (0 : ℝ) < (m : ℝ) + 1 + 1 := by positivity
    have hratio : ((m : ℝ) + 1) / ((m : ℝ) + 1 + 1) = 1 - 1 / ((m : ℝ) + 1 + 1) := by
      field_simp
      ring
    have hexp : ((m : ℝ) + 1) / ((m : ℝ) + 1 + 1) ≤ Real.exp (-(1 / ((m : ℝ) + 1 + 1))) := by
      rw [hratio]
      have h := Real.add_one_le_exp (-(1 / ((m : ℝ) + 1 + 1)))
      linarith
    have hlog_le : Real.log (((m : ℝ) + 1) / ((m : ℝ) + 1 + 1)) ≤ -(1 / ((m : ℝ) + 1 + 1)) := by
      calc Real.log (((m : ℝ) + 1) / ((m : ℝ) + 1 + 1))
          ≤ Real.log (Real.exp (-(1 / ((m : ℝ) + 1 + 1)))) :=
              Real.log_le_log (div_pos hm1_pos hm2_pos) hexp
        _ = -(1 / ((m : ℝ) + 1 + 1)) := Real.log_exp _
    rw [Real.log_div hm1_pos.ne' hm2_pos.ne'] at hlog_le
    linarith

/-- Elementary harmonic bound on `Finset.Icc 1 t`:
`∑_{s=1}^t 1 / s ≤ 1 + log t` for `1 ≤ t`. -/
theorem sum_inv_le_one_add_log {t : ℕ} (ht : 1 ≤ t) :
    ∑ s ∈ Finset.Icc 1 t, (1 : ℝ) / (s : ℝ) ≤ 1 + Real.log (t : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hreindex : ∑ s ∈ Finset.Icc 1 (m + 1), (1 : ℝ) / (s : ℝ) =
      ∑ k ∈ Finset.range (m + 1), (1 : ℝ) / ((k : ℝ) + 1) := by
    refine Finset.sum_nbij (fun s ↦ s - 1) ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_Icc] at hs
      rw [Finset.mem_range]
      omega
    · intro s₁ hs₁ s₂ hs₂ h
      simp only [Finset.mem_coe, Finset.mem_Icc] at hs₁ hs₂
      dsimp only at h
      omega
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by simp⟩
    · intro s hs
      rw [Finset.mem_Icc] at hs
      have hcast : ((s - 1 : ℕ) : ℝ) + 1 = (s : ℝ) := by
        rw [Nat.cast_sub hs.1, Nat.cast_one]
        ring
      rw [hcast]
  rw [hreindex, Nat.cast_add, Nat.cast_one]
  exact sum_inv_range_le_one_add_log m

/-- Lower bound on the partial sum of `α(k) = 1 / √k`: `√(t + 1) ≤ ∑_{k=0}^t 1 / √(k + 1)`. -/
theorem sqrt_le_stepSum_sqrtStepSize (t : ℕ) :
    Real.sqrt ((t : ℝ) + 1) ≤ stepSum sqrtStepSize t := by
  rw [stepSum_def]
  have htp : (0 : ℝ) < Real.sqrt ((t : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hterm : ∀ k ∈ Finset.range (t + 1),
      1 / Real.sqrt ((t : ℝ) + 1) ≤ sqrtStepSize (k + 1) := fun k hk ↦ by
    rw [sqrtStepSize_apply, Nat.cast_add, Nat.cast_one]
    have hkle : (k : ℝ) + 1 ≤ (t : ℝ) + 1 := by
      have hk' : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact_mod_cast Nat.add_le_add_right hk' 1
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt hkle)
  calc Real.sqrt ((t : ℝ) + 1)
      = ((t : ℝ) + 1) * (1 / Real.sqrt ((t : ℝ) + 1)) := by
          field_simp [htp.ne']
          exact Real.sq_sqrt (show (0 : ℝ) ≤ (t : ℝ) + 1 by positivity)
    _ = ∑ _k ∈ Finset.range (t + 1), 1 / Real.sqrt ((t : ℝ) + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    _ ≤ ∑ k ∈ Finset.range (t + 1), sqrtStepSize (k + 1) := Finset.sum_le_sum hterm

/-- Finite geometric series upper bound: `∑_{k=0}^{m-1} r^{k+1} ≤ r / (1 - r)` for `r ∈ [0, 1)`. -/
theorem sum_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, r ^ (k + 1) ≤ r / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  have hid : (1 - r) * ∑ k ∈ Finset.range m, r ^ (k + 1) = r - r ^ (m + 1) := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hle : (1 - r) * ∑ k ∈ Finset.range m, r ^ (k + 1) ≤ r := by
    rw [hid]
    linarith [pow_nonneg hr0 (m + 1)]
  exact (le_div_iff₀ h1r).mpr (by linarith)

end ElementaryBounds

/-! ### 2. Consensus Error Accumulation (`lemma:convergence_rate_x`) -/

section ConsensusErrorRate

private lemma totalSubgradBound_nonneg_of_prob {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Fin n → E → ℝ} {α : ℕ → ℝ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {W X G : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {ℱ : Filtration ℕ mΩ} {L : Fin n → ℝ}
    (hdyn : IsSubgradDynamics f α A W X G ℱ) (hL : BoundedSubgradients f L) :
    (∀ i : Fin n, 0 ≤ L i) ∧ 0 ≤ totalSubgradBound L := by
  have hne : (Set.univ : Set Ω).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    simpa [h] using (measure_univ (μ := μ))
  obtain ⟨ω₀, _⟩ := hne
  have hL_nn : ∀ i : Fin n, 0 ≤ L i := fun i ↦
    (norm_nonneg _).trans ((boundedSubgradients_iff.mp hL) i (W 1 ω₀ i) (G 1 ω₀ i)
      ((isSubgradDynamics_iff.mp hdyn).2.2.2.2.2.2 0 ω₀ i))
  refine ⟨hL_nn, ?_⟩
  rw [totalSubgradBound_def]
  exact Finset.sum_nonneg fun i _ ↦ hL_nn i

private lemma stepSum_eq_sqrtStepSize {α : ℕ → ℝ}
    (hα : ∀ k : ℕ, α (k + 1) = 1 / Real.sqrt ((k : ℝ) + 1)) (t : ℕ) :
    stepSum α t = stepSum sqrtStepSize t := by
  rw [stepSum_def, stepSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hα k, sqrtStepSize_apply, Nat.cast_add, Nat.cast_one]

private lemma sqrt_le_stepSum_of_sqrt {α : ℕ → ℝ}
    (hα : ∀ k : ℕ, α (k + 1) = 1 / Real.sqrt ((k : ℝ) + 1)) (t : ℕ) :
    Real.sqrt ((t : ℝ) + 1) ≤ stepSum α t := by
  rw [stepSum_eq_sqrtStepSize hα]
  exact sqrt_le_stepSum_sqrtStepSize t

private lemma stepSum_pos_of_sqrt {α : ℕ → ℝ}
    (hα : ∀ k : ℕ, α (k + 1) = 1 / Real.sqrt ((k : ℝ) + 1)) (t : ℕ) :
    0 < stepSum α t :=
  lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) (sqrt_le_stepSum_of_sqrt hα t)

/-- Unrolled expectation recursion for the consensus Lyapunov root `√(lyapunovV (W (k + 1)))`
under step size `α (k + 1) = 1 / √(k + 1)`. -/
theorem integral_sqrt_lyapunovV_W_le {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Fin n → E → ℝ} {α : ℕ → ℝ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {W X G : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {ℱ : Filtration ℕ mΩ}
    {L : Fin n → ℝ} {lam : ℝ}
    (hdyn : IsSubgradDynamics f α A W X G ℱ) (hcon : IsContractingWith A X ℱ μ lam)
    (hL : BoundedSubgradients f L)
    (hα : ∀ k : ℕ, α (k + 1) = 1 / Real.sqrt ((k : ℝ) + 1))
    (hX0 : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ) (k : ℕ) :
    ∫ ω, Real.sqrt (lyapunovV (W (k + 1) ω)) ∂μ ≤
      (Real.sqrt lam) ^ (k + 1) * (∫ ω, Real.sqrt (lyapunovV (X 0 ω)) ∂μ) +
        ∑ s ∈ Finset.Icc 1 k,
          (Real.sqrt lam) ^ (k + 1 - s) * (totalSubgradBound L / Real.sqrt (s : ℝ)) := by
  have hα_nn : ∀ t : ℕ, 0 ≤ α (t + 1) := fun t ↦ by
    rw [hα t]; positivity
  induction k with
  | zero =>
    simpa using integral_sqrt_lyapunovV_W_one_le hdyn hcon hL hX0
  | succ m ih =>
    have hstep := integral_sqrt_lyapunovV_W_succ_le hdyn hcon hL hα_nn hX0 m
    have hmul : Real.sqrt lam *
        (∫ ω, Real.sqrt (lyapunovV (W (m + 1) ω)) ∂μ + totalSubgradBound L * α (m + 1)) ≤
        Real.sqrt lam *
          ((Real.sqrt lam) ^ (m + 1) * (∫ ω, Real.sqrt (lyapunovV (X 0 ω)) ∂μ) +
            ∑ s ∈ Finset.Icc 1 m,
              (Real.sqrt lam) ^ (m + 1 - s) * (totalSubgradBound L / Real.sqrt (s : ℝ)) +
            totalSubgradBound L * α (m + 1)) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg lam)
      linarith
    refine hstep.trans (hmul.trans_eq ?_)
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext s
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnotmem, hα m]
    have hsum_eq : Real.sqrt lam *
        ∑ s ∈ Finset.Icc 1 m,
          (Real.sqrt lam) ^ (m + 1 - s) * (totalSubgradBound L / Real.sqrt (s : ℝ)) =
        ∑ s ∈ Finset.Icc 1 m,
          (Real.sqrt lam) ^ (m + 1 + 1 - s) * (totalSubgradBound L / Real.sqrt (s : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsm : s ≤ m := (Finset.mem_Icc.mp hs).2
      have hexp : m + 1 + 1 - s = (m + 1 - s) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    have hlast : Real.sqrt lam * (totalSubgradBound L * (1 / Real.sqrt ((m : ℝ) + 1))) =
        (Real.sqrt lam) ^ (m + 1 + 1 - (m + 1)) *
          (totalSubgradBound L / Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
      have hexp : m + 1 + 1 - (m + 1) = 1 := by omega
      rw [hexp, pow_one, Nat.cast_add, Nat.cast_one]
      ring
    rw [mul_add, mul_add, hsum_eq, hlast]
    have hpow : Real.sqrt lam * ((Real.sqrt lam) ^ (m + 1) *
        ∫ ω, Real.sqrt (lyapunovV (X 0 ω)) ∂μ) =
        (Real.sqrt lam) ^ (m + 1 + 1) * ∫ ω, Real.sqrt (lyapunovV (X 0 ω)) ∂μ := by
      rw [pow_succ]; ring
    rw [hpow]
    ring

/-- Weighted Frobenius consensus error accumulation bound. -/
theorem convergence_rate_frobenius_sum {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Fin n → E → ℝ} {α : ℕ → ℝ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {W X G : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {ℱ : Filtration ℕ mΩ}
    {L : Fin n → ℝ} {lam : ℝ}
    (hdyn : IsSubgradDynamics f α A W X G ℱ) (hcon : IsContractingWith A X ℱ μ lam)
    (hL : BoundedSubgradients f L)
    (hα : ∀ k : ℕ, α (k + 1) = 1 / Real.sqrt ((k : ℝ) + 1))
    (hX0 : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ) {t : ℕ} (ht : 1 ≤ t) :
    ∑ k ∈ Finset.range (t + 1), α (k + 1) * (∫ ω, Real.sqrt (lyapunovV (W (k + 1) ω)) ∂μ) ≤
      rateConst lam * (∫ ω, ‖X 0 ω - centerState (X 0 ω)‖ ∂μ) +
        totalSubgradBound L * rateConst lam * (1 + Real.log (t : ℝ)) := by
  have hc := isContractingWith_iff.mp hcon
  set r : ℝ := Real.sqrt lam
  have hr0 : 0 ≤ r := Real.sqrt_nonneg lam
  have hr1 : r < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith [hc.2.1])
  have hK : rateConst lam = r / (1 - r) := rateConst_def lam
  obtain ⟨_, htb_nn⟩ := totalSubgradBound_nonneg_of_prob μ hdyn hL
  have hX0_eq : ∫ ω, Real.sqrt (lyapunovV (X 0 ω)) ∂μ =
      ∫ ω, ‖X 0 ω - centerState (X 0 ω)‖ ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [lyapunovV_eq_norm_sub_centerState_sq, Real.sqrt_sq (norm_nonneg _)]
  have hsum_le : ∑ k ∈ Finset.range (t + 1),
        α (k + 1) * (∫ ω, Real.sqrt (lyapunovV (W (k + 1) ω)) ∂μ) ≤
      (∑ k ∈ Finset.range (t + 1), α (k + 1) * r ^ (k + 1)) *
        (∫ ω, ‖X 0 ω - centerState (X 0 ω)‖ ∂μ) +
      ∑ k ∈ Finset.range (t + 1), α (k + 1) *
        ∑ s ∈ Finset.Icc 1 k, r ^ (k + 1 - s) * (totalSubgradBound L / Real.sqrt (s : ℝ)) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hαk : 0 ≤ α (k + 1) := by rw [hα k]; positivity
    have hrec := integral_sqrt_lyapunovV_W_le hdyn hcon hL hα hX0 k
    rw [hX0_eq] at hrec
    have hmul := mul_le_mul_of_nonneg_left hrec hαk
    linarith
  have hterm1 : (∑ k ∈ Finset.range (t + 1), α (k + 1) * r ^ (k + 1)) *
        (∫ ω, ‖X 0 ω - centerState (X 0 ω)‖ ∂μ) ≤
      rateConst lam * (∫ ω, ‖X 0 ω - centerState (X 0 ω)‖ ∂μ) := by
    refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ ↦ norm_nonneg _)
    rw [hK]
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (sum_geom_le hr0 hr1 (t + 1))
    have hαle1 : α (k + 1) ≤ 1 := by
      rw [hα k]
      have h1 : (1 : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) :=
        Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) k]))
      exact div_le_one_of_le₀ h1 (by positivity)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hαle1 (pow_nonneg hr0 (k + 1))
  have hterm2 : ∑ k ∈ Finset.range (t + 1), α (k + 1) *
        ∑ s ∈ Finset.Icc 1 k, r ^ (k + 1 - s) * (totalSubgradBound L / Real.sqrt (s : ℝ)) ≤
      totalSubgradBound L * rateConst lam * (1 + Real.log (t : ℝ)) := by
    have hstep1 : ∑ k ∈ Finset.range (t + 1), α (k + 1) *
          ∑ s ∈ Finset.Icc 1 k, r ^ (k + 1 - s) * (totalSubgradBound L / Real.sqrt (s : ℝ)) ≤
        totalSubgradBound L * ∑ k ∈ Finset.range (t + 1),
          ∑ s ∈ Finset.Icc 1 k, r ^ (k + 1 - s) * ((1 : ℝ) / (s : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun s hs ↦ ?_
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      have hsk : s ≤ k := (Finset.mem_Icc.mp hs).2
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsq_le : Real.sqrt (s : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) := by
        refine Real.sqrt_le_sqrt ?_
        have hcast : (s : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hsk
        linarith
      have hprod_le : (s : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) * Real.sqrt (s : ℝ) := by
        calc (s : ℝ) = Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ) :=
              (Real.mul_self_sqrt hs_pos.le).symm
          _ ≤ Real.sqrt ((k : ℝ) + 1) * Real.sqrt (s : ℝ) :=
              mul_le_mul_of_nonneg_right hsq_le (Real.sqrt_nonneg _)
      have hinv : 1 / (Real.sqrt ((k : ℝ) + 1) * Real.sqrt (s : ℝ)) ≤ 1 / (s : ℝ) :=
        one_div_le_one_div_of_le hs_pos hprod_le
      have hlhs : α (k + 1) * (r ^ (k + 1 - s) * (totalSubgradBound L / Real.sqrt (s : ℝ))) =
          totalSubgradBound L * r ^ (k + 1 - s) *
            (1 / (Real.sqrt ((k : ℝ) + 1) * Real.sqrt (s : ℝ))) := by
        rw [hα k]
        ring
      rw [hlhs]
      have hfac_nn : 0 ≤ totalSubgradBound L * r ^ (k + 1 - s) :=
        mul_nonneg htb_nn (pow_nonneg hr0 _)
      calc totalSubgradBound L * r ^ (k + 1 - s) *
              (1 / (Real.sqrt ((k : ℝ) + 1) * Real.sqrt (s : ℝ)))
          ≤ totalSubgradBound L * r ^ (k + 1 - s) * (1 / (s : ℝ)) :=
              mul_le_mul_of_nonneg_left hinv hfac_nn
        _ = totalSubgradBound L * (r ^ (k + 1 - s) * (1 / (s : ℝ))) := by ring
    have hswap : ∑ k ∈ Finset.range (t + 1),
          ∑ s ∈ Finset.Icc 1 k, r ^ (k + 1 - s) * ((1 : ℝ) / (s : ℝ)) =
        ∑ s ∈ Finset.Icc 1 t, ((1 : ℝ) / (s : ℝ)) *
          ∑ k ∈ Finset.Icc s t, r ^ (k + 1 - s) := by
      have h1 : ∀ k ∈ Finset.range (t + 1),
          ∑ s ∈ Finset.Icc 1 k, r ^ (k + 1 - s) * ((1 : ℝ) / (s : ℝ)) =
          ∑ s ∈ Finset.Icc 1 t,
            if s ≤ k then r ^ (k + 1 - s) * ((1 : ℝ) / (s : ℝ)) else 0 := fun k hk ↦ by
        have hkt : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext s
        simp only [Finset.mem_Icc, Finset.mem_filter]
        omega
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      have hst : s ≤ t := (Finset.mem_Icc.mp hs).2
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr ?_ fun k _ ↦ by ring
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    have hinner : ∀ s ∈ Finset.Icc 1 t,
        ∑ k ∈ Finset.Icc s t, r ^ (k + 1 - s) ≤ rateConst lam := fun s hs ↦ by
      have hst : s ≤ t := (Finset.mem_Icc.mp hs).2
      have hreindex : ∑ k ∈ Finset.Icc s t, r ^ (k + 1 - s) =
          ∑ j ∈ Finset.range (t + 1 - s), r ^ (j + 1) := by
        refine Finset.sum_nbij (fun k ↦ k - s) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_Icc] at hk
          rw [Finset.mem_range]
          omega
        · intro k₁ hk₁ k₂ hk₂ h
          simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
          dsimp only at h
          omega
        · intro j hj
          simp only [Finset.mem_coe, Finset.mem_range] at hj
          exact ⟨s + j, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by simp⟩
        · intro k hk
          rw [Finset.mem_Icc] at hk
          have hexp : k + 1 - s = (k - s) + 1 := by omega
          rw [hexp]
      rw [hreindex, hK]
      exact sum_geom_le hr0 hr1 (t + 1 - s)
    have hdouble : ∑ s ∈ Finset.Icc 1 t, ((1 : ℝ) / (s : ℝ)) *
          ∑ k ∈ Finset.Icc s t, r ^ (k + 1 - s) ≤
        rateConst lam * (1 + Real.log (t : ℝ)) := by
      calc ∑ s ∈ Finset.Icc 1 t, ((1 : ℝ) / (s : ℝ)) * ∑ k ∈ Finset.Icc s t, r ^ (k + 1 - s)
          ≤ ∑ s ∈ Finset.Icc 1 t, ((1 : ℝ) / (s : ℝ)) * rateConst lam :=
              Finset.sum_le_sum fun s hs ↦
                mul_le_mul_of_nonneg_left (hinner s hs) (by positivity)
        _ = rateConst lam * ∑ s ∈ Finset.Icc 1 t, (1 : ℝ) / (s : ℝ) := by
              rw [← Finset.sum_mul, mul_comm]
        _ ≤ rateConst lam * (1 + Real.log (t : ℝ)) :=
              mul_le_mul_of_nonneg_left (sum_inv_le_one_add_log ht)
                (rateConst_nonneg hc.2.1)
    calc ∑ k ∈ Finset.range (t + 1), α (k + 1) *
            ∑ s ∈ Finset.Icc 1 k, r ^ (k + 1 - s) * (totalSubgradBound L / Real.sqrt (s : ℝ))
        ≤ totalSubgradBound L * ∑ k ∈ Finset.range (t + 1),
            ∑ s ∈ Finset.Icc 1 k, r ^ (k + 1 - s) * ((1 : ℝ) / (s : ℝ)) := hstep1
      _ = totalSubgradBound L * ∑ s ∈ Finset.Icc 1 t, ((1 : ℝ) / (s : ℝ)) *
            ∑ k ∈ Finset.Icc s t, r ^ (k + 1 - s) := by rw [hswap]
      _ ≤ totalSubgradBound L * (rateConst lam * (1 + Real.log (t : ℝ))) :=
            mul_le_mul_of_nonneg_left hdouble htb_nn
      _ = totalSubgradBound L * rateConst lam * (1 + Real.log (t : ℝ)) := by ring
  linarith

/-- **Lemma `lemma:convergence_rate_x` (first inequality)**: weighted sum of per-agent consensus
deviations bounded by `K * 𝔼[‖X(0) - X̄(0)‖_F] + L * K * (1 + ln t)`. -/
theorem convergence_rate_consensus_error_sum {n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Fin n → E → ℝ} {α : ℕ → ℝ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {W X G : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {ℱ : Filtration ℕ mΩ}
    {L : Fin n → ℝ} {lam : ℝ}
    (hdyn : IsSubgradDynamics f α A W X G ℱ) (hcon : IsContractingWith A X ℱ μ lam)
    (hL : BoundedSubgradients f L)
    (hα : ∀ k : ℕ, α (k + 1) = 1 / Real.sqrt ((k : ℝ) + 1))
    (hX0 : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ) {t : ℕ} (ht : 1 ≤ t) :
    (1 / Real.sqrt (n : ℝ)) *
        ∑ k ∈ Finset.range (t + 1), α (k + 1) *
          ∑ i : Fin n, ∫ ω, ‖W (k + 1) ω i - meanState (W (k + 1) ω)‖ ∂μ ≤
      rateConst lam * (∫ ω, ‖X 0 ω - centerState (X 0 ω)‖ ∂μ) +
        totalSubgradBound L * rateConst lam * (1 + Real.log (t : ℝ)) := by
  have hd := isSubgradDynamics_iff.mp hdyn
  have hsqn_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))
  have hterm : ∀ k : ℕ,
      ∑ i : Fin n, ∫ ω, ‖W (k + 1) ω i - meanState (W (k + 1) ω)‖ ∂μ ≤
        Real.sqrt (n : ℝ) * ∫ ω, Real.sqrt (lyapunovV (W (k + 1) ω)) ∂μ := fun k ↦ by
    have hmean_eq : ∀ ω, meanState (W (k + 1) ω) = meanState (X k ω) := fun ω ↦ by
      rw [hd.2.2.2.2.1 k ω, meanState_gossipAction_of_doublyStochastic (hd.2.2.2.1 k ω)]
    have hint : ∀ i : Fin n, Integrable (fun ω ↦ ‖W (k + 1) ω i - meanState (W (k + 1) ω)‖) μ :=
      fun i ↦ (integrable_norm_W_sub_meanState hdyn hL hX0 i k).congr
        (Eventually.of_forall fun ω ↦ by dsimp only; rw [hmean_eq ω])
    rw [← integral_finsetSum Finset.univ (fun i _ ↦ hint i), ← integral_const_mul]
    refine integral_mono (integrable_finsetSum Finset.univ fun i _ ↦ hint i)
      ((integrable_sqrt_lyapunovV_W hdyn hL hX0 k).const_mul _) fun ω ↦ ?_
    exact sum_norm_sub_meanState_le_sqrt_mul_sqrt_lyapunovV (W (k + 1) ω)
  have hle : (1 / Real.sqrt (n : ℝ)) *
        ∑ k ∈ Finset.range (t + 1), α (k + 1) *
          ∑ i : Fin n, ∫ ω, ‖W (k + 1) ω i - meanState (W (k + 1) ω)‖ ∂μ ≤
      ∑ k ∈ Finset.range (t + 1), α (k + 1) * (∫ ω, Real.sqrt (lyapunovV (W (k + 1) ω)) ∂μ) := by
    calc (1 / Real.sqrt (n : ℝ)) *
            ∑ k ∈ Finset.range (t + 1), α (k + 1) *
              ∑ i : Fin n, ∫ ω, ‖W (k + 1) ω i - meanState (W (k + 1) ω)‖ ∂μ
        ≤ (1 / Real.sqrt (n : ℝ)) *
            ∑ k ∈ Finset.range (t + 1), α (k + 1) *
              (Real.sqrt (n : ℝ) * ∫ ω, Real.sqrt (lyapunovV (W (k + 1) ω)) ∂μ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
            exact mul_le_mul_of_nonneg_left (hterm k) (by rw [hα k]; positivity)
      _ = ∑ k ∈ Finset.range (t + 1), α (k + 1) *
            (∫ ω, Real.sqrt (lyapunovV (W (k + 1) ω)) ∂μ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            field_simp [hsqn_pos.ne']
  exact hle.trans (convergence_rate_frobenius_sum hdyn hcon hL hα hX0 ht)

/-- **Lemma `lemma:convergence_rate_x` (second inequality)**: time-averaged per-agent consensus
deviations decay at rate `O((1 + ln t) / √(t + 1))`. -/
theorem convergence_rate_consensus_error_avg {n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Fin n → E → ℝ} {α : ℕ → ℝ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {W X G : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {ℱ : Filtration ℕ mΩ}
    {L : Fin n → ℝ} {lam : ℝ}
    (hdyn : IsSubgradDynamics f α A W X G ℱ) (hcon : IsContractingWith A X ℱ μ lam)
    (hL : BoundedSubgradients f L)
    (hα : ∀ k : ℕ, α (k + 1) = 1 / Real.sqrt ((k : ℝ) + 1))
    (hX0 : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ) {t : ℕ} (ht : 1 ≤ t) :
    (1 / stepSum α t) *
        ∑ k ∈ Finset.range (t + 1), α (k + 1) *
          ∑ i : Fin n, (1 / Real.sqrt (n : ℝ)) *
            ∫ ω, ‖W (k + 1) ω i - meanState (W (k + 1) ω)‖ ∂μ ≤
      (1 / Real.sqrt ((t : ℝ) + 1)) *
        (rateConst lam * (∫ ω, ‖X 0 ω - centerState (X 0 ω)‖ ∂μ) +
          totalSubgradBound L * rateConst lam * (1 + Real.log (t : ℝ))) := by
  have hc := isContractingWith_iff.mp hcon
  obtain ⟨_, htb_nn⟩ := totalSubgradBound_nonneg_of_prob μ hdyn hL
  have hpull : ∑ k ∈ Finset.range (t + 1), α (k + 1) *
        ∑ i : Fin n, (1 / Real.sqrt (n : ℝ)) *
          ∫ ω, ‖W (k + 1) ω i - meanState (W (k + 1) ω)‖ ∂μ =
      (1 / Real.sqrt (n : ℝ)) *
        ∑ k ∈ Finset.range (t + 1), α (k + 1) *
          ∑ i : Fin n, ∫ ω, ‖W (k + 1) ω i - meanState (W (k + 1) ω)‖ ∂μ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum]
    ring
  rw [hpull]
  have hS_ge : Real.sqrt ((t : ℝ) + 1) ≤ stepSum α t := sqrt_le_stepSum_of_sqrt hα t
  have hS_pos : 0 < stepSum α t := stepSum_pos_of_sqrt hα t
  have hinv_le : 1 / stepSum α t ≤ 1 / Real.sqrt ((t : ℝ) + 1) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) hS_ge
  have hlog_nn : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast ht)
  have hrhs_nn : 0 ≤ rateConst lam * (∫ ω, ‖X 0 ω - centerState (X 0 ω)‖ ∂μ) +
      totalSubgradBound L * rateConst lam * (1 + Real.log (t : ℝ)) :=
    add_nonneg (mul_nonneg (rateConst_nonneg hc.2.1) (integral_nonneg fun _ ↦ norm_nonneg _))
      (mul_nonneg (mul_nonneg htb_nn (rateConst_nonneg hc.2.1)) (by linarith))
  calc (1 / stepSum α t) * ((1 / Real.sqrt (n : ℝ)) *
          ∑ k ∈ Finset.range (t + 1), α (k + 1) *
            ∑ i : Fin n, ∫ ω, ‖W (k + 1) ω i - meanState (W (k + 1) ω)‖ ∂μ)
      ≤ (1 / stepSum α t) * (rateConst lam * (∫ ω, ‖X 0 ω - centerState (X 0 ω)‖ ∂μ) +
          totalSubgradBound L * rateConst lam * (1 + Real.log (t : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (convergence_rate_consensus_error_sum hdyn hcon hL hα hX0 ht) (by positivity)
    _ ≤ (1 / Real.sqrt ((t : ℝ) + 1)) *
          (rateConst lam * (∫ ω, ‖X 0 ω - centerState (X 0 ω)‖ ∂μ) +
            totalSubgradBound L * rateConst lam * (1 + Real.log (t : ℝ))) :=
        mul_le_mul_of_nonneg_right hinv_le hrhs_nn

end ConsensusErrorRate

/-! ### 3. Convergence Rate of Time-Averaged Mean Iterate (`lemma:converge_f_xbar`) -/

section MeanObjRate

private lemma integrable_totalObj_timeAvgMean {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Fin n → E → ℝ} {α : ℕ → ℝ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {W X G : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {ℱ : Filtration ℕ mΩ} {L : Fin n → ℝ}
    (hdyn : IsSubgradDynamics f α A W X G ℱ)
    (hf : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i)) (hL : BoundedSubgradients f L)
    (hα : ∀ k : ℕ, α (k + 1) = 1 / Real.sqrt ((k : ℝ) + 1))
    (hX0 : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ) (v : E) (t : ℕ) :
    Integrable (fun ω ↦ totalObj f (timeAvgMean α (fun k ↦ X k ω) t) - totalObj f v) μ := by
  have hS_pos : 0 < stepSum α t := stepSum_pos_of_sqrt hα t
  have hsm_avg : StronglyMeasurable (fun ω ↦ timeAvgMean α (fun k ↦ X k ω) t) := by
    have hfun : (fun ω ↦ timeAvgMean α (fun k ↦ X k ω) t) =
        fun ω ↦ (stepSum α t)⁻¹ • ∑ k ∈ Finset.range (t + 1), α (k + 1) • meanState (X k ω) :=
      funext fun ω ↦ timeAvgMean_def α (fun k ↦ X k ω) t
    rw [hfun]
    refine StronglyMeasurable.const_smul ?_ _
    exact Finset.stronglyMeasurable_fun_sum (Finset.range (t + 1)) fun k _ ↦
      ((stronglyMeasurable_meanState_X hdyn k).mono (ℱ.le k)).const_smul (α (k + 1))
  have haesm : AEStronglyMeasurable
      (fun ω ↦ totalObj f (timeAvgMean α (fun k ↦ X k ω) t) - totalObj f v) μ :=
    (((continuous_totalObj_of_boundedSubgradients hf hL).sub
      continuous_const).comp_stronglyMeasurable hsm_avg).aestronglyMeasurable
  have htb_nn : 0 ≤ totalSubgradBound L := (totalSubgradBound_nonneg_of_prob μ hdyn hL).2
  let dom : Ω → ℝ := fun ω ↦ totalSubgradBound L * ((stepSum α t)⁻¹ *
    ∑ k ∈ Finset.range (t + 1), α (k + 1) * (1 + ‖meanState (X k ω) - v‖ ^ 2))
  have hdom_int : Integrable dom μ := by
    refine ((integrable_finsetSum (Finset.range (t + 1)) fun k _ ↦ ?_).const_mul _).const_mul _
    exact ((integrable_const (1 : ℝ)).add (integrable_norm_meanState_sub_sq hdyn hL hX0 v k)
      ).const_mul (α (k + 1))
  refine hdom_int.mono' haesm (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hlip := abs_totalObj_sub_le_of_boundedSubgradients hf hL
    (timeAvgMean α (fun k ↦ X k ω) t) v
  have hdiff : timeAvgMean α (fun k ↦ X k ω) t - v =
      (stepSum α t)⁻¹ • ∑ k ∈ Finset.range (t + 1), α (k + 1) • (meanState (X k ω) - v) := by
    rw [timeAvgMean_def]
    have hv : v = (stepSum α t)⁻¹ • (stepSum α t • v) := by
      rw [smul_smul, inv_mul_cancel₀ hS_pos.ne', one_smul]
    conv_lhs => rw [hv]
    rw [← smul_sub, stepSum_def, Finset.sum_smul, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
  have hnorm : ‖timeAvgMean α (fun k ↦ X k ω) t - v‖ ≤
      (stepSum α t)⁻¹ * ∑ k ∈ Finset.range (t + 1),
        α (k + 1) * (1 + ‖meanState (X k ω) - v‖ ^ 2) := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hS_pos.le)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hS_pos.le)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    have hαk : 0 ≤ α (k + 1) := by rw [hα k]; positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hαk]
    refine mul_le_mul_of_nonneg_left ?_ hαk
    nlinarith [sq_nonneg (‖meanState (X k ω) - v‖ - 1)]
  exact hlip.trans (mul_le_mul_of_nonneg_left hnorm htb_nn)

private lemma totalObj_timeAvgMean_sub_le {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : Fin n → E → ℝ}
    (hf : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i)) {α : ℕ → ℝ}
    (hα : ∀ k : ℕ, α (k + 1) = 1 / Real.sqrt ((k : ℝ) + 1))
    (X : ℕ → PiLp 2 (fun _ : Fin n ↦ E)) (v : E) (t : ℕ) :
    totalObj f (timeAvgMean α X t) - totalObj f v ≤
      ∑ k ∈ Finset.range (t + 1),
        (α (k + 1) / stepSum α t) * (totalObj f (meanState (X k)) - totalObj f v) := by
  have hS_pos : 0 < stepSum α t := stepSum_pos_of_sqrt hα t
  let w : ℕ → ℝ := fun k ↦ α (k + 1) / stepSum α t
  have hw_nn : ∀ k ∈ Finset.range (t + 1), 0 ≤ w k := fun k _ ↦
    div_nonneg (by rw [hα k]; positivity) hS_pos.le
  have hw_sum : ∑ k ∈ Finset.range (t + 1), w k = 1 := by
    dsimp [w]
    rw [← Finset.sum_div, ← stepSum_def, div_self hS_pos.ne']
  have havg : timeAvgMean α X t = ∑ k ∈ Finset.range (t + 1), w k • meanState (X k) := by
    rw [timeAvgMean_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul]
    congr 1
    dsimp [w]
    ring
  have hjensen := (convexOn_totalObj hf).map_sum_le hw_nn hw_sum
    (fun k _ ↦ Set.mem_univ (meanState (X k)))
  rw [← havg] at hjensen
  have hv_sum : totalObj f v = ∑ k ∈ Finset.range (t + 1), w k * totalObj f v := by
    rw [← Finset.sum_mul, hw_sum, one_mul]
  calc totalObj f (timeAvgMean α X t) - totalObj f v
      ≤ (∑ k ∈ Finset.range (t + 1), w k * totalObj f (meanState (X k))) -
          ∑ k ∈ Finset.range (t + 1), w k * totalObj f v := by
            rw [← hv_sum]
            simpa only [smul_eq_mul] using sub_le_sub_right hjensen (totalObj f v)
    _ = ∑ k ∈ Finset.range (t + 1), w k * (totalObj f (meanState (X k)) - totalObj f v) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Lemma `lemma:converge_f_xbar`** (repaired with squared initial mean distance
`‖meanState (X 0 ω) - wStar‖ ^ 2`): expected objective suboptimality of the time-averaged mean
iterate decays at rate `O(ln t / √(t + 1))`. Holds for every reference point `wStar : E`, and in
particular for any `wStar ∈ optSet f`. -/
theorem convergence_rate_mean_obj {n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Fin n → E → ℝ} {α : ℕ → ℝ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {W X G : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {ℱ : Filtration ℕ mΩ}
    {L : Fin n → ℝ} {lam : ℝ}
    (hdyn : IsSubgradDynamics f α A W X G ℱ) (hcon : IsContractingWith A X ℱ μ lam)
    (hf : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i)) (hL : BoundedSubgradients f L)
    (hα : ∀ k : ℕ, α (k + 1) = 1 / Real.sqrt ((k : ℝ) + 1))
    (hX0 : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ) (wStar : E) {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, (totalObj f (timeAvgMean α (fun k ↦ X k ω) t) - totalObj f wStar) ∂μ ≤
      (n : ℝ) / 2 * ((∫ ω, ‖meanState (X 0 ω) - wStar‖ ^ 2 ∂μ) / Real.sqrt ((t : ℝ) + 1)) +
        totalSubgradBound L ^ 2 * (1 + Real.log ((t : ℝ) + 1)) /
          (2 * (n : ℝ) * Real.sqrt ((t : ℝ) + 1)) +
        2 * totalSubgradBound L * Real.sqrt (n : ℝ) * rateConst lam /
          Real.sqrt ((t : ℝ) + 1) * (∫ ω, ‖X 0 ω - centerState (X 0 ω)‖ ∂μ) +
        2 * totalSubgradBound L ^ 2 * rateConst lam * Real.sqrt (n : ℝ) *
          ((1 + Real.log (t : ℝ)) / Real.sqrt ((t : ℝ) + 1)) := by
  have hd := isSubgradDynamics_iff.mp hdyn
  have hα_nn : ∀ k : ℕ, 0 ≤ α (k + 1) := fun k ↦ by rw [hα k]; positivity
  obtain ⟨hL_nn, htb_nn⟩ := totalSubgradBound_nonneg_of_prob μ hdyn hL
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hsqn_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hS_ge : Real.sqrt ((t : ℝ) + 1) ≤ stepSum α t := sqrt_le_stepSum_of_sqrt hα t
  have hS_pos : 0 < stepSum α t := stepSum_pos_of_sqrt hα t
  have hsqt_pos : (0 : ℝ) < Real.sqrt ((t : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hstep : ∀ k : ℕ,
      α (k + 1) * (2 / (n : ℝ)) *
          ∫ ω, (totalObj f (meanState (X k ω)) - totalObj f wStar) ∂μ ≤
        (∫ ω, ‖meanState (X k ω) - wStar‖ ^ 2 ∂μ -
            ∫ ω, ‖meanState (X (k + 1) ω) - wStar‖ ^ 2 ∂μ) +
          α (k + 1) * (4 / (n : ℝ)) * totalSubgradBound L *
            ∑ i : Fin n, ∫ ω, ‖W (k + 1) ω i - meanState (W (k + 1) ω)‖ ∂μ +
          α (k + 1) ^ 2 * (totalSubgradBound L ^ 2 / (n : ℝ) ^ 2) := by
    intro k
    have hdec := iterate_decomp hdyn hf hL hα_nn hX0 wStar k
    have hint1 : Integrable (fun ω ↦ ‖meanState (X k ω) - wStar‖ ^ 2) μ :=
      integrable_norm_meanState_sub_sq hdyn hL hX0 wStar k
    have hint2 : Integrable (fun ω ↦ α (k + 1) * (2 / (n : ℝ)) *
        (totalObj f (meanState (X k ω)) - totalObj f wStar)) μ :=
      ((integrable_totalObj_meanState hdyn hf hL hX0 k).sub (integrable_const _)).const_mul _
    have hint3_i : ∀ i : Fin n, Integrable (fun ω ↦ L i *
        μ[fun ω' ↦ ‖W (k + 1) ω' i - meanState (X k ω')‖ | ℱ k] ω) μ :=
      fun i ↦ integrable_condExp.const_mul (L i)
    have hint3 : Integrable (fun ω ↦ α (k + 1) * (4 / (n : ℝ)) *
        ∑ i : Fin n, L i * μ[fun ω' ↦ ‖W (k + 1) ω' i - meanState (X k ω')‖ | ℱ k] ω) μ :=
      (integrable_finsetSum Finset.univ fun i _ ↦ hint3_i i).const_mul _
    have hint12 : Integrable (fun ω ↦ ‖meanState (X k ω) - wStar‖ ^ 2 -
        α (k + 1) * (2 / (n : ℝ)) * (totalObj f (meanState (X k ω)) - totalObj f wStar)) μ :=
      hint1.sub hint2
    have hint123 : Integrable (fun ω ↦ ‖meanState (X k ω) - wStar‖ ^ 2 -
        α (k + 1) * (2 / (n : ℝ)) * (totalObj f (meanState (X k ω)) - totalObj f wStar) +
        α (k + 1) * (4 / (n : ℝ)) *
          ∑ i : Fin n, L i * μ[fun ω' ↦ ‖W (k + 1) ω' i - meanState (X k ω')‖ | ℱ k] ω) μ :=
      hint12.add hint3
    have hint_rhs : Integrable (fun ω ↦ ‖meanState (X k ω) - wStar‖ ^ 2 -
        α (k + 1) * (2 / (n : ℝ)) * (totalObj f (meanState (X k ω)) - totalObj f wStar) +
        α (k + 1) * (4 / (n : ℝ)) *
          ∑ i : Fin n, L i * μ[fun ω' ↦ ‖W (k + 1) ω' i - meanState (X k ω')‖ | ℱ k] ω +
        α (k + 1) ^ 2 * (totalSubgradBound L ^ 2 / (n : ℝ) ^ 2)) μ :=
      hint123.add (integrable_const _)
    have hint_ineq := integral_mono_ae integrable_condExp hint_rhs hdec
    rw [integral_condExp (ℱ.le k), integral_add hint123 (integrable_const _),
      integral_add hint12 hint3, integral_sub hint1 hint2, integral_const_mul,
      integral_const_mul, integral_finsetSum Finset.univ (fun i _ ↦ hint3_i i),
      integral_const] at hint_ineq
    have hce_sum : ∑ i : Fin n,
          ∫ ω, L i * μ[fun ω' ↦ ‖W (k + 1) ω' i - meanState (X k ω')‖ | ℱ k] ω ∂μ ≤
        totalSubgradBound L * ∑ i : Fin n,
          ∫ ω, ‖W (k + 1) ω i - meanState (W (k + 1) ω)‖ ∂μ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [integral_const_mul, integral_condExp (ℱ.le k)]
      have hmean_eq : (fun ω ↦ ‖W (k + 1) ω i - meanState (X k ω)‖) =
          fun ω ↦ ‖W (k + 1) ω i - meanState (W (k + 1) ω)‖ := by
        ext ω
        rw [hd.2.2.2.2.1 k ω, meanState_gossipAction_of_doublyStochastic (hd.2.2.2.1 k ω)]
      rw [hmean_eq]
      exact mul_le_mul_of_nonneg_right (le_totalSubgradBound hL_nn i)
        (integral_nonneg fun _ ↦ norm_nonneg _)
    have hmul3 : α (k + 1) * (4 / (n : ℝ)) *
          ∑ i : Fin n, ∫ ω, L i *
            μ[fun ω' ↦ ‖W (k + 1) ω' i - meanState (X k ω')‖ | ℱ k] ω ∂μ ≤
        α (k + 1) * (4 / (n : ℝ)) * totalSubgradBound L *
          ∑ i : Fin n, ∫ ω, ‖W (k + 1) ω i - meanState (W (k + 1) ω)‖ ∂μ := by
      rw [mul_assoc (α (k + 1) * (4 / (n : ℝ)))]
      exact mul_le_mul_of_nonneg_left hce_sum (mul_nonneg (hα_nn k) (by positivity))
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hint_ineq
    linarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range (t + 1)) ↦ hstep k
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have htel : ∑ k ∈ Finset.range (t + 1),
        (∫ ω, ‖meanState (X k ω) - wStar‖ ^ 2 ∂μ -
          ∫ ω, ‖meanState (X (k + 1) ω) - wStar‖ ^ 2 ∂μ) ≤
      ∫ ω, ‖meanState (X 0 ω) - wStar‖ ^ 2 ∂μ := by
    have heq : ∑ k ∈ Finset.range (t + 1),
          (∫ ω, ‖meanState (X k ω) - wStar‖ ^ 2 ∂μ -
            ∫ ω, ‖meanState (X (k + 1) ω) - wStar‖ ^ 2 ∂μ) =
        ∫ ω, ‖meanState (X 0 ω) - wStar‖ ^ 2 ∂μ -
          ∫ ω, ‖meanState (X (t + 1) ω) - wStar‖ ^ 2 ∂μ := by
      simpa using Finset.sum_range_sub' (fun k ↦ ∫ ω, ‖meanState (X k ω) - wStar‖ ^ 2 ∂μ) (t + 1)
    rw [heq]
    linarith [integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖meanState (X (t + 1) ω) - wStar‖]
  have hcomb : ∑ k ∈ Finset.range (t + 1),
        (α (k + 1) / stepSum α t) *
          ∫ ω, (totalObj f (meanState (X k ω)) - totalObj f wStar) ∂μ ≤
      (n : ℝ) / (2 * stepSum α t) * (∫ ω, ‖meanState (X 0 ω) - wStar‖ ^ 2 ∂μ) +
        2 * totalSubgradBound L * Real.sqrt (n : ℝ) *
          ((1 / stepSum α t) * ∑ k ∈ Finset.range (t + 1), α (k + 1) *
            ∑ i : Fin n, (1 / Real.sqrt (n : ℝ)) *
              ∫ ω, ‖W (k + 1) ω i - meanState (W (k + 1) ω)‖ ∂μ) +
        totalSubgradBound L ^ 2 / (2 * (n : ℝ) * stepSum α t) *
          ∑ k ∈ Finset.range (t + 1), α (k + 1) ^ 2 := by
    have hfac_nn : 0 ≤ (n : ℝ) / (2 * stepSum α t) := by positivity
    have hsum_tel : ∑ k ∈ Finset.range (t + 1), α (k + 1) * (2 / (n : ℝ)) *
          ∫ ω, (totalObj f (meanState (X k ω)) - totalObj f wStar) ∂μ ≤
        (∫ ω, ‖meanState (X 0 ω) - wStar‖ ^ 2 ∂μ) +
          ∑ k ∈ Finset.range (t + 1), α (k + 1) * (4 / (n : ℝ)) * totalSubgradBound L *
            ∑ i : Fin n, ∫ ω, ‖W (k + 1) ω i - meanState (W (k + 1) ω)‖ ∂μ +
          ∑ k ∈ Finset.range (t + 1), α (k + 1) ^ 2 * (totalSubgradBound L ^ 2 / (n : ℝ) ^ 2) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_tel hfac_nn
    have hlhs : (n : ℝ) / (2 * stepSum α t) *
          ∑ k ∈ Finset.range (t + 1), α (k + 1) * (2 / (n : ℝ)) *
            ∫ ω, (totalObj f (meanState (X k ω)) - totalObj f wStar) ∂μ =
        ∑ k ∈ Finset.range (t + 1), (α (k + 1) / stepSum α t) *
          ∫ ω, (totalObj f (meanState (X k ω)) - totalObj f wStar) ∂μ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      field_simp [hn_pos.ne', hS_pos.ne']
    have hrhs2 : (n : ℝ) / (2 * stepSum α t) *
          ∑ k ∈ Finset.range (t + 1), α (k + 1) * (4 / (n : ℝ)) * totalSubgradBound L *
            ∑ i : Fin n, ∫ ω, ‖W (k + 1) ω i - meanState (W (k + 1) ω)‖ ∂μ =
        2 * totalSubgradBound L * Real.sqrt (n : ℝ) *
          ((1 / stepSum α t) * ∑ k ∈ Finset.range (t + 1), α (k + 1) *
            ∑ i : Fin n, (1 / Real.sqrt (n : ℝ)) *
              ∫ ω, ‖W (k + 1) ω i - meanState (W (k + 1) ω)‖ ∂μ) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.mul_sum]
      field_simp [hn_pos.ne', hS_pos.ne', hsqn_pos.ne']
      ring
    have hrhs3 : (n : ℝ) / (2 * stepSum α t) *
          ∑ k ∈ Finset.range (t + 1), α (k + 1) ^ 2 * (totalSubgradBound L ^ 2 / (n : ℝ) ^ 2) =
        totalSubgradBound L ^ 2 / (2 * (n : ℝ) * stepSum α t) *
          ∑ k ∈ Finset.range (t + 1), α (k + 1) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      field_simp [hn_pos.ne', hS_pos.ne']
    rw [hlhs, mul_add, mul_add, hrhs2, hrhs3] at hmul
    exact hmul
  have hp1 : (n : ℝ) / (2 * stepSum α t) * (∫ ω, ‖meanState (X 0 ω) - wStar‖ ^ 2 ∂μ) ≤
      (n : ℝ) / 2 * ((∫ ω, ‖meanState (X 0 ω) - wStar‖ ^ 2 ∂μ) / Real.sqrt ((t : ℝ) + 1)) := by
    have hnn : 0 ≤ ∫ ω, ‖meanState (X 0 ω) - wStar‖ ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hdiv : (∫ ω, ‖meanState (X 0 ω) - wStar‖ ^ 2 ∂μ) / stepSum α t ≤
        (∫ ω, ‖meanState (X 0 ω) - wStar‖ ^ 2 ∂μ) / Real.sqrt ((t : ℝ) + 1) :=
      div_le_div_of_nonneg_left hnn hsqt_pos hS_ge
    have heq : (n : ℝ) / (2 * stepSum α t) * (∫ ω, ‖meanState (X 0 ω) - wStar‖ ^ 2 ∂μ) =
        (n : ℝ) / 2 * ((∫ ω, ‖meanState (X 0 ω) - wStar‖ ^ 2 ∂μ) / stepSum α t) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hdiv (by positivity)
  have hp2 : 2 * totalSubgradBound L * Real.sqrt (n : ℝ) *
        ((1 / stepSum α t) * ∑ k ∈ Finset.range (t + 1), α (k + 1) *
          ∑ i : Fin n, (1 / Real.sqrt (n : ℝ)) *
            ∫ ω, ‖W (k + 1) ω i - meanState (W (k + 1) ω)‖ ∂μ) ≤
      2 * totalSubgradBound L * Real.sqrt (n : ℝ) * rateConst lam /
        Real.sqrt ((t : ℝ) + 1) * (∫ ω, ‖X 0 ω - centerState (X 0 ω)‖ ∂μ) +
      2 * totalSubgradBound L ^ 2 * rateConst lam * Real.sqrt (n : ℝ) *
        ((1 + Real.log (t : ℝ)) / Real.sqrt ((t : ℝ) + 1)) := by
    have havg := convergence_rate_consensus_error_avg hdyn hcon hL hα hX0 ht
    have hmul := mul_le_mul_of_nonneg_left havg (by positivity : 0 ≤ 2 * totalSubgradBound L *
      Real.sqrt (n : ℝ))
    exact hmul.trans_eq (by ring)
  have hp3 : totalSubgradBound L ^ 2 / (2 * (n : ℝ) * stepSum α t) *
        ∑ k ∈ Finset.range (t + 1), α (k + 1) ^ 2 ≤
      totalSubgradBound L ^ 2 * (1 + Real.log ((t : ℝ) + 1)) /
        (2 * (n : ℝ) * Real.sqrt ((t : ℝ) + 1)) := by
    have hsq_eq : ∑ k ∈ Finset.range (t + 1), α (k + 1) ^ 2 =
        ∑ k ∈ Finset.range (t + 1), (1 : ℝ) / ((k : ℝ) + 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hα k, div_pow, one_pow, Real.sq_sqrt (by positivity)]
    have hlog1 : 0 ≤ 1 + Real.log ((t : ℝ) + 1) := by
      have : 0 ≤ Real.log ((t : ℝ) + 1) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) t])
      linarith
    have h1 : totalSubgradBound L ^ 2 / (2 * (n : ℝ) * stepSum α t) *
          ∑ k ∈ Finset.range (t + 1), α (k + 1) ^ 2 ≤
        totalSubgradBound L ^ 2 * (1 + Real.log ((t : ℝ) + 1)) / (2 * (n : ℝ) * stepSum α t) := by
      rw [hsq_eq, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sum_inv_range_le_one_add_log t) (sq_nonneg _)) (by positivity)
    exact h1.trans (div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) hlog1) (by positivity)
      (mul_le_mul_of_nonneg_left hS_ge (by positivity)))
  have hjensen_int : ∫ ω, (totalObj f (timeAvgMean α (fun k ↦ X k ω) t) - totalObj f wStar) ∂μ ≤
      ∑ k ∈ Finset.range (t + 1), (α (k + 1) / stepSum α t) *
        ∫ ω, (totalObj f (meanState (X k ω)) - totalObj f wStar) ∂μ := by
    have hint_k : ∀ k ∈ Finset.range (t + 1),
        Integrable (fun ω ↦ (α (k + 1) / stepSum α t) *
          (totalObj f (meanState (X k ω)) - totalObj f wStar)) μ := fun k _ ↦
      ((integrable_totalObj_meanState hdyn hf hL hX0 k).sub (integrable_const _)).const_mul _
    calc ∫ ω, (totalObj f (timeAvgMean α (fun k ↦ X k ω) t) - totalObj f wStar) ∂μ
        ≤ ∫ ω, (∑ k ∈ Finset.range (t + 1), (α (k + 1) / stepSum α t) *
            (totalObj f (meanState (X k ω)) - totalObj f wStar)) ∂μ :=
          integral_mono (integrable_totalObj_timeAvgMean hdyn hf hL hα hX0 wStar t)
            (integrable_finsetSum (Finset.range (t + 1)) hint_k)
            (fun ω ↦ totalObj_timeAvgMean_sub_le hf hα (fun k ↦ X k ω) wStar t)
      _ = ∑ k ∈ Finset.range (t + 1), (α (k + 1) / stepSum α t) *
            ∫ ω, (totalObj f (meanState (X k ω)) - totalObj f wStar) ∂μ := by
          rw [integral_finsetSum (Finset.range (t + 1)) hint_k]
          exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  linarith

/-- Deterministic-initialization specialization of `convergence_rate_mean_obj`: when `X 0 ω = X₀`
for all `ω`, the initial-state expectations reduce to `‖meanState X₀ - wStar‖ ^ 2` and
`‖X₀ - centerState X₀‖`. -/
theorem convergence_rate_mean_obj_det {n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Fin n → E → ℝ} {α : ℕ → ℝ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {W X G : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {ℱ : Filtration ℕ mΩ}
    {L : Fin n → ℝ} {lam : ℝ} {X₀ : PiLp 2 (fun _ : Fin n ↦ E)}
    (hdyn : IsSubgradDynamics f α A W X G ℱ) (hcon : IsContractingWith A X ℱ μ lam)
    (hf : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i)) (hL : BoundedSubgradients f L)
    (hα : ∀ k : ℕ, α (k + 1) = 1 / Real.sqrt ((k : ℝ) + 1))
    (hX0_det : ∀ ω, X 0 ω = X₀) (wStar : E) {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, (totalObj f (timeAvgMean α (fun k ↦ X k ω) t) - totalObj f wStar) ∂μ ≤
      (n : ℝ) / 2 * (‖meanState X₀ - wStar‖ ^ 2 / Real.sqrt ((t : ℝ) + 1)) +
        totalSubgradBound L ^ 2 * (1 + Real.log ((t : ℝ) + 1)) /
          (2 * (n : ℝ) * Real.sqrt ((t : ℝ) + 1)) +
        2 * totalSubgradBound L * Real.sqrt (n : ℝ) * rateConst lam /
          Real.sqrt ((t : ℝ) + 1) * ‖X₀ - centerState X₀‖ +
        2 * totalSubgradBound L ^ 2 * rateConst lam * Real.sqrt (n : ℝ) *
          ((1 + Real.log (t : ℝ)) / Real.sqrt ((t : ℝ) + 1)) := by
  have hX0 : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ := by
    simpa only [hX0_det] using integrable_const (‖X₀‖ ^ 2)
  have h := convergence_rate_mean_obj hdyn hcon hf hL hα hX0 wStar ht
  simpa only [hX0_det, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
    one_smul] using h

/-- For any global minimizer `wStar ∈ optSet f`, the expected suboptimality of `timeAvgMean` is
nonnegative. -/
theorem integral_totalObj_timeAvgMean_sub_nonneg {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f : Fin n → E → ℝ} {α : ℕ → ℝ} {X : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)}
    {wStar : E} (hwStar : wStar ∈ optSet f) (t : ℕ) :
    0 ≤ ∫ ω, (totalObj f (timeAvgMean α (fun k ↦ X k ω) t) - totalObj f wStar) ∂μ :=
  integral_nonneg fun _ ↦ sub_nonneg.mpr (mem_optSet_iff.mp hwStar _)

end MeanObjRate

/-! ### 4. Convergence Rate of Time-Averaged Agent Iterates (`thm:convergence_rate_f`) -/

section AgentObjRate

private lemma abs_totalObj_timeAvgAgent_sub_mean_le {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {f : Fin n → E → ℝ} {α : ℕ → ℝ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {W X G : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {ℱ : Filtration ℕ mΩ} {L : Fin n → ℝ}
    (hdyn : IsSubgradDynamics f α A W X G ℱ)
    (hf : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i)) (hL : BoundedSubgradients f L)
    (hα : ∀ k : ℕ, α (k + 1) = 1 / Real.sqrt ((k : ℝ) + 1))
    (i : Fin n) (t : ℕ) (ω : Ω) :
    |totalObj f (timeAvgAgent α (fun k ↦ W k ω) i t) -
        totalObj f (timeAvgMean α (fun k ↦ X k ω) t)| ≤
      totalSubgradBound L * ((stepSum α t)⁻¹ *
        ∑ k ∈ Finset.range (t + 1), α (k + 1) * Real.sqrt (lyapunovV (W (k + 1) ω))) := by
  have hd := isSubgradDynamics_iff.mp hdyn
  have hS_pos : 0 < stepSum α t := stepSum_pos_of_sqrt hα t
  have htb_nn : 0 ≤ totalSubgradBound L := by
    rw [totalSubgradBound_def]
    exact Finset.sum_nonneg fun j _ ↦ BoundedSubgradients.nonneg hf hL j
  have hlip := abs_totalObj_sub_le_of_boundedSubgradients hf hL
    (timeAvgAgent α (fun k ↦ W k ω) i t) (timeAvgMean α (fun k ↦ X k ω) t)
  have hdiff : timeAvgAgent α (fun k ↦ W k ω) i t - timeAvgMean α (fun k ↦ X k ω) t =
      (stepSum α t)⁻¹ • ∑ k ∈ Finset.range (t + 1),
        α (k + 1) • (W (k + 1) ω i - meanState (X k ω)) := by
    rw [timeAvgAgent_def, timeAvgMean_def, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
  have hnorm : ‖timeAvgAgent α (fun k ↦ W k ω) i t - timeAvgMean α (fun k ↦ X k ω) t‖ ≤
      (stepSum α t)⁻¹ * ∑ k ∈ Finset.range (t + 1),
        α (k + 1) * Real.sqrt (lyapunovV (W (k + 1) ω)) := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hS_pos.le)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hS_pos.le)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    have hαk : 0 ≤ α (k + 1) := by rw [hα k]; positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hαk]
    refine mul_le_mul_of_nonneg_left ?_ hαk
    have hmean : meanState (X k ω) = meanState (W (k + 1) ω) := by
      rw [hd.2.2.2.2.1 k ω, meanState_gossipAction_of_doublyStochastic (hd.2.2.2.1 k ω)]
    rw [hmean]
    exact norm_sub_meanState_le_sqrt_lyapunovV (W (k + 1) ω) i
  exact hlip.trans (mul_le_mul_of_nonneg_left hnorm htb_nn)

private lemma integrable_totalObj_timeAvgAgent_sub_mean {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Fin n → E → ℝ} {α : ℕ → ℝ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {W X G : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {ℱ : Filtration ℕ mΩ} {L : Fin n → ℝ}
    (hdyn : IsSubgradDynamics f α A W X G ℱ)
    (hf : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i)) (hL : BoundedSubgradients f L)
    (hα : ∀ k : ℕ, α (k + 1) = 1 / Real.sqrt ((k : ℝ) + 1))
    (hX0 : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ) (i : Fin n) (t : ℕ) :
    Integrable (fun ω ↦ totalObj f (timeAvgAgent α (fun k ↦ W k ω) i t) -
      totalObj f (timeAvgMean α (fun k ↦ X k ω) t)) μ := by
  have hsm_agent : StronglyMeasurable (fun ω ↦ timeAvgAgent α (fun k ↦ W k ω) i t) := by
    have hfun : (fun ω ↦ timeAvgAgent α (fun k ↦ W k ω) i t) =
        fun ω ↦ (stepSum α t)⁻¹ • ∑ k ∈ Finset.range (t + 1), α (k + 1) • W (k + 1) ω i :=
      funext fun ω ↦ timeAvgAgent_def α (fun k ↦ W k ω) i t
    rw [hfun]
    refine StronglyMeasurable.const_smul ?_ _
    refine Finset.stronglyMeasurable_fun_sum (Finset.range (t + 1)) fun k _ ↦ ?_
    have hW_i : StronglyMeasurable (fun ω ↦ W (k + 1) ω i) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ E) i).comp_stronglyMeasurable
        (stronglyMeasurable_W hdyn k)).mono (ℱ.le (k + 1))
    exact hW_i.const_smul (α (k + 1))
  have hsm_mean : StronglyMeasurable (fun ω ↦ timeAvgMean α (fun k ↦ X k ω) t) := by
    have hfun : (fun ω ↦ timeAvgMean α (fun k ↦ X k ω) t) =
        fun ω ↦ (stepSum α t)⁻¹ • ∑ k ∈ Finset.range (t + 1), α (k + 1) • meanState (X k ω) :=
      funext fun ω ↦ timeAvgMean_def α (fun k ↦ X k ω) t
    rw [hfun]
    refine StronglyMeasurable.const_smul ?_ _
    exact Finset.stronglyMeasurable_fun_sum (Finset.range (t + 1)) fun k _ ↦
      ((stronglyMeasurable_meanState_X hdyn k).mono (ℱ.le k)).const_smul (α (k + 1))
  have hcont := continuous_totalObj_of_boundedSubgradients hf hL
  have haesm : AEStronglyMeasurable (fun ω ↦ totalObj f (timeAvgAgent α (fun k ↦ W k ω) i t) -
      totalObj f (timeAvgMean α (fun k ↦ X k ω) t)) μ :=
    ((hcont.comp_stronglyMeasurable hsm_agent).sub
      (hcont.comp_stronglyMeasurable hsm_mean)).aestronglyMeasurable
  have hdom : Integrable (fun ω ↦ totalSubgradBound L * ((stepSum α t)⁻¹ *
      ∑ k ∈ Finset.range (t + 1), α (k + 1) * Real.sqrt (lyapunovV (W (k + 1) ω)))) μ :=
    ((integrable_finsetSum (Finset.range (t + 1)) fun k _ ↦
      (integrable_sqrt_lyapunovV_W hdyn hL hX0 k).const_mul (α (k + 1))).const_mul _).const_mul _
  refine hdom.mono' haesm (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_totalObj_timeAvgAgent_sub_mean_le hdyn hf hL hα i t ω

/-- **Theorem `thm:convergence_rate_f`** (repaired with squared initial mean distance
`‖meanState (X 0 ω) - wStar‖ ^ 2`): expected objective suboptimality of every agent's
time-averaged iterate `timeAvgAgent` decays at rate `O(ln t / √(t + 1))`. Holds for every
reference point `wStar : E`, and in particular for any `wStar ∈ optSet f`. -/
theorem convergence_rate_agent_obj {n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Fin n → E → ℝ} {α : ℕ → ℝ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {W X G : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {ℱ : Filtration ℕ mΩ}
    {L : Fin n → ℝ} {lam : ℝ}
    (hdyn : IsSubgradDynamics f α A W X G ℱ) (hcon : IsContractingWith A X ℱ μ lam)
    (hf : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i)) (hL : BoundedSubgradients f L)
    (hα : ∀ k : ℕ, α (k + 1) = 1 / Real.sqrt ((k : ℝ) + 1))
    (hX0 : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ) (wStar : E) (i : Fin n) {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, (totalObj f (timeAvgAgent α (fun k ↦ W k ω) i t) - totalObj f wStar) ∂μ ≤
      (n : ℝ) / 2 * ((∫ ω, ‖meanState (X 0 ω) - wStar‖ ^ 2 ∂μ) / Real.sqrt ((t : ℝ) + 1)) +
        totalSubgradBound L ^ 2 * (1 + Real.log ((t : ℝ) + 1)) /
          (2 * (n : ℝ) * Real.sqrt ((t : ℝ) + 1)) +
        totalSubgradBound L * (2 * Real.sqrt (n : ℝ) + 1) * rateConst lam /
          Real.sqrt ((t : ℝ) + 1) * (∫ ω, ‖X 0 ω - centerState (X 0 ω)‖ ∂μ) +
        totalSubgradBound L ^ 2 * rateConst lam * (2 * Real.sqrt (n : ℝ) + 1) *
          ((1 + Real.log (t : ℝ)) / Real.sqrt ((t : ℝ) + 1)) := by
  have hc := isContractingWith_iff.mp hcon
  have htb_nn : 0 ≤ totalSubgradBound L := (totalSubgradBound_nonneg_of_prob μ hdyn hL).2
  have hS_ge : Real.sqrt ((t : ℝ) + 1) ≤ stepSum α t := sqrt_le_stepSum_of_sqrt hα t
  have hS_pos : 0 < stepSum α t := stepSum_pos_of_sqrt hα t
  have hsqt_pos : (0 : ℝ) < Real.sqrt ((t : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hint_diff := integrable_totalObj_timeAvgAgent_sub_mean hdyn hf hL hα hX0 i t
  have hint_mean := integrable_totalObj_timeAvgMean hdyn hf hL hα hX0 wStar t
  have hsplit : ∫ ω, (totalObj f (timeAvgAgent α (fun k ↦ W k ω) i t) - totalObj f wStar) ∂μ =
      ∫ ω, (totalObj f (timeAvgAgent α (fun k ↦ W k ω) i t) -
          totalObj f (timeAvgMean α (fun k ↦ X k ω) t)) ∂μ +
        ∫ ω, (totalObj f (timeAvgMean α (fun k ↦ X k ω) t) - totalObj f wStar) ∂μ := by
    rw [← integral_add hint_diff hint_mean]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)
  have hdiff_bound : ∫ ω, (totalObj f (timeAvgAgent α (fun k ↦ W k ω) i t) -
        totalObj f (timeAvgMean α (fun k ↦ X k ω) t)) ∂μ ≤
      totalSubgradBound L / Real.sqrt ((t : ℝ) + 1) *
        (rateConst lam * (∫ ω, ‖X 0 ω - centerState (X 0 ω)‖ ∂μ) +
          totalSubgradBound L * rateConst lam * (1 + Real.log (t : ℝ))) := by
    have hdom_k : ∀ k ∈ Finset.range (t + 1),
        Integrable (fun ω ↦ α (k + 1) * Real.sqrt (lyapunovV (W (k + 1) ω))) μ := fun k _ ↦
      (integrable_sqrt_lyapunovV_W hdyn hL hX0 k).const_mul (α (k + 1))
    have hdom : Integrable (fun ω ↦ totalSubgradBound L * ((stepSum α t)⁻¹ *
        ∑ k ∈ Finset.range (t + 1), α (k + 1) * Real.sqrt (lyapunovV (W (k + 1) ω)))) μ :=
      ((integrable_finsetSum (Finset.range (t + 1)) hdom_k).const_mul _).const_mul _
    have h1 : ∫ ω, (totalObj f (timeAvgAgent α (fun k ↦ W k ω) i t) -
          totalObj f (timeAvgMean α (fun k ↦ X k ω) t)) ∂μ ≤
        totalSubgradBound L * ((stepSum α t)⁻¹ *
          ∑ k ∈ Finset.range (t + 1), α (k + 1) *
            ∫ ω, Real.sqrt (lyapunovV (W (k + 1) ω)) ∂μ) := by
      calc ∫ ω, (totalObj f (timeAvgAgent α (fun k ↦ W k ω) i t) -
              totalObj f (timeAvgMean α (fun k ↦ X k ω) t)) ∂μ
          ≤ ∫ ω, totalSubgradBound L * ((stepSum α t)⁻¹ *
              ∑ k ∈ Finset.range (t + 1), α (k + 1) * Real.sqrt (lyapunovV (W (k + 1) ω))) ∂μ :=
            integral_mono hint_diff hdom fun ω ↦
              (le_abs_self _).trans (abs_totalObj_timeAvgAgent_sub_mean_le hdyn hf hL hα i t ω)
        _ = totalSubgradBound L * ((stepSum α t)⁻¹ *
              ∑ k ∈ Finset.range (t + 1), α (k + 1) *
                ∫ ω, Real.sqrt (lyapunovV (W (k + 1) ω)) ∂μ) := by
            rw [integral_const_mul, integral_const_mul, integral_finsetSum _ hdom_k]
            congr 2
            exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
    have hlog_nn : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast ht)
    have hrhs_nn : 0 ≤ rateConst lam * (∫ ω, ‖X 0 ω - centerState (X 0 ω)‖ ∂μ) +
        totalSubgradBound L * rateConst lam * (1 + Real.log (t : ℝ)) :=
      add_nonneg (mul_nonneg (rateConst_nonneg hc.2.1) (integral_nonneg fun _ ↦ norm_nonneg _))
        (mul_nonneg (mul_nonneg htb_nn (rateConst_nonneg hc.2.1)) (by linarith))
    have h2 : totalSubgradBound L * ((stepSum α t)⁻¹ *
          ∑ k ∈ Finset.range (t + 1), α (k + 1) *
            ∫ ω, Real.sqrt (lyapunovV (W (k + 1) ω)) ∂μ) ≤
        totalSubgradBound L * ((stepSum α t)⁻¹ *
          (rateConst lam * (∫ ω, ‖X 0 ω - centerState (X 0 ω)‖ ∂μ) +
            totalSubgradBound L * rateConst lam * (1 + Real.log (t : ℝ)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (convergence_rate_frobenius_sum hdyn hcon hL hα hX0 ht)
          (inv_nonneg.mpr hS_pos.le))
        htb_nn
    have hinv : (stepSum α t)⁻¹ ≤ (Real.sqrt ((t : ℝ) + 1))⁻¹ :=
      inv_anti₀ hsqt_pos hS_ge
    have h3 : totalSubgradBound L * ((stepSum α t)⁻¹ *
          (rateConst lam * (∫ ω, ‖X 0 ω - centerState (X 0 ω)‖ ∂μ) +
            totalSubgradBound L * rateConst lam * (1 + Real.log (t : ℝ)))) ≤
        totalSubgradBound L / Real.sqrt ((t : ℝ) + 1) *
          (rateConst lam * (∫ ω, ‖X 0 ω - centerState (X 0 ω)‖ ∂μ) +
            totalSubgradBound L * rateConst lam * (1 + Real.log (t : ℝ))) :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv hrhs_nn) htb_nn).trans_eq
        (by ring)
    exact h1.trans (h2.trans h3)
  have hmean_bound := convergence_rate_mean_obj hdyn hcon hf hL hα hX0 wStar ht
  rw [hsplit]
  have halg : totalSubgradBound L / Real.sqrt ((t : ℝ) + 1) *
        (rateConst lam * (∫ ω, ‖X 0 ω - centerState (X 0 ω)‖ ∂μ) +
          totalSubgradBound L * rateConst lam * (1 + Real.log (t : ℝ))) +
      ((n : ℝ) / 2 * ((∫ ω, ‖meanState (X 0 ω) - wStar‖ ^ 2 ∂μ) / Real.sqrt ((t : ℝ) + 1)) +
        totalSubgradBound L ^ 2 * (1 + Real.log ((t : ℝ) + 1)) /
          (2 * (n : ℝ) * Real.sqrt ((t : ℝ) + 1)) +
        2 * totalSubgradBound L * Real.sqrt (n : ℝ) * rateConst lam /
          Real.sqrt ((t : ℝ) + 1) * (∫ ω, ‖X 0 ω - centerState (X 0 ω)‖ ∂μ) +
        2 * totalSubgradBound L ^ 2 * rateConst lam * Real.sqrt (n : ℝ) *
          ((1 + Real.log (t : ℝ)) / Real.sqrt ((t : ℝ) + 1))) =
      (n : ℝ) / 2 * ((∫ ω, ‖meanState (X 0 ω) - wStar‖ ^ 2 ∂μ) / Real.sqrt ((t : ℝ) + 1)) +
        totalSubgradBound L ^ 2 * (1 + Real.log ((t : ℝ) + 1)) /
          (2 * (n : ℝ) * Real.sqrt ((t : ℝ) + 1)) +
        totalSubgradBound L * (2 * Real.sqrt (n : ℝ) + 1) * rateConst lam /
          Real.sqrt ((t : ℝ) + 1) * (∫ ω, ‖X 0 ω - centerState (X 0 ω)‖ ∂μ) +
        totalSubgradBound L ^ 2 * rateConst lam * (2 * Real.sqrt (n : ℝ) + 1) *
          ((1 + Real.log (t : ℝ)) / Real.sqrt ((t : ℝ) + 1)) := by ring
  linarith

/-- Deterministic-initialization specialization of `convergence_rate_agent_obj`. -/
theorem convergence_rate_agent_obj_det {n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Fin n → E → ℝ} {α : ℕ → ℝ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {W X G : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {ℱ : Filtration ℕ mΩ}
    {L : Fin n → ℝ} {lam : ℝ} {X₀ : PiLp 2 (fun _ : Fin n ↦ E)}
    (hdyn : IsSubgradDynamics f α A W X G ℱ) (hcon : IsContractingWith A X ℱ μ lam)
    (hf : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i)) (hL : BoundedSubgradients f L)
    (hα : ∀ k : ℕ, α (k + 1) = 1 / Real.sqrt ((k : ℝ) + 1))
    (hX0_det : ∀ ω, X 0 ω = X₀) (wStar : E) (i : Fin n) {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, (totalObj f (timeAvgAgent α (fun k ↦ W k ω) i t) - totalObj f wStar) ∂μ ≤
      (n : ℝ) / 2 * (‖meanState X₀ - wStar‖ ^ 2 / Real.sqrt ((t : ℝ) + 1)) +
        totalSubgradBound L ^ 2 * (1 + Real.log ((t : ℝ) + 1)) /
          (2 * (n : ℝ) * Real.sqrt ((t : ℝ) + 1)) +
        totalSubgradBound L * (2 * Real.sqrt (n : ℝ) + 1) * rateConst lam /
          Real.sqrt ((t : ℝ) + 1) * ‖X₀ - centerState X₀‖ +
        totalSubgradBound L ^ 2 * rateConst lam * (2 * Real.sqrt (n : ℝ) + 1) *
          ((1 + Real.log (t : ℝ)) / Real.sqrt ((t : ℝ) + 1)) := by
  have hX0 : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ := by
    simpa only [hX0_det] using integrable_const (‖X₀‖ ^ 2)
  have h := convergence_rate_agent_obj hdyn hcon hf hL hα hX0 wStar i ht
  simpa only [hX0_det, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
    one_smul] using h

/-- For any global minimizer `wStar ∈ optSet f`, the expected suboptimality of `timeAvgAgent` is
nonnegative. -/
theorem integral_totalObj_timeAvgAgent_sub_nonneg {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f : Fin n → E → ℝ} {α : ℕ → ℝ} {W : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)}
    {wStar : E} (hwStar : wStar ∈ optSet f) (i : Fin n) (t : ℕ) :
    0 ≤ ∫ ω, (totalObj f (timeAvgAgent α (fun k ↦ W k ω) i t) - totalObj f wStar) ∂μ :=
  integral_nonneg fun _ ↦ sub_nonneg.mpr (mem_optSet_iff.mp hwStar _)

end AgentObjRate

/-! ### 5. Explicit Rate Constants for Averaging Schemes (`cor:constantsRate`) -/

section ConstantsRate

/-- General rate-constant upper bound: for any contraction factor
`lam = 1 - 2 * δ / ((n - 1) * diam(G)^2) ≥ 0` with `δ > 0` on a connected graph `G` with `n > 1`,
`rateConst lam ≤ (n - 1) * diam(G)^2 / δ`. -/
theorem rateConst_le_of_contraction {n : ℕ} (hn : 1 < n) {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) {δ lam : ℝ} (hδ : 0 < δ)
    (hlam : lam = 1 - 2 * δ / (((n : ℝ) - 1) * (G.diam : ℝ) ^ 2)) (hlam0 : 0 ≤ lam) :
    rateConst lam ≤ ((n : ℝ) - 1) * (G.diam : ℝ) ^ 2 / δ := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  have hdiam : (0 : ℝ) < (G.diam : ℝ) := Nat.cast_pos.mpr (one_le_diam_of_connected hconn hn)
  set D : ℝ := ((n : ℝ) - 1) * (G.diam : ℝ) ^ 2
  have hD : 0 < D := mul_pos hn1 (sq_pos_of_pos hdiam)
  have hlam1 : lam < 1 := by
    rw [hlam]
    linarith [div_pos (by linarith : (0 : ℝ) < 2 * δ) hD]
  have hsqrt1 : Real.sqrt lam < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  have h1sub_pos : 0 < 1 - Real.sqrt lam := by linarith
  have hprod : (1 - Real.sqrt lam) * (1 + Real.sqrt lam) = 2 * δ / D := by
    have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam0
    nlinarith [hlam]
  have hlb : δ / D ≤ 1 - Real.sqrt lam := by
    have h2 : (1 - Real.sqrt lam) * (1 + Real.sqrt lam) ≤ (1 - Real.sqrt lam) * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) h1sub_pos.le
    rw [hprod, mul_div_assoc] at h2
    linarith
  rw [rateConst_def]
  calc Real.sqrt lam / (1 - Real.sqrt lam)
      ≤ 1 / (1 - Real.sqrt lam) := div_le_div_of_nonneg_right hsqrt1.le h1sub_pos.le
    _ ≤ 1 / (δ / D) := one_div_le_one_div_of_le (div_pos hδ hD) hlb
    _ = D / δ := by rw [one_div_div]

/-- **Corollary `cor:constantsRate` (Randomized Gossip, general `P_* > 0`)**:
with `δ = P_* / n`, `rateConst lam ≤ n * (n - 1) * diam(G)^2 / P_*`. -/
theorem constantsRate_randomizedGossip_general {n : ℕ} (hn : 1 < n) {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) {Pstar lam : ℝ} (hP : 0 < Pstar)
    (hlam : lam = 1 - 2 * (Pstar / (n : ℝ)) / (((n : ℝ) - 1) * (G.diam : ℝ) ^ 2))
    (hlam0 : 0 ≤ lam) :
    rateConst lam ≤ (n : ℝ) * ((n : ℝ) - 1) * (G.diam : ℝ) ^ 2 / Pstar := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h := rateConst_le_of_contraction hn hconn (div_pos hP hn_pos) hlam hlam0
  refine h.trans_eq ?_
  field_simp [hn_pos.ne', hP.ne']

/-- **Corollary `cor:constantsRate` (Randomized Gossip with `1 / n ≤ P_*`)**:
when `1 / n ≤ P_*` (e.g., uniform neighbor choice), `rateConst lam ≤ n^2 * (n - 1) * diam(G)^2`. -/
theorem constantsRate_randomizedGossip_of_ge_inv {n : ℕ} (hn : 1 < n) {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) {Pstar lam : ℝ} (hPge : 1 / (n : ℝ) ≤ Pstar)
    (hlam : lam = 1 - 2 * (Pstar / (n : ℝ)) / (((n : ℝ) - 1) * (G.diam : ℝ) ^ 2))
    (hlam0 : 0 ≤ lam) :
    rateConst lam ≤ (n : ℝ) ^ 2 * ((n : ℝ) - 1) * (G.diam : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hinv_pos : (0 : ℝ) < 1 / (n : ℝ) := div_pos one_pos hn_pos
  have hP : 0 < Pstar := lt_of_lt_of_le hinv_pos hPge
  have h := constantsRate_randomizedGossip_general hn hconn hP hlam hlam0
  have hnum_nn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) * (G.diam : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have : 0 ≤ (n : ℝ) - 1 := by linarith
    positivity
  calc rateConst lam
      ≤ (n : ℝ) * ((n : ℝ) - 1) * (G.diam : ℝ) ^ 2 / Pstar := h
    _ ≤ (n : ℝ) * ((n : ℝ) - 1) * (G.diam : ℝ) ^ 2 / (1 / (n : ℝ)) :=
        div_le_div_of_nonneg_left hnum_nn hinv_pos hPge
    _ = (n : ℝ) ^ 2 * ((n : ℝ) - 1) * (G.diam : ℝ) ^ 2 := by
        field_simp [hn_pos.ne']

/-- **Corollary `cor:constantsRate` (Local Max-Gossip)**: with `δ = 1 / n`,
`rateConst lam ≤ n * (n - 1) * diam(G)^2`. -/
theorem constantsRate_localMaxGossip {n : ℕ} (hn : 1 < n) {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) {lam : ℝ}
    (hlam : lam = 1 - 2 * (1 / (n : ℝ)) / (((n : ℝ) - 1) * (G.diam : ℝ) ^ 2)) :
    rateConst lam ≤ (n : ℝ) * ((n : ℝ) - 1) * (G.diam : ℝ) ^ 2 := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hdiam1 : (1 : ℝ) ≤ (G.diam : ℝ) := by exact_mod_cast one_le_diam_of_connected hconn hn
  have hD1 : (1 : ℝ) ≤ ((n : ℝ) - 1) * (G.diam : ℝ) ^ 2 := by nlinarith
  have hnum_le : 2 * (1 / (n : ℝ)) ≤ 1 := by
    rw [mul_one_div, div_le_one hn_pos]
    exact hn2
  have hlam0 : 0 ≤ lam := by
    rw [hlam]
    have hdiv : 2 * (1 / (n : ℝ)) / (((n : ℝ) - 1) * (G.diam : ℝ) ^ 2) ≤ 1 :=
      (div_le_one (by linarith)).mpr (hnum_le.trans hD1)
    linarith
  have h := rateConst_le_of_contraction hn hconn (div_pos one_pos hn_pos) hlam hlam0
  refine h.trans_eq ?_
  field_simp [hn_pos.ne']

/-- **Corollary `cor:constantsRate` (Global Max-Gossip)**: with `δ = 1 / 2`,
`rateConst lam ≤ 2 * (n - 1) * diam(G)^2`. -/
theorem constantsRate_globalMaxGossip {n : ℕ} (hn : 1 < n) {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) {lam : ℝ}
    (hlam : lam = 1 - 2 * (1 / 2 : ℝ) / (((n : ℝ) - 1) * (G.diam : ℝ) ^ 2)) :
    rateConst lam ≤ 2 * ((n : ℝ) - 1) * (G.diam : ℝ) ^ 2 := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdiam1 : (1 : ℝ) ≤ (G.diam : ℝ) := by exact_mod_cast one_le_diam_of_connected hconn hn
  have hD1 : (1 : ℝ) ≤ ((n : ℝ) - 1) * (G.diam : ℝ) ^ 2 := by nlinarith
  have hlam0 : 0 ≤ lam := by
    rw [hlam]
    have hdiv : 2 * (1 / 2 : ℝ) / (((n : ℝ) - 1) * (G.diam : ℝ) ^ 2) ≤ 1 :=
      (div_le_one (by linarith)).mpr (by linarith)
    linarith
  have h := rateConst_le_of_contraction hn hconn (by norm_num : (0 : ℝ) < 1 / 2) hlam hlam0
  refine h.trans_eq ?_
  ring

/-- **Corollary `cor:constantsRate` (Load Balancing, repaired with sharp factor of `2`)**:
with `δ = 1 / (2 * (n - 1)^2)`, `rateConst lam ≤ 2 * (n - 1)^3 * diam(G)^2`. -/
theorem constantsRate_loadBalancing {n : ℕ} (hn : 1 < n) {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) {lam : ℝ}
    (hlam : lam = 1 - 2 * (1 / (2 * ((n : ℝ) - 1) ^ 2)) / (((n : ℝ) - 1) * (G.diam : ℝ) ^ 2)) :
    rateConst lam ≤ 2 * ((n : ℝ) - 1) ^ 3 * (G.diam : ℝ) ^ 2 := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by linarith
  have hne : ((n : ℝ) - 1) ≠ 0 := by linarith
  have hdiam1 : (1 : ℝ) ≤ (G.diam : ℝ) := by exact_mod_cast one_le_diam_of_connected hconn hn
  have hD1 : (1 : ℝ) ≤ ((n : ℝ) - 1) * (G.diam : ℝ) ^ 2 := by nlinarith
  have hδ_pos : (0 : ℝ) < 1 / (2 * ((n : ℝ) - 1) ^ 2) := by positivity
  have hlam0 : 0 ≤ lam := by
    rw [hlam]
    have hnum_le : 2 * (1 / (2 * ((n : ℝ) - 1) ^ 2)) ≤ 1 := by
      have hsq1 : (1 : ℝ) ≤ ((n : ℝ) - 1) ^ 2 := by nlinarith
      rw [show 2 * (1 / (2 * ((n : ℝ) - 1) ^ 2)) = 1 / ((n : ℝ) - 1) ^ 2 by field_simp [hne]]
      exact (div_le_one (by linarith)).mpr hsq1
    have hdiv : 2 * (1 / (2 * ((n : ℝ) - 1) ^ 2)) / (((n : ℝ) - 1) * (G.diam : ℝ) ^ 2) ≤ 1 :=
      (div_le_one (by linarith)).mpr (hnum_le.trans hD1)
    linarith
  have h := rateConst_le_of_contraction hn hconn hδ_pos hlam hlam0
  refine h.trans_eq ?_
  field_simp [hne]

end ConstantsRate

end Papers.arxiv_2205_00647
