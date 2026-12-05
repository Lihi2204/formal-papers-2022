module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devansh Jalota, Karthik Gopalakrishnan,
   Navid Azizan, Ramesh Johari, Marco Pavone, "Online Learning for Traffic Routing under Unknown
   Preferences", arXiv:2203.17150 (v1), https://arxiv.org/abs/2203.17150. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_17150.OnlineModel

/-!
# Deterministic Sample-Path Regret and Constraint Violation Bounds

This module proves the deterministic sample-path counterparts of the generic dual regret inequality,
the `O(γ T)` regret bound, the `O(γ⁻¹ ‖τ^(T)‖₂)` cumulative constraint violation bound, the
time-independent uniform toll upper bound for step sizes `0 ≤ γ ≤ 1`, and the `O(√T)` sample-path
regret and constraint violation guarantees for step size `γ = 1 / √T` from Section 4.3 and
Appendix A of Jalota, Gopalakrishnan, Azizan, Johari, and Pavone, *Online Learning for Traffic
Routing under Unknown Preferences* (`arXiv:2203.17150v1`).

## Main declarations

* `Papers.arxiv_2203_17150.pathwiseRegret_le_of_nonneg_tolls`: generic sample-path dual regret
  bound for nonnegative toll sequences.
* `Papers.arxiv_2203_17150.algGradientDescent_sum_toll_dot_le`,
  `Papers.arxiv_2203_17150.algGradientDescent_pathwiseRegret_le`: `O(γ T)` sample-path regret
  bound for `algGradientDescent`.
* `Papers.arxiv_2203_17150.algGradientDescent_pathwiseViolation_le`: `O(γ⁻¹ ‖τ^(T)‖₂)`
  sample-path `L²` constraint violation bound.
* `Papers.arxiv_2203_17150.algGradientDescent_toll_le`: uniform time-independent upper bound on
  edge tolls under `0 ≤ γ ≤ 1`.
* `Papers.arxiv_2203_17150.algGradientDescent_pathwise_sqrt_bounds`: `O(√T)` sample-path regret
  and constraint violation guarantees for `γ = 1 / √T`.

## Source correspondence

Formalizes Section 4.3 and Appendix A of `Arxiv_March_2022.tex`
(`arXiv:2203.17150v1`):

* Appendix A.1 (, Lemma 1 ):
  `pathwiseRegret_le_of_nonneg_tolls`.
* Appendix A.2 (Lemma 2 ): `algGradientDescent_sum_toll_dot_le`,
  `algGradientDescent_pathwiseRegret_le`.
* Appendix A.3 (Lemma 3 , Lemma 4 ):
  `algGradientDescent_pathwiseViolation_le`, `algGradientDescent_toll_le`.
* Section 4.3 (, Theorem 2 ) and
  Appendix A.4: `algGradientDescent_pathwise_sqrt_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_17150

open Finset

private lemma walkCost_nonneg_of_nonneg {V : Type*} {Q : V → V → Type*}
    {c : TauCeti.Assignment Q ℝ} (hc : ∀ ⦃a b : V⦄ (e : Q a b), 0 ≤ c e)
    {s t : V} (p : TauCeti.ArrowWalk Q s t) : 0 ≤ TauCeti.walkCost c p := by
  rw [TauCeti.walkCost_def]
  exact List.sum_nonneg fun x hx ↦ by obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx; exact hc a.2.2

private lemma entry_le_walkCost_of_nonneg {V : Type*} {Q : V → V → Type*}
    {c : TauCeti.Assignment Q ℝ} (hc : ∀ ⦃a b : V⦄ (e : Q a b), 0 ≤ c e)
    {s t : V} (p : TauCeti.ArrowWalk Q s t) {a b : V} (e : Q a b)
    (he : (⟨a, b, e⟩ : Σ x y : V, Q x y) ∈ p.arrows) : c e ≤ TauCeti.walkCost c p := by
  induction p with
  | nil => simp at he
  | @cons x y p' e' ih =>
    change (⟨a, b, e⟩ : Σ u v : V, Q u v) ∈ (TauCeti.ArrowWalk.cons p' e').arrows at he
    rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at he
    rw [TauCeti.walkCost_cons]
    rcases he with hp' | hEq
    · linarith [ih hp', hc e']
    · obtain ⟨rfl, rfl, rfl⟩ := hEq; linarith [walkCost_nonneg_of_nonneg hc p']

section SamplePathBounds

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ a b, Fintype (Q a b)]
  (N : RoadNetwork V Q) {U : Type*} (lam : U → ℝ)

/-- Generic sample-path dual regret bound: for any sequence of nonnegative edge tolls `τ` and
corresponding user equilibrium flows `(f, f₀)`, the cumulative sample-path regret over `T` periods
is bounded above by `∑ t < T, ⟨τ^(t), c - x^t⟩`. -/
theorem pathwiseRegret_le_of_nonneg_tolls [Fintype U]
    (od : ℕ → U → V × V) (v : ℕ → U → ℝ) (τ : ℕ → TauCeti.Assignment Q ℝ)
    (f : ∀ t, PathFlow V Q U (od t)) (f₀ : ℕ → U → ℝ)
    (hτ : ∀ t ⦃a b : V⦄ (e : Q a b), 0 ≤ τ t e)
    (heq : ∀ t, IsEquilibrium N.latency (od t) (v t) lam (τ t) (f t) (f₀ t)) (T : ℕ) :
    pathwiseRegret N lam od v f f₀ T ≤
      ∑ t ∈ Finset.range T, TauCeti.assignmentCost (τ t) (N.capacity - edgeFlow (f t)) := by
  rw [pathwiseRegret_def]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have hfeas := (offlineOptCost_spec N lam (od t) (v t)).to_isIPFeasible.to_isLPFeasible
  have h1 := sum_minUserCost_le N.latency (v t) lam (τ t)
    hfeas.unitSum hfeas.nonneg hfeas.outside_nonneg
  have h2 := assignmentCost_le_capacity_of_isLPFeasible (hτ t) hfeas
  have h3 := (heq t).to_isNonAtomicEquilibrium.cost_eq_minUserCost
  have h4 := TauCeti.assignmentCost_sub_right (τ t) N.capacity (edgeFlow (f t))
  rw [offlineOptCost_def]; linarith

omit U lam in
private lemma sum_toll_dot_le_of_gradientDescent (U_card : ℕ) (γ : ℝ) (hγ : 0 < γ)
    (τ x : ℕ → TauCeti.Assignment Q ℝ) (hτ0 : τ 0 = 0)
    (hτ_step : ∀ t ⦃a b : V⦄ (e : Q a b),
      τ (t + 1) e = max (τ t e - γ * (N.capacity e - x t e)) 0)
    (hx_nonneg : ∀ t ⦃a b : V⦄ (e : Q a b), 0 ≤ x t e)
    (hx_le : ∀ t ⦃a b : V⦄ (e : Q a b), x t e ≤ (U_card : ℝ)) (T : ℕ) :
    ∑ t ∈ Finset.range T, TauCeti.assignmentCost (τ t) (N.capacity - x t) ≤
      γ * (T : ℝ) * ((edgeCard V Q : ℝ) * (maxEdgeCapacity N + (U_card : ℝ)) ^ 2 / 2) := by
  let S : ℕ → ℝ := fun t ↦ ∑ a : V, ∑ b : V, ∑ e : Q a b, (τ t e) ^ 2
  have hconst_sum : ∑ _a : V, ∑ _b : V, ∑ _e : Q _a _b,
      ((γ / 2) * (maxEdgeCapacity N + (U_card : ℝ)) ^ 2) =
      (edgeCard V Q : ℝ) * ((γ / 2) * (maxEdgeCapacity N + (U_card : ℝ)) ^ 2) := by
    rw [edgeCard_eq_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_mul]; simp
  have hstep_t : ∀ t, TauCeti.assignmentCost (τ t) (N.capacity - x t) ≤
      (S t - S (t + 1)) / (2 * γ) +
        (γ / 2) * ((edgeCard V Q : ℝ) * (maxEdgeCapacity N + (U_card : ℝ)) ^ 2) := fun t ↦ by
    have hterm : ∀ a b : V, ∀ e : Q a b, τ t e * (N.capacity e - x t e) ≤
        ((τ t e) ^ 2 - (τ (t + 1) e) ^ 2) / (2 * γ) +
          (γ / 2) * (maxEdgeCapacity N + (U_card : ℝ)) ^ 2 := fun a b e ↦ by
      have hmax_sq : (τ (t + 1) e) ^ 2 ≤ (τ t e - γ * (N.capacity e - x t e)) ^ 2 := by
        rw [hτ_step t e]
        rcases le_total 0 (τ t e - γ * (N.capacity e - x t e)) with hz | hz <;>
          simp [hz, sq_nonneg]
      have hdiff_sq : (N.capacity e - x t e) ^ 2 ≤ (maxEdgeCapacity N + (U_card : ℝ)) ^ 2 := by
        rw [← sq_abs (N.capacity e - x t e)]
        refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨?_, ?_⟩) 2
        · linarith [N.capacity_nonneg e, hx_le t e, maxEdgeCapacity_nonneg N]
        · have hu : (0 : ℝ) ≤ (U_card : ℝ) := Nat.cast_nonneg U_card
          linarith [capacity_le_maxEdgeCapacity N e, hx_nonneg t e]
      have hexp : (τ t e - γ * (N.capacity e - x t e)) ^ 2 = (τ t e) ^ 2 -
          2 * γ * (τ t e * (N.capacity e - x t e)) + γ ^ 2 * (N.capacity e - x t e) ^ 2 := by ring
      have hsub : 2 * γ * (τ t e * (N.capacity e - x t e)) ≤ (τ t e) ^ 2 - (τ (t + 1) e) ^ 2 +
          γ ^ 2 * (maxEdgeCapacity N + (U_card : ℝ)) ^ 2 := by
        linarith only [hmax_sq, hexp, mul_le_mul_of_nonneg_left hdiff_sq (sq_nonneg γ)]
      calc τ t e * (N.capacity e - x t e)
          = (2 * γ * (τ t e * (N.capacity e - x t e))) / (2 * γ) := by field_simp
        _ ≤ ((τ t e) ^ 2 - (τ (t + 1) e) ^ 2 +
              γ ^ 2 * (maxEdgeCapacity N + (U_card : ℝ)) ^ 2) / (2 * γ) :=
            div_le_div_of_nonneg_right hsub (by positivity)
        _ = ((τ t e) ^ 2 - (τ (t + 1) e) ^ 2) / (2 * γ) +
              (γ / 2) * (maxEdgeCapacity N + (U_card : ℝ)) ^ 2 := by field_simp
    calc TauCeti.assignmentCost (τ t) (N.capacity - x t)
        = ∑ a : V, ∑ b : V, ∑ e : Q a b, τ t e * (N.capacity e - x t e) := by
          simp only [TauCeti.assignmentCost_def, Pi.sub_apply, smul_eq_mul, mul_comm]
      _ ≤ ∑ a : V, ∑ b : V, ∑ e : Q a b, (((τ t e) ^ 2 - (τ (t + 1) e) ^ 2) / (2 * γ) +
            (γ / 2) * (maxEdgeCapacity N + (U_card : ℝ)) ^ 2) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun e _ ↦
            hterm a b e
      _ = (S t - S (t + 1)) / (2 * γ) +
            (γ / 2) * ((edgeCard V Q : ℝ) * (maxEdgeCapacity N + (U_card : ℝ)) ^ 2) := by
          simp only [S, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
          rw [hconst_sum]; ring
  have hS0 : S 0 = 0 := by simp [S, hτ0]
  have hST : 0 ≤ S T := Finset.sum_nonneg fun a _ ↦
    Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun e _ ↦ sq_nonneg (τ T e)
  calc ∑ t ∈ Finset.range T, TauCeti.assignmentCost (τ t) (N.capacity - x t)
      ≤ ∑ t ∈ Finset.range T, ((S t - S (t + 1)) / (2 * γ) +
            (γ / 2) * ((edgeCard V Q : ℝ) * (maxEdgeCapacity N + (U_card : ℝ)) ^ 2)) :=
        Finset.sum_le_sum fun t _ ↦ hstep_t t
    _ = (S 0 - S T) / (2 * γ) +
          γ * (T : ℝ) * ((edgeCard V Q : ℝ) * (maxEdgeCapacity N + (U_card : ℝ)) ^ 2 / 2) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, Finset.sum_range_sub' S T]; ring
    _ ≤ γ * (T : ℝ) * ((edgeCard V Q : ℝ) * (maxEdgeCapacity N + (U_card : ℝ)) ^ 2 / 2) := by
        have htel : (S 0 - S T) / (2 * γ) ≤ 0 := by
          rw [hS0, zero_sub, div_nonpos_iff]; exact Or.inr ⟨by linarith, by positivity⟩
        linarith

/-- Under `algGradientDescent N.capacity γ` with `γ > 0`, the cumulative toll-slack pairing
`∑ t < T, ⟨τ^(t), c - x^t⟩` is bounded above by `γ * T * (|E| * (max c_e + |U|)² / 2)`. -/
theorem algGradientDescent_sum_toll_dot_le [Fintype U] (γ : ℝ) (hγ : 0 < γ)
    (od : ℕ → U → V × V) (v : ℕ → U → ℝ)
    (eqChoice : ∀ t τ_t, {p : PathFlow V Q U (od t) × (U → ℝ) //
      IsEquilibrium N.latency (od t) (v t) lam τ_t p.1 p.2}) (T : ℕ) :
    ∑ t ∈ Finset.range T, TauCeti.assignmentCost
        (policyToll N lam (algGradientDescent N.capacity γ) od v eqChoice t)
        (N.capacity - policyEdgeFlow N lam (algGradientDescent N.capacity γ) od v eqChoice t) ≤
      γ * (T : ℝ) * ((edgeCard V Q : ℝ) * (maxEdgeCapacity N + Fintype.card U) ^ 2 / 2) :=
  sum_toll_dot_le_of_gradientDescent N (Fintype.card U) γ hγ _ _
    (algGradientDescent_policyToll_zero N lam γ od v eqChoice)
    (algGradientDescent_policyToll_succ N lam γ od v eqChoice)
    (fun t _ _ e ↦ policyEdgeFlow_nonneg N lam (algGradientDescent N.capacity γ) od v eqChoice t e)
    (fun t _ _ e ↦ policyEdgeFlow_le_card N lam (algGradientDescent N.capacity γ) od v eqChoice t e)
    T

/-- Under `algGradientDescent N.capacity γ` with `γ > 0`, the sample-path cumulative regret over
`T` periods is at most `γ * T * (|E| * (max c_e + |U|)² / 2)`. -/
theorem algGradientDescent_pathwiseRegret_le [Fintype U] (γ : ℝ) (hγ : 0 < γ)
    (od : ℕ → U → V × V) (v : ℕ → U → ℝ)
    (eqChoice : ∀ t τ_t, {p : PathFlow V Q U (od t) × (U → ℝ) //
      IsEquilibrium N.latency (od t) (v t) lam τ_t p.1 p.2}) (T : ℕ) :
    pathwiseRegret N lam od v (policyPathFlow N lam (algGradientDescent N.capacity γ) od v eqChoice)
        (policyOutsideFlow N lam (algGradientDescent N.capacity γ) od v eqChoice) T ≤
      γ * (T : ℝ) * ((edgeCard V Q : ℝ) * (maxEdgeCapacity N + Fintype.card U) ^ 2 / 2) := by
  have h1 := pathwiseRegret_le_of_nonneg_tolls N lam od v
    (policyToll N lam (algGradientDescent N.capacity γ) od v eqChoice)
    (policyPathFlow N lam (algGradientDescent N.capacity γ) od v eqChoice)
    (policyOutsideFlow N lam (algGradientDescent N.capacity γ) od v eqChoice)
    (policyToll_nonneg N lam (isNonnegTollPolicy_algGradientDescent N.capacity γ) od v eqChoice)
    (policy_isEquilibrium N lam (algGradientDescent N.capacity γ) od v eqChoice) T
  have h2 := algGradientDescent_sum_toll_dot_le N lam γ hγ od v eqChoice T
  simp only [policyEdgeFlow_def] at h2
  exact h1.trans h2

omit U lam in
private lemma pathwiseViolation_le_of_gradientDescent (γ : ℝ) (hγ : 0 < γ)
    (τ x : ℕ → TauCeti.Assignment Q ℝ) (hτ0 : τ 0 = 0)
    (hτ_nonneg : ∀ t ⦃a b : V⦄ (e : Q a b), 0 ≤ τ t e)
    (hτ_step : ∀ t ⦃a b : V⦄ (e : Q a b),
      τ (t + 1) e = max (τ t e - γ * (N.capacity e - x t e)) 0)
    (T : ℕ) : pathwiseViolation N x T ≤ γ⁻¹ * assignmentL2Norm (τ T) := by
  have hinv_nonneg : 0 ≤ γ⁻¹ := (inv_pos.mpr hγ).le
  have hcomp : ∀ a b : V, ∀ e : Q a b, (cumViolationVec N x T e) ^ 2 ≤ γ⁻¹ ^ 2 * (τ T e) ^ 2 :=
    fun a b e ↦ by
      have hdiff_le : ∀ t, x t e - N.capacity e ≤ γ⁻¹ * (τ (t + 1) e - τ t e) := fun t ↦ by
        have hge : τ t e - γ * (N.capacity e - x t e) ≤ τ (t + 1) e := by
          rw [hτ_step t e]; exact le_max_left _ _
        calc x t e - N.capacity e = γ⁻¹ * (γ * (x t e - N.capacity e)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul]
          _ ≤ γ⁻¹ * (τ (t + 1) e - τ t e) := mul_le_mul_of_nonneg_left (by linarith) hinv_nonneg
      have hsum_le : ∑ t ∈ Finset.range T, (x t e - N.capacity e) ≤ γ⁻¹ * τ T e :=
        (Finset.sum_le_sum fun t _ ↦ hdiff_le t).trans_eq (by
          simp [← Finset.mul_sum, Finset.sum_range_sub (fun t ↦ τ t e) T, hτ0])
      rw [← mul_pow]
      exact pow_le_pow_left₀ (cumViolationVec_nonneg N x T e)
        (max_le hsum_le (mul_nonneg hinv_nonneg (hτ_nonneg T e))) 2
  rw [pathwiseViolation_def, assignmentL2Norm_def, assignmentL2Norm_def]
  calc √(∑ a : V, ∑ b : V, ∑ e : Q a b, (cumViolationVec N x T e) ^ 2)
      ≤ √(γ⁻¹ ^ 2 * ∑ a : V, ∑ b : V, ∑ e : Q a b, (τ T e) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_; simp only [Finset.mul_sum]
        exact Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
          Finset.sum_le_sum fun e _ ↦ hcomp a b e
    _ = γ⁻¹ * √(∑ a : V, ∑ b : V, ∑ e : Q a b, (τ T e) ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg γ⁻¹), Real.sqrt_sq hinv_nonneg]

/-- Under `algGradientDescent N.capacity γ` with `γ > 0`, the sample-path `L²` cumulative
constraint violation over `T` periods is bounded above by `γ⁻¹ * assignmentL2Norm (τ^(T))`. -/
theorem algGradientDescent_pathwiseViolation_le [Finite U] (γ : ℝ) (hγ : 0 < γ)
    (od : ℕ → U → V × V) (v : ℕ → U → ℝ)
    (eqChoice : ∀ t τ_t, {p : PathFlow V Q U (od t) × (U → ℝ) //
      IsEquilibrium N.latency (od t) (v t) lam τ_t p.1 p.2}) (T : ℕ) :
    pathwiseViolation N (policyEdgeFlow N lam (algGradientDescent N.capacity γ) od v eqChoice) T ≤
      γ⁻¹ * assignmentL2Norm
        (policyToll N lam (algGradientDescent N.capacity γ) od v eqChoice T) :=
  pathwiseViolation_le_of_gradientDescent N γ hγ _ _
    (algGradientDescent_policyToll_zero N lam γ od v eqChoice)
    (policyToll_nonneg N lam (isNonnegTollPolicy_algGradientDescent N.capacity γ) od v eqChoice)
    (algGradientDescent_policyToll_succ N lam γ od v eqChoice) T

/-- For any step size `0 ≤ γ ≤ 1`, nonnegative outside-option costs `lam`, and nonnegative values
of time `v`, every edge toll generated by `algGradientDescent N.capacity γ` at any period `t` is
bounded above by `maxNonnegVal lam + maxEdgeCapacity N + Fintype.card U`. -/
theorem algGradientDescent_toll_le [Fintype U] (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (od : ℕ → U → V × V) (v : ℕ → U → ℝ) (hv : ∀ t u, 0 ≤ v t u) (hlam : ∀ u, 0 ≤ lam u)
    (eqChoice : ∀ t τ_t, {p : PathFlow V Q U (od t) × (U → ℝ) //
      IsEquilibrium N.latency (od t) (v t) lam τ_t p.1 p.2}) (t : ℕ) {a b : V} (e : Q a b) :
    policyToll N lam (algGradientDescent N.capacity γ) od v eqChoice t e ≤
      maxNonnegVal lam + maxEdgeCapacity N + Fintype.card U := by
  classical
  let π := algGradientDescent N.capacity γ
  let M : ℝ := maxNonnegVal lam + maxEdgeCapacity N + Fintype.card U
  have hM0 : 0 ≤ M := add_nonneg (add_nonneg (maxNonnegVal_nonneg lam) (maxEdgeCapacity_nonneg N))
    (Nat.cast_nonneg _)
  induction t with
  | zero => simpa [π, M] using hM0
  | succ t ih =>
    rw [algGradientDescent_policyToll_succ N lam γ od v eqChoice t e]
    refine max_le ?_ hM0
    rcases lt_or_ge (maxNonnegVal lam) (policyToll N lam π od v eqChoice t e) with hgt | hle
    · have hx0 : policyEdgeFlow N lam π od v eqChoice t e = 0 := by
        rw [policyEdgeFlow_def, edgeFlow_apply_eq_sum_filter]
        refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun P hP ↦ ?_
        have heq := policy_isEquilibrium N lam π od v eqChoice t
        rcases heq.to_isBinaryFlow.1 u P with h0 | h1
        · exact h0
        · exfalso
          have hcost1 := (heq.pathCost_le h1).trans (minUserCost_le_outside _ _ _ _ _)
          have hcost2 : policyToll N lam π od v eqChoice t e ≤
              pathCost N.latency (policyToll N lam π od v eqChoice t) (v t u) P := by
            rw [pathCost_def]
            have hlat_nonneg := mul_nonneg (hv t u) (walkCost_nonneg_of_nonneg N.latency_nonneg P.1)
            have htoll_le := entry_le_walkCost_of_nonneg (fun x y e' ↦ policyToll_nonneg N lam
              (isNonnegTollPolicy_algGradientDescent N.capacity γ) od v eqChoice t e')
              P.1 e (Finset.mem_filter.mp hP).2
            linarith
          linarith [le_maxNonnegVal_of_nonneg (hlam u)]
      rw [hx0, sub_zero]; linarith [ih, mul_nonneg hγ0 (N.capacity_nonneg e)]
    · have hxle := policyEdgeFlow_le_card N lam π od v eqChoice t e
      have hx0 := policyEdgeFlow_nonneg N lam π od v eqChoice t e
      have hγx : γ * policyEdgeFlow N lam π od v eqChoice t e ≤ Fintype.card U :=
        (mul_le_mul_of_nonneg_right hγ1 hx0).trans ((one_mul _).trans_le hxle)
      have hcap0 : 0 ≤ γ * N.capacity e := mul_nonneg hγ0 (N.capacity_nonneg e)
      have hcapM : 0 ≤ maxEdgeCapacity N := maxEdgeCapacity_nonneg N
      have hM_def : M = maxNonnegVal lam + maxEdgeCapacity N + Fintype.card U := rfl
      linarith

/-- Setting step size `γ = 1 / √T` in `algGradientDescent`, for any horizon `T : ℕ` (including
`T = 0`), nonnegative values of time `v`, and nonnegative outside-option costs `lam`, both
sample-path cumulative regret and sample-path `L²` capacity constraint violation are `O(√T)`. -/
theorem algGradientDescent_pathwise_sqrt_bounds [Fintype U]
    (od : ℕ → U → V × V) (v : ℕ → U → ℝ) (hv : ∀ t u, 0 ≤ v t u) (hlam : ∀ u, 0 ≤ lam u)
    (eqChoice : ∀ t τ_t, {p : PathFlow V Q U (od t) × (U → ℝ) //
      IsEquilibrium N.latency (od t) (v t) lam τ_t p.1 p.2}) (T : ℕ) :
    let γ : ℝ := 1 / √(T : ℝ)
    let π := algGradientDescent N.capacity γ
    pathwiseRegret N lam od v (policyPathFlow N lam π od v eqChoice)
        (policyOutsideFlow N lam π od v eqChoice) T ≤
      ((edgeCard V Q : ℝ) * (Fintype.card U + maxEdgeCapacity N) ^ 2 / 2) * √(T : ℝ) ∧
    pathwiseViolation N (policyEdgeFlow N lam π od v eqChoice) T ≤
      (edgeCard V Q : ℝ) * (maxNonnegVal lam + maxEdgeCapacity N + Fintype.card U) * √(T : ℝ) := by
  intro γ π
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  · have hsqrt_pos : 0 < √(T : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)
    have hγ_pos : 0 < γ := one_div_pos.mpr hsqrt_pos
    have hγ1 : γ ≤ 1 :=
      div_le_one_of_le₀ (Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hT)) hsqrt_pos.le
    refine ⟨?_, ?_⟩
    · have hγT : γ * (T : ℝ) = √(T : ℝ) := by
        dsimp only [γ]; rw [one_div, inv_mul_eq_div, Real.div_sqrt]
      calc pathwiseRegret N lam od v (policyPathFlow N lam π od v eqChoice)
            (policyOutsideFlow N lam π od v eqChoice) T
          ≤ γ * (T : ℝ) * ((edgeCard V Q : ℝ) * (maxEdgeCapacity N + Fintype.card U) ^ 2 / 2) :=
            algGradientDescent_pathwiseRegret_le N lam γ hγ_pos od v eqChoice T
        _ = ((edgeCard V Q : ℝ) * (Fintype.card U + maxEdgeCapacity N) ^ 2 / 2) * √(T : ℝ) := by
            rw [hγT, add_comm (maxEdgeCapacity N) (Fintype.card U), mul_comm]
    · let M : ℝ := maxNonnegVal lam + maxEdgeCapacity N + Fintype.card U
      have hM0 : 0 ≤ M := add_nonneg
        (add_nonneg (maxNonnegVal_nonneg lam) (maxEdgeCapacity_nonneg N)) (Nat.cast_nonneg _)
      have hnorm_le := assignmentL2Norm_le_card_mul (policyToll N lam π od v eqChoice T) hM0
        (fun a b e ↦ policyToll_nonneg N lam
          (isNonnegTollPolicy_algGradientDescent N.capacity γ) od v eqChoice T e)
        (fun a b e ↦ algGradientDescent_toll_le N lam γ hγ_pos.le hγ1 od v hv hlam eqChoice T e)
      have hγ_inv : γ⁻¹ = √(T : ℝ) := by simp [γ]
      calc pathwiseViolation N (policyEdgeFlow N lam π od v eqChoice) T
          ≤ γ⁻¹ * assignmentL2Norm (policyToll N lam π od v eqChoice T) :=
            algGradientDescent_pathwiseViolation_le N lam γ hγ_pos od v eqChoice T
        _ ≤ γ⁻¹ * ((edgeCard V Q : ℝ) * M) :=
            mul_le_mul_of_nonneg_left hnorm_le (inv_pos.mpr hγ_pos).le
        _ = (edgeCard V Q : ℝ) * M * √(T : ℝ) := by rw [hγ_inv, mul_comm]

end SamplePathBounds

end Papers.arxiv_2203_17150
