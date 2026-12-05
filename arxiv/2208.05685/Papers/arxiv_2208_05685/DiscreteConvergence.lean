module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Quang A, Nguyen Thanh Huong, Dang
   Quang Long, "Existence results and numerical solution of fully fourth order nonlinear
   functional differential equations", arXiv:2208.05685 (v1), https://arxiv.org/abs/2208.05685.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_05685.DiscreteScheme
public import Papers.arxiv_2208_05685.Examples

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Discrete Convergence Analysis, Second-Order Recovery, and Benchmark Specializations

Formalization of discrete ball invariance under strict margin $0 \le M_b < M$, repaired global
$O(N^{-1})$ convergence of the discrete iterative method, interior/solution second-order
$O(N^{-2})$ convergence recovery when $L_7 = 0$, concrete discrete convergence theorems for
benchmarks, and strict positivity on the closed ball $B[0, 15]$ guarding $u^{3/2}$ away from
zero under standard Lean axioms.

## Main declarations

* Discrete ball invariance under strict margin: `exists_threshold_discState_mem_domainD`.
* Repaired global $O(N^{-1})$ discrete convergence: `prop4_converges_of_strictBound`,
  `prop4_canonical_converges_of_strictBound`, `thm3_converges_of_strictBound`,
  `thm3_canonical_converges_of_strictBound`.
* Second-order $O(N^{-2})$ recovery without delayed third derivative:
  `prop4_secondOrder_of_noDelayedThirdDeriv`, `prop4_canonical_secondOrder_of_noDelayedThirdDeriv`,
  `thm3_secondOrder_of_noDelayedThirdDeriv`, `thm3_canonical_secondOrder_of_noDelayedThirdDeriv`.
* Concrete benchmark applications and positivity guard: `example1_discrete_secondOrder_convergence`,
  `example3_discrete_convergence`, `example2_inducedState_pos_on_ball`.

## Source correspondence

`Paper1_11-8_.tex` (`arXiv:2208.05685v1`):
* Section 3: `exists_threshold_discState_mem_domainD`,
  `prop4_converges_of_strictBound`, `prop4_canonical_converges_of_strictBound`,
  `prop4_secondOrder_of_noDelayedThirdDeriv`, `prop4_canonical_secondOrder_of_noDelayedThirdDeriv`.
* Section 3: `thm3_converges_of_strictBound`,
  `thm3_canonical_converges_of_strictBound`, `thm3_secondOrder_of_noDelayedThirdDeriv`,
  `thm3_canonical_secondOrder_of_noDelayedThirdDeriv`.
* Section 4:
  `example1_discrete_secondOrder_convergence`, `example2_inducedState_pos_on_ball`,
  `example3_discrete_convergence`.

## Formalization Notes

See `Papers/arxiv_2208_05685/DiscreteScheme.lean` and `Papers/arxiv_2208_05685/Examples.lean` for
formal counterexamples to unguarded $O(h^2)$ convergence in `\label{prop4}`/`\label{thm3}`,
non-strict ball invariance, and the benchmark constants in `\label{eqExam2}` and `\label{eqExam3}`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2208_05685

/-! ### 1. Discrete Ball Invariance Under Strict Margin -/

section DiscreteBallInvariance

private lemma inv_384_le_greenL1Bound (m : Fin 4) : (1 / 384 : ℝ) ≤ greenL1Bound m := by
  fin_cases m
  · exact (by norm_num : (1 / 384 : ℝ) ≤ 1 / 384).trans_eq greenL1Bound_zero.symm
  · have hsqrt : Real.sqrt 3 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    exact (one_div_le_one_div_of_le (by positivity) (by linarith) :
      (1 / 384 : ℝ) ≤ 1 / (72 * Real.sqrt 3)).trans_eq greenL1Bound_one.symm
  · exact (by norm_num : (1 / 384 : ℝ) ≤ 1 / 12).trans_eq greenL1Bound_two.symm
  · exact (by norm_num : (1 / 384 : ℝ) ≤ 1 / 2).trans_eq greenL1Bound_three.symm

private lemma greenL1Bound_le_half (m : Fin 4) : greenL1Bound m ≤ 1 / 2 := by
  fin_cases m
  · exact greenL1Bound_zero.le.trans (by norm_num)
  · have hsqrt : 1 ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
    exact greenL1Bound_one.le.trans
      (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith))
  · exact greenL1Bound_two.le.trans (by norm_num)
  · exact greenL1Bound_three.le.trans (by norm_num)

private lemma discOp_ball_bound_of_threshold {M_b M c_m : ℝ} {m : Fin 4} {N : ℕ}
    (hN : 0 < N) (hM_b : 0 ≤ M_b) (hM_lt : M_b < M) (hc : c_m ≤ 11 / 4)
    (hThresh : (11 / 4 : ℝ) * M_b ≤ (1 / 384 : ℝ) * (M - M_b) * (N : ℝ)) :
    (greenL1Bound m + c_m / (N : ℝ)) * M_b ≤ greenL1Bound m * M := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hgreen := inv_384_le_greenL1Bound m
  have h1 : (11 / 4 : ℝ) * M_b ≤ greenL1Bound m * (M - M_b) * (N : ℝ) :=
    hThresh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hgreen (sub_nonneg.mpr hM_lt.le)) hN_pos.le)
  have h2 : (11 / 4 : ℝ) / (N : ℝ) * M_b ≤ greenL1Bound m * (M - M_b) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hN_pos]; exact h1
  have h3 : c_m / (N : ℝ) * M_b ≤ (11 / 4 : ℝ) / (N : ℝ) * M_b :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc hN_pos.le) hM_b
  linarith

private lemma discState_mem_domainD_of_bound (prob : BVPProblem) {M_b M : ℝ} {ψ : ℝ → ℝ}
    {N : ℕ} (hN : 0 < N) (hM_b : 0 ≤ M_b) (hM_lt : M_b < M)
    (hThresh : (11 / 4 : ℝ) * M_b ≤ (1 / 384 : ℝ) * (M - M_b) * (N : ℝ))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hψ_bd : ∀ j ≤ N, |ψ (gridNode N j)| ≤ M_b) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (t, prob.discState N ψ t) ∈ prob.domainD M := by
  have h0 : ∀ {x : ℝ}, x ∈ Icc 0 1 → |discOp0 N ψ x| ≤ greenL1Bound 0 * M := fun hx ↦ by
    have ha := abs_discOp0_le hN hx hψ_bd
    have hb := discOp_ball_bound_of_threshold (m := 0) (c_m := 1 / 64) hN hM_b hM_lt
      (by norm_num) hThresh
    rw [show 1 / (64 * (N : ℝ)) = (1 / 64) / (N : ℝ) by ring] at ha
    exact ha.trans hb
  have h1 : ∀ {x : ℝ}, x ∈ Icc 0 1 → |discOp1 N ψ x| ≤ greenL1Bound 1 * M := fun hx ↦ by
    have ha := abs_discOp1_le hN hx hψ_bd
    have hb := discOp_ball_bound_of_threshold (m := 1) (c_m := 1 / 24) hN hM_b hM_lt
      (by norm_num) hThresh
    rw [show 1 / (24 * (N : ℝ)) = (1 / 24) / (N : ℝ) by ring] at ha
    exact ha.trans hb
  have h2 : ∀ {x : ℝ}, x ∈ Icc 0 1 → |discOp2 N ψ x| ≤ greenL1Bound 2 * M := fun hx ↦ by
    have ha := abs_discOp2_le hN hx hψ_bd
    have hb := discOp_ball_bound_of_threshold (m := 2) (c_m := 1 / 2) hN hM_b hM_lt
      (by norm_num) hThresh
    rw [show 1 / (2 * (N : ℝ)) = (1 / 2) / (N : ℝ) by ring] at ha
    exact ha.trans hb
  have h3 : ∀ {x : ℝ}, x ∈ Icc 0 1 → |discOp3 N ψ x| ≤ greenL1Bound 3 * M := fun hx ↦ by
    have ha := abs_discOp3_le hN hx hψ_bd
    have hb := discOp_ball_bound_of_threshold (m := 3) (c_m := 11 / 4) hN hM_b hM_lt
      le_rfl hThresh
    rw [show 11 / (4 * (N : ℝ)) = (11 / 4) / (N : ℝ) by ring] at ha
    exact ha.trans hb
  refine ⟨ht, fun i ↦ ?_⟩
  have hbnd : ∀ (m : Fin 4) {s : ℝ} (hs : s ∈ Icc 0 1) (op : ℝ → ℝ),
      |op s| ≤ greenL1Bound m * M →
      |iteratedDeriv m.1 prob.hermitePoly s + op s| ≤
        prob.hermiteDerivNorm m + greenL1Bound m * M := fun m {s} hs op hop ↦
    (abs_add_le _ _).trans (add_le_add
      (prob.abs_iteratedDeriv_hermitePoly_le_hermiteDerivNorm m hs) hop)
  fin_cases i
  · exact hbnd 0 ht _ (h0 ht)
  · exact hbnd 0 (hφ_mem 0 t ht) _ (h0 (hφ_mem 0 t ht))
  · change |deriv prob.hermitePoly t + discOp1 N ψ t| ≤
      prob.hermiteDerivNorm 1 + greenL1Bound 1 * M
    simpa only [Fin.val_one, iteratedDeriv_one] using hbnd 1 ht _ (h1 ht)
  · change |deriv prob.hermitePoly (prob.φ 1 t) + discOp1 N ψ (prob.φ 1 t)| ≤
      prob.hermiteDerivNorm 1 + greenL1Bound 1 * M
    simpa only [Fin.val_one, iteratedDeriv_one] using hbnd 1 (hφ_mem 1 t ht) _ (h1 (hφ_mem 1 t ht))
  · exact hbnd 2 ht _ (h2 ht)
  · exact hbnd 2 (hφ_mem 2 t ht) _ (h2 (hφ_mem 2 t ht))
  · exact hbnd 3 ht _ (h3 ht)
  · exact hbnd 3 (hφ_mem 3 t ht) _ (h3 (hφ_mem 3 t ht))

/-- Uniform mesh-refinement threshold ensuring that all discrete fixed-point states
`(t, prob.discState N (discPsi prob ψ₀ N k) t)` remain inside `prob.domainD M` and all discrete
iterates satisfy `|discPsi prob ψ₀ N k t| ≤ M_b` on `[0, 1]` whenever `0 ≤ M_b < M`. -/
theorem exists_threshold_discState_mem_domainD (prob : BVPProblem) {M_b M : ℝ} {ψ₀ : ℝ → ℝ}
    (hM_b : 0 ≤ M_b) (hM_lt : M_b < M)
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M_b)
    (hψ₀_bd : ∀ t ∈ Icc 0 1, |ψ₀ t| ≤ M_b) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N → ∀ (k : ℕ) {t : ℝ}, t ∈ Icc 0 1 →
      (t, prob.discState N (discPsi prob ψ₀ N k) t) ∈ prob.domainD M ∧
        |discPsi prob ψ₀ N k t| ≤ M_b := by
  have hden : 0 < (1 / 384 : ℝ) * (M - M_b) := mul_pos (by norm_num) (sub_pos.mpr hM_lt)
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge ((11 / 4 : ℝ) * M_b / ((1 / 384 : ℝ) * (M - M_b)))
  refine ⟨max 1 N₁, lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 N₁), fun {N} hN k {t} ht ↦ ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 N₁)) hN
  have hN₁_le : (N₁ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr ((le_max_right 1 N₁).trans hN)
  have hThresh : (11 / 4 : ℝ) * M_b ≤ (1 / 384 : ℝ) * (M - M_b) * (N : ℝ) :=
    ((div_le_iff₀ hden).mp (hN₁.trans hN₁_le)).trans_eq (by ring)
  have hpsi_bd : ∀ n : ℕ, ∀ s ∈ Icc 0 1, |discPsi prob ψ₀ N n s| ≤ M_b := by
    intro n
    induction n with
    | zero => intro s hs; rw [discPsi_zero]; exact hψ₀_bd s hs
    | succ n ih =>
      intro s hs
      have hmem := discState_mem_domainD_of_bound prob hN_pos hM_b hM_lt hThresh hφ_mem
        (fun j hj ↦ ih _ (gridNode_mem_Icc hN_pos hj)) hs
      rw [discPsi_succ_apply, prob.discOpA_apply]
      exact hf_bd _ hmem
  exact ⟨discState_mem_domainD_of_bound prob hN_pos hM_b hM_lt hThresh hφ_mem
      (fun j hj ↦ hpsi_bd k _ (gridNode_mem_Icc hN_pos hj)) ht,
    hpsi_bd k t ht⟩

end DiscreteBallInvariance

/-! ### 2. Shared Quadrature, Recurrence, and Interior-Norm Helpers -/

section SharedConvergenceHelpers

private noncomputable def discIntSupNorm (N : ℕ) (g : ℝ → ℝ) : ℝ :=
  if h : 2 ≤ N then
    (Finset.Ico 1 N).sup' ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, h⟩⟩ fun i ↦ |g (gridNode N i)|
  else 0

private lemma discIntSupNorm_nonneg (N : ℕ) (g : ℝ → ℝ) : 0 ≤ discIntSupNorm N g := by
  dsimp only [discIntSupNorm]
  split_ifs with hN
  · exact (abs_nonneg _).trans
      (Finset.le_sup' (fun i ↦ |g (gridNode N i)|) (Finset.mem_Ico.mpr ⟨le_rfl, hN⟩))
  · exact le_rfl

private lemma abs_le_discIntSupNorm {N i : ℕ} (hN : 2 ≤ N) (hi0 : 0 < i) (hiN : i < N)
    (g : ℝ → ℝ) : |g (gridNode N i)| ≤ discIntSupNorm N g := by
  dsimp only [discIntSupNorm]
  split_ifs
  exact Finset.le_sup' (fun j ↦ |g (gridNode N j)|) (Finset.mem_Ico.mpr ⟨hi0, hiN⟩)

private lemma discIntSupNorm_le_iff {N : ℕ} (hN : 2 ≤ N) (g : ℝ → ℝ) (B : ℝ) :
    discIntSupNorm N g ≤ B ↔ ∀ i, 0 < i → i < N → |g (gridNode N i)| ≤ B := by
  dsimp only [discIntSupNorm]
  split_ifs
  exact ⟨fun h i hi0 hiN ↦ (Finset.le_sup' (fun j ↦ |g (gridNode N j)|)
        (Finset.mem_Ico.mpr ⟨hi0, hiN⟩)).trans h,
      fun h ↦ Finset.sup'_le _ _ fun i hi ↦ h i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2⟩

private lemma geometric_rec_bound {e : ℕ → ℝ} {qbar B : ℝ}
    (he0 : e 0 = 0) (hq0 : 0 ≤ qbar) (hq1 : qbar < 1) (hB : 0 ≤ B)
    (hrec : ∀ k : ℕ, e (k + 1) ≤ qbar * e k + B) (k : ℕ) :
    e k ≤ B / (1 - qbar) := by
  have h1q : 0 < 1 - qbar := sub_pos.mpr hq1
  induction k with
  | zero => rw [he0]; exact div_nonneg hB h1q.le
  | succ k ih =>
    calc e (k + 1) ≤ qbar * e k + B := hrec k
      _ ≤ qbar * (B / (1 - qbar)) + B := add_le_add (mul_le_mul_of_nonneg_left ih hq0) le_rfl
      _ = B / (1 - qbar) := by field_simp [h1q.ne']; ring

private lemma div_sq_le_div {c : ℝ} {N : ℕ} (hc : 0 ≤ c) (hN : 0 < N) :
    c / (N : ℝ) ^ 2 ≤ c / (N : ℝ) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  exact div_le_div_of_nonneg_left hc hN_pos (by nlinarith)

private lemma exists_uniform_iterPsi_quadrature_constants (prob : BVPProblem) {M : ℝ} {ψ₀ : ℝ → ℝ}
    (hM : 0 < M)
    (hφ_cd : ∀ m, ContDiffOn ℝ 2 (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cd : ContDiffOn ℝ 2 (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (hψ₀_cd : ContDiffOn ℝ 2 ψ₀ (Icc 0 1))
    (hψ₀_bd : ∀ t ∈ Icc 0 1, |ψ₀ t| ≤ M) :
    ∃ Q_int Q_glob : ℝ, 0 ≤ Q_int ∧ Q_int ≤ Q_glob ∧ ∀ {N : ℕ} (k : ℕ), 0 < N →
      (∀ {x : ℝ}, x ∈ Icc 0 1 →
        |ODE.clampedBeamOp0 (iterPsi prob ψ₀ k) x - discOp0 N (iterPsi prob ψ₀ k) x| ≤
          Q_int / (N : ℝ) ^ 2) ∧
      (∀ {x : ℝ}, x ∈ Icc 0 1 →
        |ODE.clampedBeamOp1 (iterPsi prob ψ₀ k) x - discOp1 N (iterPsi prob ψ₀ k) x| ≤
          Q_int / (N : ℝ) ^ 2) ∧
      (∀ {x : ℝ}, x ∈ Icc 0 1 →
        |ODE.clampedBeamOp2 (iterPsi prob ψ₀ k) x - discOp2 N (iterPsi prob ψ₀ k) x| ≤
          Q_int / (N : ℝ) ^ 2) ∧
      (∀ i, 0 < i → i < N →
        |ODE.clampedBeamOp3 (iterPsi prob ψ₀ k) (gridNode N i) -
            discOp3 N (iterPsi prob ψ₀ k) (gridNode N i)| ≤
          Q_int / (N : ℝ) ^ 2) ∧
      (∀ {x : ℝ}, x ∈ Icc 0 1 →
        |ODE.clampedBeamOp3 (iterPsi prob ψ₀ k) x - discOp3 N (iterPsi prob ψ₀ k) x| ≤
          Q_glob / (N : ℝ)) := by
  obtain ⟨B₀, B₁, B₂, hB₀, hB₁, hB₂, hB⟩ :=
    exists_uniform_c2_bound_iterPsi prob hM hφ_cd hφ_mem hf_cd hf_bd hψ₀_cd hψ₀_bd
  let Q₀ : ℝ := ((145 / 432 : ℝ) * B₀ + (3 / 32) * B₁ + (1 / 192) * B₂) / 12
  let Q₁ : ℝ := ((3 / 2 : ℝ) * B₀ + (5 / 12) * B₁ + (1 / 24) * B₂) / 12
  let Q₂ : ℝ := (10 * B₀ + (26 / 9 : ℝ) * B₁ + (4 / 27) * B₂) / 12
  let Q₃_int : ℝ := (6 * B₀ + 3 * B₁ + B₂) / 12
  let Q_int : ℝ := max (max Q₀ Q₁) (max Q₂ Q₃_int)
  let Q_glob : ℝ := max Q_int (4 * B₀ + Q₃_int)
  have hQ₀_nn : 0 ≤ Q₀ := by dsimp only [Q₀]; positivity
  have hQ_int_nn : 0 ≤ Q_int := hQ₀_nn.trans ((le_max_left Q₀ Q₁).trans (le_max_left _ _))
  refine ⟨Q_int, Q_glob, hQ_int_nn, le_max_left _ _, fun {N} k hN ↦ ?_⟩
  have hψk_cd := (prop2 prob hφ_cd hφ_mem hf_cd hf_bd hψ₀_cd hψ₀_bd k).1
  have hm0 : ∀ s ∈ Icc 0 1, |iterPsi prob ψ₀ k s| ≤ B₀ := fun s hs ↦ (hB k s hs).1
  have hm1 : ∀ s ∈ Icc 0 1, |derivWithin (iterPsi prob ψ₀ k) (Icc 0 1) s| ≤ B₁ :=
    fun s hs ↦ (hB k s hs).2.1
  have hm2 : ∀ s ∈ Icc 0 1, |iteratedDerivWithin 2 (iterPsi prob ψ₀ k) (Icc 0 1) s| ≤ B₂ :=
    fun s hs ↦ (hB k s hs).2.2
  have hN2 : (0 : ℝ) ≤ (N : ℝ) ^ 2 := sq_nonneg _
  have h0 : ∀ {x : ℝ}, x ∈ Icc 0 1 →
      |ODE.clampedBeamOp0 (iterPsi prob ψ₀ k) x - discOp0 N (iterPsi prob ψ₀ k) x| ≤
        Q_int / (N : ℝ) ^ 2 := fun {x} hx ↦ by
    rw [discOp0_apply]
    refine (ODE.abs_clampedBeamOp0_sub_compositeTrapezoidal_le_of_bounds
      hψk_cd hN hx hm0 hm1 hm2).trans ?_
    rw [show ((145 / 432 : ℝ) * B₀ + (3 / 32) * B₁ + (1 / 192) * B₂) / (12 * (N : ℝ) ^ 2) =
      Q₀ / (N : ℝ) ^ 2 by dsimp only [Q₀]; ring]
    exact div_le_div_of_nonneg_right ((le_max_left Q₀ Q₁).trans (le_max_left _ _)) hN2
  have h1 : ∀ {x : ℝ}, x ∈ Icc 0 1 →
      |ODE.clampedBeamOp1 (iterPsi prob ψ₀ k) x - discOp1 N (iterPsi prob ψ₀ k) x| ≤
        Q_int / (N : ℝ) ^ 2 := fun {x} hx ↦ by
    rw [discOp1_apply]
    refine (ODE.abs_clampedBeamOp1_sub_compositeTrapezoidal_le_of_bounds
      hψk_cd hN hx hm0 hm1 hm2).trans ?_
    rw [show ((3 / 2 : ℝ) * B₀ + (5 / 12) * B₁ + (1 / 24) * B₂) / (12 * (N : ℝ) ^ 2) =
      Q₁ / (N : ℝ) ^ 2 by dsimp only [Q₁]; ring]
    exact div_le_div_of_nonneg_right ((le_max_right Q₀ Q₁).trans (le_max_left _ _)) hN2
  have h2 : ∀ {x : ℝ}, x ∈ Icc 0 1 →
      |ODE.clampedBeamOp2 (iterPsi prob ψ₀ k) x - discOp2 N (iterPsi prob ψ₀ k) x| ≤
        Q_int / (N : ℝ) ^ 2 := fun {x} hx ↦ by
    rw [discOp2_apply]
    refine (ODE.abs_clampedBeamOp2_sub_compositeTrapezoidal_le_of_bounds
      hψk_cd hN hx hm0 hm1 hm2).trans ?_
    rw [show (10 * B₀ + (26 / 9 : ℝ) * B₁ + (4 / 27) * B₂) / (12 * (N : ℝ) ^ 2) =
      Q₂ / (N : ℝ) ^ 2 by dsimp only [Q₂]; ring]
    exact div_le_div_of_nonneg_right ((le_max_left Q₂ Q₃_int).trans (le_max_right _ _)) hN2
  have h3_int : ∀ i, 0 < i → i < N →
      |ODE.clampedBeamOp3 (iterPsi prob ψ₀ k) (gridNode N i) -
          discOp3 N (iterPsi prob ψ₀ k) (gridNode N i)| ≤ Q_int / (N : ℝ) ^ 2 :=
    fun i hi0 hiN ↦ by
      rw [discOp3_apply, gridNode_def]
      refine (ODE.abs_clampedBeamOp3_sub_compositeTrapezoidal_node_le_of_bounds
        hψk_cd hN hi0 hiN hm0 hm1 hm2).trans ?_
      rw [show (6 * B₀ + 3 * B₁ + B₂) / (12 * (N : ℝ) ^ 2) =
        Q₃_int / (N : ℝ) ^ 2 by dsimp only [Q₃_int]; ring]
      exact div_le_div_of_nonneg_right ((le_max_right Q₂ Q₃_int).trans (le_max_right _ _)) hN2
  have h3_glob : ∀ {x : ℝ}, x ∈ Icc 0 1 →
      |ODE.clampedBeamOp3 (iterPsi prob ψ₀ k) x - discOp3 N (iterPsi prob ψ₀ k) x| ≤
        Q_glob / (N : ℝ) := fun {x} _ ↦ by
    rw [discOp3_apply]
    refine (ODE.abs_clampedBeamOp3_sub_compositeTrapezoidal_le_of_bounds
      x hψk_cd hN hm0 hm1 hm2).trans ?_
    have hQ₃_nn : 0 ≤ Q₃_int := by dsimp only [Q₃_int]; positivity
    have hsplit : 4 * B₀ / (N : ℝ) + (6 * B₀ + 3 * B₁ + B₂) / (12 * (N : ℝ) ^ 2) =
        4 * B₀ / (N : ℝ) + Q₃_int / (N : ℝ) ^ 2 := by dsimp only [Q₃_int]; ring
    rw [hsplit]
    have hdiv := div_sq_le_div hQ₃_nn hN
    refine (add_le_add le_rfl hdiv).trans ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right (le_max_right _ _) (Nat.cast_pos.mpr hN).le
  exact ⟨h0, h1, h2, h3_int, h3_glob⟩

private lemma exists_contraction_threshold {L : Fin 8 → ℝ} (hq : contractionConst L < 1) :
    let R_L : ℝ :=
      (L 0 + L 1) / 64 + (L 2 + L 3) / 24 + (L 4 + L 5) / 2 + (L 6 + L 7) * (11 / 4)
    ∃ N₂ : ℕ, 0 < N₂ ∧ ∀ {N : ℕ}, N₂ ≤ N →
      contractionConst L + R_L / (N : ℝ) ≤ (1 + contractionConst L) / 2 := by
  intro R_L
  have h1q : 0 < 1 - contractionConst L := sub_pos.mpr hq
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * R_L / (1 - contractionConst L))
  refine ⟨max 1 n, lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 n), fun {N} hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 n)) hN)
  have hn_le : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr ((le_max_right 1 n).trans hN)
  have hmul : 2 * R_L ≤ (1 - contractionConst L) * (N : ℝ) :=
    ((div_le_iff₀ h1q).mp (hn.trans hn_le)).trans_eq (mul_comm _ _)
  have hdiv : R_L / (N : ℝ) ≤ (1 - contractionConst L) / 2 := by
    rw [div_le_div_iff₀ hN_pos zero_lt_two]; linarith
  linarith

private lemma discOp_sub_clampedBeamOp_le
    (discOp : ℕ → (ℝ → ℝ) → ℝ → ℝ) (op : (ℝ → ℝ) → ℝ → ℝ)
    (hsub : ∀ N ψ₁ ψ₂ x, discOp N (fun s ↦ ψ₁ s - ψ₂ s) x = discOp N ψ₁ x - discOp N ψ₂ x)
    {ψ₁ ψ₂ : ℝ → ℝ} {N : ℕ} {x bound_diff bound_quad : ℝ}
    (hd : |discOp N (fun s ↦ ψ₁ s - ψ₂ s) x| ≤ bound_diff)
    (hq : |op ψ₂ x - discOp N ψ₂ x| ≤ bound_quad) :
    |discOp N ψ₁ x - op ψ₂ x| ≤ bound_diff + bound_quad := by
  have hid : discOp N ψ₁ x - op ψ₂ x =
      discOp N (fun s ↦ ψ₁ s - ψ₂ s) x + (discOp N ψ₂ x - op ψ₂ x) := by
    rw [hsub]; ring
  rw [hid, abs_sub_comm (op ψ₂ x) (discOp N ψ₂ x)] at *
  exact (abs_add_le _ _).trans (add_le_add hd hq)

private lemma discOp0123_sum_le {L : Fin 8 → ℝ} {N : ℕ} {e Q : ℝ}
    {d₀ d₁ d₂ d₃ d₄ d₅ d₆ d₇ : ℝ} (hN : 0 < N) (hL_nn : ∀ i, 0 ≤ L i)
    (h0 : d₀ ≤ (greenL1Bound 0 + 1 / (64 * (N : ℝ))) * e + Q)
    (h1 : d₁ ≤ (greenL1Bound 0 + 1 / (64 * (N : ℝ))) * e + Q)
    (h2 : d₂ ≤ (greenL1Bound 1 + 1 / (24 * (N : ℝ))) * e + Q)
    (h3 : d₃ ≤ (greenL1Bound 1 + 1 / (24 * (N : ℝ))) * e + Q)
    (h4 : d₄ ≤ (greenL1Bound 2 + 1 / (2 * (N : ℝ))) * e + Q)
    (h5 : d₅ ≤ (greenL1Bound 2 + 1 / (2 * (N : ℝ))) * e + Q)
    (h6 : d₆ ≤ (greenL1Bound 3 + 11 / (4 * (N : ℝ))) * e + Q)
    (h7 : L 7 * d₇ ≤ L 7 * ((greenL1Bound 3 + 11 / (4 * (N : ℝ))) * e + Q)) :
    L 0 * d₀ + L 1 * d₁ + L 2 * d₂ + L 3 * d₃ +
        L 4 * d₄ + L 5 * d₅ + L 6 * d₆ + L 7 * d₇ ≤
      (contractionConst L +
          ((L 0 + L 1) / 64 + (L 2 + L 3) / 24 + (L 4 + L 5) / 2 + (L 6 + L 7) * (11 / 4)) /
            (N : ℝ)) * e +
        (∑ i : Fin 8, L i) * Q := by
  have m0 := mul_le_mul_of_nonneg_left h0 (hL_nn 0)
  have m1 := mul_le_mul_of_nonneg_left h1 (hL_nn 1)
  have m2 := mul_le_mul_of_nonneg_left h2 (hL_nn 2)
  have m3 := mul_le_mul_of_nonneg_left h3 (hL_nn 3)
  have m4 := mul_le_mul_of_nonneg_left h4 (hL_nn 4)
  have m5 := mul_le_mul_of_nonneg_left h5 (hL_nn 5)
  have m6 := mul_le_mul_of_nonneg_left h6 (hL_nn 6)
  have hn0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  rw [contractionConst_def, Fin.sum_univ_eight]
  have hsum := add_le_add (add_le_add (add_le_add m0 m1) (add_le_add m2 m3))
    (add_le_add (add_le_add m4 m5) (add_le_add m6 h7))
  have hlin : L 0 * d₀ + L 1 * d₁ + L 2 * d₂ + L 3 * d₃ +
      L 4 * d₄ + L 5 * d₅ + L 6 * d₆ + L 7 * d₇ ≤
      L 0 * ((greenL1Bound 0 + 1 / (64 * (N : ℝ))) * e + Q) +
        L 1 * ((greenL1Bound 0 + 1 / (64 * (N : ℝ))) * e + Q) +
        L 2 * ((greenL1Bound 1 + 1 / (24 * (N : ℝ))) * e + Q) +
        L 3 * ((greenL1Bound 1 + 1 / (24 * (N : ℝ))) * e + Q) +
        L 4 * ((greenL1Bound 2 + 1 / (2 * (N : ℝ))) * e + Q) +
        L 5 * ((greenL1Bound 2 + 1 / (2 * (N : ℝ))) * e + Q) +
        L 6 * ((greenL1Bound 3 + 11 / (4 * (N : ℝ))) * e + Q) +
        L 7 * ((greenL1Bound 3 + 11 / (4 * (N : ℝ))) * e + Q) := by linarith
  exact hlin.trans_eq (by field_simp [hn0]; ring)

private lemma discSupNorm_congr_Icc {N : ℕ} (hN : 0 < N) {g₁ g₂ : ℝ → ℝ}
    (hEq : EqOn g₁ g₂ (Icc 0 1)) : discSupNorm N g₁ = discSupNorm N g₂ := by
  refine le_antisymm ((discSupNorm_le_iff N g₁ _).2 fun i hi ↦ ?_)
    ((discSupNorm_le_iff N g₂ _).2 fun i hi ↦ ?_)
  · rw [hEq (gridNode_mem_Icc hN hi)]; exact abs_le_discSupNorm hi g₂
  · rw [← hEq (gridNode_mem_Icc hN hi)]; exact abs_le_discSupNorm hi g₁

end SharedConvergenceHelpers

/-! ### 3. Repaired Global $O(N^{-1})$ Convergence (Proposition 4 and Theorem 3) -/

section FirstOrderConvergence

/-- Repaired discrete-iteration convergence under a strict bound `0 ≤ M_b < M`: for `N ≥ N₀`,
the discrete iterates `discPsi`, `discU`, `discY`, `discV`, `discZ` converge to the continuous
iterates at rate `O(N⁻¹)` in `discSupNorm N`, uniformly in `k : ℕ`. -/
theorem prop4_converges_of_strictBound (prob : BVPProblem) {M_b M : ℝ} {L : Fin 8 → ℝ}
    {ψ₀ : ℝ → ℝ} (hM_b : 0 ≤ M_b) (hM_lt : M_b < M)
    (hφ_cd : ∀ m, ContDiffOn ℝ 2 (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cd : ContDiffOn ℝ 2 (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M_b)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1)
    (hψ₀_cd : ContDiffOn ℝ 2 ψ₀ (Icc 0 1))
    (hψ₀_bd : ∀ t ∈ Icc 0 1, |ψ₀ t| ≤ M_b) :
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 < N₀ ∧ 0 ≤ C ∧ ∀ {N : ℕ}, N₀ ≤ N → ∀ k : ℕ,
      discSupNorm N (fun t ↦ discPsi prob ψ₀ N k t - iterPsi prob ψ₀ k t) ≤ C / (N : ℝ) ∧
        discSupNorm N (fun t ↦ discU prob ψ₀ N k t - iterU prob ψ₀ k t) ≤ C / (N : ℝ) ∧
        discSupNorm N (fun t ↦ discY prob ψ₀ N k t - iterY prob ψ₀ k t) ≤ C / (N : ℝ) ∧
        discSupNorm N (fun t ↦ discV prob ψ₀ N k t - iterV prob ψ₀ k t) ≤ C / (N : ℝ) ∧
        discSupNorm N (fun t ↦ discZ prob ψ₀ N k t - iterZ prob ψ₀ k t) ≤ C / (N : ℝ) := by
  have hM : 0 < M := hM_b.trans_lt hM_lt
  have hφ_cont : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1) := fun m ↦ (hφ_cd m).continuousOn
  have hf_bd' : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M := fun p hp ↦ (hf_bd p hp).trans hM_lt.le
  have hψ₀_bd' : ∀ t ∈ Icc 0 1, |ψ₀ t| ≤ M := fun t ht ↦ (hψ₀_bd t ht).trans hM_lt.le
  obtain ⟨N₁, hN₁_pos, hBall⟩ :=
    exists_threshold_discState_mem_domainD prob hM_b hM_lt hφ_mem hf_bd hψ₀_bd
  obtain ⟨Q_int, Q_glob, hQ_int_nn, hQ_le, hQuad⟩ :=
    exists_uniform_iterPsi_quadrature_constants prob hM hφ_cd hφ_mem hf_cd hf_bd' hψ₀_cd hψ₀_bd'
  have hQ_glob_nn : 0 ≤ Q_glob := hQ_int_nn.trans hQ_le
  obtain ⟨N₂, _, hContr⟩ := exists_contraction_threshold hq
  let qbar : ℝ := (1 + contractionConst L) / 2
  have hqbar0 : 0 ≤ qbar := by
    dsimp only [qbar]; linarith [contractionConst_nonneg L hL_nn]
  have hqbar1 : qbar < 1 := by dsimp only [qbar]; linarith
  let Lsum : ℝ := ∑ i : Fin 8, L i
  have hLsum_nn : 0 ≤ Lsum := Finset.sum_nonneg fun i _ ↦ hL_nn i
  let C_ψ : ℝ := (Lsum * Q_glob) / (1 - qbar)
  have hC_ψ_nn : 0 ≤ C_ψ := div_nonneg (mul_nonneg hLsum_nn hQ_glob_nn) (sub_pos.mpr hqbar1).le
  let C : ℝ := (13 / 4 : ℝ) * C_ψ + Q_glob
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨max N₁ N₂, C, lt_of_lt_of_le hN₁_pos (le_max_left N₁ N₂), hC_nn, fun {N} hN k ↦ ?_⟩
  have hN₁ : N₁ ≤ N := (le_max_left N₁ N₂).trans hN
  have hN₂ : N₂ ≤ N := (le_max_right N₁ N₂).trans hN
  have hN_pos : 0 < N := lt_of_lt_of_le hN₁_pos hN₁
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN_pos
  have hN_pos_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let e : ℕ → ℝ := fun n ↦ discSupNorm N (fun t ↦ discPsi prob ψ₀ N n t - iterPsi prob ψ₀ n t)
  have he0 : e 0 = 0 := by
    apply le_antisymm _ (discSupNorm_nonneg N _)
    rw [discSupNorm_le_iff]
    intro i _; simp only [discPsi_zero, iterPsi_zero, sub_self, abs_zero, le_refl]
  have hrec : ∀ n : ℕ, e (n + 1) ≤ qbar * e n + (Lsum * Q_glob) / (N : ℝ) := fun n ↦ by
    rw [show e (n + 1) =
        discSupNorm N (fun t ↦ discPsi prob ψ₀ N (n + 1) t - iterPsi prob ψ₀ (n + 1) t) from rfl,
      discSupNorm_le_iff]
    intro i hi
    let t := gridNode N i
    have ht : t ∈ Icc 0 1 := gridNode_mem_Icc hN_pos hi
    have hmem_d : (t, prob.discState N (discPsi prob ψ₀ N n) t) ∈ prob.domainD M :=
      (hBall hN₁ n ht).1
    have hmem_c : (t, prob.inducedState (iterPsi prob ψ₀ n) t) ∈ prob.domainD M :=
      prob.inducedState_mem_domainD
        (iterPsi_continuousOn prob hφ_cont hφ_mem hf_cd.continuousOn hf_bd'
          hψ₀_cd.continuousOn hψ₀_bd' n)
        (fun s hs ↦ iterPsi_abs_le prob hφ_cont hφ_mem hf_cd.continuousOn hf_bd'
          hψ₀_cd.continuousOn hψ₀_bd' n hs) hφ_mem ht
    have hlip := hf_lip t _ _ hmem_d hmem_c
    rw [Fin.sum_univ_eight] at hlip
    simp only [BVPProblem.discState_zero, BVPProblem.discState_one, BVPProblem.discState_two,
      BVPProblem.discState_three, BVPProblem.discState_four, BVPProblem.discState_five,
      BVPProblem.discState_six, BVPProblem.discState_seven, BVPProblem.inducedState_zero,
      BVPProblem.inducedState_one, BVPProblem.inducedState_two, BVPProblem.inducedState_three,
      BVPProblem.inducedState_four, BVPProblem.inducedState_five, BVPProblem.inducedState_six,
      BVPProblem.inducedState_seven, add_sub_add_left_eq_sub] at hlip
    have hq_n := hQuad n hN_pos
    have hnodal : ∀ j ≤ N, |discPsi prob ψ₀ N n (gridNode N j) -
        iterPsi prob ψ₀ n (gridNode N j)| ≤ e n := fun j hj ↦
      abs_le_discSupNorm hj (fun t ↦ discPsi prob ψ₀ N n t - iterPsi prob ψ₀ n t)
    have h_op0 : ∀ {x : ℝ}, x ∈ Icc 0 1 →
        |discOp0 N (discPsi prob ψ₀ N n) x - ODE.clampedBeamOp0 (iterPsi prob ψ₀ n) x| ≤
          (greenL1Bound 0 + 1 / (64 * (N : ℝ))) * e n + Q_glob / (N : ℝ) := fun hx ↦
      discOp_sub_clampedBeamOp_le discOp0 ODE.clampedBeamOp0 discOp0_sub
        (abs_discOp0_le hN_pos hx hnodal)
        ((hq_n.1 hx).trans ((div_sq_le_div hQ_int_nn hN_pos).trans
          (div_le_div_of_nonneg_right hQ_le hN_pos_r.le)))
    have h_op1 : ∀ {x : ℝ}, x ∈ Icc 0 1 →
        |discOp1 N (discPsi prob ψ₀ N n) x - ODE.clampedBeamOp1 (iterPsi prob ψ₀ n) x| ≤
          (greenL1Bound 1 + 1 / (24 * (N : ℝ))) * e n + Q_glob / (N : ℝ) := fun hx ↦
      discOp_sub_clampedBeamOp_le discOp1 ODE.clampedBeamOp1 discOp1_sub
        (abs_discOp1_le hN_pos hx hnodal)
        ((hq_n.2.1 hx).trans ((div_sq_le_div hQ_int_nn hN_pos).trans
          (div_le_div_of_nonneg_right hQ_le hN_pos_r.le)))
    have h_op2 : ∀ {x : ℝ}, x ∈ Icc 0 1 →
        |discOp2 N (discPsi prob ψ₀ N n) x - ODE.clampedBeamOp2 (iterPsi prob ψ₀ n) x| ≤
          (greenL1Bound 2 + 1 / (2 * (N : ℝ))) * e n + Q_glob / (N : ℝ) := fun hx ↦
      discOp_sub_clampedBeamOp_le discOp2 ODE.clampedBeamOp2 discOp2_sub
        (abs_discOp2_le hN_pos hx hnodal)
        ((hq_n.2.2.1 hx).trans ((div_sq_le_div hQ_int_nn hN_pos).trans
          (div_le_div_of_nonneg_right hQ_le hN_pos_r.le)))
    have h_op3 : ∀ {x : ℝ}, x ∈ Icc 0 1 →
        |discOp3 N (discPsi prob ψ₀ N n) x - ODE.clampedBeamOp3 (iterPsi prob ψ₀ n) x| ≤
          (greenL1Bound 3 + 11 / (4 * (N : ℝ))) * e n + Q_glob / (N : ℝ) := fun hx ↦
      discOp_sub_clampedBeamOp_le discOp3 ODE.clampedBeamOp3 discOp3_sub
        (abs_discOp3_le hN_pos hx hnodal) (hq_n.2.2.2.2 hx)
    have hsum := discOp0123_sum_le hN_pos hL_nn (h_op0 ht) (h_op0 (hφ_mem 0 t ht))
      (h_op1 ht) (h_op1 (hφ_mem 1 t ht)) (h_op2 ht) (h_op2 (hφ_mem 2 t ht))
      (h_op3 ht) (mul_le_mul_of_nonneg_left (h_op3 (hφ_mem 3 t ht)) (hL_nn 7))
    have h_diff : discPsi prob ψ₀ N (n + 1) t - iterPsi prob ψ₀ (n + 1) t =
        prob.f t (prob.discState N (discPsi prob ψ₀ N n) t) -
          prob.f t (prob.inducedState (iterPsi prob ψ₀ n) t) := rfl
    have h_mul : (∑ i : Fin 8, L i) * (Q_glob / (N : ℝ)) = (Lsum * Q_glob) / (N : ℝ) := by
      dsimp only [Lsum]; ring
    have hcontr : (contractionConst L + ((L 0 + L 1) / 64 + (L 2 + L 3) / 24 +
        (L 4 + L 5) / 2 + (L 6 + L 7) * (11 / 4)) / (N : ℝ)) * e n ≤ qbar * e n :=
      mul_le_mul_of_nonneg_right (hContr hN₂) (discSupNorm_nonneg N _)
    calc |discPsi prob ψ₀ N (n + 1) t - iterPsi prob ψ₀ (n + 1) t|
        = |prob.f t (prob.discState N (discPsi prob ψ₀ N n) t) -
            prob.f t (prob.inducedState (iterPsi prob ψ₀ n) t)| := by rw [h_diff]
      _ ≤ _ := hlip
      _ ≤ _ := hsum
      _ ≤ qbar * e n + (Lsum * Q_glob) / (N : ℝ) := by
          rw [h_mul]; exact add_le_add hcontr le_rfl
  have he_bd : e k ≤ C_ψ / (N : ℝ) := by
    have hgb := geometric_rec_bound he0 hqbar0 hqbar1
      (div_nonneg (mul_nonneg hLsum_nn hQ_glob_nn) hN_pos_r.le) hrec k
    exact hgb.trans_eq (by dsimp only [C_ψ]; ring)
  have hpsi_bd : discSupNorm N (fun t ↦ discPsi prob ψ₀ N k t - iterPsi prob ψ₀ k t) ≤
      C / (N : ℝ) := by
    refine he_bd.trans (div_le_div_of_nonneg_right ?_ hN_pos_r.le)
    dsimp only [C]; linarith
  have hnodal_k : ∀ j ≤ N, |discPsi prob ψ₀ N k (gridNode N j) -
      iterPsi prob ψ₀ k (gridNode N j)| ≤ C_ψ / (N : ℝ) := fun j hj ↦
    (abs_le_discSupNorm hj (fun t ↦ discPsi prob ψ₀ N k t - iterPsi prob ψ₀ k t)).trans he_bd
  have hq_k := hQuad k hN_pos
  have h_op_finish : ∀ {m : Fin 4} {c_m : ℝ}, 0 ≤ c_m → c_m ≤ 11 / 4 →
      (greenL1Bound m + c_m / (N : ℝ)) * (C_ψ / (N : ℝ)) + Q_glob / (N : ℝ) ≤ C / (N : ℝ) :=
    fun {m} {c_m} hc0 hc ↦ by
      have hm_le := greenL1Bound_le_half m
      have hle : c_m / (N : ℝ) ≤ 11 / 4 := (div_le_self hc0 hN1).trans hc
      have hmul : (greenL1Bound m + c_m / (N : ℝ)) * (C_ψ / (N : ℝ)) ≤
          ((13 / 4 : ℝ) * C_ψ) / (N : ℝ) := by
        rw [mul_div_assoc']; exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) hC_ψ_nn) hN_pos_r.le
      dsimp only [C]; rw [add_div]; exact add_le_add hmul le_rfl
  refine ⟨hpsi_bd, ?_, ?_, ?_, ?_⟩
  · rw [discSupNorm_le_iff]; intro i hi
    have ht := gridNode_mem_Icc hN_pos hi
    rw [discU_apply, iterU_apply, add_sub_add_left_eq_sub]
    refine (discOp_sub_clampedBeamOp_le discOp0 ODE.clampedBeamOp0 discOp0_sub
      (abs_discOp0_le hN_pos ht hnodal_k)
      ((hq_k.1 ht).trans ((div_sq_le_div hQ_int_nn hN_pos).trans
        (div_le_div_of_nonneg_right hQ_le hN_pos_r.le)))).trans ?_
    rw [show 1 / (64 * (N : ℝ)) = (1 / 64) / (N : ℝ) by ring]
    exact h_op_finish (m := 0) (by norm_num) (by norm_num)
  · rw [discSupNorm_le_iff]; intro i hi
    have ht := gridNode_mem_Icc hN_pos hi
    rw [discY_apply, iterY_apply, add_sub_add_left_eq_sub]
    refine (discOp_sub_clampedBeamOp_le discOp1 ODE.clampedBeamOp1 discOp1_sub
      (abs_discOp1_le hN_pos ht hnodal_k)
      ((hq_k.2.1 ht).trans ((div_sq_le_div hQ_int_nn hN_pos).trans
        (div_le_div_of_nonneg_right hQ_le hN_pos_r.le)))).trans ?_
    rw [show 1 / (24 * (N : ℝ)) = (1 / 24) / (N : ℝ) by ring]
    exact h_op_finish (m := 1) (by norm_num) (by norm_num)
  · rw [discSupNorm_le_iff]; intro i hi
    have ht := gridNode_mem_Icc hN_pos hi
    rw [discV_apply, iterV_apply, add_sub_add_left_eq_sub]
    refine (discOp_sub_clampedBeamOp_le discOp2 ODE.clampedBeamOp2 discOp2_sub
      (abs_discOp2_le hN_pos ht hnodal_k)
      ((hq_k.2.2.1 ht).trans ((div_sq_le_div hQ_int_nn hN_pos).trans
        (div_le_div_of_nonneg_right hQ_le hN_pos_r.le)))).trans ?_
    rw [show 1 / (2 * (N : ℝ)) = (1 / 2) / (N : ℝ) by ring]
    exact h_op_finish (m := 2) (by norm_num) (by norm_num)
  · rw [discSupNorm_le_iff]; intro i hi
    have ht := gridNode_mem_Icc hN_pos hi
    rw [discZ_apply, iterZ_apply, add_sub_add_left_eq_sub]
    refine (discOp_sub_clampedBeamOp_le discOp3 ODE.clampedBeamOp3 discOp3_sub
      (abs_discOp3_le hN_pos ht hnodal_k) (hq_k.2.2.2.2 ht)).trans ?_
    rw [show 11 / (4 * (N : ℝ)) = (11 / 4) / (N : ℝ) by ring]
    exact h_op_finish (m := 3) (by norm_num) le_rfl

/-- Canonical specialization of `prop4_converges_of_strictBound` starting from
`ψ₀(t) = f(t, 0, ..., 0)`. -/
theorem prop4_canonical_converges_of_strictBound (prob : BVPProblem) {M_b M : ℝ}
    {L : Fin 8 → ℝ} (hM_b : 0 ≤ M_b) (hM_lt : M_b < M)
    (hφ_cd : ∀ m, ContDiffOn ℝ 2 (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cd : ContDiffOn ℝ 2 (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M_b)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1) :
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 < N₀ ∧ 0 ≤ C ∧ ∀ {N : ℕ}, N₀ ≤ N → ∀ k : ℕ,
      discSupNorm N (fun t ↦ discPsi prob (canonicalPsiZero prob) N k t -
          iterPsi prob (canonicalPsiZero prob) k t) ≤ C / (N : ℝ) ∧
        discSupNorm N (fun t ↦ discU prob (canonicalPsiZero prob) N k t -
          iterU prob (canonicalPsiZero prob) k t) ≤ C / (N : ℝ) ∧
        discSupNorm N (fun t ↦ discY prob (canonicalPsiZero prob) N k t -
          iterY prob (canonicalPsiZero prob) k t) ≤ C / (N : ℝ) ∧
        discSupNorm N (fun t ↦ discV prob (canonicalPsiZero prob) N k t -
          iterV prob (canonicalPsiZero prob) k t) ≤ C / (N : ℝ) ∧
        discSupNorm N (fun t ↦ discZ prob (canonicalPsiZero prob) N k t -
          iterZ prob (canonicalPsiZero prob) k t) ≤ C / (N : ℝ) :=
  prop4_converges_of_strictBound prob hM_b hM_lt hφ_cd hφ_mem hf_cd hf_bd hL_nn hf_lip hq
    (contDiffOn_canonicalPsiZero prob (hM_b.trans_lt hM_lt).le hf_cd)
    (fun _ ht ↦ by
      rw [canonicalPsiZero_apply]
      exact hf_bd _ (prob.pair_zero_mem_domainD (hM_b.trans_lt hM_lt).le ht))

/-- Repaired full-convergence estimate under a strict bound `0 ≤ M_b < M`: for `N ≥ N₀`, the
discrete iterates `discU`, `discY`, `discV`, `discZ` converge to the exact solution `u` and its
first three derivatives at rate `M_m * p_k * d + O(N⁻¹)` in `discSupNorm N`. -/
theorem thm3_converges_of_strictBound (prob : BVPProblem) {M_b M : ℝ} {L : Fin 8 → ℝ}
    {ψ₀ : ℝ → ℝ} (hM_b : 0 ≤ M_b) (hM_lt : M_b < M)
    (hφ_cd : ∀ m, ContDiffOn ℝ 2 (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cd : ContDiffOn ℝ 2 (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M_b)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1)
    (hψ₀_cd : ContDiffOn ℝ 2 ψ₀ (Icc 0 1))
    (hψ₀_bd : ∀ t ∈ Icc 0 1, |ψ₀ t| ≤ M_b) :
    let u := prob.exactSolU (hM_b.trans_lt hM_lt).le (fun m ↦ (hφ_cd m).continuousOn) hφ_mem
      hf_cd.continuousOn (fun p hp ↦ (hf_bd p hp).trans hM_lt.le) hL_nn hf_lip hq
    let d := supNormIcc (fun s ↦ iterPsi prob ψ₀ 1 s - ψ₀ s)
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 < N₀ ∧ 0 ≤ C ∧ ∀ {N : ℕ}, N₀ ≤ N → ∀ k : ℕ,
      let p_k := iterErrorFactor (contractionConst L) k
      discSupNorm N (fun t ↦ discU prob ψ₀ N k t - u t) ≤
          greenL1Bound 0 * (p_k * d) + C / (N : ℝ) ∧
        discSupNorm N (fun t ↦ discY prob ψ₀ N k t - derivWithin u (Icc 0 1) t) ≤
          greenL1Bound 1 * (p_k * d) + C / (N : ℝ) ∧
        discSupNorm N (fun t ↦ discV prob ψ₀ N k t - iteratedDerivWithin 2 u (Icc 0 1) t) ≤
          greenL1Bound 2 * (p_k * d) + C / (N : ℝ) ∧
        discSupNorm N (fun t ↦ discZ prob ψ₀ N k t - iteratedDerivWithin 3 u (Icc 0 1) t) ≤
          greenL1Bound 3 * (p_k * d) + C / (N : ℝ) := by
  intro u d
  obtain ⟨N₀, C, hN₀, hC, hprop4⟩ := prop4_converges_of_strictBound prob hM_b hM_lt hφ_cd hφ_mem
    hf_cd hf_bd hL_nn hf_lip hq hψ₀_cd hψ₀_bd
  have hM_le : 0 ≤ M := (hM_b.trans_lt hM_lt).le
  have hφ_cont : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1) := fun m ↦ (hφ_cd m).continuousOn
  have hf_bd' : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M := fun p hp ↦ (hf_bd p hp).trans hM_lt.le
  have hψ₀_bd' : ∀ t ∈ Icc 0 1, |ψ₀ t| ≤ M := fun t ht ↦ (hψ₀_bd t ht).trans hM_lt.le
  refine ⟨N₀, C, hN₀, hC, fun {N} hN k ↦ ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN
  obtain ⟨_, hU, hY, hV, hZ⟩ := hprop4 hN k
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [discSupNorm_le_iff]; intro i hi
    have ht := gridNode_mem_Icc hN_pos hi
    have h1 := (abs_le_discSupNorm hi _).trans hU
    have h2 := abs_iterU_sub_exactSolU_le prob hM_le hφ_cont hφ_mem hf_cd.continuousOn hf_bd'
      hL_nn hf_lip hq hψ₀_cd.continuousOn hψ₀_bd' k ht
    exact (abs_sub_le _ (iterU prob ψ₀ k (gridNode N i)) _).trans (by linarith)
  · rw [discSupNorm_le_iff]; intro i hi
    have ht := gridNode_mem_Icc hN_pos hi
    have h1 := (abs_le_discSupNorm hi _).trans hY
    have h2 := abs_iterY_sub_deriv_le prob hM_le hφ_cont hφ_mem hf_cd.continuousOn hf_bd'
      hL_nn hf_lip hq hψ₀_cd.continuousOn hψ₀_bd' k ht
    exact (abs_sub_le _ (iterY prob ψ₀ k (gridNode N i)) _).trans (by linarith)
  · rw [discSupNorm_le_iff]; intro i hi
    have ht := gridNode_mem_Icc hN_pos hi
    have h1 := (abs_le_discSupNorm hi _).trans hV
    have h2 := abs_iterV_sub_iteratedDeriv_two_le prob hM_le hφ_cont hφ_mem hf_cd.continuousOn
      hf_bd' hL_nn hf_lip hq hψ₀_cd.continuousOn hψ₀_bd' k ht
    exact (abs_sub_le _ (iterV prob ψ₀ k (gridNode N i)) _).trans (by linarith)
  · rw [discSupNorm_le_iff]; intro i hi
    have ht := gridNode_mem_Icc hN_pos hi
    have h1 := (abs_le_discSupNorm hi _).trans hZ
    have h2 := abs_iterZ_sub_iteratedDeriv_three_le prob hM_le hφ_cont hφ_mem hf_cd.continuousOn
      hf_bd' hL_nn hf_lip hq hψ₀_cd.continuousOn hψ₀_bd' k ht
    exact (abs_sub_le _ (iterZ prob ψ₀ k (gridNode N i)) _).trans (by linarith)

/-- Canonical specialization of `thm3_converges_of_strictBound` starting from
`ψ₀(t) = f(t, 0, ..., 0)`. -/
theorem thm3_canonical_converges_of_strictBound (prob : BVPProblem) {M_b M : ℝ}
    {L : Fin 8 → ℝ} (hM_b : 0 ≤ M_b) (hM_lt : M_b < M)
    (hφ_cd : ∀ m, ContDiffOn ℝ 2 (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cd : ContDiffOn ℝ 2 (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M_b)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1) :
    let u := prob.exactSolU (hM_b.trans_lt hM_lt).le (fun m ↦ (hφ_cd m).continuousOn) hφ_mem
      hf_cd.continuousOn (fun p hp ↦ (hf_bd p hp).trans hM_lt.le) hL_nn hf_lip hq
    let ψ₀ := canonicalPsiZero prob
    let d := supNormIcc (fun s ↦ iterPsi prob ψ₀ 1 s - ψ₀ s)
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 < N₀ ∧ 0 ≤ C ∧ ∀ {N : ℕ}, N₀ ≤ N → ∀ k : ℕ,
      let p_k := iterErrorFactor (contractionConst L) k
      discSupNorm N (fun t ↦ discU prob ψ₀ N k t - u t) ≤
          greenL1Bound 0 * (p_k * d) + C / (N : ℝ) ∧
        discSupNorm N (fun t ↦ discY prob ψ₀ N k t - derivWithin u (Icc 0 1) t) ≤
          greenL1Bound 1 * (p_k * d) + C / (N : ℝ) ∧
        discSupNorm N (fun t ↦ discV prob ψ₀ N k t - iteratedDerivWithin 2 u (Icc 0 1) t) ≤
          greenL1Bound 2 * (p_k * d) + C / (N : ℝ) ∧
        discSupNorm N (fun t ↦ discZ prob ψ₀ N k t - iteratedDerivWithin 3 u (Icc 0 1) t) ≤
          greenL1Bound 3 * (p_k * d) + C / (N : ℝ) :=
  thm3_converges_of_strictBound prob hM_b hM_lt hφ_cd hφ_mem hf_cd hf_bd hL_nn hf_lip hq
    (contDiffOn_canonicalPsiZero prob (hM_b.trans_lt hM_lt).le hf_cd)
    (fun _ ht ↦ by
      rw [canonicalPsiZero_apply]
      exact hf_bd _ (prob.pair_zero_mem_domainD (hM_b.trans_lt hM_lt).le ht))

end FirstOrderConvergence

/-! ### 4. Second-Order $O(N^{-2})$ Recovery When $L_7 = 0$ -/

section SecondOrderConvergence

/-- Second-order $O(N^{-2})$ discrete convergence when `L 7 = 0` (no dependence on the delayed
third derivative `z̄`): `discU`, `discY`, `discV` converge at rate `O(N⁻²)` globally in
`discSupNorm N`, while `discPsi` and `discZ` converge at rate `O(N⁻²)` at every interior grid
node `0 < i < N`. -/
theorem prop4_secondOrder_of_noDelayedThirdDeriv (prob : BVPProblem) {M_b M : ℝ}
    {L : Fin 8 → ℝ} {ψ₀ : ℝ → ℝ} (hM_b : 0 ≤ M_b) (hM_lt : M_b < M)
    (hφ_cd : ∀ m, ContDiffOn ℝ 2 (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cd : ContDiffOn ℝ 2 (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M_b)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1)
    (hL7 : L 7 = 0)
    (hψ₀_cd : ContDiffOn ℝ 2 ψ₀ (Icc 0 1))
    (hψ₀_bd : ∀ t ∈ Icc 0 1, |ψ₀ t| ≤ M_b) :
    ∃ N₀ : ℕ, ∃ C : ℝ, 2 ≤ N₀ ∧ 0 ≤ C ∧ ∀ {N : ℕ}, N₀ ≤ N → ∀ k : ℕ,
      (∀ i, 0 < i → i < N →
        |discPsi prob ψ₀ N k (gridNode N i) - iterPsi prob ψ₀ k (gridNode N i)| ≤
          C / (N : ℝ) ^ 2) ∧
        discSupNorm N (fun t ↦ discU prob ψ₀ N k t - iterU prob ψ₀ k t) ≤ C / (N : ℝ) ^ 2 ∧
        discSupNorm N (fun t ↦ discY prob ψ₀ N k t - iterY prob ψ₀ k t) ≤ C / (N : ℝ) ^ 2 ∧
        discSupNorm N (fun t ↦ discV prob ψ₀ N k t - iterV prob ψ₀ k t) ≤ C / (N : ℝ) ^ 2 ∧
        (∀ i, 0 < i → i < N →
          |discZ prob ψ₀ N k (gridNode N i) - iterZ prob ψ₀ k (gridNode N i)| ≤
            C / (N : ℝ) ^ 2) := by
  have hM : 0 < M := hM_b.trans_lt hM_lt
  have hφ_cont : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1) := fun m ↦ (hφ_cd m).continuousOn
  have hf_bd' : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M := fun p hp ↦ (hf_bd p hp).trans hM_lt.le
  have hψ₀_bd' : ∀ t ∈ Icc 0 1, |ψ₀ t| ≤ M := fun t ht ↦ (hψ₀_bd t ht).trans hM_lt.le
  obtain ⟨N₁, hN₁_pos, hBall⟩ :=
    exists_threshold_discState_mem_domainD prob hM_b hM_lt hφ_mem hf_bd hψ₀_bd
  obtain ⟨Q_int, _, hQ_int_nn, _, hQuad⟩ :=
    exists_uniform_iterPsi_quadrature_constants prob hM hφ_cd hφ_mem hf_cd hf_bd' hψ₀_cd hψ₀_bd'
  obtain ⟨N₂, _, hContr⟩ := exists_contraction_threshold hq
  let qbar : ℝ := (1 + contractionConst L) / 2
  have hqbar0 : 0 ≤ qbar := by
    dsimp only [qbar]; linarith [contractionConst_nonneg L hL_nn]
  have hqbar1 : qbar < 1 := by dsimp only [qbar]; linarith
  let Lsum : ℝ := ∑ i : Fin 8, L i
  have hLsum_nn : 0 ≤ Lsum := Finset.sum_nonneg fun i _ ↦ hL_nn i
  let C_ψ : ℝ := (Lsum * Q_int) / (1 - qbar)
  have hC_ψ_nn : 0 ≤ C_ψ := div_nonneg (mul_nonneg hLsum_nn hQ_int_nn) (sub_pos.mpr hqbar1).le
  let C : ℝ := (13 / 4 : ℝ) * C_ψ + Q_int
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  let N₀ : ℕ := max 2 (max N₁ N₂)
  refine ⟨N₀, C, le_max_left 2 (max N₁ N₂), hC_nn, fun {N} hN k ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_left 2 (max N₁ N₂)).trans hN
  have hN₁ : N₁ ≤ N := ((le_max_left N₁ N₂).trans (le_max_right 2 (max N₁ N₂))).trans hN
  have hN₂ : N₂ ≤ N := ((le_max_right N₁ N₂).trans (le_max_right 2 (max N₁ N₂))).trans hN
  have hN_pos : 0 < N := by omega
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN_pos
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hN_pos) 2
  let e : ℕ → ℝ := fun n ↦ discIntSupNorm N (fun t ↦ discPsi prob ψ₀ N n t - iterPsi prob ψ₀ n t)
  have he0 : e 0 = 0 := by
    apply le_antisymm _ (discIntSupNorm_nonneg N _)
    rw [discIntSupNorm_le_iff hN2]
    intro i _ _; simp only [discPsi_zero, iterPsi_zero, sub_self, abs_zero, le_refl]
  have hrec : ∀ n : ℕ, e (n + 1) ≤ qbar * e n + (Lsum * Q_int) / (N : ℝ) ^ 2 := fun n ↦ by
    rw [show e (n + 1) = discIntSupNorm N (fun t ↦
        discPsi prob ψ₀ N (n + 1) t - iterPsi prob ψ₀ (n + 1) t) from rfl,
      discIntSupNorm_le_iff hN2]
    intro i hi0 hiN
    let t := gridNode N i
    have ht_oo : t ∈ Ioo 0 1 := gridNode_mem_Ioo hi0 hiN
    have ht : t ∈ Icc 0 1 := Ioo_subset_Icc_self ht_oo
    have hmem_d : (t, prob.discState N (discPsi prob ψ₀ N n) t) ∈ prob.domainD M :=
      (hBall hN₁ n ht).1
    have hmem_c : (t, prob.inducedState (iterPsi prob ψ₀ n) t) ∈ prob.domainD M :=
      prob.inducedState_mem_domainD
        (iterPsi_continuousOn prob hφ_cont hφ_mem hf_cd.continuousOn hf_bd'
          hψ₀_cd.continuousOn hψ₀_bd' n)
        (fun s hs ↦ iterPsi_abs_le prob hφ_cont hφ_mem hf_cd.continuousOn hf_bd'
          hψ₀_cd.continuousOn hψ₀_bd' n hs) hφ_mem ht
    have hlip := hf_lip t _ _ hmem_d hmem_c
    rw [Fin.sum_univ_eight] at hlip
    simp only [BVPProblem.discState_zero, BVPProblem.discState_one, BVPProblem.discState_two,
      BVPProblem.discState_three, BVPProblem.discState_four, BVPProblem.discState_five,
      BVPProblem.discState_six, BVPProblem.discState_seven, BVPProblem.inducedState_zero,
      BVPProblem.inducedState_one, BVPProblem.inducedState_two, BVPProblem.inducedState_three,
      BVPProblem.inducedState_four, BVPProblem.inducedState_five, BVPProblem.inducedState_six,
      BVPProblem.inducedState_seven, add_sub_add_left_eq_sub] at hlip
    have hq_n := hQuad n hN_pos
    have hint : ∀ j, 0 < j → j < N →
        |discPsi prob ψ₀ N n (gridNode N j) - iterPsi prob ψ₀ n (gridNode N j)| ≤ e n :=
      fun j hj0 hjN ↦ abs_le_discIntSupNorm hN2 hj0 hjN
        (fun t ↦ discPsi prob ψ₀ N n t - iterPsi prob ψ₀ n t)
    have h_op0 : ∀ {x : ℝ}, x ∈ Icc 0 1 →
        |discOp0 N (discPsi prob ψ₀ N n) x - ODE.clampedBeamOp0 (iterPsi prob ψ₀ n) x| ≤
          (greenL1Bound 0 + 1 / (64 * (N : ℝ))) * e n + Q_int / (N : ℝ) ^ 2 := fun hx ↦
      discOp_sub_clampedBeamOp_le discOp0 ODE.clampedBeamOp0 discOp0_sub
        (abs_discOp0_le_interior hN2 hx hint) (hq_n.1 hx)
    have h_op1 : ∀ {x : ℝ}, x ∈ Icc 0 1 →
        |discOp1 N (discPsi prob ψ₀ N n) x - ODE.clampedBeamOp1 (iterPsi prob ψ₀ n) x| ≤
          (greenL1Bound 1 + 1 / (24 * (N : ℝ))) * e n + Q_int / (N : ℝ) ^ 2 := fun hx ↦
      discOp_sub_clampedBeamOp_le discOp1 ODE.clampedBeamOp1 discOp1_sub
        (abs_discOp1_le_interior hN2 hx hint) (hq_n.2.1 hx)
    have h_op2 : ∀ {x : ℝ}, x ∈ Icc 0 1 →
        |discOp2 N (discPsi prob ψ₀ N n) x - ODE.clampedBeamOp2 (iterPsi prob ψ₀ n) x| ≤
          (greenL1Bound 2 + 1 / (2 * (N : ℝ))) * e n + Q_int / (N : ℝ) ^ 2 := fun hx ↦
      discOp_sub_clampedBeamOp_le discOp2 ODE.clampedBeamOp2 discOp2_sub
        (abs_discOp2_le_interior hN2 hx hint) (hq_n.2.2.1 hx)
    have h_op3 : |discOp3 N (discPsi prob ψ₀ N n) t - ODE.clampedBeamOp3 (iterPsi prob ψ₀ n) t| ≤
        (greenL1Bound 3 + 11 / (4 * (N : ℝ))) * e n + Q_int / (N : ℝ) ^ 2 :=
      discOp_sub_clampedBeamOp_le discOp3 ODE.clampedBeamOp3 discOp3_sub
        (abs_discOp3_le_interior hN2 ht_oo hint) (hq_n.2.2.2.1 i hi0 hiN)
    have h7 : L 7 * |discOp3 N (discPsi prob ψ₀ N n) (prob.φ 3 t) -
          ODE.clampedBeamOp3 (iterPsi prob ψ₀ n) (prob.φ 3 t)| ≤
        L 7 * ((greenL1Bound 3 + 11 / (4 * (N : ℝ))) * e n + Q_int / (N : ℝ) ^ 2) := by
      rw [hL7, zero_mul, zero_mul]
    have hsum := discOp0123_sum_le hN_pos hL_nn (h_op0 ht) (h_op0 (hφ_mem 0 t ht))
      (h_op1 ht) (h_op1 (hφ_mem 1 t ht)) (h_op2 ht) (h_op2 (hφ_mem 2 t ht)) h_op3 h7
    have h_diff : discPsi prob ψ₀ N (n + 1) t - iterPsi prob ψ₀ (n + 1) t =
        prob.f t (prob.discState N (discPsi prob ψ₀ N n) t) -
          prob.f t (prob.inducedState (iterPsi prob ψ₀ n) t) := rfl
    have h_mul : (∑ i : Fin 8, L i) * (Q_int / (N : ℝ) ^ 2) =
        (Lsum * Q_int) / (N : ℝ) ^ 2 := by
      dsimp only [Lsum]; ring
    have hcontr : (contractionConst L + ((L 0 + L 1) / 64 + (L 2 + L 3) / 24 +
        (L 4 + L 5) / 2 + (L 6 + L 7) * (11 / 4)) / (N : ℝ)) * e n ≤ qbar * e n :=
      mul_le_mul_of_nonneg_right (hContr hN₂) (discIntSupNorm_nonneg N _)
    calc |discPsi prob ψ₀ N (n + 1) t - iterPsi prob ψ₀ (n + 1) t|
        = |prob.f t (prob.discState N (discPsi prob ψ₀ N n) t) -
            prob.f t (prob.inducedState (iterPsi prob ψ₀ n) t)| := by rw [h_diff]
      _ ≤ _ := hlip
      _ ≤ _ := hsum
      _ ≤ qbar * e n + (Lsum * Q_int) / (N : ℝ) ^ 2 := by
          rw [h_mul]; exact add_le_add hcontr le_rfl
  have he_bd : e k ≤ C_ψ / (N : ℝ) ^ 2 := by
    have hgb := geometric_rec_bound he0 hqbar0 hqbar1
      (div_nonneg (mul_nonneg hLsum_nn hQ_int_nn) hN2_pos.le) hrec k
    exact hgb.trans_eq (by dsimp only [C_ψ]; ring)
  have hpsi_bd : ∀ i, 0 < i → i < N →
      |discPsi prob ψ₀ N k (gridNode N i) - iterPsi prob ψ₀ k (gridNode N i)| ≤
        C / (N : ℝ) ^ 2 := fun i hi0 hiN ↦ by
    refine ((abs_le_discIntSupNorm hN2 hi0 hiN
        (fun t ↦ discPsi prob ψ₀ N k t - iterPsi prob ψ₀ k t)).trans he_bd).trans
      (div_le_div_of_nonneg_right ?_ hN2_pos.le)
    dsimp only [C]; linarith
  have hint_k : ∀ j, 0 < j → j < N →
      |discPsi prob ψ₀ N k (gridNode N j) - iterPsi prob ψ₀ k (gridNode N j)| ≤
        C_ψ / (N : ℝ) ^ 2 := fun j hj0 hjN ↦
    (abs_le_discIntSupNorm hN2 hj0 hjN
      (fun t ↦ discPsi prob ψ₀ N k t - iterPsi prob ψ₀ k t)).trans he_bd
  have hq_k := hQuad k hN_pos
  have h_op_finish : ∀ {m : Fin 4} {c_m : ℝ}, 0 ≤ c_m → c_m ≤ 11 / 4 →
      (greenL1Bound m + c_m / (N : ℝ)) * (C_ψ / (N : ℝ) ^ 2) + Q_int / (N : ℝ) ^ 2 ≤
        C / (N : ℝ) ^ 2 := fun {m} {c_m} hc0 hc ↦ by
    have hm_le := greenL1Bound_le_half m
    have hc_le : c_m / (N : ℝ) ≤ 11 / 4 := (div_le_self hc0 hN1).trans hc
    have hmul : (greenL1Bound m + c_m / (N : ℝ)) * (C_ψ / (N : ℝ) ^ 2) ≤
        ((13 / 4 : ℝ) * C_ψ) / (N : ℝ) ^ 2 := by
      rw [mul_div_assoc']; exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hC_ψ_nn) hN2_pos.le
    dsimp only [C]; rw [add_div]; exact add_le_add hmul le_rfl
  refine ⟨hpsi_bd, ?_, ?_, ?_, ?_⟩
  · rw [discSupNorm_le_iff]; intro i hi
    have ht := gridNode_mem_Icc hN_pos hi
    rw [discU_apply, iterU_apply, add_sub_add_left_eq_sub]
    refine (discOp_sub_clampedBeamOp_le discOp0 ODE.clampedBeamOp0 discOp0_sub
      (abs_discOp0_le_interior hN2 ht hint_k) (hq_k.1 ht)).trans ?_
    rw [show 1 / (64 * (N : ℝ)) = (1 / 64) / (N : ℝ) by ring]
    exact h_op_finish (m := 0) (by norm_num) (by norm_num)
  · rw [discSupNorm_le_iff]; intro i hi
    have ht := gridNode_mem_Icc hN_pos hi
    rw [discY_apply, iterY_apply, add_sub_add_left_eq_sub]
    refine (discOp_sub_clampedBeamOp_le discOp1 ODE.clampedBeamOp1 discOp1_sub
      (abs_discOp1_le_interior hN2 ht hint_k) (hq_k.2.1 ht)).trans ?_
    rw [show 1 / (24 * (N : ℝ)) = (1 / 24) / (N : ℝ) by ring]
    exact h_op_finish (m := 1) (by norm_num) (by norm_num)
  · rw [discSupNorm_le_iff]; intro i hi
    have ht := gridNode_mem_Icc hN_pos hi
    rw [discV_apply, iterV_apply, add_sub_add_left_eq_sub]
    refine (discOp_sub_clampedBeamOp_le discOp2 ODE.clampedBeamOp2 discOp2_sub
      (abs_discOp2_le_interior hN2 ht hint_k) (hq_k.2.2.1 ht)).trans ?_
    rw [show 1 / (2 * (N : ℝ)) = (1 / 2) / (N : ℝ) by ring]
    exact h_op_finish (m := 2) (by norm_num) (by norm_num)
  · intro i hi0 hiN
    have ht_oo := gridNode_mem_Ioo hi0 hiN
    rw [discZ_apply, iterZ_apply, add_sub_add_left_eq_sub]
    refine (discOp_sub_clampedBeamOp_le discOp3 ODE.clampedBeamOp3 discOp3_sub
      (abs_discOp3_le_interior hN2 ht_oo hint_k) (hq_k.2.2.2.1 i hi0 hiN)).trans ?_
    rw [show 11 / (4 * (N : ℝ)) = (11 / 4) / (N : ℝ) by ring]
    exact h_op_finish (m := 3) (by norm_num) le_rfl

/-- Canonical specialization of `prop4_secondOrder_of_noDelayedThirdDeriv` starting from
`ψ₀(t) = f(t, 0, ..., 0)`. -/
theorem prop4_canonical_secondOrder_of_noDelayedThirdDeriv (prob : BVPProblem) {M_b M : ℝ}
    {L : Fin 8 → ℝ} (hM_b : 0 ≤ M_b) (hM_lt : M_b < M)
    (hφ_cd : ∀ m, ContDiffOn ℝ 2 (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cd : ContDiffOn ℝ 2 (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M_b)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1)
    (hL7 : L 7 = 0) :
    ∃ N₀ : ℕ, ∃ C : ℝ, 2 ≤ N₀ ∧ 0 ≤ C ∧ ∀ {N : ℕ}, N₀ ≤ N → ∀ k : ℕ,
      (∀ i, 0 < i → i < N →
        |discPsi prob (canonicalPsiZero prob) N k (gridNode N i) -
            iterPsi prob (canonicalPsiZero prob) k (gridNode N i)| ≤
          C / (N : ℝ) ^ 2) ∧
        discSupNorm N (fun t ↦ discU prob (canonicalPsiZero prob) N k t -
          iterU prob (canonicalPsiZero prob) k t) ≤ C / (N : ℝ) ^ 2 ∧
        discSupNorm N (fun t ↦ discY prob (canonicalPsiZero prob) N k t -
          iterY prob (canonicalPsiZero prob) k t) ≤ C / (N : ℝ) ^ 2 ∧
        discSupNorm N (fun t ↦ discV prob (canonicalPsiZero prob) N k t -
          iterV prob (canonicalPsiZero prob) k t) ≤ C / (N : ℝ) ^ 2 ∧
        (∀ i, 0 < i → i < N →
          |discZ prob (canonicalPsiZero prob) N k (gridNode N i) -
              iterZ prob (canonicalPsiZero prob) k (gridNode N i)| ≤
            C / (N : ℝ) ^ 2) :=
  prop4_secondOrder_of_noDelayedThirdDeriv prob hM_b hM_lt hφ_cd hφ_mem hf_cd hf_bd hL_nn
    hf_lip hq hL7 (contDiffOn_canonicalPsiZero prob (hM_b.trans_lt hM_lt).le hf_cd)
    (fun _ ht ↦ by
      rw [canonicalPsiZero_apply]
      exact hf_bd _ (prob.pair_zero_mem_domainD (hM_b.trans_lt hM_lt).le ht))

/-- Second-order $O(N^{-2})$ solution convergence when `L 7 = 0`: `discU`, `discY`, `discV` satisfy
`M_m * p_k * d + O(N⁻²)` globally in `discSupNorm N`, and `discZ` satisfies `M_3 * p_k * d + O(N⁻²)`
at all interior grid nodes `0 < i < N`. -/
theorem thm3_secondOrder_of_noDelayedThirdDeriv (prob : BVPProblem) {M_b M : ℝ} {L : Fin 8 → ℝ}
    {ψ₀ : ℝ → ℝ} (hM_b : 0 ≤ M_b) (hM_lt : M_b < M)
    (hφ_cd : ∀ m, ContDiffOn ℝ 2 (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cd : ContDiffOn ℝ 2 (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M_b)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1)
    (hL7 : L 7 = 0)
    (hψ₀_cd : ContDiffOn ℝ 2 ψ₀ (Icc 0 1))
    (hψ₀_bd : ∀ t ∈ Icc 0 1, |ψ₀ t| ≤ M_b) :
    let u := prob.exactSolU (hM_b.trans_lt hM_lt).le (fun m ↦ (hφ_cd m).continuousOn) hφ_mem
      hf_cd.continuousOn (fun p hp ↦ (hf_bd p hp).trans hM_lt.le) hL_nn hf_lip hq
    let d := supNormIcc (fun s ↦ iterPsi prob ψ₀ 1 s - ψ₀ s)
    ∃ N₀ : ℕ, ∃ C : ℝ, 2 ≤ N₀ ∧ 0 ≤ C ∧ ∀ {N : ℕ}, N₀ ≤ N → ∀ k : ℕ,
      let p_k := iterErrorFactor (contractionConst L) k
      discSupNorm N (fun t ↦ discU prob ψ₀ N k t - u t) ≤
          greenL1Bound 0 * (p_k * d) + C / (N : ℝ) ^ 2 ∧
        discSupNorm N (fun t ↦ discY prob ψ₀ N k t - derivWithin u (Icc 0 1) t) ≤
          greenL1Bound 1 * (p_k * d) + C / (N : ℝ) ^ 2 ∧
        discSupNorm N (fun t ↦ discV prob ψ₀ N k t - iteratedDerivWithin 2 u (Icc 0 1) t) ≤
          greenL1Bound 2 * (p_k * d) + C / (N : ℝ) ^ 2 ∧
        (∀ i, 0 < i → i < N →
          |discZ prob ψ₀ N k (gridNode N i) -
              iteratedDerivWithin 3 u (Icc 0 1) (gridNode N i)| ≤
            greenL1Bound 3 * (p_k * d) + C / (N : ℝ) ^ 2) := by
  intro u d
  obtain ⟨N₀, C, hN₀, hC, hprop4⟩ := prop4_secondOrder_of_noDelayedThirdDeriv prob hM_b hM_lt
    hφ_cd hφ_mem hf_cd hf_bd hL_nn hf_lip hq hL7 hψ₀_cd hψ₀_bd
  have hM_le : 0 ≤ M := (hM_b.trans_lt hM_lt).le
  have hφ_cont : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1) := fun m ↦ (hφ_cd m).continuousOn
  have hf_bd' : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M := fun p hp ↦ (hf_bd p hp).trans hM_lt.le
  have hψ₀_bd' : ∀ t ∈ Icc 0 1, |ψ₀ t| ≤ M := fun t ht ↦ (hψ₀_bd t ht).trans hM_lt.le
  refine ⟨N₀, C, hN₀, hC, fun {N} hN k ↦ ?_⟩
  have hN_pos : 0 < N := by omega
  obtain ⟨_, hU, hY, hV, hZ⟩ := hprop4 hN k
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [discSupNorm_le_iff]; intro i hi
    have ht := gridNode_mem_Icc hN_pos hi
    have h1 := (abs_le_discSupNorm hi _).trans hU
    have h2 := abs_iterU_sub_exactSolU_le prob hM_le hφ_cont hφ_mem hf_cd.continuousOn hf_bd'
      hL_nn hf_lip hq hψ₀_cd.continuousOn hψ₀_bd' k ht
    exact (abs_sub_le _ (iterU prob ψ₀ k (gridNode N i)) _).trans (by linarith)
  · rw [discSupNorm_le_iff]; intro i hi
    have ht := gridNode_mem_Icc hN_pos hi
    have h1 := (abs_le_discSupNorm hi _).trans hY
    have h2 := abs_iterY_sub_deriv_le prob hM_le hφ_cont hφ_mem hf_cd.continuousOn hf_bd'
      hL_nn hf_lip hq hψ₀_cd.continuousOn hψ₀_bd' k ht
    exact (abs_sub_le _ (iterY prob ψ₀ k (gridNode N i)) _).trans (by linarith)
  · rw [discSupNorm_le_iff]; intro i hi
    have ht := gridNode_mem_Icc hN_pos hi
    have h1 := (abs_le_discSupNorm hi _).trans hV
    have h2 := abs_iterV_sub_iteratedDeriv_two_le prob hM_le hφ_cont hφ_mem hf_cd.continuousOn
      hf_bd' hL_nn hf_lip hq hψ₀_cd.continuousOn hψ₀_bd' k ht
    exact (abs_sub_le _ (iterV prob ψ₀ k (gridNode N i)) _).trans (by linarith)
  · intro i hi0 hiN
    have ht := gridNode_mem_Icc hN_pos hiN.le
    have h1 := hZ i hi0 hiN
    have h2 := abs_iterZ_sub_iteratedDeriv_three_le prob hM_le hφ_cont hφ_mem hf_cd.continuousOn
      hf_bd' hL_nn hf_lip hq hψ₀_cd.continuousOn hψ₀_bd' k ht
    exact (abs_sub_le _ (iterZ prob ψ₀ k (gridNode N i)) _).trans (by linarith)

/-- Canonical specialization of `thm3_secondOrder_of_noDelayedThirdDeriv` starting from
`ψ₀(t) = f(t, 0, ..., 0)`. -/
theorem thm3_canonical_secondOrder_of_noDelayedThirdDeriv (prob : BVPProblem) {M_b M : ℝ}
    {L : Fin 8 → ℝ} (hM_b : 0 ≤ M_b) (hM_lt : M_b < M)
    (hφ_cd : ∀ m, ContDiffOn ℝ 2 (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cd : ContDiffOn ℝ 2 (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M_b)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1)
    (hL7 : L 7 = 0) :
    let u := prob.exactSolU (hM_b.trans_lt hM_lt).le (fun m ↦ (hφ_cd m).continuousOn) hφ_mem
      hf_cd.continuousOn (fun p hp ↦ (hf_bd p hp).trans hM_lt.le) hL_nn hf_lip hq
    let ψ₀ := canonicalPsiZero prob
    let d := supNormIcc (fun s ↦ iterPsi prob ψ₀ 1 s - ψ₀ s)
    ∃ N₀ : ℕ, ∃ C : ℝ, 2 ≤ N₀ ∧ 0 ≤ C ∧ ∀ {N : ℕ}, N₀ ≤ N → ∀ k : ℕ,
      let p_k := iterErrorFactor (contractionConst L) k
      discSupNorm N (fun t ↦ discU prob ψ₀ N k t - u t) ≤
          greenL1Bound 0 * (p_k * d) + C / (N : ℝ) ^ 2 ∧
        discSupNorm N (fun t ↦ discY prob ψ₀ N k t - derivWithin u (Icc 0 1) t) ≤
          greenL1Bound 1 * (p_k * d) + C / (N : ℝ) ^ 2 ∧
        discSupNorm N (fun t ↦ discV prob ψ₀ N k t - iteratedDerivWithin 2 u (Icc 0 1) t) ≤
          greenL1Bound 2 * (p_k * d) + C / (N : ℝ) ^ 2 ∧
        (∀ i, 0 < i → i < N →
          |discZ prob ψ₀ N k (gridNode N i) -
              iteratedDerivWithin 3 u (Icc 0 1) (gridNode N i)| ≤
            greenL1Bound 3 * (p_k * d) + C / (N : ℝ) ^ 2) :=
  thm3_secondOrder_of_noDelayedThirdDeriv prob hM_b hM_lt hφ_cd hφ_mem hf_cd hf_bd hL_nn hf_lip hq
    hL7 (contDiffOn_canonicalPsiZero prob (hM_b.trans_lt hM_lt).le hf_cd)
    (fun _ ht ↦ by
      rw [canonicalPsiZero_apply]
      exact hf_bd _ (prob.pair_zero_mem_domainD (hM_b.trans_lt hM_lt).le ht))

end SecondOrderConvergence

/-! ### 5. Benchmark Specializations and Positivity Guard -/

section BenchmarkSpecializations

private lemma hasDerivAt_inv_pow_aux {c : ℝ} {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : t + 1 ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ c / (s + 1) ^ k) (-(c * (k : ℝ)) / (t + 1) ^ (k + 1)) t := by
  have hpow : HasDerivAt (fun s : ℝ ↦ (s + 1) ^ k) ((k : ℝ) * (t + 1) ^ (k - 1)) t := by
    convert ((hasDerivAt_id' t).add_const 1).pow k using 1; ring
  have hdiv := (hasDerivAt_const t c).div hpow (pow_ne_zero k ht)
  convert hdiv using 1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  simp only [Nat.succ_sub_one, zero_mul, zero_sub, pow_succ]
  field_simp [ht]

private lemma inv_one_add_derivs :
    let u : ℝ → ℝ := fun t ↦ 1 / (t + 1)
    EqOn (derivWithin u (Icc 0 1)) (fun t ↦ -1 / (t + 1) ^ 2) (Icc 0 1) ∧
      EqOn (iteratedDerivWithin 2 u (Icc 0 1)) (fun t ↦ 2 / (t + 1) ^ 3) (Icc 0 1) ∧
      EqOn (iteratedDerivWithin 3 u (Icc 0 1)) (fun t ↦ -6 / (t + 1) ^ 4) (Icc 0 1) := by
  intro u
  have hud := uniqueDiffOn_Icc zero_lt_one
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, t + 1 ≠ 0 := fun t ht ↦ by linarith [ht.1]
  have hd1 : EqOn (derivWithin u (Icc 0 1)) (fun t ↦ -1 / (t + 1) ^ 2) (Icc 0 1) := fun t ht ↦ by
    have h : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) / (s + 1) ^ 1) (-1 / (t + 1) ^ 2) t := by
      simpa only [one_mul, Nat.cast_one] using
        hasDerivAt_inv_pow_aux (c := 1) (k := 1) le_rfl (hne t ht)
    exact ((show (fun s : ℝ ↦ (1 : ℝ) / (s + 1) ^ 1) = u from funext fun s ↦ by simp [u]) ▸
      h).hasDerivWithinAt.derivWithin (hud t ht)
  have hd2 : EqOn (iteratedDerivWithin 2 u (Icc 0 1)) (fun t ↦ 2 / (t + 1) ^ 3) (Icc 0 1) :=
    fun t ht ↦ by
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr hd1 (hd1 ht)]
      have h : HasDerivAt (fun s : ℝ ↦ (-1 : ℝ) / (s + 1) ^ 2) (2 / (t + 1) ^ 3) t := by
        simpa only [neg_mul, one_mul, neg_neg, Nat.cast_ofNat] using
          hasDerivAt_inv_pow_aux (c := -1) (k := 2) (by norm_num) (hne t ht)
      exact h.hasDerivWithinAt.derivWithin (hud t ht)
  have hd3 : EqOn (iteratedDerivWithin 3 u (Icc 0 1)) (fun t ↦ -6 / (t + 1) ^ 4) (Icc 0 1) :=
    fun t ht ↦ by
      rw [iteratedDerivWithin_succ, derivWithin_congr hd2 (hd2 ht)]
      have h : HasDerivAt (fun s : ℝ ↦ (2 : ℝ) / (s + 1) ^ 3) (-6 / (t + 1) ^ 4) t := by
        convert hasDerivAt_inv_pow_aux (c := 2) (k := 3) (by norm_num) (hne t ht) using 2; norm_num
      exact h.hasDerivWithinAt.derivWithin (hud t ht)
  exact ⟨hd1, hd2, hd3⟩

private lemma derivWithin_congr_eqOn_three {u v : ℝ → ℝ} (hEq : EqOn u v (Icc 0 1)) :
    EqOn (derivWithin u (Icc 0 1)) (derivWithin v (Icc 0 1)) (Icc 0 1) ∧
      EqOn (iteratedDerivWithin 2 u (Icc 0 1)) (iteratedDerivWithin 2 v (Icc 0 1)) (Icc 0 1) ∧
      EqOn (iteratedDerivWithin 3 u (Icc 0 1)) (iteratedDerivWithin 3 v (Icc 0 1)) (Icc 0 1) := by
  have hd1 : EqOn (derivWithin u (Icc 0 1)) (derivWithin v (Icc 0 1)) (Icc 0 1) := fun _ ht ↦
    derivWithin_congr hEq (hEq ht)
  have hd2 : EqOn (iteratedDerivWithin 2 u (Icc 0 1))
      (iteratedDerivWithin 2 v (Icc 0 1)) (Icc 0 1) := fun _ ht ↦ by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
      iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact derivWithin_congr hd1 (hd1 ht)
  have hd3 : EqOn (iteratedDerivWithin 3 u (Icc 0 1))
      (iteratedDerivWithin 3 v (Icc 0 1)) (Icc 0 1) := fun x ht ↦ by
    calc iteratedDerivWithin 3 u (Icc 0 1) x
        = derivWithin (iteratedDerivWithin 2 u (Icc 0 1)) (Icc 0 1) x := by
            rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDerivWithin_succ]
      _ = derivWithin (iteratedDerivWithin 2 v (Icc 0 1)) (Icc 0 1) x :=
            derivWithin_congr hd2 (hd2 ht)
      _ = iteratedDerivWithin 3 v (Icc 0 1) x := by
            symm; rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDerivWithin_succ]
  exact ⟨hd1, hd2, hd3⟩

/-- Second-order $O(N^{-2})$ discrete convergence of the canonical scheme for the first benchmark
problem `example1Prob` directly against the closed-form solution `u(t) = 1 / (t + 1)` and its
explicit derivatives. -/
theorem example1_discrete_secondOrder_convergence :
    let ψ₀ := canonicalPsiZero example1Prob
    let L : Fin 8 → ℝ := ![6, 12 / 5, 0, 0, 0, 0, 0, 0]
    let d := supNormIcc (fun s ↦ iterPsi example1Prob ψ₀ 1 s - ψ₀ s)
    ∃ N₀ : ℕ, ∃ C : ℝ, 2 ≤ N₀ ∧ 0 ≤ C ∧ ∀ {N : ℕ}, N₀ ≤ N → ∀ k : ℕ,
      let p_k := iterErrorFactor (contractionConst L) k
      discSupNorm N (fun t ↦ discU example1Prob ψ₀ N k t - 1 / (t + 1)) ≤
          greenL1Bound 0 * (p_k * d) + C / (N : ℝ) ^ 2 ∧
        discSupNorm N (fun t ↦ discY example1Prob ψ₀ N k t - (-1 / (t + 1) ^ 2)) ≤
          greenL1Bound 1 * (p_k * d) + C / (N : ℝ) ^ 2 ∧
        discSupNorm N (fun t ↦ discV example1Prob ψ₀ N k t - 2 / (t + 1) ^ 3) ≤
          greenL1Bound 2 * (p_k * d) + C / (N : ℝ) ^ 2 ∧
        (∀ i, 0 < i → i < N →
          |discZ example1Prob ψ₀ N k (gridNode N i) - (-6 / (gridNode N i + 1) ^ 4)| ≤
            greenL1Bound 3 * (p_k * d) + C / (N : ℝ) ^ 2) := by
  intro ψ₀ L d
  obtain ⟨_, _, hφ_mem, _, _, hL_nn, hf_lip, hq⟩ := example1_thm1_hypotheses
  have hφ_cd : ∀ m, ContDiffOn ℝ 2 (example1Prob.φ m) (Icc 0 1) := fun _ ↦
    (contDiff_id.div_const 2).contDiffOn
  have hfst : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 8 → ℝ) ↦ p.1) (example1Prob.domainD 25) :=
    contDiff_fst.contDiffOn
  have hp0 : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 8 → ℝ) ↦ p.2 0) (example1Prob.domainD 25) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) 0).comp
      (ContinuousLinearMap.snd ℝ ℝ (Fin 8 → ℝ))).contDiff.contDiffOn
  have hp1 : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 8 → ℝ) ↦ p.2 1) (example1Prob.domainD 25) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) 1).comp
      (ContinuousLinearMap.snd ℝ ℝ (Fin 8 → ℝ))).contDiff.contDiffOn
  have hne : ∀ k : ℕ, ∀ p ∈ example1Prob.domainD 25, (p.1 + 1) ^ k ≠ 0 := fun k p hp ↦
    pow_ne_zero k (by linarith [(example1Prob.mem_domainD_iff 25 p).mp hp |>.1.1])
  have hf_cd : ContDiffOn ℝ 2 (Function.uncurry example1Prob.f) (example1Prob.domainD 25) := by
    change ContDiffOn ℝ 2 (fun p : ℝ × (Fin 8 → ℝ) ↦
        22 / (p.1 + 1) ^ 5 + (1 / (p.1 + 1) ^ 2) * (p.2 0 ^ 2 + p.2 0 ^ 3) * p.2 1)
      (example1Prob.domainD 25)
    exact (contDiffOn_const.div ((hfst.add contDiffOn_const).pow 5) (hne 5)).add
      (((contDiffOn_const.div ((hfst.add contDiffOn_const).pow 2) (hne 2)).mul
        ((hp0.pow 2).add (hp0.pow 3))).mul hp1)
  have hf_bd_strict : ∀ p ∈ example1Prob.domainD 25, |example1Prob.f p.1 p.2| ≤ 99 / 4 := by
    intro p hp
    have hnorm0 : example1Prob.hermiteDerivNorm 0 = 1 := example1_hermiteDerivNorm.1
    have hB0 : example1Prob.stateBound 25 0 = 409 / 384 := by
      rw [BVPProblem.stateBound_zero, hnorm0, greenL1Bound_zero]; norm_num
    have hB1 : example1Prob.stateBound 25 1 = 409 / 384 := by
      rw [BVPProblem.stateBound_one, hnorm0, greenL1Bound_zero]; norm_num
    rw [example1Prob.mem_domainD_iff] at hp
    have hx0 : |p.2 0| ≤ 409 / 384 := hB0 ▸ hp.2 0
    have hx1 : |p.2 1| ≤ 409 / 384 := hB1 ▸ hp.2 1
    have ht1 : 1 ≤ p.1 + 1 := by linarith [hp.1.1]
    have hinv2 : 1 / (p.1 + 1) ^ 2 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ ht1) (by positivity)
    have h1 : |22 / (p.1 + 1) ^ 5| ≤ 22 := by
      rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      have hp5 : (1 : ℝ) ≤ (p.1 + 1) ^ 5 := one_le_pow₀ ht1; linarith
    have h2 : |(1 / (p.1 + 1) ^ 2) * (p.2 0 ^ 2 + p.2 0 ^ 3) * p.2 1| ≤
        ((409 / 384) ^ 2 + (409 / 384) ^ 3) * (409 / 384) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (p.1 + 1) ^ 2)]
      have hp2 : |p.2 0 ^ 2| ≤ (409 / 384) ^ 2 := by rw [abs_pow]; gcongr
      have hp3 : |p.2 0 ^ 3| ≤ (409 / 384) ^ 3 := by rw [abs_pow]; gcongr
      have hsq : |p.2 0 ^ 2 + p.2 0 ^ 3| ≤ (409 / 384) ^ 2 + (409 / 384) ^ 3 :=
        (abs_add_le _ _).trans (add_le_add hp2 hp3)
      simpa only [one_mul] using mul_le_mul (mul_le_mul hinv2 hsq (abs_nonneg _) zero_le_one)
        hx1 (abs_nonneg _) (by positivity)
    rw [example1Prob_f]
    have htr := abs_add_le (22 / (p.1 + 1) ^ 5)
      ((1 / (p.1 + 1) ^ 2) * (p.2 0 ^ 2 + p.2 0 ^ 3) * p.2 1)
    linarith
  have hL7 : L 7 = 0 := by norm_num [L]
  obtain ⟨N₀, C, hN₀, hC, hthm⟩ := thm3_canonical_secondOrder_of_noDelayedThirdDeriv example1Prob
    (M_b := 99 / 4) (M := 25) (L := L) (by norm_num) (by norm_num) hφ_cd hφ_mem hf_cd
    hf_bd_strict hL_nn hf_lip hq hL7
  let u := example1Prob.exactSolU (by norm_num : (0 : ℝ) ≤ 25) (fun m ↦ (hφ_cd m).continuousOn)
    hφ_mem hf_cd.continuousOn (fun p hp ↦ (hf_bd_strict p hp).trans (by norm_num))
    hL_nn hf_lip hq
  obtain ⟨_, _, _, _, hu_uniq⟩ := example1_existsUnique
  have hu_eq : EqOn u (fun t ↦ 1 / (t + 1)) (Icc 0 1) := hu_uniq u
    (example1Prob.exactSolU_isSolution _ _ _ _ _ _ _ _)
    (example1Prob.exactSolU_satisfiesAPrioriBound _ _ _ _ _ _ _ _)
  obtain ⟨hd1, hd2, hd3⟩ := derivWithin_congr_eqOn_three hu_eq
  dsimp only [u] at hu_eq hd1 hd2 hd3
  obtain ⟨he1, he2, he3⟩ := inv_one_add_derivs
  refine ⟨N₀, C, hN₀, hC, fun {N} hN k ↦ ?_⟩
  have hN_pos : 0 < N := by omega
  obtain ⟨hU, hY, hV, hZ⟩ := hthm hN k
  refine ⟨?_, ?_, ?_, ?_⟩
  · rwa [discSupNorm_congr_Icc hN_pos (fun t ht ↦ by rw [hu_eq ht])] at hU
  · rwa [discSupNorm_congr_Icc hN_pos (fun t ht ↦ by rw [hd1 ht, he1 ht])] at hY
  · rwa [discSupNorm_congr_Icc hN_pos (fun t ht ↦ by rw [hd2 ht, he2 ht])] at hV
  · intro i hi0 hiN
    have ht := gridNode_mem_Icc hN_pos hiN.le
    have hz := hZ i hi0 hiN
    rwa [hd3 ht, he3 ht] at hz

/-- Repaired global $O(N^{-1})$ discrete convergence of the canonical scheme for the
full-nonlinearity benchmark problem `example3Prob` directly against `Real.exp` and its
derivatives. -/
theorem example3_discrete_convergence :
    let ψ₀ := canonicalPsiZero example3Prob
    let L : Fin 8 → ℝ :=
      ![13 / 10, 36 / 5, 471 / 1000, 0, 941 / 1000, 32 / 100, 31 / 100, 86 / 100]
    let d := supNormIcc (fun s ↦ iterPsi example3Prob ψ₀ 1 s - ψ₀ s)
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 < N₀ ∧ 0 ≤ C ∧ ∀ {N : ℕ}, N₀ ≤ N → ∀ k : ℕ,
      let p_k := iterErrorFactor (contractionConst L) k
      discSupNorm N (fun t ↦ discU example3Prob ψ₀ N k t - Real.exp t) ≤
          greenL1Bound 0 * (p_k * d) + C / (N : ℝ) ∧
        discSupNorm N (fun t ↦ discY example3Prob ψ₀ N k t - Real.exp t) ≤
          greenL1Bound 1 * (p_k * d) + C / (N : ℝ) ∧
        discSupNorm N (fun t ↦ discV example3Prob ψ₀ N k t - Real.exp t) ≤
          greenL1Bound 2 * (p_k * d) + C / (N : ℝ) ∧
        discSupNorm N (fun t ↦ discZ example3Prob ψ₀ N k t - Real.exp t) ≤
          greenL1Bound 3 * (p_k * d) + C / (N : ℝ) := by
  intro ψ₀ L d
  obtain ⟨_, _, hφ_mem, _, _, hL_nn, hf_lip, hq⟩ := example3_thm1_hypotheses
  have hφ_cd : ∀ m, ContDiffOn ℝ 2 (example3Prob.φ m) (Icc 0 1) := fun _ ↦
    (contDiff_id.div_const 2).contDiffOn
  have hfst : ContDiff ℝ 2 (fun p : ℝ × (Fin 8 → ℝ) ↦ p.1) := contDiff_fst
  have hp : ∀ i : Fin 8, ContDiff ℝ 2 (fun p : ℝ × (Fin 8 → ℝ) ↦ p.2 i) := fun i ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) i).comp
      (ContinuousLinearMap.snd ℝ ℝ (Fin 8 → ℝ))).contDiff
  have hf_cd : ContDiffOn ℝ 2 (Function.uncurry example3Prob.f) (example3Prob.domainD 20) := by
    change ContDiffOn ℝ 2 (fun p : ℝ × (Fin 8 → ℝ) ↦ Real.exp p.1 + (1 / 9) *
        (p.2 1 ^ 2 * p.2 7 - p.2 2 * p.2 5 + p.2 0 * p.2 6 - p.2 4 ^ 2))
      (example3Prob.domainD 20)
    exact ((Real.contDiff_exp.comp hfst).add (contDiff_const.mul
      ((((((hp 1).pow 2).mul (hp 7)).sub ((hp 2).mul (hp 5))).add
        ((hp 0).mul (hp 6))).sub ((hp 4).pow 2)))).contDiffOn
  have hf_bd_strict : ∀ p ∈ example3Prob.domainD 20, |example3Prob.f p.1 p.2| ≤ 19 := by
    intro p hp_mem
    have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hsqrt_gt : (1732 : ℝ) / 1000 < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hg1_lt : greenL1Bound 1 < (125 : ℝ) / 15588 := by
      calc greenL1Bound 1 = 1 / (72 * Real.sqrt 3) := greenL1Bound_one
        _ < 1 / (72 * (1732 / 1000)) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        _ = 125 / 15588 := by norm_num
    obtain ⟨hn0, hn1, hn2, hn3⟩ := example3_hermiteDerivNorm
    have hB0 : example3Prob.stateBound 20 0 ≤ 2771 / 1000 := by
      rw [BVPProblem.stateBound_zero, hn0, greenL1Bound_zero]; linarith
    have hB1 : example3Prob.stateBound 20 1 ≤ 2771 / 1000 := by
      rw [BVPProblem.stateBound_one, hn0, greenL1Bound_zero]; linarith
    have hB2 : example3Prob.stateBound 20 2 ≤ 2879 / 1000 := by
      rw [BVPProblem.stateBound_two, hn1]; linarith
    have hB4 : example3Prob.stateBound 20 4 ≤ 4231 / 1000 := by
      rw [BVPProblem.stateBound_four, hn2, greenL1Bound_two]; linarith
    have hB5 : example3Prob.stateBound 20 5 ≤ 4231 / 1000 := by
      rw [BVPProblem.stateBound_five, hn2, greenL1Bound_two]; linarith
    have hB6 : example3Prob.stateBound 20 6 ≤ 11691 / 1000 := by
      rw [BVPProblem.stateBound_six, hn3, greenL1Bound_three]; linarith
    have hB7 : example3Prob.stateBound 20 7 ≤ 11691 / 1000 := by
      rw [BVPProblem.stateBound_seven, hn3, greenL1Bound_three]; linarith
    rw [example3Prob.mem_domainD_iff] at hp_mem
    have hx0 := (hp_mem.2 0).trans hB0
    have hx1 := (hp_mem.2 1).trans hB1
    have hx2 := (hp_mem.2 2).trans hB2
    have hx4 := (hp_mem.2 4).trans hB4
    have hx5 := (hp_mem.2 5).trans hB5
    have hx6 := (hp_mem.2 6).trans hB6
    have hx7 := (hp_mem.2 7).trans hB7
    have hexp_lo : 1 ≤ Real.exp p.1 := Real.one_le_exp hp_mem.1.1
    have hexp_hi : Real.exp p.1 ≤ 2719 / 1000 :=
      (Real.exp_le_exp.mpr hp_mem.1.2).trans (by linarith)
    have h17 : |p.2 1 ^ 2 * p.2 7| ≤ (2771 / 1000) ^ 2 * (11691 / 1000) := by
      rw [abs_mul, abs_pow]; gcongr
    have h25 : |p.2 2 * p.2 5| ≤ (2879 / 1000) * (4231 / 1000) := by rw [abs_mul]; gcongr
    have h06 : |p.2 0 * p.2 6| ≤ (2771 / 1000) * (11691 / 1000) := by rw [abs_mul]; gcongr
    have h4 : |p.2 4 ^ 2| ≤ (4231 / 1000) ^ 2 := by rw [abs_pow]; gcongr
    have hx17_b := abs_le.mp h17
    have hx25_b := abs_le.mp h25
    have hx06_b := abs_le.mp h06
    have hx4_b := abs_le.mp h4
    have hx4_sq : 0 ≤ p.2 4 ^ 2 := sq_nonneg _
    rw [example3Prob_f, abs_le]
    constructor <;> linarith
  obtain ⟨N₀, C, hN₀, hC, hthm⟩ := thm3_canonical_converges_of_strictBound example3Prob
    (M_b := 19) (M := 20) (L := L) (by norm_num) (by norm_num) hφ_cd hφ_mem hf_cd
    hf_bd_strict hL_nn hf_lip hq
  let u := example3Prob.exactSolU (by norm_num : (0 : ℝ) ≤ 20) (fun m ↦ (hφ_cd m).continuousOn)
    hφ_mem hf_cd.continuousOn (fun p hp ↦ (hf_bd_strict p hp).trans (by norm_num))
    hL_nn hf_lip hq
  obtain ⟨_, _, _, _, hu_uniq⟩ := example3_existsUnique
  have hu_eq : EqOn u Real.exp (Icc 0 1) := hu_uniq u
    (example3Prob.exactSolU_isSolution _ _ _ _ _ _ _ _)
    (example3Prob.exactSolU_satisfiesAPrioriBound _ _ _ _ _ _ _ _)
  obtain ⟨hd1, hd2, hd3⟩ := derivWithin_congr_eqOn_three hu_eq
  dsimp only [u] at hu_eq hd1 hd2 hd3
  have hexp_d : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) 1,
      iteratedDerivWithin n Real.exp (Icc 0 1) t = Real.exp t := fun n t ht ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      Real.contDiff_exp.contDiffAt ht]
    simpa only [one_mul, one_pow] using congrFun (iteratedDeriv_exp_const_mul n 1) t
  have he1 : EqOn (derivWithin Real.exp (Icc 0 1)) Real.exp (Icc 0 1) := fun t ht ↦ by
    rw [← iteratedDerivWithin_one]; exact hexp_d 1 t ht
  have he2 : EqOn (iteratedDerivWithin 2 Real.exp (Icc 0 1)) Real.exp (Icc 0 1) := hexp_d 2
  have he3 : EqOn (iteratedDerivWithin 3 Real.exp (Icc 0 1)) Real.exp (Icc 0 1) := hexp_d 3
  refine ⟨N₀, C, hN₀, hC, fun {N} hN k ↦ ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN
  obtain ⟨hU, hY, hV, hZ⟩ := hthm hN k
  refine ⟨?_, ?_, ?_, ?_⟩
  · rwa [discSupNorm_congr_Icc hN_pos (fun t ht ↦ by rw [hu_eq ht])] at hU
  · rwa [discSupNorm_congr_Icc hN_pos (fun t ht ↦ by rw [hd1 ht, he1 ht])] at hY
  · rwa [discSupNorm_congr_Icc hN_pos (fun t ht ↦ by rw [hd2 ht, he2 ht])] at hV
  · rwa [discSupNorm_congr_Icc hN_pos (fun t ht ↦ by rw [hd3 ht, he3 ht])] at hZ

/-- Positivity guard for the `u^(3/2)` benchmark (`example2Prob` and `example2RepairedProb`):
whenever `(a, b, c, d) = (1, e, 1, e)` and every `φ_m` maps `[0, 1]` into `[0, 1]`, any
continuous `ψ` with `‖ψ‖_[0,1] ≤ 15` induces states strictly bounded below by `123 / 128` in
components `0` and `1` across `[0, 1]`, and any classical solution `v` with `|v⁽⁴⁾| ≤ 15` (or
satisfying the `M = 15` a priori bound when `|f| ≤ 15` on `domainD 15`) satisfies `123 / 128 ≤ v t`
on `[0, 1]`. -/
theorem example2_inducedState_pos_on_ball (prob : BVPProblem)
    (ha : prob.a = 1) (hb : prob.b = Real.exp 1)
    (hc : prob.c = 1) (hd : prob.d = Real.exp 1)
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1) :
    (∀ {ψ : ℝ → ℝ}, ContinuousOn ψ (Icc 0 1) → (∀ s ∈ Icc 0 1, |ψ s| ≤ 15) →
      ∀ t ∈ Icc 0 1,
        123 / 128 ≤ prob.inducedState ψ t 0 ∧ 123 / 128 ≤ prob.inducedState ψ t 1) ∧
    (∀ {v : ℝ → ℝ}, prob.IsSolution v →
      (∀ t ∈ Icc 0 1, |iteratedDerivWithin 4 v (Icc 0 1) t| ≤ 15) →
      ∀ t ∈ Icc 0 1, 123 / 128 ≤ v t) ∧
    (∀ {v : ℝ → ℝ}, (∀ p ∈ prob.domainD 15, |prob.f p.1 p.2| ≤ 15) →
      prob.IsSolution v → prob.SatisfiesAPrioriBound 15 v →
      ∀ t ∈ Icc 0 1, 123 / 128 ≤ v t) := by
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hpoly_ge : ∀ s ∈ Icc (0 : ℝ) 1, 1 ≤ prob.hermitePoly s := fun s hs ↦ by
    rw [prob.hermitePoly_apply, ODE.clampedBeamBoundaryPoly_def, ha, hb, hc, hd]
    rw [show 1 + 1 * s + (3 * (Real.exp 1 - 1) - 2 * 1 - Real.exp 1) * s ^ 2 +
        (2 * (1 - Real.exp 1) + 1 + Real.exp 1) * s ^ 3 =
        (3 - Real.exp 1) * s ^ 3 + (2 * Real.exp 1 - 5) * s ^ 2 + s + 1 by ring]
    nlinarith [hs.1, pow_nonneg hs.1 2, pow_nonneg hs.1 3]
  have hop_pos : ∀ {ψ : ℝ → ℝ}, ContinuousOn ψ (Icc 0 1) →
      (∀ s ∈ Icc 0 1, |ψ s| ≤ 15) → ∀ s ∈ Icc 0 1,
      123 / 128 ≤ prob.hermitePoly s + ODE.clampedBeamOp0 ψ s :=
    fun {ψ} hψ_cont hψ_bd s hs ↦ by
      have hop := ODE.abs_clampedBeamOp0_le hψ_cont hψ_bd hs
      have hlo : -(5 / 128 : ℝ) ≤ ODE.clampedBeamOp0 ψ s := by linarith [(abs_le.mp hop).1]
      linarith [hpoly_ge s hs]
  have hv_of_4 : ∀ {v : ℝ → ℝ}, prob.IsSolution v →
      (∀ t ∈ Icc 0 1, |iteratedDerivWithin 4 v (Icc 0 1) t| ≤ 15) →
      ∀ t ∈ Icc 0 1, 123 / 128 ≤ v t := fun {v} hv_sol hv4 t ht ↦ by
    let χ : ℝ → ℝ := fun s ↦ prob.f s (prob.evalState v s)
    obtain ⟨hχ_cont, _⟩ := prob.prop1_to_fixedPt hφ_mem hv_sol
    have hv_eq := (ODE.isClampedBeamBVPSol_iff_eqOn hχ_cont).mp hv_sol
    have hχ_bd : ∀ s ∈ Icc 0 1, |χ s| ≤ 15 := fun s hs ↦ by
      have h4 := ((prob.isSolution_iff v).mp hv_sol).2.2.2.2.2 hs
      dsimp only at h4
      dsimp only [χ]
      rw [← h4]
      exact hv4 s hs
    have hpos := hop_pos hχ_cont hχ_bd t ht
    have hv_t := hv_eq ht
    dsimp only at hv_t
    rwa [prob.hermitePoly_apply, ← hv_t] at hpos
  refine ⟨fun {ψ} hψ_cont hψ_bd t ht ↦ ?_, fun hv_sol hv4 t ht ↦ hv_of_4 hv_sol hv4 t ht, ?_⟩
  · exact ⟨by rw [prob.inducedState_zero]; exact hop_pos hψ_cont hψ_bd t ht,
      by rw [prob.inducedState_one]; exact hop_pos hψ_cont hψ_bd (prob.φ 0 t) (hφ_mem 0 t ht)⟩
  · intro v hf_bd hv_sol hv_ap t ht
    refine hv_of_4 hv_sol (fun s hs ↦ ?_) t ht
    have h4 := ((prob.isSolution_iff v).mp hv_sol).2.2.2.2.2 hs
    dsimp only at h4
    rw [h4]
    exact hf_bd _ (prob.evalState_mem_domainD_of_satisfiesAPrioriBound hv_ap hφ_mem hs)

end BenchmarkSpecializations

end Papers.arxiv_2208_05685

end
