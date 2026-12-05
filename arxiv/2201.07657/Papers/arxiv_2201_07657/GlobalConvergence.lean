module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Thi Khanh Hien, Dimitri Papadimitriou,
   "Multiblock ADMM for nonsmooth nonconvex optimization with nonlinear coupling constraints",
   arXiv:2201.07657, https://arxiv.org/abs/2201.07657. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_07657.LyapunovDescent

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Multiblock ADMM: Global Convergence and Convergence Rates under KŁ

Global convergence of the full trajectory `{(x^k, y^k, ω^k)}` to a critical point of the
augmented Lagrangian `L_β` and finite-step, R-linear, and polynomial convergence rates under the
Kurdyka--Łojasiewicz (KŁ) property from Le Thi Khanh Hien and Dimitri Papadimitriou, *Multiblock
ADMM for nonsmooth nonconvex optimization with nonlinear coupling constraints*
(`arXiv:2201.07657`, Section 3.3 and Appendix A.3).

## Main declarations

- `Papers.arxiv_2201_07657.thm_global`: Theorem 2 (`thrm:global`, Appendix A.3 `proof-global`),
  proving finite-length summability `∑_k ‖z^{k+1} - z^k‖ < ∞`, global convergence to a critical
  point `(x^*, y^*, ω^*)`, and finite-step (`σ_L = 0`), R-linear (`σ_L ∈ (0, 1/2]`), and
  polynomial `O(k^{-(1 - σ_L) / (2 σ_L - 1)})` (`σ_L ∈ (1/2, 1)`) convergence rates.

## Source correspondence

- `mADMM.tex`: Section 3.3 (`thrm:global`, (37)) and Appendix A.3
  (`proof-global`, lines 1067–1113).

## Formalization Notes

- In Theorem 2 (`thrm:global`, `mADMM.tex:759`), for `σ_{L̃} ∈ (1/2, 1]` the printed rate
  exponent `-(1 - σ_{L̃}) / (σ_{L̃} - 1)` simplifies to `+1` (diverging) and divides by zero at
  `σ_{L̃} = 1`; under the cited Attouch--Bolte (2009) Theorem 2 (`mADMM.tex:1109`), the KŁ
  exponent range is `σ_{L̃} ∈ (1/2, 1)` and the polynomial decay exponent is
  `-(1 - σ_{L̃}) / (2 σ_{L̃} - 1)`.
-/

public section

namespace Papers.arxiv_2201_07657

open Filter Topology InnerProductSpace

section

variable {m : ℕ} {E : Fin m → Type*} {Y W : Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, CompleteSpace (E i)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  {P : Problem m E Y W} {β L_h σ_B ν μ_B δTilde : ℝ}
  {u : ∀ i : Fin m, E i → PiLp 2 E × Y × W → ℝ}
  {η : Fin m → PiLp 2 E × Y × W → ℝ → ℝ}
  {D : ∀ i : Fin m, E i → E i → ℝ}
  {underlineEta LBar : Fin m → ℝ}
  {x : ℕ → PiLp 2 E} {y : ℕ → Y} {ω : ℕ → W}

private lemma le_of_sq_le_sq_of_nonneg {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) :
    a ≤ b := by
  by_contra hlt; push Not at hlt
  nlinarith [mul_nonneg (sub_pos.2 hlt).le (by linarith : 0 ≤ a + b)]

private lemma tele_sum_range (f : ℕ → ℝ) (k n : ℕ) :
    ∑ j ∈ Finset.range n, (f (k + j) - f (k + j + 1)) = f k - f (k + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show k + (n + 1) = k + n + 1 by ring]; ring

private lemma augLag_eq_coe_of_one_le
    (hA : StandingAssumptions P L_h σ_B ν)
    (T : MADMMTrajectory P β L_h u x y ω) {k : ℕ} (hk : 1 ≤ k) :
    P.augLag β (x k) (y k) (ω k) =
      ((P.smoothLag β (x k) (y k) (ω k) +
        ∑ i : Fin m, (P.g i ((x k).ofLp i)).toReal : ℝ) : EReal) := by
  rw [Problem.augLag_def, Problem.sepG_def]
  have hsum : (∑ i : Fin m, P.g i ((x k).ofLp i)) =
      ((∑ i : Fin m, (P.g i ((x k).ofLp i)).toReal : ℝ) : EReal) := by
    classical
    have hcongr : ∀ i : Fin m, P.g i ((x k).ofLp i) =
        ((P.g i ((x k).ofLp i)).toReal : EReal) := fun i ↦
      (EReal.coe_toReal (T.x_dom k i hk) (hA.g_ne_bot i _)).symm
    rw [Finset.sum_congr rfl fun i _ ↦ hcongr i]
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add]
  rw [hsum, ← EReal.coe_add]

private lemma lyapunovFunc_eq_coe_of_one_le
    (hA : StandingAssumptions P L_h σ_B ν)
    (T : MADMMTrajectory P β L_h u x y ω) {k : ℕ} (hk : 1 ≤ k) :
    lyapunovFunc P β L_h σ_B (x k, y k, ω k, y (k - 1)) =
      ((P.smoothLag β (x k) (y k) (ω k) +
        ∑ i : Fin m, (P.g i ((x k).ofLp i)).toReal +
        3 * (2 * L_h) ^ 2 / (β * σ_B) * ‖y k - y (k - 1)‖ ^ 2 : ℝ) : EReal) := by
  rw [lyapunovFunc_def, augLag_eq_coe_of_one_le hA T hk, ← EReal.coe_add]

private lemma bst_step_ineq
    {Φ : PiLp 2 E × Y × W × Y → EReal} {w : ℕ → PiLp 2 E × Y × W × Y}
    {Ω : Set (PiLp 2 E × Y × W × Y)}
    {c_star σL a₀ b₀ ε_kl η₀ C_kl : ℝ} {N_dist N_val k : ℕ}
    (hA : StandingAssumptions P L_h σ_B ν) (T : MADMMTrajectory P β L_h u x y ω)
    (hΦ_eq : Φ = lyapunovFunc P β L_h σ_B) (hw_eq : ∀ n, w n = (x n, y n, ω n, y (n - 1)))
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    (hdec : ∀ n ≥ 1, a₀ * (‖x (n + 1) - x n‖ ^ 2 + ‖y (n + 1) - y n‖ ^ 2) ≤
      (Φ (w n)).toReal - (Φ (w (n + 1))).toReal)
    (hsubgrad : ∀ n ≥ 2, ∃ ξTilde ∈ VariationalAnalysis.limitingSubdiff Φ (w n),
      ‖ξTilde‖ ≤ b₀ * (‖x n - x (n - 1)‖ + ‖y n - y (n - 1)‖ + ‖y (n - 1) - y (n - 2)‖))
    (hKL_unif : VariationalAnalysis.SatisfiesSubdiffKLOn Φ {z | Metric.infDist z Ω < ε_kl}
      c_star η₀ (TauCeti.lojasiewiczProfile C_kl σL))
    (hEmin_nn : ∀ n, 0 ≤ (Φ (w (n + 1))).toReal - c_star)
    (hEmin_anti : ∀ n, (Φ (w (n + 2))).toReal - c_star ≤ (Φ (w (n + 1))).toReal - c_star)
    (hN_dist : ∀ n ≥ N_dist, Metric.infDist (w n) Ω < ε_kl)
    (hN_val : ∀ n ≥ N_val, (Φ (w (n + 1))).toReal - c_star < η₀)
    (hk : max (max N_dist N_val) 2 ≤ k) :
    let ψ : ℝ → ℝ := TauCeti.lojasiewiczProfile C_kl σL
    let δ : ℕ → ℝ := fun n ↦
      ‖x (n + 1) - x n‖ + ‖y (n + 1) - y n‖ + (1 / 2) * ‖y n - y (n - 1)‖
    δ (k + 1) ≤ (5 / 8) * δ k +
      (32 * b₀ / a₀) * (ψ ((Φ (w (k + 1))).toReal - c_star) -
        ψ ((Φ (w (k + 2))).toReal - c_star)) := by
  set E_min : ℕ → ℝ := fun n ↦ (Φ (w (n + 1))).toReal - c_star
  set ψ : ℝ → ℝ := TauCeti.lojasiewiczProfile C_kl σL
  set C' : ℝ := 32 * b₀ / a₀
  set δ : ℕ → ℝ := fun n ↦
    ‖x (n + 1) - x n‖ + ‖y (n + 1) - y n‖ + (1 / 2) * ‖y n - y (n - 1)‖
  have hδ_nn : ∀ n, 0 ≤ δ n := fun n ↦ by dsimp only [δ]; positivity
  have hk_dist : N_dist ≤ k + 1 := by
    have := le_max_left N_dist N_val; have := le_max_left (max N_dist N_val) 2; omega
  have hk_val : N_val ≤ k := by
    have := le_max_right N_dist N_val; have := le_max_left (max N_dist N_val) 2; omega
  have hk2 : 2 ≤ k := (le_max_right _ _).trans hk
  have hEk_nn := hEmin_nn k; have hEk1_nn := hEmin_nn (k + 1)
  have hEk_anti := hEmin_anti k; have hEk_lt := hN_val k hk_val
  rcases eq_or_lt_of_le hEk_nn with hEk0 | hEk_pos
  · have hEk10 : E_min (k + 1) = 0 := le_antisymm (hEk0 ▸ hEk_anti) hEk1_nn
    have hdec_k := hdec (k + 1) (by omega)
    have hdiff0 : (Φ (w (k + 1))).toReal - (Φ (w (k + 2))).toReal = 0 := by
      dsimp only [E_min] at hEk0 hEk10; linarith
    have hx0 : ‖x (k + 2) - x (k + 1)‖ = 0 := sq_eq_zero_iff.1 (by
      nlinarith [sq_nonneg ‖x (k + 2) - x (k + 1)‖, sq_nonneg ‖y (k + 2) - y (k + 1)‖])
    have hy0 : ‖y (k + 2) - y (k + 1)‖ = 0 := sq_eq_zero_iff.1 (by
      nlinarith [sq_nonneg ‖x (k + 2) - x (k + 1)‖, sq_nonneg ‖y (k + 2) - y (k + 1)‖])
    change δ (k + 1) ≤ (5 / 8) * δ k + C' * (ψ (E_min k) - ψ (E_min (k + 1)))
    have hψ_diff0 : ψ (E_min k) - ψ (E_min (k + 1)) = 0 := by
      rw [hEk10]; dsimp only [E_min]; rw [← hEk0, sub_self]
    rw [hψ_diff0, mul_zero, add_zero]
    dsimp only [δ]; simp only [Nat.add_sub_cancel, hx0, hy0, zero_add]
    linarith [norm_nonneg (x (k + 1) - x k), norm_nonneg (y (k + 1) - y k),
      norm_nonneg (y k - y (k - 1))]
  · obtain ⟨ξTilde, hξ_mem, hξ_le⟩ := hsubgrad (k + 1) (by omega)
    have hbot_k : Φ (w (k + 1)) ≠ ⊥ := by
      rw [hΦ_eq, hw_eq, lyapunovFunc_eq_coe_of_one_le hA T (by omega)]; exact EReal.coe_ne_bot _
    have htop_k : Φ (w (k + 1)) ≠ ⊤ := by
      rw [hΦ_eq, hw_eq, lyapunovFunc_eq_coe_of_one_le hA T (by omega)]; exact EReal.coe_ne_top _
    have hkl_k := hKL_unif.2 (w (k + 1)) (hN_dist (k + 1) hk_dist) hbot_k htop_k
      ⟨by linarith, by linarith⟩ ξTilde hξ_mem
    have hconc := hKL_unif.1.mul_sub_le_sub hEk1_nn hEk_anti hEk_lt hEk_pos
    have hderiv_pos : 0 < deriv ψ (E_min k) := hKL_unif.1.deriv_pos ⟨hEk_pos, hEk_lt⟩
    have h1 : 1 ≤ deriv ψ (E_min k) * (b₀ * (2 * δ k)) := by
      have hstep_le : ‖x (k + 1) - x k‖ + ‖y (k + 1) - y k‖ + ‖y k - y (k - 1)‖ ≤ 2 * δ k := by
        dsimp only [δ]; linarith [norm_nonneg (x (k + 1) - x k), norm_nonneg (y (k + 1) - y k),
          norm_nonneg (y k - y (k - 1))]
      simp only [Nat.add_sub_cancel] at hξ_le
      calc (1 : ℝ) ≤ deriv ψ (E_min k) * ‖ξTilde‖ := hkl_k
        _ ≤ deriv ψ (E_min k) * (b₀ * (‖x (k + 1) - x k‖ + ‖y (k + 1) - y k‖ +
              ‖y k - y (k - 1)‖)) := mul_le_mul_of_nonneg_left hξ_le hderiv_pos.le
        _ ≤ deriv ψ (E_min k) * (b₀ * (2 * δ k)) := by gcongr
    let u_next : ℝ := ‖x (k + 2) - x (k + 1)‖ + ‖y (k + 2) - y (k + 1)‖
    have hu_sq : (a₀ / 2) * u_next ^ 2 ≤ E_min k - E_min (k + 1) := by
      have hdec_k := hdec (k + 1) (by omega)
      have hsq2 : u_next ^ 2 ≤ 2 * (‖x (k + 2) - x (k + 1)‖ ^ 2 + ‖y (k + 2) - y (k + 1)‖ ^ 2) := by
        dsimp only [u_next]
        nlinarith [sq_nonneg (‖x (k + 2) - x (k + 1)‖ - ‖y (k + 2) - y (k + 1)‖)]
      have hE_diff : (Φ (w (k + 1))).toReal - (Φ (w (k + 2))).toReal = E_min k - E_min (k + 1) := by
        dsimp only [E_min]; ring
      rw [← hE_diff]; nlinarith
    have hquad : u_next ^ 2 ≤ (4 * b₀ / a₀) * (ψ (E_min k) - ψ (E_min (k + 1))) * δ k := by
      have hmul : E_min k - E_min (k + 1) ≤
          (E_min k - E_min (k + 1)) * (deriv ψ (E_min k) * (b₀ * (2 * δ k))) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hEk_anti)
      have h2 : E_min k - E_min (k + 1) ≤ (ψ (E_min k) - ψ (E_min (k + 1))) * (b₀ * (2 * δ k)) :=
        hmul.trans (by
          rw [← mul_assoc, mul_comm (E_min k - E_min (k + 1)) (deriv ψ (E_min k))]
          exact mul_le_mul_of_nonneg_right hconc (by have := hδ_nn k; positivity))
      have h3 := mul_le_mul_of_nonneg_left (hu_sq.trans h2)
        (show (0 : ℝ) ≤ 2 / a₀ by positivity)
      have hlhs : (2 / a₀) * ((a₀ / 2) * u_next ^ 2) = u_next ^ 2 := by field_simp [ha₀.ne']
      have hrhs : (2 / a₀) * ((ψ (E_min k) - ψ (E_min (k + 1))) * (b₀ * (2 * δ k))) =
          (4 * b₀ / a₀) * (ψ (E_min k) - ψ (E_min (k + 1))) * δ k := by ring
      linarith
    have hΔψ_nn : 0 ≤ ψ (E_min k) - ψ (E_min (k + 1)) := sub_nonneg.2
      (hKL_unif.1.strictMonoOn.monotoneOn
        ⟨hEk1_nn, hEk_anti.trans_lt hEk_lt⟩ ⟨hEk_nn, hEk_lt⟩ hEk_anti)
    have hsq_le : u_next ^ 2 ≤ ((1 / 8) * δ k + C' * (ψ (E_min k) - ψ (E_min (k + 1)))) ^ 2 := by
      have hdiv : u_next ^ 2 ≤ ((1 / 8) * δ k) * (C' * (ψ (E_min k) - ψ (E_min (k + 1)))) :=
        hquad.trans_eq (by dsimp only [C']; ring)
      have h4 : 4 * (((1 / 8) * δ k) * (C' * (ψ (E_min k) - ψ (E_min (k + 1))))) ≤
          ((1 / 8) * δ k + C' * (ψ (E_min k) - ψ (E_min (k + 1)))) ^ 2 := by
        nlinarith [sq_nonneg ((1 / 8) * δ k - C' * (ψ (E_min k) - ψ (E_min (k + 1))))]
      linarith [mul_nonneg (show 0 ≤ (1 / 8) * δ k by have := hδ_nn k; positivity)
        (show 0 ≤ C' * (ψ (E_min k) - ψ (E_min (k + 1))) by positivity)]
    have hamgm := le_of_sq_le_sq_of_nonneg hsq_le (by have := hδ_nn k; positivity)
    change u_next + (1 / 2) * ‖y (k + 1) - y (k + 1 - 1)‖ ≤
      (5 / 8) * (‖x (k + 1) - x k‖ + ‖y (k + 1) - y k‖ + (1 / 2) * ‖y k - y (k - 1)‖) +
        C' * (ψ (E_min k) - ψ (E_min (k + 1)))
    dsimp only [u_next, δ] at hamgm ⊢; simp only [Nat.add_sub_cancel]
    linarith [norm_nonneg (x (k + 1) - x k), norm_nonneg (y (k + 1) - y k),
      norm_nonneg (y k - y (k - 1))]

private lemma emin_rpow_one_sub_le_of_kl
    {E_val δ_val σL C_kl b₀ : ℝ}
    (hσ_pos : 0 < σL) (hσ_lt1 : σL < 1) (hCkl : 0 < C_kl) (hb₀ : 0 < b₀)
    (hE_pos : 0 < E_val) (hδ_nn : 0 ≤ δ_val) (hkl : 1 ≤ C_kl * E_val ^ (-σL) * (2 * b₀ * δ_val)) :
    0 < δ_val ∧ E_val ^ (1 - σL) ≤ (2 * C_kl * b₀) ^ ((1 - σL) / σL) * δ_val ^ ((1 - σL) / σL) := by
  have h1σ : 0 < 1 - σL := sub_pos.2 hσ_lt1
  have hEσ_pos : 0 < E_val ^ σL := Real.rpow_pos_of_pos hE_pos σL
  have hEmin_σ : E_val ^ σL ≤ 2 * C_kl * b₀ * δ_val := by
    rw [Real.rpow_neg hE_pos.le] at hkl
    have hmul := mul_le_mul_of_nonneg_left hkl hEσ_pos.le
    have hcancel : E_val ^ σL * (C_kl * (E_val ^ σL)⁻¹ * (2 * b₀ * δ_val)) =
        2 * C_kl * b₀ * δ_val := by field_simp [hEσ_pos.ne']
    linarith
  have hδ_pos : 0 < δ_val := by
    by_contra hle; push Not at hle
    have h0 : δ_val = 0 := le_antisymm hle hδ_nn
    rw [h0, mul_zero] at hEmin_σ; linarith
  have hpow := Real.rpow_le_rpow hEσ_pos.le hEmin_σ (div_nonneg h1σ.le hσ_pos.le)
  rw [← Real.rpow_mul hE_pos.le, mul_div_cancel₀ _ hσ_pos.ne',
    show 2 * C_kl * b₀ * δ_val = (2 * C_kl * b₀) * δ_val by ring,
    Real.mul_rpow (by positivity) hδ_pos.le] at hpow
  exact ⟨hδ_pos, hpow⟩

private lemma tail_series_kl_rate
    {Φ : PiLp 2 E × Y × W × Y → EReal} {w : ℕ → PiLp 2 E × Y × W × Y}
    {Ω : Set (PiLp 2 E × Y × W × Y)}
    {c_star σL a₀ b₀ ε_kl η₀ C_kl : ℝ} {N_dist N_val : ℕ} {δ Δ : ℕ → ℝ}
    (hA : StandingAssumptions P L_h σ_B ν) (T : MADMMTrajectory P β L_h u x y ω)
    (hΦ_eq : Φ = lyapunovFunc P β L_h σ_B) (hw_eq : ∀ n, w n = (x n, y n, ω n, y (n - 1)))
    (hσL : σL ∈ Set.Ico 0 1) (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hCkl : 0 < C_kl)
    (hdec : ∀ n ≥ 1, a₀ * (‖x (n + 1) - x n‖ ^ 2 + ‖y (n + 1) - y n‖ ^ 2) ≤
      (Φ (w n)).toReal - (Φ (w (n + 1))).toReal)
    (hsubgrad : ∀ n ≥ 2, ∃ ξTilde ∈ VariationalAnalysis.limitingSubdiff Φ (w n),
      ‖ξTilde‖ ≤ b₀ * (‖x n - x (n - 1)‖ + ‖y n - y (n - 1)‖ + ‖y (n - 1) - y (n - 2)‖))
    (hKL_unif : VariationalAnalysis.SatisfiesSubdiffKLOn Φ {z | Metric.infDist z Ω < ε_kl}
      c_star η₀ (TauCeti.lojasiewiczProfile C_kl σL))
    (hEmin_nn : ∀ n, 0 ≤ (Φ (w (n + 1))).toReal - c_star)
    (hEmin_anti : ∀ n, (Φ (w (n + 2))).toReal - c_star ≤ (Φ (w (n + 1))).toReal - c_star)
    (hN_dist : ∀ n ≥ N_dist, Metric.infDist (w n) Ω < ε_kl)
    (hN_val : ∀ n ≥ N_val, (Φ (w (n + 1))).toReal - c_star < η₀)
    (hδ_eq : ∀ n, δ n = ‖x (n + 1) - x n‖ + ‖y (n + 1) - y n‖ + (1 / 2) * ‖y n - y (n - 1)‖)
    (hΔ_nn : ∀ n, 0 ≤ Δ n) (hΔ_sub : ∀ n, Δ n - Δ (n + 1) = δ n)
    (hΔ_anti : ∀ n, Δ (n + 1) ≤ Δ n) (hΔ_lim : Tendsto Δ atTop (𝓝 0))
    (hΔ_tail : ∀ k ≥ max (max N_dist N_val) 2,
      Δ k ≤ (8 / 3) * δ k + (8 / 3) * (32 * b₀ / a₀) *
        TauCeti.lojasiewiczProfile C_kl σL ((Φ (w (k + 1))).toReal - c_star)) :
    (σL = 0 → ∃ k₀ : ℕ, ∀ k ≥ k₀, Δ k = 0) ∧
    (σL ∈ Set.Ioc 0 (1 / 2) → Optimization.ConvergesRLinearlyTo Δ 0) ∧
    (σL ∈ Set.Ioo (1 / 2) 1 →
      ∃ μ > (0 : ℝ), ∃ k₀ : ℕ, ∀ k ≥ k₀,
        Δ k ≤ μ * (k : ℝ) ^ (-((1 - σL) / (2 * σL - 1)))) := by
  set E_min : ℕ → ℝ := fun n ↦ (Φ (w (n + 1))).toReal - c_star
  set ψ : ℝ → ℝ := TauCeti.lojasiewiczProfile C_kl σL
  set C' : ℝ := 32 * b₀ / a₀
  set N₀ : ℕ := max (max N_dist N_val) 2
  have hC'_pos : 0 < C' := by positivity
  have hδ_nn : ∀ n, 0 ≤ δ n := fun n ↦ by rw [hδ_eq]; positivity
  have h1σ : 0 < 1 - σL := sub_pos.2 hσL.2
  have hzero_step : ∀ k ≥ N₀, E_min k = 0 → Δ (k + 2) = 0 := fun k hk hEk0 ↦ by
    have hEk10 : E_min (k + 1) = 0 := le_antisymm (hEk0 ▸ hEmin_anti k) (hEmin_nn (k + 1))
    have hEk20 : E_min (k + 2) = 0 := le_antisymm (hEk10 ▸ hEmin_anti (k + 1)) (hEmin_nn (k + 2))
    have hdec1 := hdec (k + 1) (by omega); have hdec2 := hdec (k + 2) (by omega)
    have hd1 : (Φ (w (k + 1))).toReal - (Φ (w (k + 2))).toReal = 0 := by
      dsimp only [E_min] at hEk0 hEk10; linarith
    have hd2 : (Φ (w (k + 2))).toReal - (Φ (w (k + 3))).toReal = 0 := by
      dsimp only [E_min] at hEk10 hEk20; linarith
    have hy0 : ‖y (k + 2) - y (k + 1)‖ = 0 := sq_eq_zero_iff.1 (by
      nlinarith [sq_nonneg ‖x (k + 2) - x (k + 1)‖, sq_nonneg ‖y (k + 2) - y (k + 1)‖])
    have hx1 : ‖x (k + 3) - x (k + 2)‖ = 0 := sq_eq_zero_iff.1 (by
      nlinarith [sq_nonneg ‖x (k + 3) - x (k + 2)‖, sq_nonneg ‖y (k + 3) - y (k + 2)‖])
    have hy1 : ‖y (k + 3) - y (k + 2)‖ = 0 := sq_eq_zero_iff.1 (by
      nlinarith [sq_nonneg ‖x (k + 3) - x (k + 2)‖, sq_nonneg ‖y (k + 3) - y (k + 2)‖])
    have hδ2 : δ (k + 2) = 0 := by
      rw [hδ_eq (k + 2), show k + 2 - 1 = k + 1 by omega, hx1, hy1, hy0]; norm_num
    have h1 := hΔ_tail (k + 2) (by omega)
    have hψ2 : ψ ((Φ (w (k + 2 + 1))).toReal - c_star) = 0 := by
      change ψ (E_min (k + 2)) = 0; rw [hEk20]; exact TauCeti.lojasiewiczProfile_zero C_kl σL
    rw [hδ2, mul_zero, hψ2, mul_zero, add_zero] at h1
    exact le_antisymm h1 (hΔ_nn (k + 2))
  have hkl_pos : ∀ k ≥ N₀, 0 < E_min k →
      1 ≤ C_kl * E_min k ^ (-σL) * (2 * b₀ * δ k) := fun k hk hEk_pos ↦ by
    obtain ⟨ξTilde, hξ_mem, hξ_le⟩ := hsubgrad (k + 1) (by omega)
    have hk_dist : N_dist ≤ k + 1 := by
      have := le_max_left N_dist N_val; have := le_max_left (max N_dist N_val) 2; omega
    have hk_val : N_val ≤ k := by
      have := le_max_right N_dist N_val; have := le_max_left (max N_dist N_val) 2; omega
    have hbot_k : Φ (w (k + 1)) ≠ ⊥ := by
      rw [hΦ_eq, hw_eq, lyapunovFunc_eq_coe_of_one_le hA T (by omega)]; exact EReal.coe_ne_bot _
    have htop_k : Φ (w (k + 1)) ≠ ⊤ := by
      rw [hΦ_eq, hw_eq, lyapunovFunc_eq_coe_of_one_le hA T (by omega)]; exact EReal.coe_ne_top _
    have hkl_k := hKL_unif.2 (w (k + 1)) (hN_dist (k + 1) hk_dist) hbot_k htop_k
      ⟨by dsimp only [E_min] at hEk_pos; linarith, by have := hN_val k hk_val; linarith⟩
      ξTilde hξ_mem
    rw [show (Φ (w (k + 1))).toReal - c_star = E_min k from rfl,
      TauCeti.deriv_lojasiewiczProfile hσL.2 hEk_pos] at hkl_k
    have hstep_le : ‖x (k + 1) - x k‖ + ‖y (k + 1) - y k‖ + ‖y k - y (k - 1)‖ ≤ 2 * δ k := by
      rw [hδ_eq]; linarith [norm_nonneg (x (k + 1) - x k), norm_nonneg (y (k + 1) - y k),
        norm_nonneg (y k - y (k - 1))]
    simp only [Nat.add_sub_cancel] at hξ_le
    calc (1 : ℝ) ≤ C_kl * E_min k ^ (-σL) * ‖ξTilde‖ := hkl_k
      _ ≤ C_kl * E_min k ^ (-σL) * (b₀ * (‖x (k + 1) - x k‖ + ‖y (k + 1) - y k‖ +
            ‖y k - y (k - 1)‖)) := mul_le_mul_of_nonneg_left hξ_le (by positivity)
      _ ≤ C_kl * E_min k ^ (-σL) * (2 * b₀ * δ k) := by
          have : b₀ * (‖x (k + 1) - x k‖ + ‖y (k + 1) - y k‖ + ‖y k - y (k - 1)‖) ≤
              2 * b₀ * δ k := by nlinarith
          exact mul_le_mul_of_nonneg_left this (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    have hconst : ∀ k ≥ N₀, 0 < E_min k → (2 * C_kl * b₀)⁻¹ ≤ Δ k - Δ (k + 1) :=
      fun k hk hEk_pos ↦ by
        have hkl := hkl_pos k hk hEk_pos
        rw [neg_zero, Real.rpow_zero, mul_one] at hkl
        rw [hΔ_sub k, inv_le_iff_one_le_mul₀ (by positivity)]; linarith
    obtain ⟨k₀, hk₀N, hk₀⟩ := Optimization.exists_forall_eq_zero_of_pos_imp_const_le_sub_succ
      (inv_pos.2 (by positivity : 0 < 2 * C_kl * b₀))
      (fun k _ ↦ hEmin_nn k) (fun k _ ↦ hEmin_anti k) (fun k _ ↦ hΔ_nn k) hconst
    refine ⟨k₀ + 2, fun k hk ↦ ?_⟩
    have hΔ2 : Δ (k₀ + 2) = 0 := hzero_step k₀ hk₀N (hk₀ k₀ le_rfl)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk
    have hle : Δ (k₀ + 2 + d) ≤ Δ (k₀ + 2) := by
      induction d with
      | zero => simp
      | succ d ih =>
          rw [show k₀ + 2 + (d + 1) = (k₀ + 2 + d) + 1 by ring]
          exact (hΔ_anti _).trans ih
    exact le_antisymm (hΔ2 ▸ hle) (hΔ_nn _)
  · intro hioc
    have hσ_pos := hioc.1
    obtain ⟨N_Δ, hN_Δ⟩ := eventually_atTop.1 (hΔ_lim (Iic_mem_nhds zero_lt_one))
    let C_mid : ℝ := 8 / 3 + (8 / 3) * C' * (C_kl / (1 - σL)) * (2 * C_kl * b₀) ^ ((1 - σL) / σL)
    have hCmid_pos : 0 < C_mid := by positivity
    refine Optimization.convergesRLinearlyTo_of_rpow_le_sub_succ_Ioc (α := 1) (C := C_mid)
      (N := max N₀ N_Δ) ⟨zero_lt_one, le_rfl⟩ hCmid_pos
      (fun k _ ↦ hΔ_nn k) (fun k _ ↦ hΔ_anti k) hΔ_lim fun k hk _ ↦ ?_
    rw [Real.rpow_one, hΔ_sub k]
    rcases eq_or_lt_of_le (hEmin_nn k) with hEk0 | hEk_pos
    · have h1 := hΔ_tail k ((le_max_left N₀ N_Δ).trans hk)
      have hψ0 : ψ ((Φ (w (k + 1))).toReal - c_star) = 0 := by
        dsimp only [ψ]; rw [← hEk0]; exact TauCeti.lojasiewiczProfile_zero C_kl σL
      rw [hψ0, mul_zero, add_zero] at h1
      have hcm : 8 / 3 ≤ C_mid := by
        dsimp only [C_mid]
        have hterm : 0 ≤ (8 / 3) * C' * (C_kl / (1 - σL)) *
            (2 * C_kl * b₀) ^ ((1 - σL) / σL) := by positivity
        linarith
      nlinarith [hδ_nn k]
    · obtain ⟨hδk_pos, hEmin_1σ⟩ := emin_rpow_one_sub_le_of_kl hσ_pos hσL.2 hCkl hb₀ hEk_pos
        (hδ_nn k) (hkl_pos k ((le_max_left N₀ N_Δ).trans hk) hEk_pos)
      have hδ_le1 : δ k ≤ 1 := by
        have hΔ1 : Δ k ≤ 1 := hN_Δ k ((le_max_right N₀ N_Δ).trans hk)
        linarith [hΔ_sub k, hΔ_nn (k + 1)]
      have hδ_pow : δ k ^ ((1 - σL) / σL) ≤ δ k := by
        have hexp : (1 : ℝ) ≤ (1 - σL) / σL :=
          (le_div_iff₀ hσ_pos).2 (by linarith [hioc.2])
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hδk_pos hδ_le1 hexp
      have h1 := hΔ_tail k ((le_max_left N₀ N_Δ).trans hk)
      change Δ k ≤ (8 / 3) * δ k + (8 / 3) * C' * ψ (E_min k) at h1
      dsimp only [ψ] at h1
      rw [TauCeti.lojasiewiczProfile_of_pos hEk_pos] at h1
      have hcoeff_nn : 0 ≤ (8 / 3) * C' * (C_kl / (1 - σL)) := by positivity
      have h2_pre : (8 / 3) * C' * (C_kl / (1 - σL) * E_min k ^ (1 - σL)) ≤
          ((8 / 3) * C' * (C_kl / (1 - σL)) * (2 * C_kl * b₀) ^ ((1 - σL) / σL)) *
            δ k ^ ((1 - σL) / σL) := by
        have hmul := mul_le_mul_of_nonneg_left hEmin_1σ hcoeff_nn
        have hring : (8 / 3) * C' * (C_kl / (1 - σL)) *
            ((2 * C_kl * b₀) ^ ((1 - σL) / σL) * δ k ^ ((1 - σL) / σL)) =
            ((8 / 3) * C' * (C_kl / (1 - σL)) * (2 * C_kl * b₀) ^ ((1 - σL) / σL)) *
              δ k ^ ((1 - σL) / σL) := by ring
        linarith
      have h2 := h2_pre.trans (mul_le_mul_of_nonneg_left hδ_pow (by positivity))
      dsimp only [C_mid]; linarith
  · intro hioo
    have hσ_pos : 0 < σL := lt_trans (by norm_num) hioo.1
    obtain ⟨N_Δ, hN_Δ⟩ := eventually_atTop.1 (hΔ_lim (Iic_mem_nhds zero_lt_one))
    let C_mid : ℝ := 8 / 3 + (8 / 3) * C' * (C_kl / (1 - σL)) * (2 * C_kl * b₀) ^ ((1 - σL) / σL)
    have hCmid_pos : 0 < C_mid := by positivity
    let C₂_rate : ℝ := max (8 / 3 / (1 - σL)) (C_mid ^ (σL / (1 - σL)) / (1 - σL))
    have hC₂_pos : 0 < C₂_rate := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    let E_hat : ℕ → ℝ := fun k ↦ Δ k ^ (1 / (1 - σL))
    have hEhat_pow : ∀ k : ℕ, E_hat k ^ (1 - σL) = Δ k := fun k ↦ by
      dsimp only [E_hat]; rw [← Real.rpow_mul (hΔ_nn k), one_div_mul_cancel h1σ.ne', Real.rpow_one]
    have htrich := Optimization.discrete_lojasiewicz_rate_trichotomy
      (x := Δ) (xBar := (0 : ℝ)) (E := E_hat) (M := 1) (θ := σL) (C₁ := 1) (C₂ := C₂_rate)
      (N := max N₀ N_Δ) zero_lt_one hσL zero_lt_one hC₂_pos hΔ_lim
      (fun k _ ↦ Real.rpow_nonneg (hΔ_nn k) _)
      (fun k _ ↦ Real.rpow_le_rpow (hΔ_nn (k + 1)) (hΔ_anti k) (by positivity))
      (by
        rw [Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [hΔ_lim (Iio_mem_nhds (Real.rpow_pos_of_pos hε (1 - σL)))] with k hk
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (hΔ_nn k) _)]
        calc Δ k ^ (1 / (1 - σL)) < (ε ^ (1 - σL)) ^ (1 / (1 - σL)) :=
              Real.rpow_lt_rpow (hΔ_nn k) hk (by positivity)
          _ = ε := by rw [← Real.rpow_mul hε.le, mul_one_div_cancel h1σ.ne', Real.rpow_one])
      (fun k _ h0 ↦ by
        have hΔ0 : Δ k = 0 := by rw [← hEhat_pow k, h0, Real.zero_rpow h1σ.ne']
        exact (le_antisymm (by have := hΔ_anti k; linarith) (hΔ_nn (k + 1))).trans hΔ0.symm)
      (fun k _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.2 (hΔ_anti k)), neg_sub,
          hEhat_pow k, hEhat_pow (k + 1), one_mul, one_mul, one_mul])
      (fun k hk hEhat_pos ↦ by
        have hΔk_pos : 0 < Δ k := by
          by_contra hle; push Not at hle
          have h0 : Δ k = 0 := le_antisymm hle (hΔ_nn k)
          rw [show E_hat k = 0 from by dsimp only [E_hat]; rw [h0, Real.zero_rpow (by positivity)]]
            at hEhat_pos
          exact lt_irrefl 0 hEhat_pos
        have hΔ_le1 : Δ k ≤ 1 := hN_Δ k ((le_max_right N₀ N_Δ).trans hk)
        have hΔ_diff : ‖Δ (k + 1) - Δ k‖ = δ k := by
          rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.2 (hΔ_anti k)), neg_sub, hΔ_sub k]
        rw [hΔ_diff, one_mul]
        have hEhat_σ_eq : E_hat k ^ σL = Δ k ^ (σL / (1 - σL)) := by
          dsimp only [E_hat]; rw [← Real.rpow_mul (hΔ_nn k), one_div_mul_eq_div]
        have hpos_E : 0 < E_hat k ^ σL := Real.rpow_pos_of_pos hEhat_pos σL
        rw [Real.rpow_neg hEhat_pos.le]
        have hcancel : (E_hat k ^ σL)⁻¹ * E_hat k ^ σL = 1 := inv_mul_cancel₀ hpos_E.ne'
        have hgoal_of : E_hat k ^ σL ≤ (1 - σL) * (C₂_rate * δ k) →
            1 ≤ (1 - σL) * (E_hat k ^ σL)⁻¹ * (C₂_rate * δ k) := fun hle ↦ by
          have hmul := mul_le_mul_of_nonneg_left hle (inv_pos.2 hpos_E).le
          linarith
        refine hgoal_of ?_
        rcases eq_or_lt_of_le (hEmin_nn k) with hEk0 | hEk_pos
        · have h1 := hΔ_tail k ((le_max_left N₀ N_Δ).trans hk)
          have hψ0 : ψ ((Φ (w (k + 1))).toReal - c_star) = 0 := by
            dsimp only [ψ]; rw [← hEk0]; exact TauCeti.lojasiewiczProfile_zero C_kl σL
          rw [hψ0, mul_zero, add_zero] at h1
          have hEhat_le_Δ : E_hat k ^ σL ≤ Δ k := by
            rw [hEhat_σ_eq]
            calc Δ k ^ (σL / (1 - σL)) ≤ Δ k ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_ge hΔk_pos hΔ_le1
                    ((le_div_iff₀ h1σ).2 (by linarith [hioo.1]))
              _ = Δ k := Real.rpow_one _
          have hC₂ : (8 / 3 : ℝ) ≤ (1 - σL) * C₂_rate := (div_le_iff₀' h1σ).1 (le_max_left _ _)
          nlinarith [hδ_nn k]
        · obtain ⟨hδk_pos, hEmin_1σ⟩ := emin_rpow_one_sub_le_of_kl hσ_pos hσL.2 hCkl hb₀ hEk_pos
            (hδ_nn k) (hkl_pos k ((le_max_left N₀ N_Δ).trans hk) hEk_pos)
          have hδ_le1 : δ k ≤ 1 := by linarith [hΔ_sub k, hΔ_nn (k + 1)]
          have hδ_pow : δ k ≤ δ k ^ ((1 - σL) / σL) := by
            calc δ k = δ k ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ ≤ δ k ^ ((1 - σL) / σL) :=
                  Real.rpow_le_rpow_of_exponent_ge hδk_pos hδ_le1
                    ((div_le_one hσ_pos).2 (by linarith [hioo.1]))
          have h1 := hΔ_tail k ((le_max_left N₀ N_Δ).trans hk)
          change Δ k ≤ (8 / 3) * δ k + (8 / 3) * C' * ψ (E_min k) at h1
          dsimp only [ψ] at h1
          rw [TauCeti.lojasiewiczProfile_of_pos hEk_pos] at h1
          have hΔ_sub_pow : Δ k ≤ C_mid * δ k ^ ((1 - σL) / σL) := by
            have h2 := mul_le_mul_of_nonneg_left hEmin_1σ
              (show 0 ≤ (8 / 3) * C' * (C_kl / (1 - σL)) by positivity)
            have hring : (8 / 3) * C' * (C_kl / (1 - σL)) *
                ((2 * C_kl * b₀) ^ ((1 - σL) / σL) * δ k ^ ((1 - σL) / σL)) =
                ((8 / 3) * C' * (C_kl / (1 - σL)) * (2 * C_kl * b₀) ^ ((1 - σL) / σL)) *
                  δ k ^ ((1 - σL) / σL) := by ring
            dsimp only [C_mid]; linarith
          have hEhat_δ : E_hat k ^ σL ≤ C_mid ^ (σL / (1 - σL)) * δ k := by
            rw [hEhat_σ_eq]
            have hpow := Real.rpow_le_rpow (hΔ_nn k) hΔ_sub_pow (div_nonneg hσ_pos.le h1σ.le)
            rw [Real.mul_rpow hCmid_pos.le (Real.rpow_nonneg hδk_pos.le _),
              ← Real.rpow_mul hδk_pos.le, show (1 - σL) / σL * (σL / (1 - σL)) = 1 by
                field_simp [hσ_pos.ne', h1σ.ne'], Real.rpow_one] at hpow
            exact hpow
          have hC₂ : C_mid ^ (σL / (1 - σL)) ≤ (1 - σL) * C₂_rate :=
            (div_le_iff₀' h1σ).1 (le_max_right _ _)
          nlinarith [hδ_nn k])
    obtain ⟨μ, hμ, k₀, hk₀⟩ := htrich.2.2 hioo
    exact ⟨μ, hμ, k₀, fun k hk ↦ by
      have h1 := hk₀ k hk; rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg (hΔ_nn k)] at h1⟩

omit [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
  [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [InnerProductSpace ℝ W] [CompleteSpace W] in
private lemma tail_err_le
    {z : ℕ → PiLp 2 E × Y × W} {zStar : PiLp 2 E × Y × W} {δ Δ : ℕ → ℝ} {C_tail : ℝ}
    (hCtail : 0 ≤ C_tail) (hsum_z : Summable (fun k ↦ ‖z (k + 1) - z k‖))
    (hz_lim : Tendsto z atTop (𝓝 zStar))
    (hstep_z : ∀ k ≥ 1, ‖z (k + 1) - z k‖ ≤ C_tail * δ k)
    (hsum_δ : Summable δ) (hΔ_eq : ∀ k, Δ k = ∑' j : ℕ, δ (j + k))
    (hΔ_anti : ∀ k, Δ (k + 1) ≤ Δ k) {k : ℕ} (hk1 : 1 ≤ k) :
    ‖z k - zStar‖ ≤ C_tail * Δ (k - 1) := by
  have hsum_tail : Summable (fun j : ℕ ↦ ‖z (j + k + 1) - z (j + k)‖) :=
    ((summable_nat_add_iff k).2 hsum_z).congr fun j ↦ by simp only [Nat.add_assoc]
  have hnorm_le_tsum : ‖z k - zStar‖ ≤ ∑' j : ℕ, ‖z (j + k + 1) - z (j + k)‖ := by
    have hpart : ∀ n : ℕ, ‖z (n + k) - z k‖ ≤ ∑' j : ℕ, ‖z (j + k + 1) - z (j + k)‖ := fun n ↦ by
      have htele : z (n + k) - z k = ∑ j ∈ Finset.range n, (z (j + k + 1) - z (j + k)) := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ← ih, show n + 1 + k = n + k + 1 by ring]; abel
      exact (htele ▸ norm_sum_le _ _).trans
        (hsum_tail.sum_le_tsum (Finset.range n) fun _ _ ↦ norm_nonneg _)
    rw [norm_sub_rev]
    exact le_of_tendsto (((hz_lim.comp (tendsto_add_atTop_nat k)).sub_const (z k)).norm)
      (Eventually.of_forall hpart)
  calc ‖z k - zStar‖
      ≤ ∑' j : ℕ, ‖z (j + k + 1) - z (j + k)‖ := hnorm_le_tsum
    _ ≤ ∑' j : ℕ, C_tail * δ (j + k) :=
        hsum_tail.tsum_le_tsum (fun j ↦ by
          rw [show j + k + 1 = (j + k) + 1 by ring]; exact hstep_z (j + k) (by omega))
          (((summable_nat_add_iff k).2 hsum_δ).mul_left C_tail)
    _ = C_tail * Δ k := by rw [tsum_mul_left, ← hΔ_eq k]
    _ ≤ C_tail * Δ (k - 1) := by
        have hsub : k - 1 + 1 = k := by omega
        exact mul_le_mul_of_nonneg_left (hsub ▸ hΔ_anti (k - 1)) hCtail

private lemma delta_summable_of_bst_step
    {ψ : ℝ → ℝ} {E_min δ : ℕ → ℝ} {η₀ C' : ℝ} {N_val N₀ : ℕ}
    (hC' : 0 ≤ C') (hN₀ : N_val ≤ N₀)
    (hdes : TauCeti.IsDesingularizingOn η₀ ψ)
    (hEmin_nn : ∀ n, 0 ≤ E_min n) (hEmin_anti : ∀ n, E_min (n + 1) ≤ E_min n)
    (hN_val : ∀ n ≥ N_val, E_min n < η₀) (hδ_nn : ∀ n, 0 ≤ δ n)
    (hBST : ∀ k ≥ N₀, δ (k + 1) ≤ (5 / 8) * δ k + C' * (ψ (E_min k) - ψ (E_min (k + 1)))) :
    Summable δ := by
  have hsum_δ_Icc : ∀ K : ℕ, N₀ ≤ K →
      (3 / 8) * ∑ k ∈ Finset.Icc N₀ K, δ k ≤ δ N₀ + C' * ψ (E_min N₀) := fun K hK ↦ by
    have hIcc_range : ∀ g : ℕ → ℝ,
        ∑ k ∈ Finset.Icc N₀ K, g k = ∑ j ∈ Finset.range (K + 1 - N₀), g (N₀ + j) := fun g ↦ by
      change ∑ k ∈ Finset.Ico N₀ (K + 1), g k = _
      rw [Finset.sum_Ico_eq_sum_range]
    have hsum_step : ∑ k ∈ Finset.Icc N₀ K, δ (k + 1) ≤
        (5 / 8) * ∑ k ∈ Finset.Icc N₀ K, δ k + C' * (ψ (E_min N₀) - ψ (E_min (K + 1))) := by
      calc ∑ k ∈ Finset.Icc N₀ K, δ (k + 1)
          ≤ ∑ k ∈ Finset.Icc N₀ K, ((5 / 8) * δ k + C' * (ψ (E_min k) - ψ (E_min (k + 1)))) :=
            Finset.sum_le_sum fun k hk ↦ hBST k (Finset.mem_Icc.1 hk).1
        _ = (5 / 8) * ∑ k ∈ Finset.Icc N₀ K, δ k + C' * (ψ (E_min N₀) - ψ (E_min (K + 1))) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              hIcc_range (fun n ↦ ψ (E_min n) - ψ (E_min (n + 1))),
              tele_sum_range (fun n ↦ ψ (E_min n)) N₀ (K + 1 - N₀),
              show N₀ + (K + 1 - N₀) = K + 1 by omega]
    have hshift : ∑ k ∈ Finset.Icc N₀ K, δ (k + 1) + δ N₀ =
        ∑ k ∈ Finset.Icc N₀ K, δ k + δ (K + 1) := by
      rw [hIcc_range, hIcc_range]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hK
      rw [show N₀ + m + 1 - N₀ = m + 1 by omega]
      clear hK hIcc_range hsum_step
      induction m with
      | zero => simp; ring
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun j ↦ δ (N₀ + j)),
          show N₀ + (m + 1) + 1 = N₀ + (m + 1 + 1) by ring, ← add_assoc N₀ m 1]
        linarith
    have hψ_nn : 0 ≤ ψ (E_min (K + 1)) :=
      hdes.nonneg ⟨hEmin_nn (K + 1), (hEmin_anti K).trans_lt (hN_val K (hN₀.trans hK))⟩
    have hmul_ψ : 0 ≤ C' * ψ (E_min (K + 1)) := mul_nonneg hC' hψ_nn
    rw [mul_sub] at hsum_step
    linarith [hshift, hδ_nn (K + 1)]
  rw [← summable_nat_add_iff N₀]
  refine summable_of_sum_range_le (fun _ ↦ hδ_nn _)
    (c := (δ N₀ + C' * ψ (E_min N₀)) / (3 / 8)) fun n ↦ ?_
  have hψN₀ : 0 ≤ ψ (E_min N₀) := hdes.nonneg ⟨hEmin_nn N₀, hN_val N₀ hN₀⟩
  cases n with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      have := hδ_nn N₀; positivity
  | succ n =>
    have hfin : ∑ i ∈ Finset.range (n + 1), δ (i + N₀) = ∑ k ∈ Finset.Icc N₀ (N₀ + n), δ k := by
      change ∑ i ∈ Finset.range (n + 1), δ (i + N₀) = ∑ k ∈ Finset.Ico N₀ (N₀ + n + 1), δ k
      rw [Finset.sum_Ico_eq_sum_range, show N₀ + n + 1 - N₀ = n + 1 by omega]
      exact Finset.sum_congr rfl fun j _ ↦ by ring_nf
    rw [hfin, le_div_iff₀' (by norm_num : (0 : ℝ) < 3 / 8)]
    exact hsum_δ_Icc (N₀ + n) (Nat.le_add_right N₀ n)

private lemma delta_tail_bound_of_bst_step
    {ψ : ℝ → ℝ} {E_min δ : ℕ → ℝ} {η₀ C' : ℝ} {N_val N₀ : ℕ}
    (hC' : 0 ≤ C') (hN₀ : N_val ≤ N₀) (hsum_δ : Summable δ)
    (hdes : TauCeti.IsDesingularizingOn η₀ ψ)
    (hEmin_nn : ∀ n, 0 ≤ E_min n) (hEmin_anti : ∀ n, E_min (n + 1) ≤ E_min n)
    (hN_val : ∀ n ≥ N_val, E_min n < η₀)
    (hBST : ∀ k ≥ N₀, δ (k + 1) ≤ (5 / 8) * δ k + C' * (ψ (E_min k) - ψ (E_min (k + 1)))) :
    ∀ k ≥ N₀, (∑' j : ℕ, δ (j + k)) ≤ (8 / 3) * δ k + (8 / 3) * C' * ψ (E_min k) := by
  intro k hk
  have hsum_k := (summable_nat_add_iff k).2 hsum_δ
  have hsum_k1 := (summable_nat_add_iff (k + 1)).2 hsum_δ
  have hk_val_j : ∀ j : ℕ, N_val ≤ k + j := fun j ↦ hN₀.trans (hk.trans (Nat.le_add_right k j))
  have hpsi_mono : ∀ j : ℕ, ψ (E_min (k + j + 1)) ≤ ψ (E_min (k + j)) := fun j ↦
    hdes.strictMonoOn.monotoneOn
      ⟨hEmin_nn _, (hEmin_anti (k + j)).trans_lt (hN_val (k + j) (hk_val_j j))⟩
      ⟨hEmin_nn _, hN_val (k + j) (hk_val_j j)⟩ (hEmin_anti (k + j))
  have hpsi_sum : Summable (fun j : ℕ ↦ ψ (E_min (k + j)) - ψ (E_min (k + j + 1))) := by
    refine summable_of_sum_range_le
      (fun j ↦ sub_nonneg.2 (hpsi_mono j)) (c := ψ (E_min k)) fun n ↦ ?_
    rw [tele_sum_range (fun m ↦ ψ (E_min m)) k n]
    linarith [hdes.nonneg ⟨hEmin_nn (k + n), hN_val (k + n) (hk_val_j n)⟩]
  have htsum_psi :
      C' * ∑' j : ℕ, (ψ (E_min (k + j)) - ψ (E_min (k + j + 1))) ≤ C' * ψ (E_min k) := by
    refine mul_le_mul_of_nonneg_left (hpsi_sum.tsum_le_of_sum_le fun (s : Finset ℕ) ↦ ?_) hC'
    obtain ⟨n, hn⟩ := Finset.exists_nat_subset_range s
    calc ∑ j ∈ s, (ψ (E_min (k + j)) - ψ (E_min (k + j + 1)))
        ≤ ∑ j ∈ Finset.range n, (ψ (E_min (k + j)) - ψ (E_min (k + j + 1))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hn fun j _ _ ↦ sub_nonneg.2 (hpsi_mono j)
      _ = ψ (E_min k) - ψ (E_min (k + n)) := tele_sum_range (fun m ↦ ψ (E_min m)) k n
      _ ≤ ψ (E_min k) := by linarith [hdes.nonneg ⟨hEmin_nn (k + n), hN_val (k + n) (hk_val_j n)⟩]
  have hΔ_sub : (∑' j : ℕ, δ (j + k)) - (∑' j : ℕ, δ (j + (k + 1))) = δ k := by
    have h1 := hsum_k.tsum_eq_zero_add; simp only [zero_add] at h1
    have heq : (∑' j : ℕ, δ (j + (k + 1))) = ∑' b : ℕ, δ (b + 1 + k) := by
      congr 1; ext j; congr 1; ring
    rw [h1, heq, add_sub_cancel_right]
  have hle_j : ∀ j : ℕ, δ (j + (k + 1)) ≤
      (5 / 8) * δ (j + k) + C' * (ψ (E_min (k + j)) - ψ (E_min (k + j + 1))) := fun j ↦ by
    rw [show j + (k + 1) = (j + k) + 1 by ring, show k + j = j + k by ring]
    exact hBST (j + k) (hk.trans (Nat.le_add_left k j))
  have htsum_step :
      (∑' j : ℕ, δ (j + (k + 1))) ≤ (5 / 8) * (∑' j : ℕ, δ (j + k)) + C' * ψ (E_min k) := by
    have h1 := hsum_k1.tsum_le_tsum hle_j ((hsum_k.mul_left (5 / 8)).add (hpsi_sum.mul_left C'))
    rw [Summable.tsum_add (hsum_k.mul_left (5 / 8)) (hpsi_sum.mul_left C'),
      tsum_mul_left, tsum_mul_left] at h1
    exact h1.trans (add_le_add_right htsum_psi _)
  linarith

private lemma step_z_le_of_res [NeZero m] [∀ i, FiniteDimensional ℝ (E i)]
    (hA : StandingAssumptions P L_h σ_B ν) (T : MADMMTrajectory P β L_h u x y ω)
    (hParam : ParamCondition P β L_h σ_B μ_B δTilde u η D underlineEta x y ω)
    (hU : AssumptionU P β u LBar x y ω)
    (hD : ∀ (i : Fin m) (a b : E i), D i a b = (1 / 2) * ‖a - b‖ ^ 2)
    (hBxy : Bornology.IsBounded (Set.range fun k ↦ (x k, y k))) :
    ∃ C_tail > (0 : ℝ), ∀ k ≥ 1,
      ‖(x (k + 1), y (k + 1), ω (k + 1)) - (x k, y k, ω k)‖ ≤
        C_tail * (‖x (k + 1) - x k‖ + ‖y (k + 1) - y k‖ + (1 / 2) * ‖y k - y (k - 1)‖) := by
  have hβ := T.β_pos; have hσ := hA.σ_B_pos; have hL := hA.L_h_pos
  obtain ⟨_, _, _, hres, _, _, _⟩ := prop_iteration_complexity hA T hParam hU hD hBxy
  let Cc : ℝ := Real.sqrt 15 * L_h / (β * Real.sqrt σ_B)
  have hCc_pos : 0 < Cc := by positivity
  let C_tail : ℝ := 1 + 2 * β * Cc
  refine ⟨C_tail, by positivity, fun k hk1 ↦ ?_⟩
  obtain ⟨_, _, _, _, _, hRc2⟩ := hres (k + 1) (by omega)
  have hRc := hRc2 (by omega)
  have hsub1 : k + 1 - 1 = k := by omega
  have hsub2 : k + 1 - 2 = k - 1 := by omega
  rw [hsub1, hsub2] at hRc
  have hω_step : ‖ω (k + 1) - ω k‖ ≤ β * Cc * (‖y (k + 1) - y k‖ + ‖y k - y (k - 1)‖) := by
    rw [show ω (k + 1) - ω k = β • (P.φ (x (k + 1)) + P.B (y (k + 1))) by
      rw [T.ω_update k, add_sub_cancel_left], norm_smul, Real.norm_of_nonneg hβ.le]
    dsimp only [Cc]
    exact (mul_le_mul_of_nonneg_left hRc hβ.le).trans_eq (by ring)
  set δk : ℝ := ‖x (k + 1) - x k‖ + ‖y (k + 1) - y k‖ + (1 / 2) * ‖y k - y (k - 1)‖
  have hδ1 : ‖x (k + 1) - x k‖ + ‖y (k + 1) - y k‖ + ‖y k - y (k - 1)‖ ≤ 2 * δk := by
    dsimp only [δk]; linarith [norm_nonneg (x (k + 1) - x k), norm_nonneg (y (k + 1) - y k),
      norm_nonneg (y k - y (k - 1))]
  have hsum_step : ‖x (k + 1) - x k‖ + ‖y (k + 1) - y k‖ + ‖ω (k + 1) - ω k‖ ≤ C_tail * δk := by
    have hx_le : ‖x (k + 1) - x k‖ ≤ δk := by
      dsimp only [δk]; linarith [norm_nonneg (y (k + 1) - y k), norm_nonneg (y k - y (k - 1))]
    have hy_le : ‖y (k + 1) - y k‖ ≤ δk := by
      dsimp only [δk]; linarith [norm_nonneg (x (k + 1) - x k), norm_nonneg (y k - y (k - 1))]
    have hω_le : ‖ω (k + 1) - ω k‖ ≤ (2 * β * Cc) * δk := by
      have hβCc : 0 ≤ β * Cc := mul_nonneg hβ.le hCc_pos.le
      calc ‖ω (k + 1) - ω k‖ ≤ β * Cc * (‖y (k + 1) - y k‖ + ‖y k - y (k - 1)‖) := hω_step
        _ ≤ β * Cc * (2 * δk) := by nlinarith [norm_nonneg (x (k + 1) - x k)]
        _ = (2 * β * Cc) * δk := by ring
    calc ‖x (k + 1) - x k‖ + ‖y (k + 1) - y k‖ + ‖ω (k + 1) - ω k‖
        ≤ δk + (2 * β * Cc) * δk := by
          have : ‖x (k + 1) - x k‖ + ‖y (k + 1) - y k‖ ≤ δk := by
            dsimp only [δk]; linarith [norm_nonneg (y k - y (k - 1))]
          linarith
      _ = C_tail * δk := by dsimp only [C_tail]; ring
  rw [Prod.mk_sub_mk, Prod.mk_sub_mk]; simp only [Prod.norm_def]
  have := norm_nonneg (x (k + 1) - x k); have := norm_nonneg (y (k + 1) - y k)
  have := norm_nonneg (ω (k + 1) - ω k)
  exact (max_le (by linarith) (max_le (by linarith) (by linarith))).trans hsum_step

omit [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
  [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [InnerProductSpace ℝ W] [CompleteSpace W] in
private lemma seq_rate_branches_of_tail_rate
    {z : ℕ → PiLp 2 E × Y × W} {zStar : PiLp 2 E × Y × W} {Δ : ℕ → ℝ}
    {σL C_tail : ℝ} (hσL : σL ∈ Set.Ico 0 1) (hCtail : 0 < C_tail)
    (hΔ_nn : ∀ k, 0 ≤ Δ k)
    (htail : ∀ {k : ℕ}, 1 ≤ k → ‖z k - zStar‖ ≤ C_tail * Δ (k - 1))
    (hΔ_fin : σL = 0 → ∃ k₀ : ℕ, ∀ k ≥ k₀, Δ k = 0)
    (hΔ_rlin : σL ∈ Set.Ioc 0 (1 / 2) → Optimization.ConvergesRLinearlyTo Δ 0)
    (hΔ_poly : σL ∈ Set.Ioo (1 / 2) 1 →
      ∃ μ > (0 : ℝ), ∃ k₀ : ℕ, ∀ k ≥ k₀,
        Δ k ≤ μ * (k : ℝ) ^ (-((1 - σL) / (2 * σL - 1)))) :
    (σL = 0 → ∃ k₀ : ℕ, ∀ k ≥ k₀, z k = zStar) ∧
      (σL ∈ Set.Ioc 0 (1 / 2) → Optimization.ConvergesRLinearlyTo z zStar) ∧
      (σL ∈ Set.Ioo (1 / 2) 1 →
        ∃ k₁ ≥ 1, ∃ w₁ > (0 : ℝ), ∀ k ≥ k₁,
          ‖z k - zStar‖ ≤ w₁ * (k : ℝ) ^ (-((1 - σL) / (2 * σL - 1)))) := by
  refine ⟨fun h0 ↦ ?_, fun hioc ↦ ?_, fun hioo ↦ ?_⟩
  · obtain ⟨k₀, hk₀⟩ := hΔ_fin h0
    refine ⟨max (k₀ + 1) 1, fun k hk ↦ ?_⟩
    have herr := htail ((le_max_right (k₀ + 1) 1).trans hk)
    rw [hk₀ (k - 1) (by omega), mul_zero] at herr
    exact sub_eq_zero.1 (norm_le_zero_iff.1 herr)
  · obtain ⟨μ, hμ, C₀, hC₀, k₀, hk₀⟩ :=
      Optimization.convergesRLinearlyTo_iff_exists_norm_le.1 (hΔ_rlin hioc)
    refine Optimization.convergesRLinearlyTo_iff_exists_norm_le.2
      ⟨μ, hμ, C_tail * C₀ / μ, by positivity [hμ.1], max (k₀ + 1) 1, fun k hk ↦ ?_⟩
    have hk1 : 1 ≤ k := (le_max_right (k₀ + 1) 1).trans hk
    have hΔ_le := hk₀ (k - 1) (by omega)
    rw [sub_zero, Real.norm_of_nonneg (hΔ_nn (k - 1))] at hΔ_le
    have hpow_eq : μ ^ k = μ ^ (k - 1) * μ := by
      have hsub : k - 1 + 1 = k := by omega
      nth_rw 1 [← hsub]
      exact pow_succ μ (k - 1)
    calc ‖z k - zStar‖ ≤ C_tail * Δ (k - 1) := htail hk1
      _ ≤ C_tail * (C₀ * μ ^ (k - 1)) := mul_le_mul_of_nonneg_left hΔ_le hCtail.le
      _ = (C_tail * C₀ / μ) * μ ^ k := by rw [hpow_eq]; field_simp [hμ.1.ne']
  · obtain ⟨μ, hμ, k₀, hk₀⟩ := hΔ_poly hioo
    have h1σ : 0 < 1 - σL := sub_pos.2 hσL.2
    let p : ℝ := (1 - σL) / (2 * σL - 1)
    have hp_pos : 0 < p := div_pos h1σ (by linarith [hioo.1])
    refine ⟨max (k₀ + 1) 2, (le_max_left 1 2).trans (le_max_right (k₀ + 1) 2),
      C_tail * μ * (2 : ℝ) ^ p, by positivity, fun k hk ↦ ?_⟩
    have hk2 : 2 ≤ k := (le_max_right (k₀ + 1) 2).trans hk
    have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    have hrpow_le : ((k - 1 : ℕ) : ℝ) ^ (-p) ≤ (2 : ℝ) ^ p * (k : ℝ) ^ (-p) := by
      rw [Real.rpow_neg hkm1_pos.le, Real.rpow_neg (by positivity)]
      have hhalf_le : (k : ℝ) / 2 ≤ ((k - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        linarith
      have h1 := Real.rpow_le_rpow (by positivity) hhalf_le hp_pos.le
      rw [Real.div_rpow (by positivity) zero_le_two] at h1
      have hinv := inv_anti₀ (div_pos (Real.rpow_pos_of_pos (by positivity) p)
        (Real.rpow_pos_of_pos zero_lt_two p)) h1
      rw [inv_div, div_eq_mul_inv] at hinv
      linarith [show ((k : ℝ) ^ p)⁻¹ * (2 : ℝ) ^ p = (2 : ℝ) ^ p * ((k : ℝ) ^ p)⁻¹ by ring]
    calc ‖z k - zStar‖ ≤ C_tail * Δ (k - 1) := htail (by omega)
      _ ≤ C_tail * (μ * ((k - 1 : ℕ) : ℝ) ^ (-p)) :=
          mul_le_mul_of_nonneg_left (hk₀ (k - 1) (by omega)) hCtail.le
      _ ≤ C_tail * (μ * ((2 : ℝ) ^ p * (k : ℝ) ^ (-p))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_le hμ.le) hCtail.le
      _ = (C_tail * μ * (2 : ℝ) ^ p) * (k : ℝ) ^ (-p) := by ring

omit [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] in
private lemma tsum_shift_sub {f : ℕ → ℝ} (hf_nn : ∀ k, 0 ≤ f k) (hf_sum : Summable f) :
    (∀ k, 0 ≤ ∑' j : ℕ, f (j + k)) ∧
    (∀ k, (∑' j : ℕ, f (j + k)) - (∑' j : ℕ, f (j + (k + 1))) = f k) ∧
    (∀ k, (∑' j : ℕ, f (j + (k + 1))) ≤ ∑' j : ℕ, f (j + k)) := by
  have h1 : ∀ k, 0 ≤ ∑' j : ℕ, f (j + k) := fun k ↦ tsum_nonneg fun j ↦ hf_nn (j + k)
  have h2 : ∀ k, (∑' j : ℕ, f (j + k)) - (∑' j : ℕ, f (j + (k + 1))) = f k := fun k ↦ by
    have h0 := ((summable_nat_add_iff k).2 hf_sum).tsum_eq_zero_add
    simp only [zero_add] at h0
    have heq : (∑' j : ℕ, f (j + (k + 1))) = ∑' b : ℕ, f (b + 1 + k) := by
      congr 1; ext j; congr 1; ring
    rw [h0, heq, add_sub_cancel_right]
  exact ⟨h1, h2, fun k ↦ by linarith [h2 k, h1 k, hf_nn k]⟩

private lemma lyapunov_tail_rate_summary [NeZero m]
    [∀ i, FiniteDimensional ℝ (E i)] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ W]
    {δ Δ : ℕ → ℝ}
    (hA : StandingAssumptions P L_h σ_B ν)
    (T : MADMMTrajectory P β L_h u x y ω)
    (hParam : ParamCondition P β L_h σ_B μ_B δTilde u η D underlineEta x y ω)
    (hU : AssumptionU P β u LBar x y ω)
    (hD : ∀ (i : Fin m) (a b : E i), D i a b = (1 / 2) * ‖a - b‖ ^ 2)
    (hBounded : Bornology.IsBounded (Set.range fun k ↦ (x k, y k, ω k)))
    {σL : ℝ} (hσL : σL ∈ Set.Ico 0 1)
    (hKL : ∀ w₀ : PiLp 2 E × Y × W × Y,
      (∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n ↦ (x (φ n), y (φ n), ω (φ n), y (φ n - 1))) atTop (𝓝 w₀)) →
      ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), ∃ c > (0 : ℝ),
        VariationalAnalysis.SatisfiesSubdiffKLOn
          (lyapunovFunc P β L_h σ_B) (Metric.ball w₀ r)
          (lyapunovFunc P β L_h σ_B w₀).toReal η (TauCeti.lojasiewiczProfile c σL))
    (hδ_eq : ∀ n, δ n = ‖x (n + 1) - x n‖ + ‖y (n + 1) - y n‖ + (1 / 2) * ‖y n - y (n - 1)‖)
    (hΔ_eq : ∀ n, Δ n = ∑' j : ℕ, δ (j + n)) :
    Summable δ ∧
      (∀ k, 0 ≤ Δ k) ∧
      (∀ k, Δ (k + 1) ≤ Δ k) ∧
      (σL = 0 → ∃ k₀ : ℕ, ∀ k ≥ k₀, Δ k = 0) ∧
      (σL ∈ Set.Ioc 0 (1 / 2) → Optimization.ConvergesRLinearlyTo Δ 0) ∧
      (σL ∈ Set.Ioo (1 / 2) 1 →
        ∃ μ > (0 : ℝ), ∃ k₀ : ℕ, ∀ k ≥ k₀,
          Δ k ≤ μ * (k : ℝ) ^ (-((1 - σL) / (2 * σL - 1)))) := by
  have hβ := T.β_pos; have hσ := hA.σ_B_pos; have hL := hA.L_h_pos
  have hδ1 : 0 < δTilde - 1 := sub_pos.2 hParam.δTilde_gt_one
  have : FiniteDimensional ℝ (PiLp 2 E) :=
    Module.Finite.equiv (PiLp.continuousLinearEquiv 2 ℝ E).symm.toLinearEquiv
  have hBxy : Bornology.IsBounded (Set.range fun k ↦ (x k, y k)) := by
    obtain ⟨R, hR⟩ :=
      Metric.isBounded_iff_subset_ball ((0 : PiLp 2 E), (0 : Y), (0 : W)) |>.1 hBounded
    rw [Metric.isBounded_iff_subset_ball ((0 : PiLp 2 E), (0 : Y))]
    refine ⟨max R 0 + 1, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hb := hR ⟨k, rfl⟩
    simp only [Metric.mem_ball, Prod.dist_eq, dist_zero_right, max_lt_iff] at hb ⊢
    exact ⟨hb.1.trans_le (by linarith [le_max_left R 0]),
      hb.2.1.trans_le (by linarith [le_max_left R 0])⟩
  let w : ℕ → PiLp 2 E × Y × W × Y := fun k ↦ (x k, y k, ω k, y (k - 1))
  let Φ : PiLp 2 E × Y × W × Y → EReal := lyapunovFunc P β L_h σ_B
  let ηTilde : ℝ := Finset.inf' Finset.univ Finset.univ_nonempty underlineEta
  have hη_pos : 0 < ηTilde :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ hParam.underlineEta_pos i
  let a₀ : ℝ := min ((1 / 2) * ηTilde) (3 * (δTilde - 1) * (2 * L_h) ^ 2 / (β * σ_B))
  have ha₀_pos : 0 < a₀ := lt_min (by positivity) (by positivity)
  have hdec : ∀ k ≥ 1, a₀ * (‖x (k + 1) - x k‖ ^ 2 + ‖y (k + 1) - y k‖ ^ 2) ≤
      (Φ (w k)).toReal - (Φ (w (k + 1))).toReal := fun k hk ↦ by
    have h1 := lyapunovFunc_suff_decrease hA T hParam hD hk
    have hm1 := mul_le_mul_of_nonneg_right
      (min_le_left ((1 / 2) * ηTilde) (3 * (δTilde - 1) * (2 * L_h) ^ 2 / (β * σ_B)))
      (sq_nonneg ‖x (k + 1) - x k‖)
    have hm2 := mul_le_mul_of_nonneg_right
      (min_le_right ((1 / 2) * ηTilde) (3 * (δTilde - 1) * (2 * L_h) ^ 2 / (β * σ_B)))
      (sq_nonneg ‖y (k + 1) - y k‖)
    dsimp only [Φ, w, a₀] at hm1 hm2 ⊢
    simp only [Nat.add_sub_cancel]
    linarith
  have hanti : ∀ k ≥ 1, (Φ (w (k + 1))).toReal ≤ (Φ (w k)).toReal := fun k hk ↦ by
    have h1 := hdec k hk
    have hnn : 0 ≤ a₀ * (‖x (k + 1) - x k‖ ^ 2 + ‖y (k + 1) - y k‖ ^ 2) := by positivity
    linarith
  have hBw : Bornology.IsBounded (Set.range w) := by
    obtain ⟨R, hR⟩ :=
      Metric.isBounded_iff_subset_ball ((0 : PiLp 2 E), (0 : Y), (0 : W)) |>.1 hBounded
    rw [Metric.isBounded_iff_subset_ball ((0 : PiLp 2 E), (0 : Y), (0 : W), (0 : Y))]
    refine ⟨max R 0 + 1, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hb1 := hR ⟨k, rfl⟩; have hb2 := hR ⟨k - 1, rfl⟩
    simp only [Metric.mem_ball, Prod.dist_eq, dist_zero_right, max_lt_iff] at hb1 hb2 ⊢
    exact ⟨hb1.1.trans_le (by linarith [le_max_left R 0]),
      hb1.2.1.trans_le (by linarith [le_max_left R 0]),
      hb1.2.2.trans_le (by linarith [le_max_left R 0]),
      hb2.2.1.trans_le (by linarith [le_max_left R 0])⟩
  obtain ⟨hΩ_ne, hΩ_comp, hinfDist_lim⟩ := clusterSet_compact_and_infDist_tendsto hBw
  let Ω : Set (PiLp 2 E × Y × W × Y) :=
    {w₀ | ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n ↦ w (φ n)) atTop (𝓝 w₀)}
  have hℓ_bdd : BddBelow (Set.range fun k : ℕ ↦ (Φ (w (k + 1))).toReal) :=
    lyapunovFunc_seq_bddBelow hA T hParam
      (fun k hk ↦ by
        have h := hanti k hk; dsimp only [Φ, w] at h; simpa only [Nat.add_sub_cancel] using h)
  let c_star : ℝ := ⨅ k : ℕ, (Φ (w (k + 1))).toReal
  have hℓ_lim : Tendsto (fun k : ℕ ↦ (Φ (w (k + 1))).toReal) atTop (𝓝 c_star) :=
    tendsto_atTop_ciInf (antitone_nat_of_succ_le fun k ↦ hanti (k + 1) (by omega)) hℓ_bdd
  have hΩ_const : ∀ w₀ ∈ Ω, Φ w₀ = (c_star : EReal) := by
    rintro w₀ ⟨φ, hφ, hsub⟩
    obtain ⟨hbot, htop, hval⟩ := lyapunovFunc_tendsto_of_subseq hA T hParam hφ hsub
    have hsub_c : Tendsto (fun n ↦ (Φ (w (φ (n + 1)))).toReal) atTop (𝓝 c_star) := by
      have h1 := hℓ_lim.comp ((tendsto_atTop_atTop (f := fun n ↦ φ (n + 1) - 1)).2 fun b ↦
        ⟨b + 1, fun n hn ↦ by have := hφ.id_le (n + 1); simp only [id_eq] at this; omega⟩)
      refine h1.congr fun n ↦ ?_
      have hφ1 : 1 ≤ φ (n + 1) := by have := hφ.id_le (n + 1); simp only [id_eq] at this; omega
      have hsub1 : φ (n + 1) - 1 + 1 = φ (n + 1) := by omega
      dsimp only [Function.comp_apply] at *; rw [hsub1]
    dsimp only [Φ]
    rw [← EReal.coe_toReal htop hbot,
      tendsto_nhds_unique (hval.comp (tendsto_add_atTop_nat 1)) hsub_c]
  obtain ⟨ε_kl, hεkl_pos, η₀, hη₀_pos, C_kl, hCkl_pos, hKL_unif⟩ :=
    exists_uniform_lojasiewicz_of_isCompact hΩ_comp hΩ_ne hσL hΩ_const hKL
  obtain ⟨b₀, hb₀_pos, hsubgrad⟩ := lyapunovFunc_subgrad_bound hA T hParam hU hD hBxy
  have hEmin_nn : ∀ k : ℕ, 0 ≤ (Φ (w (k + 1))).toReal - c_star :=
    fun k ↦ sub_nonneg.2 (ciInf_le hℓ_bdd k)
  have hEmin_anti : ∀ k : ℕ,
      (Φ (w (k + 2))).toReal - c_star ≤ (Φ (w (k + 1))).toReal - c_star :=
    fun k ↦ by linarith [hanti (k + 1) (by omega)]
  obtain ⟨N_dist, hN_dist⟩ := eventually_atTop.1 (hinfDist_lim (Iio_mem_nhds hεkl_pos))
  obtain ⟨N_val, hN_val⟩ := eventually_atTop.1
    ((by simpa using hℓ_lim.sub_const c_star :
      Tendsto (fun k : ℕ ↦ (Φ (w (k + 1))).toReal - c_star) atTop (𝓝 0)) (Iio_mem_nhds hη₀_pos))
  let N₀ : ℕ := max (max N_dist N_val) 2
  let ψ : ℝ → ℝ := TauCeti.lojasiewiczProfile C_kl σL
  let C' : ℝ := 32 * b₀ / a₀
  have hδ_nn : ∀ k : ℕ, 0 ≤ δ k := fun k ↦ by rw [hδ_eq]; positivity
  have hN₀_val : N_val ≤ N₀ := by
    have := le_max_right N_dist N_val; have := le_max_left (max N_dist N_val) 2; omega
  have hBST_step : ∀ k ≥ N₀,
      δ (k + 1) ≤ (5 / 8) * δ k +
        C' * (ψ ((Φ (w (k + 1))).toReal - c_star) - ψ ((Φ (w (k + 2))).toReal - c_star)) :=
    fun k hk ↦ by
      rw [hδ_eq (k + 1), hδ_eq k]
      exact bst_step_ineq hA T rfl (fun _ ↦ rfl) ha₀_pos hb₀_pos hdec hsubgrad hKL_unif
        hEmin_nn hEmin_anti hN_dist hN_val hk
  have hsum_δ := delta_summable_of_bst_step (by positivity) hN₀_val hKL_unif.1
    hEmin_nn hEmin_anti hN_val hδ_nn hBST_step
  obtain ⟨hΔ_nn0, hΔ_sub0, hΔ_anti0⟩ := tsum_shift_sub hδ_nn hsum_δ
  have hΔ_nn : ∀ k, 0 ≤ Δ k := fun k ↦ by rw [hΔ_eq]; exact hΔ_nn0 k
  have hΔ_sub : ∀ k, Δ k - Δ (k + 1) = δ k := fun k ↦ by rw [hΔ_eq, hΔ_eq]; exact hΔ_sub0 k
  have hΔ_anti : ∀ k, Δ (k + 1) ≤ Δ k := fun k ↦ by rw [hΔ_eq, hΔ_eq]; exact hΔ_anti0 k
  have hΔ_lim : Tendsto Δ atTop (𝓝 0) := by
    simpa only [← hΔ_eq] using tendsto_sum_nat_add δ
  obtain ⟨hΔ_fin, hΔ_rlin, hΔ_poly⟩ := tail_series_kl_rate hA T rfl (fun _ ↦ rfl)
    hσL ha₀_pos hb₀_pos hCkl_pos hdec hsubgrad hKL_unif hEmin_nn hEmin_anti
    hN_dist hN_val hδ_eq hΔ_nn hΔ_sub hΔ_anti hΔ_lim
    (fun k hk ↦ by
      rw [hΔ_eq]
      exact delta_tail_bound_of_bst_step (by positivity) hN₀_val hsum_δ hKL_unif.1
        hEmin_nn hEmin_anti hN_val hBST_step k hk)
  exact ⟨hsum_δ, hΔ_nn, hΔ_anti, hΔ_fin, hΔ_rlin, hΔ_poly⟩

omit [∀ i, InnerProductSpace ℝ (E i)]
  [InnerProductSpace ℝ Y] [InnerProductSpace ℝ W] in
private lemma tendsto_triple_of_step_le
    {x : ℕ → PiLp 2 E} {y : ℕ → Y} {ω : ℕ → W} {δ : ℕ → ℝ} {C_tail : ℝ}
    (hsum_δ : Summable δ)
    (hstep_z_le : ∀ k ≥ 1,
      ‖(x (k + 1), y (k + 1), ω (k + 1)) - (x k, y k, ω k)‖ ≤ C_tail * δ k) :
    Summable (fun k ↦ ‖(x (k + 1), y (k + 1), ω (k + 1)) - (x k, y k, ω k)‖) ∧
      ∃ (xStar : PiLp 2 E) (yStar : Y) (ωStar : W),
        Tendsto (fun k ↦ (x k, y k, ω k)) atTop (𝓝 (xStar, yStar, ωStar)) := by
  have hsum_z : Summable (fun k ↦ ‖(x (k + 1), y (k + 1), ω (k + 1)) - (x k, y k, ω k)‖) := by
    rw [← summable_nat_add_iff 1]
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ hstep_z_le (k + 1) (by omega))
      (((summable_nat_add_iff 1).2 hsum_δ).mul_left C_tail)
  have hcauchy : CauchySeq (fun k ↦ (x k, y k, ω k)) :=
    cauchySeq_of_summable_dist (by simpa only [dist_eq_norm, norm_sub_rev] using hsum_z)
  obtain ⟨⟨xStar, yStar, ωStar⟩, hz_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨hsum_z, xStar, yStar, ωStar, hz_lim⟩

private lemma thm_global_of_tail_rate [NeZero m] [∀ i, FiniteDimensional ℝ (E i)]
    {δ Δ : ℕ → ℝ}
    (hA : StandingAssumptions P L_h σ_B ν)
    (T : MADMMTrajectory P β L_h u x y ω)
    (hParam : ParamCondition P β L_h σ_B μ_B δTilde u η D underlineEta x y ω)
    (hU : AssumptionU P β u LBar x y ω)
    (hD : ∀ (i : Fin m) (a b : E i), D i a b = (1 / 2) * ‖a - b‖ ^ 2)
    (hBounded : Bornology.IsBounded (Set.range fun k ↦ (x k, y k, ω k)))
    {σL : ℝ} (hσL : σL ∈ Set.Ico 0 1)
    (hδ_eq : ∀ n, δ n = ‖x (n + 1) - x n‖ + ‖y (n + 1) - y n‖ + (1 / 2) * ‖y n - y (n - 1)‖)
    (hΔ_eq : ∀ n, Δ n = ∑' j : ℕ, δ (j + n))
    (hsum_δ : Summable δ) (hΔ_nn : ∀ k, 0 ≤ Δ k) (hΔ_anti : ∀ k, Δ (k + 1) ≤ Δ k)
    (hΔ_fin : σL = 0 → ∃ k₀ : ℕ, ∀ k ≥ k₀, Δ k = 0)
    (hΔ_rlin : σL ∈ Set.Ioc 0 (1 / 2) → Optimization.ConvergesRLinearlyTo Δ 0)
    (hΔ_poly : σL ∈ Set.Ioo (1 / 2) 1 →
      ∃ μ > (0 : ℝ), ∃ k₀ : ℕ, ∀ k ≥ k₀,
        Δ k ≤ μ * (k : ℝ) ^ (-((1 - σL) / (2 * σL - 1)))) :
    Summable (fun k ↦ ‖(x (k + 1), y (k + 1), ω (k + 1)) - (x k, y k, ω k)‖) ∧
      ∃ (xStar : PiLp 2 E) (yStar : Y) (ωStar : W),
        Tendsto (fun k ↦ (x k, y k, ω k)) atTop (𝓝 (xStar, yStar, ωStar)) ∧
        P.IsCriticalPoint β xStar yStar ωStar ∧
        (σL = 0 → ∃ k₀ : ℕ, ∀ k ≥ k₀, (x k, y k, ω k) = (xStar, yStar, ωStar)) ∧
        (σL ∈ Set.Ioc 0 (1 / 2) →
          Optimization.ConvergesRLinearlyTo (fun k ↦ (x k, y k, ω k)) (xStar, yStar, ωStar)) ∧
        (σL ∈ Set.Ioo (1 / 2) 1 →
          ∃ k₁ ≥ 1, ∃ w₁ > (0 : ℝ), ∀ k ≥ k₁,
            ‖(x k, y k, ω k) - (xStar, yStar, ωStar)‖ ≤
              w₁ * (k : ℝ) ^ (-((1 - σL) / (2 * σL - 1)))) := by
  have : FiniteDimensional ℝ (PiLp 2 E) :=
    Module.Finite.equiv (PiLp.continuousLinearEquiv 2 ℝ E).symm.toLinearEquiv
  have hBxy : Bornology.IsBounded (Set.range fun k ↦ (x k, y k)) := by
    obtain ⟨R, hR⟩ :=
      Metric.isBounded_iff_subset_ball ((0 : PiLp 2 E), (0 : Y), (0 : W)) |>.1 hBounded
    rw [Metric.isBounded_iff_subset_ball ((0 : PiLp 2 E), (0 : Y))]
    refine ⟨max R 0 + 1, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hb := hR ⟨k, rfl⟩
    simp only [Metric.mem_ball, Prod.dist_eq, dist_zero_right, max_lt_iff] at hb ⊢
    exact ⟨hb.1.trans_le (by linarith [le_max_left R 0]),
      hb.2.1.trans_le (by linarith [le_max_left R 0])⟩
  obtain ⟨C_tail, hCtail_pos, hstep_z_le0⟩ := step_z_le_of_res hA T hParam hU hD hBxy
  have hstep_z_le : ∀ k ≥ 1,
      ‖(x (k + 1), y (k + 1), ω (k + 1)) - (x k, y k, ω k)‖ ≤ C_tail * δ k :=
    fun k hk ↦ by rw [hδ_eq k]; exact hstep_z_le0 k hk
  obtain ⟨hsum_z, xStar, yStar, ωStar, hz_lim⟩ := tendsto_triple_of_step_le hsum_δ hstep_z_le
  have hcrit : P.IsCriticalPoint β xStar yStar ωStar :=
    (thm_subsequential hA T hParam strictMono_id
      (continuous_fst.continuousAt.tendsto.comp hz_lim)
      ((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hz_lim)
      ((continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hz_lim)).2.2.2
  have hrates :
      (σL = 0 → ∃ k₀ : ℕ, ∀ k ≥ k₀, (x k, y k, ω k) = (xStar, yStar, ωStar)) ∧
      (σL ∈ Set.Ioc 0 (1 / 2) →
        Optimization.ConvergesRLinearlyTo (fun k ↦ (x k, y k, ω k)) (xStar, yStar, ωStar)) ∧
      (σL ∈ Set.Ioo (1 / 2) 1 →
        ∃ k₁ ≥ 1, ∃ w₁ > (0 : ℝ), ∀ k ≥ k₁,
          ‖(x k, y k, ω k) - (xStar, yStar, ωStar)‖ ≤
            w₁ * (k : ℝ) ^ (-((1 - σL) / (2 * σL - 1)))) :=
    seq_rate_branches_of_tail_rate (z := fun k ↦ (x k, y k, ω k)) (zStar := (xStar, yStar, ωStar))
      hσL hCtail_pos hΔ_nn
      (fun hk1 ↦ tail_err_le (z := fun k ↦ (x k, y k, ω k)) (zStar := (xStar, yStar, ωStar))
        hCtail_pos.le hsum_z hz_lim hstep_z_le hsum_δ hΔ_eq hΔ_anti hk1)
      hΔ_fin hΔ_rlin hΔ_poly
  exact ⟨hsum_z, xStar, yStar, ωStar, hz_lim, hcrit, hrates⟩

/-- Theorem 2 (`thrm:global`, Appendix A.3 `proof-global`): global convergence and convergence
rate of Algorithm 1 (`mADMM`) under the Kurdyka--Łojasiewicz (KŁ) property of the Lyapunov
merit function `lyapunovFunc P β L_h σ_B` (`eq:lyapunov`), with sharp Attouch--Bolte exponent
`-(1 - σL) / (2 * σL - 1)` in the sublinear regime `σL ∈ (1/2, 1)`. -/
theorem thm_global [NeZero m]
    [∀ i, FiniteDimensional ℝ (E i)] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ W]
    (hA : StandingAssumptions P L_h σ_B ν)
    (T : MADMMTrajectory P β L_h u x y ω)
    (hParam : ParamCondition P β L_h σ_B μ_B δTilde u η D underlineEta x y ω)
    (hU : AssumptionU P β u LBar x y ω)
    (hD : ∀ (i : Fin m) (a b : E i), D i a b = (1 / 2) * ‖a - b‖ ^ 2)
    (hBounded : Bornology.IsBounded (Set.range fun k ↦ (x k, y k, ω k)))
    {σL : ℝ} (hσL : σL ∈ Set.Ico 0 1)
    (hKL : ∀ w₀ : PiLp 2 E × Y × W × Y,
      (∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n ↦ (x (φ n), y (φ n), ω (φ n), y (φ n - 1))) atTop (𝓝 w₀)) →
      ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), ∃ c > (0 : ℝ),
        VariationalAnalysis.SatisfiesSubdiffKLOn
          (lyapunovFunc P β L_h σ_B) (Metric.ball w₀ r)
          (lyapunovFunc P β L_h σ_B w₀).toReal η (TauCeti.lojasiewiczProfile c σL)) :
    Summable (fun k ↦ ‖(x (k + 1), y (k + 1), ω (k + 1)) - (x k, y k, ω k)‖) ∧
      ∃ (xStar : PiLp 2 E) (yStar : Y) (ωStar : W),
        Tendsto (fun k ↦ (x k, y k, ω k)) atTop (𝓝 (xStar, yStar, ωStar)) ∧
        P.IsCriticalPoint β xStar yStar ωStar ∧
        (σL = 0 → ∃ k₀ : ℕ, ∀ k ≥ k₀, (x k, y k, ω k) = (xStar, yStar, ωStar)) ∧
        (σL ∈ Set.Ioc 0 (1 / 2) →
          Optimization.ConvergesRLinearlyTo (fun k ↦ (x k, y k, ω k)) (xStar, yStar, ωStar)) ∧
        (σL ∈ Set.Ioo (1 / 2) 1 →
          ∃ k₁ ≥ 1, ∃ w₁ > (0 : ℝ), ∀ k ≥ k₁,
            ‖(x k, y k, ω k) - (xStar, yStar, ωStar)‖ ≤
              w₁ * (k : ℝ) ^ (-((1 - σL) / (2 * σL - 1)))) := by
  obtain ⟨hsum_δ, hΔ_nn, hΔ_anti, hΔ_fin, hΔ_rlin, hΔ_poly⟩ :=
    lyapunov_tail_rate_summary hA T hParam hU hD hBounded hσL hKL (fun _ ↦ rfl) (fun _ ↦ rfl)
  exact thm_global_of_tail_rate hA T hParam hU hD hBounded hσL (fun _ ↦ rfl) (fun _ ↦ rfl)
    hsum_δ hΔ_nn hΔ_anti hΔ_fin hΔ_rlin hΔ_poly

end

end Papers.arxiv_2201_07657

end
