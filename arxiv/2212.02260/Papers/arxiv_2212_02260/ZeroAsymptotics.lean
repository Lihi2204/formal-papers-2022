module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luana L. Silva Ribeiro, Alagacone Sri
   Ranga, Yen Chi Lun, "Complementary Romanovski-Routh polynomials and their zeros",
   arXiv:2212.02260, https://arxiv.org/abs/2212.02260. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.DiscreteOrthogonality
public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2212_02260.ZerosAndSturm

import Mathlib.FieldTheory.Separable
import Mathlib.Topology.Algebra.Polynomial
import Papers.arxiv_2212_02260.Asymptotics
import Papers.arxiv_2212_02260.Defs

/-!
# Complementary Romanovski–Routh Polynomials: Zero Asymptotics (`λ → ∞` and `η → ∞`)

This module formalizes Theorem 4.2 of Ribeiro, Sri Ranga, and Lun
(`arXiv:2212.02260v1`) under standard Lean axioms, giving a fully rigorous proof directly from the
Theorem 4.1 polynomial remainder expansions (`crrHermitePoly_expansion` and
`crrLaguerrePoly_expansion`), simple-root polynomial perturbation via the intermediate value
theorem, and ordered-root uniqueness:

1. **Large-`λ` zero asymptotics (`λ → ∞`)**:
   - Uniform bound `crrZero_asymptotic_lambda_uniform_bound`: for any `n` and `η`,
     `|\sqrt{\lambda} x_{n,j+1}^{(\eta,\lambda)} - (h_{n,j+1} + \eta / \sqrt{\lambda})| \le
     C / \lambda` uniformly for `j : Fin n` and sufficiently large `\lambda`.
   - `crrZero_asymptotic_lambda_mul_sqrt`, `crrZero_asymptotic_lambda`, and
     `crrZero_asymptotic_lambda_rpow`:
     $x_{n, j+1}^{(\eta, \lambda)} = \frac{h_{n, j+1}}{\sqrt{\lambda}} + \frac{\eta}{\lambda} +
     O(\lambda^{-3/2})$ as $\lambda \to \infty$.
2. **Large-`η` zero asymptotics (`η → ∞` and `η → -∞`)**:
   - Uniform bound `crrZero_asymptotic_eta_uniform_bound`: for any `λ > 0` and `n`,
     `|x_{n,j+1}^{(\eta,\lambda)} - 2\eta / l_{n, n-j}^{(2\lambda-1)}| \le C / \eta` uniformly
     for `j : Fin n` and sufficiently large `\eta`.
   - `crrZero_asymptotic_eta` and `crrZero_asymptotic_eta_atBot`:
     $x_{n, j+1}^{(\eta, \lambda)} = \frac{2\eta}{l_{n, n-j}^{(2\lambda-1)}} + O(\eta^{-1})$
     as $\eta \to \infty$, together with the reflected $\eta \to -\infty$ expansion.

## Main declarations

* `crrZero_asymptotic_lambda_uniform_bound`, `crrZero_asymptotic_lambda_mul_sqrt`,
  `crrZero_asymptotic_lambda`, `crrZero_asymptotic_lambda_rpow`.
* `crrZero_asymptotic_eta_uniform_bound`, `crrZero_asymptotic_eta`,
  `crrZero_asymptotic_eta_atBot`.

## Source correspondence

* `OnZerosOfRomanovski_correcao_DEPOIS.tex` (`arXiv:2212.02260v1`):
  - Section 4, Theorem 4.2:
    `crrZero_asymptotic_lambda`, `crrZero_asymptotic_lambda_rpow`,
    `crrZero_asymptotic_lambda_mul_sqrt`, `crrZero_asymptotic_eta`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_02260

open Asymptotics Filter Finset Polynomial
open scoped Nat Topology

/-! ### 1. Polynomial Perturbation and Order-Isomorphism Helpers -/

section PerturbationHelpers

private lemma poly_lipschitz_on_ball (Q : ℝ[X]) (x₀ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ L ≥ 0, ∀ {δ : ℝ}, |δ| ≤ r → |Q.eval (x₀ + δ) - Q.eval x₀| ≤ L * |δ| := by
  let R : ℝ[X] := Q.comp (C x₀ + X)
  have hR_eval : ∀ δ : ℝ, R.eval δ = Q.eval (x₀ + δ) := fun δ ↦ by
    simp only [R, eval_comp, eval_add, eval_C, eval_X]
  have hR_0 : R.coeff 0 = Q.eval x₀ := by
    rw [coeff_zero_eq_eval_zero, hR_eval, add_zero]
  refine ⟨∑ k ∈ Finset.Ico 1 (R.natDegree + 1), |R.coeff k| * r ^ (k - 1),
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr _),
    fun {δ} hδ ↦ ?_⟩
  have hdiff :
      Q.eval (x₀ + δ) - Q.eval x₀ =
        δ * ∑ k ∈ Finset.Ico 1 (R.natDegree + 1), R.coeff k * δ ^ (k - 1) := by
    rw [← hR_eval, ← hR_0, eval_eq_sum_range, ← Nat.Ico_zero_eq_range,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos _)]
    simp only [pow_zero, mul_one, add_sub_cancel_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hpow : δ ^ k = δ * δ ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_add, pow_one]
      ring
    rw [hpow]
    ring
  rw [hdiff, abs_mul, mul_comm |δ|]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg δ)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg δ) hδ _) (abs_nonneg _)

private lemma poly_taylor_remainder_on_ball (P : ℝ[X]) (x₀ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ M ≥ 0, ∀ {δ : ℝ}, |δ| ≤ r →
      |P.eval (x₀ + δ) - (P.eval x₀ + P.derivative.eval x₀ * δ)| ≤ M * δ ^ 2 := by
  let R : ℝ[X] := P.comp (C x₀ + X)
  have hR_eval : ∀ δ : ℝ, R.eval δ = P.eval (x₀ + δ) := fun δ ↦ by
    simp only [R, eval_comp, eval_add, eval_C, eval_X]
  have hR_0 : R.coeff 0 = P.eval x₀ := by
    rw [coeff_zero_eq_eval_zero, hR_eval, add_zero]
  have hR_deriv : R.derivative = P.derivative.comp (C x₀ + X) := by
    simp [R, derivative_comp]
  have hR_1 : R.coeff 1 = P.derivative.eval x₀ := by
    have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 0) hR_deriv
    rw [coeff_derivative, coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_C, eval_X,
      add_zero] at hc
    simpa using hc
  refine ⟨∑ k ∈ Finset.Ico 2 (R.natDegree + 2), |R.coeff k| * r ^ (k - 2),
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr _),
    fun {δ} hδ ↦ ?_⟩
  have hdiff :
      P.eval (x₀ + δ) - (P.eval x₀ + P.derivative.eval x₀ * δ) =
        δ ^ 2 * ∑ k ∈ Finset.Ico 2 (R.natDegree + 2), R.coeff k * δ ^ (k - 2) := by
    rw [← hR_eval, ← hR_0, ← hR_1, eval_eq_sum_range' (by omega : R.natDegree < R.natDegree + 2),
      ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos _),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < R.natDegree + 2)]
    simp only [pow_zero, pow_one, mul_one, ← add_assoc, add_sub_cancel_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
    have hpow : δ ^ k = δ ^ 2 * δ ^ (k - 2) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk2, pow_add]
      ring
    rw [hpow]
    ring
  rw [hdiff, abs_mul, abs_pow, sq_abs, mul_comm (δ ^ 2)]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg δ)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg δ) hδ _) (abs_nonneg _)

private lemma exists_eval_eq_zero_Ioo_of_approx (F : ℝ[X]) {a center ρ : ℝ}
    (ha : a ≠ 0) (hρ : 0 < ρ)
    (hminus : |F.eval (center - ρ) - a * (-ρ)| < |a| * ρ)
    (hplus : |F.eval (center + ρ) - a * ρ| < |a| * ρ) :
    ∃ z ∈ Set.Ioo (center - ρ) (center + ρ), F.eval z = 0 := by
  have hle : center - ρ ≤ center + ρ := by linarith
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · rw [abs_of_neg ha_neg] at hminus hplus
    have h1 : 0 < F.eval (center - ρ) := by linarith [(abs_lt.mp hminus).1]
    have h2 : F.eval (center + ρ) < 0 := by linarith [(abs_lt.mp hplus).2]
    exact intermediate_value_Ioo' hle F.continuous.continuousOn ⟨h2, h1⟩
  · rw [abs_of_pos ha_pos] at hminus hplus
    have h1 : F.eval (center - ρ) < 0 := by linarith [(abs_lt.mp hminus).2]
    have h2 : 0 < F.eval (center + ρ) := by linarith [(abs_lt.mp hplus).1]
    exact intermediate_value_Ioo hle F.continuous.continuousOn ⟨h1, h2⟩

private lemma val_le_of_strictMono_fin {n : ℕ} {g : Fin n → Fin n} (hg : StrictMono g) :
    ∀ m (hm : m < n), m ≤ (g ⟨m, hm⟩).val := by
  intro m
  induction m with
  | zero => intro _; exact Nat.zero_le _
  | succ k ih =>
    intro hk
    have hlt : g ⟨k, by omega⟩ < g ⟨k + 1, hk⟩ := hg (by simp)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) hlt)

private lemma eq_id_of_strictMono_fin {n : ℕ} {g : Fin n → Fin n} (hg : StrictMono g)
    (k : Fin n) : g k = k := by
  have h1 : k.val ≤ (g k).val := by
    have h := val_le_of_strictMono_fin hg k.val k.isLt
    rwa [Fin.mk_val] at h
  let g' : Fin n → Fin n := fun i ↦ Fin.rev (g (Fin.rev i))
  have hg' : StrictMono g' := fun _ _ hab ↦
    Fin.rev_lt_rev.mpr (hg (Fin.rev_lt_rev.mpr hab))
  have h2 : (Fin.rev k).val ≤ (g' (Fin.rev k)).val := by
    have h := val_le_of_strictMono_fin hg' (Fin.rev k).val (Fin.rev k).isLt
    rwa [Fin.mk_val] at h
  simp only [g', Fin.rev_rev, Fin.val_rev] at h2
  have hk := k.isLt
  have hgk := (g k).isLt
  exact Fin.ext (by omega)

private lemma eq_crrZero_of_strictMono_eval_eq_zero {lam : ℝ} (hlam : 0 < lam) (eta : ℝ)
    {n : ℕ} {f : Fin n → ℝ} (hf_mono : StrictMono f)
    (hf_root : ∀ k : Fin n, (crrPoly lam eta n).eval (f k) = 0) (k : Fin n) :
    f k = crrZero lam eta n k := by
  have hex : ∀ i : Fin n, ∃ j : Fin n, crrZero lam eta n j = f i := fun i ↦ by
    rw [← mem_roots_crrPoly_iff_exists_crrZero hlam eta,
      mem_roots (crrPoly_ne_zero hlam eta n), IsRoot.def]
    exact hf_root i
  choose g hg using hex
  have hg_mono : StrictMono g := fun a b hab ↦ by
    rw [← (strictMono_crrZero hlam eta n).lt_iff_lt, hg a, hg b]
    exact hf_mono hab
  rw [← hg k, eq_id_of_strictMono_fin hg_mono k]

private lemma exists_pos_min_abs {m : ℕ} {a : Fin (m + 1) → ℝ} (ha : ∀ k, a k ≠ 0) :
    ∃ d > 0, ∀ k, d ≤ |a k| :=
  ⟨Finset.univ.inf' Finset.univ_nonempty (fun k ↦ |a k|),
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ abs_pos.mpr (ha k),
    fun k ↦ Finset.inf'_le _ (Finset.mem_univ k)⟩

private lemma exists_pos_adj_gap {m : ℕ} {f : Fin (m + 1) → ℝ} (hf : StrictMono f) :
    ∃ gap > 0, ∀ i : Fin m, gap ≤ f i.succ - f i.castSucc := by
  by_cases hm : 0 < m
  · refine ⟨Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
        (fun i : Fin m ↦ f i.succ - f i.castSucc), ?_, fun i ↦ ?_⟩
    · simp only [Finset.lt_inf'_iff, Finset.mem_univ, forall_true_left]
      exact fun i ↦ sub_pos.mpr (hf i.castSucc_lt_succ)
    · exact Finset.inf'_le _ (Finset.mem_univ i)
  · exact ⟨1, zero_lt_one, fun i ↦ absurd i.isLt (by omega)⟩

end PerturbationHelpers

/-! ### 2. Theorem 4.2 (Part 1): Large-`λ` Zero Asymptotics -/

section LargeLambdaAsymptotics

/-- **Theorem 4.2 (Part 1, uniform bound)**: For each `n : ℕ` and `η : ℝ`, there exist `C ≥ 0`
and `λ₀ ≥ 1` such that for all `λ ≥ λ₀` and all `j : Fin n`,
$\left|\sqrt{\lambda} x_{n, j+1}^{(\eta, \lambda)} -
\left(h_{n, j+1} + \frac{\eta}{\sqrt{\lambda}}\right)\right| \le \frac{C}{\lambda}$. -/
theorem crrZero_asymptotic_lambda_uniform_bound (n : ℕ) (eta : ℝ) :
    ∃ C ≥ 0, ∃ lam₀ ≥ 1, ∀ {lam : ℝ}, lam₀ ≤ lam → ∀ j : Fin n,
      |Real.sqrt lam * crrZero lam eta n j - (hermiteZero n j + eta / Real.sqrt lam)| ≤
        C / lam := by
  cases n with
  | zero => exact ⟨0, le_rfl, 1, le_rfl, fun _ j ↦ Fin.elim0 j⟩
  | succ m =>
    let h : Fin (m + 1) → ℝ := hermiteZero (m + 1)
    let R_h : ℝ := ∑ k : Fin (m + 1), |h k|
    have hR_h_le : ∀ k : Fin (m + 1), |h k| ≤ R_h := fun k ↦
      Finset.single_le_sum (f := fun i ↦ |h i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
    have hr_nn : 0 ≤ R_h + 1 := by
      have : 0 ≤ R_h := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _; linarith
    obtain ⟨R, hExp, hBnd⟩ := crrHermitePoly_expansion eta (m + 1)
    obtain ⟨C_R, hCR_nn, hCR⟩ := hBnd (R_h + 1) hr_nn
    choose M_fn hM_nn hM_bnd using fun k : Fin (m + 1) ↦
      poly_taylor_remainder_on_ball (physicistsHermiteR (m + 1)) (h k) zero_le_one
    choose L_fn hL_nn hL_bnd using fun k : Fin (m + 1) ↦
      poly_lipschitz_on_ball (physicistsHermiteR m) (h k) zero_le_one
    let M : ℝ := ∑ k : Fin (m + 1), M_fn k
    let L : ℝ := ∑ k : Fin (m + 1), L_fn k
    have hM_le : ∀ k, M_fn k ≤ M := fun k ↦
      Finset.single_le_sum (f := M_fn) (fun i _ ↦ hM_nn i) (Finset.mem_univ k)
    have hL_le : ∀ k, L_fn k ≤ L := fun k ↦
      Finset.single_le_sum (f := L_fn) (fun i _ ↦ hL_nn i) (Finset.mem_univ k)
    let a : Fin (m + 1) → ℝ := fun k ↦ (physicistsHermiteR (m + 1)).derivative.eval (h k)
    have ha_ne : ∀ k, a k ≠ 0 := fun k ↦ by
      have hsep := separable_physicistsHermiteR (m + 1)
      simpa [a] using hsep.eval₂_derivative_ne_zero (RingHom.id ℝ)
        (by simpa using eval_hermiteZero (m + 1) k)
    have ha_eq : ∀ k, a k = 2 * ((m : ℝ) + 1) * (physicistsHermiteR m).eval (h k) := fun k ↦ by
      simp [a, derivative_physicistsHermiteR_succ m]
    obtain ⟨d_min, hd_pos, hd_le⟩ := exists_pos_min_abs ha_ne
    obtain ⟨gap, hgap_pos, hgap_le⟩ := exists_pos_adj_gap (strictMono_hermiteZero (m + 1))
    let E : ℝ := M * (|eta| + 1) ^ 2 + 2 * |eta| * ((m : ℝ) + 1) * L * (|eta| + 1) + C_R
    have hE_nn : 0 ≤ E := by
      have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ hM_nn i
      have hL0 : 0 ≤ L := Finset.sum_nonneg fun i _ ↦ hL_nn i
      positivity
    let C : ℝ := (E + 1) / d_min
    have hC_pos : 0 < C := by positivity
    let lam₀ : ℝ := max (max 1 ((|eta| + 1) ^ 2)) (max (C ^ 2) (2 * C / gap))
    have hlam₀_ge : 1 ≤ lam₀ := (le_max_left 1 ((|eta| + 1) ^ 2)).trans (le_max_left _ _)
    refine ⟨C, hC_pos.le, lam₀, hlam₀_ge, fun {lam} hlam j ↦ ?_⟩
    have hlam_ge1 : 1 ≤ lam := hlam₀_ge.trans hlam
    have hlam_pos : 0 < lam := by linarith
    have hs_ge1 : 1 ≤ Real.sqrt lam := by simpa using Real.sqrt_le_sqrt hlam_ge1
    have hs_pos : 0 < Real.sqrt lam := by linarith
    let eps : ℝ := 1 / Real.sqrt lam
    have heps_def : eps = 1 / Real.sqrt lam := rfl
    have heps_pos : 0 < eps := by positivity
    have heps_le1 : |eps| ≤ 1 := by
      rw [abs_of_pos heps_pos, heps_def, one_div]; exact inv_le_one_of_one_le₀ hs_ge1
    have heps_sq : eps ^ 2 = 1 / lam := by
      rw [heps_def, div_pow, one_pow, Real.sq_sqrt hlam_pos.le]
    have heta_s_le : (|eta| + 1) * eps ≤ 1 := by
      rw [heps_def, mul_one_div, div_le_one hs_pos]
      exact Real.le_sqrt_of_sq_le ((le_max_right 1 _).trans ((le_max_left _ _).trans hlam))
    have hC_eps_le : C * eps ≤ 1 := by
      rw [heps_def, mul_one_div, div_le_one hs_pos]
      exact Real.le_sqrt_of_sq_le ((le_max_left _ _).trans ((le_max_right _ _).trans hlam))
    have hgap_bound : 2 * C / lam ≤ gap := by
      have h1 := (div_le_iff₀ hgap_pos).mp
        ((le_max_right _ _).trans ((le_max_right _ _).trans hlam))
      exact (div_le_iff₀ hlam_pos).mpr (by linarith)
    have herr_bnd : ∀ (k : Fin (m + 1)) {s : ℝ}, |s| = C / lam →
        |(crrHermitePoly lam eta (m + 1)).eval (h k + (eta * eps + s)) - a k * s| <
          |a k| * (C / lam) := by
      intro k s hs_abs
      have hs_le_eps : |s| ≤ eps := by
        rw [hs_abs, show C / lam = (C * eps) * eps by rw [mul_assoc, ← sq, heps_sq]; ring]
        exact mul_le_of_le_one_left heps_pos.le hC_eps_le
      have hδ_le : |eta * eps + s| ≤ (|eta| + 1) * eps := by
        calc |eta * eps + s|
            ≤ |eta * eps| + |s| := abs_add_le _ _
          _ = |eta| * eps + |s| := by rw [abs_mul, abs_of_pos heps_pos]
          _ ≤ (|eta| + 1) * eps := by linarith [hs_le_eps]
      have hδ_le1 : |eta * eps + s| ≤ 1 := hδ_le.trans heta_s_le
      have hx_le : |h k + (eta * eps + s)| ≤ R_h + 1 :=
        (abs_add_le _ _).trans (add_le_add (hR_h_le k) hδ_le1)
      have hExp_eval := congrArg (Polynomial.eval (h k + (eta * eps + s))) (hExp hlam_pos)
      simp only [eval_add, eval_sub, eval_mul, eval_C, Nat.succ_ne_zero, ↓reduceIte,
        Nat.add_sub_cancel] at hExp_eval
      have hsplit :
          (crrHermitePoly lam eta (m + 1)).eval (h k + (eta * eps + s)) - a k * s =
            ((physicistsHermiteR (m + 1)).eval (h k + (eta * eps + s)) -
              ((physicistsHermiteR (m + 1)).eval (h k) + a k * (eta * eps + s))) -
              (2 * eta * ((m : ℝ) + 1) * eps) *
                ((physicistsHermiteR m).eval (h k + (eta * eps + s)) -
                  (physicistsHermiteR m).eval (h k)) +
              (1 / lam) * (R eps).eval (h k + (eta * eps + s)) := by
        rw [hExp_eval, eval_hermiteZero (m + 1) k, ha_eq k]
        simp only [heps_def, Nat.cast_add, Nat.cast_one]; ring
      have hb1 :
          |(physicistsHermiteR (m + 1)).eval (h k + (eta * eps + s)) -
            ((physicistsHermiteR (m + 1)).eval (h k) + a k * (eta * eps + s))| ≤
              M * (|eta| + 1) ^ 2 / lam := by
        refine (hM_bnd k hδ_le1).trans ?_
        have hsq : (eta * eps + s) ^ 2 ≤ ((|eta| + 1) * eps) ^ 2 := by
          rw [← sq_abs (eta * eps + s)]; exact pow_le_pow_left₀ (abs_nonneg _) hδ_le 2
        calc M_fn k * (eta * eps + s) ^ 2
            ≤ M * (((|eta| + 1) * eps) ^ 2) :=
              mul_le_mul (hM_le k) hsq (sq_nonneg _) (Finset.sum_nonneg fun i _ ↦ hM_nn i)
          _ = M * (|eta| + 1) ^ 2 / lam := by rw [mul_pow, heps_sq]; ring
      have hb2 :
          |(2 * eta * ((m : ℝ) + 1) * eps) *
            ((physicistsHermiteR m).eval (h k + (eta * eps + s)) -
              (physicistsHermiteR m).eval (h k))| ≤
            2 * |eta| * ((m : ℝ) + 1) * L * (|eta| + 1) / lam := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
          abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1), abs_of_pos heps_pos]
        have hL_bnd' := (hL_bnd k hδ_le1).trans
          (mul_le_mul (hL_le k) hδ_le (abs_nonneg _) (Finset.sum_nonneg fun i _ ↦ hL_nn i))
        calc 2 * |eta| * ((m : ℝ) + 1) * eps *
              |(physicistsHermiteR m).eval (h k + (eta * eps + s)) -
                (physicistsHermiteR m).eval (h k)|
            ≤ 2 * |eta| * ((m : ℝ) + 1) * eps * (L * ((|eta| + 1) * eps)) :=
              mul_le_mul_of_nonneg_left hL_bnd' (by positivity)
          _ = 2 * |eta| * ((m : ℝ) + 1) * L * (|eta| + 1) / lam := by
              rw [show 2 * |eta| * ((m : ℝ) + 1) * eps * (L * ((|eta| + 1) * eps)) =
                  2 * |eta| * ((m : ℝ) + 1) * L * (|eta| + 1) * eps ^ 2 by ring, heps_sq]; ring
      have hb3 : |(1 / lam) * (R eps).eval (h k + (eta * eps + s))| ≤ C_R / lam := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / lam), one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right (hCR heps_le1 hx_le) hlam_pos.le
      have htot :
          |(crrHermitePoly lam eta (m + 1)).eval (h k + (eta * eps + s)) - a k * s| ≤
            E / lam := by
        rw [hsplit]
        refine (abs_add_le _ _).trans (le_trans (add_le_add ((abs_sub _ _).trans
          (add_le_add hb1 hb2)) hb3) ?_)
        simp only [E]; ring_nf; exact le_rfl
      refine htot.trans_lt ?_
      have hEC : E < |a k| * C := by
        calc E < E + 1 := by linarith
          _ = d_min * C := by simp only [C]; field_simp [hd_pos.ne']
          _ ≤ |a k| * C := mul_le_mul_of_nonneg_right (hd_le k) hC_pos.le
      rw [← mul_div_assoc]; exact div_lt_div_of_pos_right hEC hlam_pos
    have hroot_ex : ∀ k : Fin (m + 1),
        ∃ z ∈ Set.Ioo (h k + eta * eps - C / lam) (h k + eta * eps + C / lam),
          (crrHermitePoly lam eta (m + 1)).eval z = 0 := by
      intro k
      have hminus :=
        herr_bnd k (by rw [abs_neg, abs_of_pos (by positivity)] : |-(C / lam)| = C / lam)
      have hplus := herr_bnd k (abs_of_pos (by positivity) : |C / lam| = C / lam)
      rw [show h k + (eta * eps + -(C / lam)) = (h k + eta * eps) - C / lam by ring] at hminus
      rw [show h k + (eta * eps + C / lam) = (h k + eta * eps) + C / lam by ring] at hplus
      exact exists_eval_eq_zero_Ioo_of_approx (crrHermitePoly lam eta (m + 1)) (ha_ne k)
        (by positivity : 0 < C / lam) hminus hplus
    choose z hz_Ioo hz_root using hroot_ex
    have hz_mono : StrictMono z := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      have hgap_i := hgap_le i
      have h2C : C / lam + C / lam = 2 * C / lam := by ring
      have h1 : z i.castSucc < h i.castSucc + eta * eps + C / lam := (hz_Ioo i.castSucc).2
      have h2 : h i.succ + eta * eps - C / lam < z i.succ := (hz_Ioo i.succ).1
      linarith
    let x : Fin (m + 1) → ℝ := fun k ↦ z k / Real.sqrt lam
    have hx_mono : StrictMono x := fun _ _ hab ↦ div_lt_div_of_pos_right (hz_mono hab) hs_pos
    have hx_root : ∀ k : Fin (m + 1), (crrPoly lam eta (m + 1)).eval (x k) = 0 := fun k ↦ by
      have hev := hz_root k
      rw [eval_crrHermitePoly, crrHermiteRescaled_def] at hev
      have hfac_pos :
          0 < (2 : ℝ) ^ (m + 1) * (ascPochhammer ℝ (m + 1)).eval lam /
            (Real.sqrt lam) ^ (m + 1) := by
        have hpoch := ascPochhammer_pos (m + 1) lam hlam_pos; positivity
      exact (mul_eq_zero.mp hev).resolve_left hfac_pos.ne'
    have hx_eq : x j = crrZero lam eta (m + 1) j :=
      eq_crrZero_of_strictMono_eval_eq_zero hlam_pos eta hx_mono hx_root j
    have hz_eq : Real.sqrt lam * crrZero lam eta (m + 1) j = z j := by
      rw [← hx_eq]; simp only [x]; field_simp [hs_pos.ne']
    rw [hz_eq, show eta / Real.sqrt lam = eta * eps by dsimp only [eps]; ring]
    exact (abs_lt.mpr ⟨by linarith [(hz_Ioo j).1], by linarith [(hz_Ioo j).2]⟩).le

/-- **Theorem 4.2 (Part 1, `√λ`-rescaled `Filter.atTop` form)**:
For each $n \in \mathbb{N}$, $\eta \in \mathbb{R}$, and $j : \mathrm{Fin}\ n$,
$\sqrt{\lambda} x_{n, j+1}^{(\eta, \lambda)} = h_{n, j+1} + \frac{\eta}{\sqrt{\lambda}} +
O(\lambda^{-1})$ as $\lambda \to \infty$. -/
theorem crrZero_asymptotic_lambda_mul_sqrt (n : ℕ) (eta : ℝ) (j : Fin n) :
    (fun lam : ℝ ↦
        Real.sqrt lam * crrZero lam eta n j - (hermiteZero n j + eta / Real.sqrt lam))
      =O[Filter.atTop] (fun lam : ℝ ↦ 1 / lam) := by
  obtain ⟨C, _, lam₀, hlam₀, hC⟩ := crrZero_asymptotic_lambda_uniform_bound n eta
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop lam₀] with lam hlam
  have hlam_pos : 0 < lam := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / lam), mul_one_div]
  exact hC hlam j

/-- **Theorem 4.2 (Part 1, `Filter.atTop` form with `(√λ)⁻¹ ^ 3`)**:
For each $n \in \mathbb{N}$, $\eta \in \mathbb{R}$, and $j : \mathrm{Fin}\ n$,
$x_{n, j+1}^{(\eta, \lambda)} = \frac{h_{n, j+1}}{\sqrt{\lambda}} + \frac{\eta}{\lambda} +
O\big((1/\sqrt{\lambda})^3\big)$ as $\lambda \to \infty$. -/
theorem crrZero_asymptotic_lambda (n : ℕ) (eta : ℝ) (j : Fin n) :
    (fun lam : ℝ ↦ crrZero lam eta n j - (hermiteZero n j / Real.sqrt lam + eta / lam))
      =O[Filter.atTop] (fun lam : ℝ ↦ (Real.sqrt lam)⁻¹ ^ 3) := by
  obtain ⟨C, _, lam₀, hlam₀, hC⟩ := crrZero_asymptotic_lambda_uniform_bound n eta
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop lam₀] with lam hlam
  have hlam_pos : 0 < lam := by linarith
  have hs_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
  have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam_pos.le
  have hdiff :
      crrZero lam eta n j - (hermiteZero n j / Real.sqrt lam + eta / lam) =
        (Real.sqrt lam * crrZero lam eta n j - (hermiteZero n j + eta / Real.sqrt lam)) /
          Real.sqrt lam := by
    have hη : eta / lam = (eta / Real.sqrt lam) / Real.sqrt lam := by
      rw [div_div, Real.mul_self_sqrt hlam_pos.le]
    rw [hη]; field_simp [hs_pos.ne']
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hdiff, abs_div, abs_of_pos hs_pos,
    abs_of_pos (by positivity : 0 < (Real.sqrt lam)⁻¹ ^ 3)]
  have hdiv : (C / lam) / Real.sqrt lam = C * (Real.sqrt lam)⁻¹ ^ 3 := by
    calc (C / lam) / Real.sqrt lam
        = C / (lam * Real.sqrt lam) := div_div C lam (Real.sqrt lam)
      _ = C / (Real.sqrt lam ^ 2 * Real.sqrt lam) := by rw [hsq]
      _ = C * (Real.sqrt lam)⁻¹ ^ 3 := by rw [← pow_succ, div_eq_mul_inv, inv_pow]
  exact (div_le_div_of_nonneg_right (hC hlam j) hs_pos.le).trans_eq hdiv

/-- **Theorem 4.2 (Part 1, `Filter.atTop` form with `λ ^ (-(3 / 2))`)**:
For each $n \in \mathbb{N}$, $\eta \in \mathbb{R}$, and $j : \mathrm{Fin}\ n$,
$x_{n, j+1}^{(\eta, \lambda)} = \frac{h_{n, j+1}}{\sqrt{\lambda}} + \frac{\eta}{\lambda} +
O(\lambda^{-3/2})$ as $\lambda \to \infty$. -/
theorem crrZero_asymptotic_lambda_rpow (n : ℕ) (eta : ℝ) (j : Fin n) :
    (fun lam : ℝ ↦ crrZero lam eta n j - (hermiteZero n j / Real.sqrt lam + eta / lam))
      =O[Filter.atTop] (fun lam : ℝ ↦ lam ^ (-(3 / 2 : ℝ))) := by
  refine (crrZero_asymptotic_lambda n eta j).trans ?_
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  have hpow : (Real.sqrt lam)⁻¹ ^ 3 = lam ^ (-(3 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hlam.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hlam.le]
    norm_num
  rw [hpow, one_mul]

end LargeLambdaAsymptotics

/-! ### 3. Theorem 4.2 (Part 2): Large-`η` Zero Asymptotics -/

section LargeEtaAsymptotics

/-- **Theorem 4.2 (Part 2, uniform bound)**: For each `λ > 0` and `n : ℕ`, there exist `C ≥ 0`
and `η₀ ≥ 1` such that for all `η ≥ η₀` and all `j : Fin n`,
$\left|x_{n, j+1}^{(\eta, \lambda)} - \frac{2\eta}{l_{n, n-j}^{(2\lambda-1)}}\right| \le
\frac{C}{\eta}$. -/
theorem crrZero_asymptotic_eta_uniform_bound {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    ∃ C ≥ 0, ∃ eta₀ ≥ 1, ∀ {eta : ℝ}, eta₀ ≤ eta → ∀ j : Fin n,
      |crrZero lam eta n j - 2 * eta / genLaguerreZero (2 * lam - 1) n (Fin.rev j)| ≤
        C / eta := by
  cases n with
  | zero => exact ⟨0, le_rfl, 1, le_rfl, fun _ j ↦ Fin.elim0 j⟩
  | succ m =>
    have hα : -1 < 2 * lam - 1 := by linarith
    let l : Fin (m + 1) → ℝ := genLaguerreZero (2 * lam - 1) (m + 1)
    have hl_pos : ∀ k : Fin (m + 1), 0 < l k := genLaguerreZero_pos hα (m + 1)
    let R_l : ℝ := ∑ k : Fin (m + 1), l k
    have hR_l_le : ∀ k : Fin (m + 1), |l k| ≤ R_l := fun k ↦ by
      rw [abs_of_pos (hl_pos k)]
      exact Finset.single_le_sum (f := l) (fun i _ ↦ (hl_pos i).le) (Finset.mem_univ k)
    have hr_nn : 0 ≤ R_l + 1 := by
      have : 0 ≤ R_l := Finset.sum_nonneg fun i _ ↦ (hl_pos i).le; linarith
    obtain ⟨R, hExp, hBnd⟩ := crrLaguerrePoly_expansion hlam (m + 1)
    obtain ⟨C_R, hCR_nn, hCR⟩ := hBnd (R_l + 1) hr_nn
    choose M_fn hM_nn hM_bnd using fun k : Fin (m + 1) ↦
      poly_taylor_remainder_on_ball (genLaguerre ℝ (2 * lam - 1) (m + 1)) (l k) zero_le_one
    let M : ℝ := ∑ k : Fin (m + 1), M_fn k
    have hM_le : ∀ k, M_fn k ≤ M := fun k ↦
      Finset.single_le_sum (f := M_fn) (fun i _ ↦ hM_nn i) (Finset.mem_univ k)
    let a : Fin (m + 1) → ℝ := fun k ↦
      (genLaguerre ℝ (2 * lam - 1) (m + 1)).derivative.eval (l k)
    have ha_ne : ∀ k, a k ≠ 0 := fun k ↦ by
      simpa [a] using (separable_genLaguerre hα (m + 1)).eval₂_derivative_ne_zero (RingHom.id ℝ)
        (by simpa using eval_genLaguerreZero hα (m + 1) k)
    obtain ⟨d_min, hd_pos, hd_le⟩ := exists_pos_min_abs ha_ne
    obtain ⟨gap, hgap_pos, hgap_le⟩ := exists_pos_adj_gap (strictMono_genLaguerreZero hα (m + 1))
    let C₁ : ℝ := (M + C_R + 1) / d_min
    have hC₁_pos : 0 < C₁ := by
      have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ hM_nn i; positivity
    have hl0_pos : 0 < l 0 := hl_pos 0
    have hl0_le : ∀ k : Fin (m + 1), l 0 ≤ l k := fun k ↦
      (strictMono_genLaguerreZero hα (m + 1)).monotone (Fin.zero_le k)
    let eta₀ : ℝ := max (max 1 C₁) (max (2 * C₁ / l 0) (2 * C₁ / gap))
    have heta₀_ge1 : 1 ≤ eta₀ := (le_max_left 1 C₁).trans (le_max_left _ _)
    let C : ℝ := 4 * C₁ / l 0 ^ 2
    refine ⟨C, by positivity, eta₀, heta₀_ge1, fun {eta} heta j ↦ ?_⟩
    have heta_ge1 : 1 ≤ eta := heta₀_ge1.trans heta
    have heta_pos : 0 < eta := by linarith
    have heta_sq_ge : eta ≤ eta ^ 2 := by nlinarith
    have hC₁_le_eta : C₁ ≤ eta := (le_max_right 1 C₁).trans ((le_max_left _ _).trans heta)
    have hC₁_sq_le : C₁ / eta ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos heta_pos)).mpr (by nlinarith)
    have hC₁_eta_sq_le : C₁ ^ 2 / eta ^ 2 ≤ 1 :=
      (div_le_one (sq_pos_of_pos heta_pos)).mpr (pow_le_pow_left₀ hC₁_pos.le hC₁_le_eta 2)
    have hlow_bnd : C₁ / eta ^ 2 ≤ l 0 / 2 := by
      have h2 : 2 * C₁ ≤ eta ^ 2 * l 0 := by
        have := (div_le_iff₀ hl0_pos).mp ((le_max_left _ _).trans ((le_max_right _ _).trans heta))
        nlinarith
      rw [div_le_div_iff₀ (sq_pos_of_pos heta_pos) zero_lt_two]; linarith
    have hgap_bnd : 2 * C₁ / eta ^ 2 ≤ gap := by
      have h2 : 2 * C₁ ≤ eta ^ 2 * gap := by
        have := (div_le_iff₀ hgap_pos).mp
          ((le_max_right _ _).trans ((le_max_right _ _).trans heta))
        nlinarith
      exact (div_le_iff₀ (sq_pos_of_pos heta_pos)).mpr (by linarith)
    have heps_le1 : |1 / eta| ≤ 1 := by
      rw [abs_of_pos (by positivity : 0 < 1 / eta), one_div]; exact inv_le_one_of_one_le₀ heta_ge1
    have herr_bnd : ∀ (k : Fin (m + 1)) {s : ℝ}, |s| = C₁ / eta ^ 2 →
        |(crrLaguerrePoly lam eta (m + 1)).eval (l k + s) - a k * s| <
          |a k| * (C₁ / eta ^ 2) := by
      intro k s hs_abs
      have hs_le1 : |s| ≤ 1 := hs_abs.le.trans hC₁_sq_le
      have hx_le : |l k + s| ≤ R_l + 1 :=
        (abs_add_le _ _).trans (add_le_add (hR_l_le k) hs_le1)
      have hExp_eval := congrArg (Polynomial.eval (l k + s)) (hExp heta_pos.ne')
      simp only [eval_add, eval_mul, eval_C] at hExp_eval
      have hsplit :
          (crrLaguerrePoly lam eta (m + 1)).eval (l k + s) - a k * s =
            ((genLaguerre ℝ (2 * lam - 1) (m + 1)).eval (l k + s) -
              ((genLaguerre ℝ (2 * lam - 1) (m + 1)).eval (l k) + a k * s)) +
              (1 / eta ^ 2) * (R (1 / eta)).eval (l k + s) := by
        rw [hExp_eval, eval_genLaguerreZero hα (m + 1) k]; ring
      have hb1 :
          |(genLaguerre ℝ (2 * lam - 1) (m + 1)).eval (l k + s) -
            ((genLaguerre ℝ (2 * lam - 1) (m + 1)).eval (l k) + a k * s)| ≤ M / eta ^ 2 := by
        refine (hM_bnd k hs_le1).trans ?_
        have hs_sq : s ^ 2 = C₁ ^ 2 / eta ^ 2 * (1 / eta ^ 2) := by
          rw [← sq_abs s, hs_abs]; ring
        have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ hM_nn i
        calc M_fn k * s ^ 2
            ≤ M * s ^ 2 := mul_le_mul_of_nonneg_right (hM_le k) (sq_nonneg s)
          _ = M * (C₁ ^ 2 / eta ^ 2 * (1 / eta ^ 2)) := by rw [hs_sq]
          _ ≤ M * (1 * (1 / eta ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hC₁_eta_sq_le (by positivity)) hM0
          _ = M / eta ^ 2 := by ring
      have hb2 : |(1 / eta ^ 2) * (R (1 / eta)).eval (l k + s)| ≤ C_R / eta ^ 2 := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / eta ^ 2), one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right (hCR heps_le1 hx_le) (sq_nonneg eta)
      have htot :
          |(crrLaguerrePoly lam eta (m + 1)).eval (l k + s) - a k * s| ≤
            (M + C_R) / eta ^ 2 := by
        rw [hsplit]
        exact (abs_add_le _ _).trans ((add_le_add hb1 hb2).trans_eq (by ring))
      refine htot.trans_lt ?_
      have hMC : M + C_R < |a k| * C₁ := by
        calc M + C_R < M + C_R + 1 := by linarith
          _ = d_min * C₁ := by simp only [C₁]; field_simp [hd_pos.ne']
          _ ≤ |a k| * C₁ := mul_le_mul_of_nonneg_right (hd_le k) hC₁_pos.le
      rw [← mul_div_assoc]; exact div_lt_div_of_pos_right hMC (sq_pos_of_pos heta_pos)
    have hroot_ex : ∀ k : Fin (m + 1),
        ∃ y ∈ Set.Ioo (l k - C₁ / eta ^ 2) (l k + C₁ / eta ^ 2),
          (crrLaguerrePoly lam eta (m + 1)).eval y = 0 := fun k ↦
      exists_eval_eq_zero_Ioo_of_approx (crrLaguerrePoly lam eta (m + 1)) (ha_ne k)
        (by positivity : 0 < C₁ / eta ^ 2)
        (herr_bnd k (by rw [abs_neg, abs_of_pos (by positivity)]))
        (herr_bnd k (abs_of_pos (by positivity)))
    choose y hy_Ioo hy_root using hroot_ex
    have hy_pos : ∀ k : Fin (m + 1), l k / 2 < y k := fun k ↦ by
      have hk0 := hl0_le k
      linarith [(hy_Ioo k).1]
    have hy_mono : StrictMono y := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      have hgap_i := hgap_le i
      have h2C : C₁ / eta ^ 2 + C₁ / eta ^ 2 = 2 * C₁ / eta ^ 2 := by ring
      have h1 : y i.castSucc < l i.castSucc + C₁ / eta ^ 2 := (hy_Ioo i.castSucc).2
      have h2 : l i.succ - C₁ / eta ^ 2 < y i.succ := (hy_Ioo i.succ).1
      linarith
    let x : Fin (m + 1) → ℝ := fun k ↦ 2 * eta / y (Fin.rev k)
    have hx_mono : StrictMono x := fun a b hab ↦
      div_lt_div_of_pos_left (by positivity : 0 < 2 * eta)
        (by linarith [hl_pos (Fin.rev b), hy_pos (Fin.rev b)])
        (hy_mono (Fin.rev_lt_rev.mpr hab))
    have hx_root : ∀ k : Fin (m + 1), (crrPoly lam eta (m + 1)).eval (x k) = 0 := fun k ↦ by
      have hy_ne : y (Fin.rev k) ≠ 0 :=
        (by linarith [hl_pos (Fin.rev k), hy_pos (Fin.rev k)] : 0 < y (Fin.rev k)).ne'
      have hev := hy_root (Fin.rev k)
      rw [crrLaguerrePoly_eval_of_ne_zero lam heta_pos.ne' (m + 1) hy_ne] at hev
      have hfac_pos :
          0 < ((ascPochhammer ℝ (m + 1)).eval lam / (eta ^ (m + 1) * ((m + 1)! : ℝ))) *
            (y (Fin.rev k)) ^ (m + 1) := by
        have hpoch := ascPochhammer_pos (m + 1) lam hlam
        have hy_p : 0 < y (Fin.rev k) := by linarith [hl_pos (Fin.rev k), hy_pos (Fin.rev k)]
        positivity
      exact (mul_eq_zero.mp hev).resolve_left hfac_pos.ne'
    have hx_eq : crrZero lam eta (m + 1) j = 2 * eta / y (Fin.rev j) :=
      (eq_crrZero_of_strictMono_eval_eq_zero hlam eta hx_mono hx_root j).symm
    let i : Fin (m + 1) := Fin.rev j
    have hyi_pos : 0 < y i := by linarith [hl_pos i, hy_pos i]
    have hli_pos : 0 < l i := hl_pos i
    have hdiff_id :
        crrZero lam eta (m + 1) j - 2 * eta / l i =
          2 * eta * (l i - y i) / (y i * l i) := by
      rw [hx_eq]
      change 2 * eta / y i - 2 * eta / l i = 2 * eta * (l i - y i) / (y i * l i)
      field_simp [hyi_pos.ne', hli_pos.ne']
    have hyl_pos : 0 < y i * l i := mul_pos hyi_pos hli_pos
    have hden_ge : l 0 ^ 2 / 2 ≤ y i * l i := by
      have h1 : l 0 / 2 ≤ y i := by linarith [hl0_le i, hy_pos i]
      have h2 : l 0 ≤ l i := hl0_le i
      calc l 0 ^ 2 / 2 = (l 0 / 2) * l 0 := by ring
        _ ≤ y i * l i := mul_le_mul h1 h2 hl0_pos.le (by linarith)
    have hnum_le : 2 * eta * |l i - y i| ≤ 2 * C₁ / eta := by
      have hyl : |l i - y i| ≤ C₁ / eta ^ 2 := by
        rw [abs_sub_comm]
        exact (abs_lt.mpr ⟨by linarith [(hy_Ioo i).1], by linarith [(hy_Ioo i).2]⟩).le
      calc 2 * eta * |l i - y i|
          ≤ 2 * eta * (C₁ / eta ^ 2) := mul_le_mul_of_nonneg_left hyl (by positivity)
        _ = 2 * C₁ / eta := by field_simp [heta_pos.ne']
    rw [hdiff_id, abs_div, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos heta_pos,
      abs_of_pos hyl_pos]
    calc 2 * eta * |l i - y i| / (y i * l i)
        ≤ (2 * C₁ / eta) / (l 0 ^ 2 / 2) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = C / eta := by simp only [C]; ring

/-- **Theorem 4.2 (Part 2, `η → ∞` asymptotic form)**:
For each $\lambda > 0$, $n \in \mathbb{N}$, and $j : \mathrm{Fin}\ n$,
$x_{n, j+1}^{(\eta, \lambda)} = \frac{2\eta}{l_{n, n-j}^{(2\lambda-1)}} + O(1/\eta)$
as $\eta \to \infty$. -/
theorem crrZero_asymptotic_eta {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (j : Fin n) :
    (fun eta : ℝ ↦
        crrZero lam eta n j - 2 * eta / genLaguerreZero (2 * lam - 1) n (Fin.rev j))
      =O[Filter.atTop] (fun eta : ℝ ↦ 1 / eta) := by
  obtain ⟨C, _, eta₀, heta₀, hC⟩ := crrZero_asymptotic_eta_uniform_bound hlam n
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop eta₀] with eta heta
  have heta_pos : 0 < eta := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / eta), mul_one_div]
  exact hC heta j

/-- **Theorem 4.2 (Part 2, reflected `η → -∞` asymptotic form)**:
For each $\lambda > 0$, $n \in \mathbb{N}$, and $j : \mathrm{Fin}\ n$,
$x_{n, j+1}^{(\eta, \lambda)} = \frac{2\eta}{l_{n, j+1}^{(2\lambda-1)}} + O(1/\eta)$
as $\eta \to -\infty$. -/
theorem crrZero_asymptotic_eta_atBot {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (j : Fin n) :
    (fun eta : ℝ ↦
        crrZero lam eta n j - 2 * eta / genLaguerreZero (2 * lam - 1) n j)
      =O[Filter.atBot] (fun eta : ℝ ↦ 1 / eta) := by
  have hcomp := (crrZero_asymptotic_eta hlam n (Fin.rev j)).comp_tendsto tendsto_neg_atBot_atTop
  have heq :
      (fun eta : ℝ ↦
          crrZero lam eta n j - 2 * eta / genLaguerreZero (2 * lam - 1) n j) =
        fun eta : ℝ ↦
          -(crrZero lam (-eta) n (Fin.rev j) -
            2 * (-eta) / genLaguerreZero (2 * lam - 1) n (Fin.rev (Fin.rev j))) := by
    ext eta
    have hsym := crrZero_neg_eta hlam (-eta) n j
    rw [neg_neg] at hsym
    rw [hsym, Fin.rev_rev]
    ring
  rw [heq]
  refine (hcomp.neg_left).trans ?_
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards with eta
  simp [one_div]

end LargeEtaAsymptotics

end Papers.arxiv_2212_02260

end
