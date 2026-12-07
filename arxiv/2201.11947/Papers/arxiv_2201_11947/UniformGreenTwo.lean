module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siva Athreya, Nitya Gadhiwala, Ritvik R.
   Radhakrishnan, "Elliptic Harnack Inequality for ${\mathbb{Z}}^d$", arXiv:2201.11947 (v2),
   https://arxiv.org/abs/2201.11947, DOI: https://doi.org/10.2140/involve.2022.15.687. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11947.UniformGreen

/-!
# Planar Uniform Green Function Inequality ($d = 2$) and Quarter-Ball Green Ratio

This module formalizes Proposition 2.2(b) (`\label{p:ugi}`, `\label{eq:ugi2}`) and the
quarter-ball Green ratio comparison (`\label{eq:gh}`) of `arXiv:2201.11947v2` on $\mathbb{Z}^d$
(`Fin d → ℤ`) under standard Lean axioms:
1. **Uniform Green inequality for $d = 2$ (`\label{eq:ugi2}`)**:
   - Exact logarithmic bounds $G_1 \log(R / r) \le g_{B(x_0, R)}(x, y) \le G_2 \log(R / r)$
     whenever $2 r \le R$ (as used in the paper's proof, line 816).
   - Refutation at $r = R$ (`not_forall_ugi2_at_eq_radius`), where $\log(R / r) = 0$ while
     $g_B(x, y) > 0$.
   - Uniform $\log(2 R / r)$ bounds
     $G_1' \log(2 R / r) \le g_{B(x_0, R)}(x, y) \le G_2' \log(2 R / r)$ valid for all
     $x, y \in B(x_0, R / 2)$ without restricting $2 r \le R$.
2. **Green ratio comparison on quarter-balls (`\label{eq:gh}`)**:
   $g_B(x_1, y) \le C_d g_B(x_2, y)$ for all $x_1, x_2 \in B(x_0, R / 4)$ and
   $y \in \partial_i B(x_0, R / 2)$ when $R > 32$.

## Main declarations

- `Papers.«arxiv-2201.11947».exists_killedGreen_latticeBall_bounds_two_of_two_mul_le`
- `Papers.«arxiv-2201.11947».not_forall_ugi2_at_eq_radius`
- `Papers.«arxiv-2201.11947».exists_killedGreen_latticeBall_bounds_two`
- `Papers.«arxiv-2201.11947».not_forall_quarterBall_dist_ge_quarter_radius`
- `Papers.«arxiv-2201.11947».not_forall_inv_ratio_quarterBall_green`
- `Papers.«arxiv-2201.11947».exists_killedGreen_quarterBall_ratio`

## Source correspondence

- `arXiv:2201.11947v2` (`arxiv_submissionv3.tex`): Proposition 2.2(b)
  (`\label{p:ugi}`, `\label{eq:ugi2}`), Section 4 (`\label{sec:ugi}`), and Theorem 1.1 step
  `\label{eq:gh}` (lines 396–398).

See `README.md` (`## Formalization Notes`) for details on Proposition 2.2(b) (Equation (2.7)) and
the quarter-ball Green ratio comparison (Equations (2.11)–(2.13)).
-/

public section
noncomputable section
namespace Papers.arxiv_2201_11947

open Combinatorics.Grid Filter Function MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory
  Set TauCeti.Probability
open scoped ENNReal Finset

/-! ### 1. Uniform Green Inequality for $d = 2$ (`\label{eq:ugi2}`) and $r = R$ Refutation -/

section GreenDimTwo

private lemma killedGreen_two_tail_sum_le
    {U₁ U₂ Ce ce R : ℝ} (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hCe : 0 < Ce) (hce : 0 < ce) (hR : 2 ≤ R)
    (hgupp : ∀ (x y : Fin 2 → ℤ) (n : ℕ),
      srwProb 2 n x y ≤
        U₁ / ((max n 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 2) *
          Real.exp (-U₂ * (intL1Dist x y : ℝ) ^ 2 / ((max n 1 : ℕ) : ℝ)))
    (hexit : ∀ ⦃R : ℝ⦄, 2 ≤ R → ∀ (x₀ x : Fin 2 → ℤ) (n : ℕ),
      (srwLaw 2 x).real {ω | (n : ℕ∞) < boxExitTime (latticeBall x₀ R : Set (Fin 2 → ℤ)) ω} ≤
        Ce * Real.exp (-ce * ((n : ℝ) / R ^ 2)))
    (x₀ x y : Fin 2 → ℤ) (N : ℕ) :
    ∑ n ∈ Finset.Icc (⌊R ^ 2⌋₊ + 1) N,
        killedSrwProb 2 (latticeBall x₀ R : Set (Fin 2 → ℤ)) n x y ≤
      (2 * U₁ * Ce * Real.exp ce) * (2 / min 1 (ce / 2)) := by
  let B : Finset (Fin 2 → ℤ) := latticeBall x₀ R
  let D : Set (Fin 2 → ℤ) := (B : Set (Fin 2 → ℤ))
  let M : ℕ := ⌊R ^ 2⌋₊
  let δr : ℝ := (ce / 2) / R ^ 2
  have hδr_pos : 0 < δr := by positivity
  let ρ : ℝ := Real.exp (-δr)
  have hρ_nn : 0 ≤ ρ := Real.exp_nonneg _
  have hρ_lt1 : ρ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hR2_ge4 : 4 ≤ R ^ 2 := by nlinarith
  have h1_sub_ρ : min 1 (ce / 2) / (2 * R ^ 2) ≤ 1 - ρ := by
    by_cases hδ1 : δr ≤ 1
    · have h1 := Real.add_one_le_exp (-δr)
      have h2 : δr / 2 ≤ 1 - ρ := by
        have h3 := Real.exp_le_one_iff.mpr (by linarith : -δr ≤ 0)
        have h4 : δr * (1 - δr / 2) ≤ 1 - ρ := by
          have hquad := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ δr) 3
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
            Nat.factorial, Nat.cast_one, pow_zero, div_one, zero_add, pow_one] at hquad
          norm_num at hquad
          have hprod : Real.exp δr * ρ = 1 := by dsimp [ρ]; rw [← Real.exp_add]; ring_nf; simp
          have h5 : (1 + δr) * ρ ≤ 1 := by
            have := mul_le_mul_of_nonneg_right
              (by linarith [sq_nonneg δr] : 1 + δr ≤ Real.exp δr) hρ_nn
            rwa [hprod] at this
          nlinarith
        nlinarith
      have hmin : min 1 (ce / 2) ≤ ce / 2 := min_le_right _ _
      calc min 1 (ce / 2) / (2 * R ^ 2)
          ≤ (ce / 2) / (2 * R ^ 2) := div_le_div_of_nonneg_right hmin (by positivity)
        _ = δr / 2 := by dsimp [δr]; ring
        _ ≤ 1 - ρ := h2
    · push Not at hδ1
      have hρ_e1 : ρ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      have he1 : Real.exp (-1) ≤ 1 / 2 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h2 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (-1 : ℝ)]
      have hmin : min 1 (ce / 2) ≤ 1 := min_le_left _ _
      calc min 1 (ce / 2) / (2 * R ^ 2)
          ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        _ ≤ 1 - ρ := by linarith
  have hterm (n : ℕ) (hn : n ∈ Finset.Icc (M + 1) N) :
      killedSrwProb 2 D n x y ≤ ((2 * U₁ * Ce * Real.exp ce) / R ^ 2) * ρ ^ n := by
    have hn_gt_R2 : R ^ 2 < (n : ℝ) := by
      have h1 : (M + 1 : ℕ) ≤ n := (Finset.mem_Icc.mp hn).1
      have h2 : R ^ 2 < ((M + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one (R ^ 2)
      exact h2.trans_le (Nat.cast_le.mpr h1)
    have hn_gt4 : 4 < n := by exact_mod_cast (hR2_ge4.trans_lt hn_gt_R2)
    let m : ℕ := n / 2
    let m' : ℕ := n - m
    have hm1 : 1 ≤ m := by dsimp [m]; omega
    have hm'1 : 1 ≤ m' := by dsimp [m', m]; omega
    have hm'_gt : R ^ 2 / 2 < (m' : ℝ) := by
      have h1 : (n : ℝ) ≤ 2 * (m' : ℝ) := by exact_mod_cast (by dsimp [m', m]; omega : n ≤ 2 * m')
      linarith
    have hsum_m : m + m' = n := by dsimp [m', m]; omega
    conv_lhs => rw [← hsum_m]
    rw [killedSrwProb_add_eq_sum]
    have hm'_ub (z : Fin 2 → ℤ) : killedSrwProb 2 D m' z y ≤ (2 * U₁) / R ^ 2 := by
      have h1 := (killedSrwProb_le_srwProb 2 D m' z y).trans (hgupp z y m')
      rw [max_eq_left hm'1, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one] at h1
      have hexp1 : Real.exp (-U₂ * (intL1Dist z y : ℝ) ^ 2 / (m' : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (by nlinarith [sq_nonneg (intL1Dist z y : ℝ)]) (Nat.cast_nonneg m'))
      calc killedSrwProb 2 D m' z y
          ≤ U₁ / (m' : ℝ) * 1 := h1.trans (mul_le_mul_of_nonneg_left hexp1 (by positivity))
        _ = U₁ / (m' : ℝ) := mul_one _
        _ ≤ U₁ / (R ^ 2 / 2) := div_le_div_of_nonneg_left hU₁.le (by positivity) hm'_gt.le
        _ = (2 * U₁) / R ^ 2 := by ring
    have hm_sum : ∑ z ∈ B, killedSrwProb 2 D m x z ≤
        (Ce * Real.exp ce) * ρ ^ n := by
      rw [sum_killedSrwProb_eq_prob_lt_boxExitTime]
      have h1 := hexit hR x₀ x m
      have hm_ge : ((n : ℝ) - 1) / 2 ≤ (m : ℝ) := by
        have hnat : n ≤ 2 * m + 1 := by dsimp [m]; omega
        have hreal : (n : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast hnat
        linarith
      have harg : -ce * ((m : ℝ) / R ^ 2) ≤ ce + -δr * (n : ℝ) := by
        have h1' : -((m : ℝ) / R ^ 2) ≤ 1 - ((n : ℝ) / (2 * R ^ 2)) := by
          have hdiv : ((n : ℝ) - 1) / (2 * R ^ 2) ≤ (m : ℝ) / R ^ 2 := by
            rw [show ((n : ℝ) - 1) / (2 * R ^ 2) = (((n : ℝ) - 1) / 2) / R ^ 2 by ring]
            exact div_le_div_of_nonneg_right hm_ge (by positivity)
          have hinv : 1 / (2 * R ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
          linarith [show ((n : ℝ) - 1) / (2 * R ^ 2) =
            (n : ℝ) / (2 * R ^ 2) - 1 / (2 * R ^ 2) by ring]
        have h2' := mul_le_mul_of_nonneg_left h1' hce.le
        dsimp [δr]
        linarith [show ce * (1 - (n : ℝ) / (2 * R ^ 2)) =
            ce + -(ce / 2 / R ^ 2) * (n : ℝ) by ring,
          show -ce * ((m : ℝ) / R ^ 2) = ce * -((m : ℝ) / R ^ 2) by ring]
      calc (srwLaw 2 x).real {ω | (m : ℕ∞) < boxExitTime D ω}
          ≤ Ce * Real.exp (-ce * ((m : ℝ) / R ^ 2)) := h1
        _ ≤ Ce * Real.exp (ce + -δr * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hCe.le
        _ = (Ce * Real.exp ce) * ρ ^ n := by
            dsimp [ρ]; rw [Real.exp_add, ← Real.exp_nat_mul]; ring_nf
    calc ∑ z ∈ B, killedSrwProb 2 D m x z * killedSrwProb 2 D m' z y
        ≤ (∑ z ∈ B, killedSrwProb 2 D m x z) * ((2 * U₁) / R ^ 2) := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hm'_ub z)
            (killedSrwProb_nonneg _ _ _ _ _)
      _ ≤ ((Ce * Real.exp ce) * ρ ^ n) * ((2 * U₁) / R ^ 2) :=
          mul_le_mul_of_nonneg_right hm_sum (by positivity)
      _ = ((2 * U₁ * Ce * Real.exp ce) / R ^ 2) * ρ ^ n := by ring
  have hgeom : ∑ n ∈ Finset.Icc (M + 1) N, ρ ^ n ≤ 2 * R ^ 2 / min 1 (ce / 2) := by
    have hsub : Finset.Icc (M + 1) N ⊆ Finset.range (N + 1) := fun n hn ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hn).2)
    have hgeom_range : ∑ n ∈ Finset.range (N + 1), ρ ^ n ≤ (1 - ρ)⁻¹ := by
      rw [geom_sum_eq hρ_lt1.ne (N + 1), ← one_div]
      have hnum : 1 - ρ ^ (N + 1) ≤ 1 := by linarith [pow_nonneg hρ_nn (N + 1)]
      have hquot : (ρ ^ (N + 1) - 1) / (ρ - 1) = (1 - ρ ^ (N + 1)) / (1 - ρ) := by
        field_simp [sub_ne_zero.mpr hρ_lt1.ne, sub_ne_zero.mpr hρ_lt1.ne']; ring
      rw [hquot]
      exact div_le_div_of_nonneg_right hnum (by linarith)
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hρ_nn _).trans
      hgeom_range
    have h2 : (1 - ρ)⁻¹ ≤ 2 * R ^ 2 / min 1 (ce / 2) := by
      rw [← one_div, div_le_div_iff₀ (by linarith) (by positivity)]
      linarith [mul_le_mul_of_nonneg_right h1_sub_ρ (by positivity : 0 ≤ 2 * R ^ 2),
        show min 1 (ce / 2) / (2 * R ^ 2) * (2 * R ^ 2) = min 1 (ce / 2) by
          field_simp [pow_ne_zero 2 (by positivity : R ≠ 0)]]
    exact h1.trans h2
  calc ∑ n ∈ Finset.Icc (M + 1) N, killedSrwProb 2 D n x y
      ≤ ((2 * U₁ * Ce * Real.exp ce) / R ^ 2) * ∑ n ∈ Finset.Icc (M + 1) N, ρ ^ n := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    _ ≤ ((2 * U₁ * Ce * Real.exp ce) / R ^ 2) * (2 * R ^ 2 / min 1 (ce / 2)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = (2 * U₁ * Ce * Real.exp ce) * (2 / min 1 (ce / 2)) := by
        field_simp [pow_ne_zero 2 (by positivity : R ≠ 0)]

private lemma exists_killedGreen_two_core :
    ∃ (c_low c_up_log c_up_const : ℝ), 0 < c_low ∧ 0 < c_up_log ∧ 0 < c_up_const ∧
      ∀ ⦃R : ℝ⦄, 2 ≤ R → ∀ (x₀ : Fin 2 → ℤ) {x y : Fin 2 → ℤ},
        x ∈ latticeBall x₀ (R / 2) → y ∈ latticeBall x₀ (R / 2) →
        let r : ℝ := max 1 (intL1Dist x y)
        c_low * Real.log (R / r) ≤ killedGreen 2 (latticeBall x₀ R : Set (Fin 2 → ℤ)) x y ∧
          killedGreen 2 (latticeBall x₀ R : Set (Fin 2 → ℤ)) x y ≤
            c_up_const + c_up_log * Real.log (R / r) := by
  obtain ⟨A, hA, C, hC, hklow⟩ := exists_killedSrwProb_gaussian_lower (by omega : 1 ≤ 2)
  obtain ⟨U₁, hU₁, U₂, hU₂, hgupp⟩ := exists_srwProb_gaussian_upper (by omega : 1 ≤ 2)
  obtain ⟨Ce, hCe, ce, hce, hexit⟩ := exists_uniform_ball_exit_tail (by omega : 1 ≤ 2)
  let c_low : ℝ := A * Real.exp (-C)
  let c_up_log : ℝ := 2 * U₁
  let c_tail : ℝ := (2 * U₁ * Ce * Real.exp ce) * (2 / min 1 (ce / 2))
  let c_up_const : ℝ := 1 + U₁ * (1 + 2 / U₂ ^ 2) + c_tail
  refine ⟨c_low, c_up_log, c_up_const, by positivity, by positivity,
    by dsimp [c_up_const, c_tail]; positivity, fun {R} hR x₀ {x y} hx hy ↦ ?_⟩
  intro r
  let B : Finset (Fin 2 → ℤ) := latticeBall x₀ R
  let D : Set (Fin 2 → ℤ) := (B : Set (Fin 2 → ℤ))
  let rn : ℕ := max 1 (intL1Dist x y)
  have hrn1 : 1 ≤ rn := le_max_left 1 _
  have hr_eq : r = (rn : ℝ) := by dsimp [r, rn]; rw [Nat.cast_max, Nat.cast_one]
  have hr_pos : 0 < r := hr_eq ▸ Nat.cast_pos.mpr hrn1
  have hr1 : 1 ≤ r := hr_eq ▸ Nat.one_le_cast.mpr hrn1
  have hr_le_R : r ≤ R := by dsimp [r]; exact max_one_intL1Dist_le_of_mem_half_ball hR hx hy
  have hdu_le_rn : intL1Dist x y ≤ rn := le_max_right 1 _
  have hr2_le_R2 : ((rn ^ 2 : ℕ) : ℝ) ≤ R ^ 2 := by
    push_cast; rw [← hr_eq]; exact pow_le_pow_left₀ hr_pos.le hr_le_R 2
  let M : ℕ := ⌊R ^ 2⌋₊
  have hr2_le_M : rn ^ 2 ≤ M := (Nat.le_floor_iff (by positivity)).mpr hr2_le_R2
  have hM_ge4 : 4 ≤ M := (Nat.le_floor_iff (by positivity)).mpr (by norm_num; nlinarith)
  have hlogR2 : Real.log (R ^ 2) = 2 * Real.log R := by rw [Real.log_pow]; norm_num
  have hlog_rn2 : Real.log ((rn ^ 2 : ℕ) : ℝ) = 2 * Real.log r := by
    have h1 : ((rn ^ 2 : ℕ) : ℝ) = r ^ 2 := by push_cast; rw [hr_eq]
    rw [h1, Real.log_pow]; norm_num
  refine ⟨?_, ?_⟩
  · have hstep_klow {n : ℕ} (hn : n ∈ Finset.Icc (rn ^ 2) M) :
        c_low * ((n : ℝ))⁻¹ ≤ killedSrwProb 2 D n x y + killedSrwProb 2 D (n + 1) x y := by
      have hn1 : rn ^ 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn2 : (n : ℝ) ≤ R ^ 2 :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le (by positivity))
      have hmax_n : max 1 (intL1Dist x y) ≤ n := (Nat.le_self_pow (by omega) rn).trans hn1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hexp : Real.exp (-C) ≤ Real.exp (-C * (intL1Dist x y : ℝ) ^ 2 / (n : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hsq1 : (intL1Dist x y : ℝ) ^ 2 ≤ (rn ^ 2 : ℕ) := by
          push_cast; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hdu_le_rn) 2
        have h1 : (intL1Dist x y : ℝ) ^ 2 / (n : ℝ) ≤ 1 :=
          (div_le_one hn_pos).mpr (hsq1.trans (Nat.cast_le.mpr hn1))
        have h2 := mul_le_mul_of_nonneg_left h1 hC.le
        rw [neg_mul, neg_div]; linarith [mul_div_assoc C ((intL1Dist x y : ℝ) ^ 2) (n : ℝ)]
      have hkl := hklow hR x₀ hx hy hmax_n hn2
      rw [show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one] at hkl
      calc c_low * ((n : ℝ))⁻¹
          = (A / (n : ℝ)) * Real.exp (-C) := by dsimp [c_low]; ring
        _ ≤ A / (n : ℝ) * Real.exp (-C * (intL1Dist x y : ℝ) ^ 2 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ ≤ killedSrwProb 2 D n x y + killedSrwProb 2 D (n + 1) x y := hkl
    have hM1_log : 2 * Real.log R ≤ Real.log ((M + 1 : ℕ) : ℝ) := by
      have hgt : R ^ 2 < ((M + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one (R ^ 2)
      rw [← hlogR2]
      exact Real.log_le_log (by positivity) hgt.le
    have hlog_sum : 2 * Real.log (R / r) ≤ ∑ n ∈ Finset.Icc (rn ^ 2) M, ((n : ℝ))⁻¹ := by
      have h1 := log_sub_log_le_sum_Icc_inv (Nat.one_le_pow 2 rn hrn1) hr2_le_M
      rw [hlog_rn2] at h1
      rw [Real.log_div (by positivity) hr_pos.ne']
      linarith
    have hsum_green : c_low * ∑ n ∈ Finset.Icc (rn ^ 2) M, ((n : ℝ))⁻¹ ≤
        2 * killedGreen 2 D x y := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum fun n hn ↦ hstep_klow hn).trans
        (sum_Icc_killedSrwProb_add_succ_le (by omega) B.finite_toSet x y (rn ^ 2) M)
    linarith [mul_le_mul_of_nonneg_left hlog_sum (by positivity : 0 ≤ c_low)]
  · rw [killedGreen_def]
    refine (summable_killedSrwProb_of_finite 2 B.finite_toSet x y).tsum_le_of_sum_le fun s ↦ ?_
    let N : ℕ := max M (s.sup id)
    have hs_sub : s ⊆ Finset.range (N + 1) := fun n hn ↦
      Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Finset.le_sup (f := id) hn).trans (le_max_right _ _)))
    have hM_le_N : M ≤ N := le_max_left _ _
    have hr2_le_N : rn ^ 2 ≤ N := hr2_le_M.trans hM_le_N
    have hsplit : ∑ n ∈ Finset.range (N + 1), killedSrwProb 2 D n x y =
        killedSrwProb 2 D 0 x y + ∑ n ∈ Finset.Icc 1 (rn ^ 2), killedSrwProb 2 D n x y +
          ∑ n ∈ Finset.Icc (rn ^ 2 + 1) M, killedSrwProb 2 D n x y +
          ∑ n ∈ Finset.Icc (M + 1) N, killedSrwProb 2 D n x y := by
      have hrange : Finset.range (N + 1) =
          insert 0 ((Finset.Icc 1 (rn ^ 2) ∪ Finset.Icc (rn ^ 2 + 1) M) ∪
            Finset.Icc (M + 1) N) := by
        ext n
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]; omega
      rw [hrange, Finset.sum_insert (by simp),
        Finset.sum_union (Finset.disjoint_left.mpr fun n h1 h2 ↦ by
          simp only [Finset.mem_union, Finset.mem_Icc] at h1 h2; omega),
        Finset.sum_union (Finset.disjoint_left.mpr fun n h1 h2 ↦ by
          simp only [Finset.mem_Icc] at h1 h2; omega)]
      simp only [add_assoc]
    have hp0 : killedSrwProb 2 D 0 x y ≤ 1 :=
      (killedSrwProb_le_srwProb 2 D 0 x y).trans (srwProb_le_one 2 0 x y)
    have hnear_sum : ∑ n ∈ Finset.Icc 1 (rn ^ 2), killedSrwProb 2 D n x y ≤
        U₁ * (1 + 2 / U₂ ^ 2) := by
      by_cases hxy : x = y
      · subst hxy
        have hrn1' : rn = 1 := by simp [rn]
        rw [hrn1', Nat.one_pow, Finset.Icc_self, Finset.sum_singleton]
        have h1 := (killedSrwProb_le_srwProb 2 D 1 x x).trans (hgupp x x 1)
        simp only [Nat.max_self, Nat.cast_one, show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num,
          Real.rpow_one, div_one, intL1Dist_self, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, mul_zero, Real.exp_zero, mul_one] at h1
        exact h1.trans (le_mul_of_one_le_right hU₁.le
          (by linarith [show (0 : ℝ) ≤ 2 / U₂ ^ 2 by positivity]))
      · have hdu_pos : 1 ≤ intL1Dist x y :=
          Nat.pos_of_ne_zero fun h0 ↦ hxy (intL1Dist_eq_zero_iff.mp h0)
        have hr_eq_du : r = (intL1Dist x y : ℝ) := by
          rw [hr_eq]; congr 1; exact max_eq_right hdu_pos
        have hterm (n : ℕ) (hn : n ∈ Finset.Icc 1 (rn ^ 2)) :
            killedSrwProb 2 D n x y ≤ U₁ * (1 + 2 / U₂ ^ 2) / r ^ 2 := by
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
          have h1 := (killedSrwProb_le_srwProb 2 D n x y).trans (hgupp x y n)
          rw [max_eq_left hn1, ← hr_eq_du, show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num,
            Real.rpow_one] at h1
          let t : ℝ := r ^ 2 / (n : ℝ)
          have hexp_eq : U₁ / (n : ℝ) * Real.exp (-U₂ * r ^ 2 / (n : ℝ)) =
              (U₁ / r ^ 2) * (t ^ ((2 : ℝ) / 2) * Real.exp (-U₂ * t)) := by
            rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]; dsimp [t]
            field_simp [pow_ne_zero 2 hr_pos.ne']
          rw [hexp_eq] at h1
          have hfact : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
          exact h1.trans ((mul_le_mul_of_nonneg_left
            (hfact ▸ rpow_half_mul_exp_neg_le 2 hU₂ (by positivity)) (by positivity)).trans_eq
            (by ring))
        calc ∑ n ∈ Finset.Icc 1 (rn ^ 2), killedSrwProb 2 D n x y
            ≤ ∑ _n ∈ Finset.Icc 1 (rn ^ 2), U₁ * (1 + 2 / U₂ ^ 2) / r ^ 2 := Finset.sum_le_sum hterm
          _ = r ^ 2 * (U₁ * (1 + 2 / U₂ ^ 2) / r ^ 2) := by
              rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
                Nat.cast_pow, ← hr_eq]
          _ = U₁ * (1 + 2 / U₂ ^ 2) := by field_simp [pow_ne_zero 2 hr_pos.ne']
    have hmid_sum : ∑ n ∈ Finset.Icc (rn ^ 2 + 1) M, killedSrwProb 2 D n x y ≤
        c_up_log * Real.log (R / r) := by
      have hterm (n : ℕ) (hn : n ∈ Finset.Icc (rn ^ 2 + 1) M) :
          killedSrwProb 2 D n x y ≤ U₁ * ((n : ℝ))⁻¹ := by
        have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
        have h1 := (killedSrwProb_le_srwProb 2 D n x y).trans (hgupp x y n)
        rw [max_eq_left hn1, show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one] at h1
        have hexp1 : Real.exp (-U₂ * (intL1Dist x y : ℝ) ^ 2 / (n : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
            (by nlinarith [sq_nonneg (intL1Dist x y : ℝ)]) (Nat.cast_nonneg n))
        calc killedSrwProb 2 D n x y
            ≤ U₁ / (n : ℝ) * 1 := h1.trans (mul_le_mul_of_nonneg_left hexp1 (by positivity))
          _ = U₁ * ((n : ℝ))⁻¹ := by ring
      have hM_log : Real.log (M : ℝ) ≤ 2 * Real.log R := by
        rw [← hlogR2]
        exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.floor_le (by positivity))
      calc ∑ n ∈ Finset.Icc (rn ^ 2 + 1) M, killedSrwProb 2 D n x y
          ≤ U₁ * ∑ n ∈ Finset.Icc (rn ^ 2 + 1) M, ((n : ℝ))⁻¹ := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
        _ ≤ U₁ * (Real.log (M : ℝ) - Real.log ((rn ^ 2 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (sum_Icc_inv_le_log_sub_log (Nat.one_le_pow 2 rn hrn1) hr2_le_M) hU₁.le
        _ ≤ c_up_log * Real.log (R / r) := by
            rw [hlog_rn2, Real.log_div (by positivity) hr_pos.ne']
            have h1 : Real.log (M : ℝ) - 2 * Real.log r ≤ 2 * (Real.log R - Real.log r) := by
              linarith
            dsimp [c_up_log]
            linarith [mul_le_mul_of_nonneg_left h1 hU₁.le]
    have htail_sum : ∑ n ∈ Finset.Icc (M + 1) N, killedSrwProb 2 D n x y ≤ c_tail :=
      killedGreen_two_tail_sum_le hU₁ hU₂ hCe hce hR hgupp hexit x₀ x y N
    calc ∑ n ∈ s, killedSrwProb 2 D n x y
        ≤ ∑ n ∈ Finset.range (N + 1), killedSrwProb 2 D n x y :=
          Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ ↦ killedSrwProb_nonneg _ _ _ _ _
      _ = killedSrwProb 2 D 0 x y + ∑ n ∈ Finset.Icc 1 (rn ^ 2), killedSrwProb 2 D n x y +
            ∑ n ∈ Finset.Icc (rn ^ 2 + 1) M, killedSrwProb 2 D n x y +
            ∑ n ∈ Finset.Icc (M + 1) N, killedSrwProb 2 D n x y := hsplit
      _ ≤ 1 + U₁ * (1 + 2 / U₂ ^ 2) + c_up_log * Real.log (R / r) + c_tail :=
          add_le_add (add_le_add (add_le_add hp0 hnear_sum) hmid_sum) htail_sum
      _ = c_up_const + c_up_log * Real.log (R / r) := by dsimp [c_up_const]; ring

/-- **Uniform Green inequality for $d = 2$ under $2 r \le R$** (`\label{p:ugi}`,
`\label{eq:ugi2}`): there exist constants $G_1, G_2 > 0$ such that for all $R \ge 2$,
$x_0 \in \mathbb{Z}^2$, and $x, y \in B(x_0, R / 2)$ with $2 r \le R$ where
$r = \max\{1, d(x, y)\}$, $G_1 \log(R / r) \le g_{B(x_0, R)}(x, y) \le G_2 \log(R / r)$. -/
theorem exists_killedGreen_latticeBall_bounds_two_of_two_mul_le :
    ∃ G₁ > 0, ∃ G₂ > 0, ∀ ⦃R : ℝ⦄, 2 ≤ R → ∀ (x₀ : Fin 2 → ℤ) {x y : Fin 2 → ℤ},
      x ∈ latticeBall x₀ (R / 2) → y ∈ latticeBall x₀ (R / 2) →
      let r : ℝ := max 1 (intL1Dist x y)
      2 * r ≤ R →
      G₁ * Real.log (R / r) ≤ killedGreen 2 (latticeBall x₀ R : Set (Fin 2 → ℤ)) x y ∧
        killedGreen 2 (latticeBall x₀ R : Set (Fin 2 → ℤ)) x y ≤ G₂ * Real.log (R / r) := by
  obtain ⟨c_low, c_up_log, c_up_const, hc_low, hc_up_log, hc_up_const, hcore⟩ :=
    exists_killedGreen_two_core
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨c_low, hc_low, c_up_const / Real.log 2 + c_up_log, by positivity,
    fun {R} hR x₀ {x y} hx hy hr2 ↦ ?_⟩
  let r : ℝ := max 1 (intL1Dist x y)
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlog_ge : Real.log 2 ≤ Real.log (R / r) :=
    Real.log_le_log zero_lt_two ((le_div_iff₀ hr_pos).mpr (by linarith))
  obtain ⟨hlow, hupp⟩ := hcore hR x₀ hx hy
  refine ⟨hlow, hupp.trans ?_⟩
  have h1 : c_up_const ≤ (c_up_const / Real.log 2) * Real.log (R / r) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
    linarith [mul_le_mul_of_nonneg_left hlog_ge hc_up_const.le]
  linarith [show (c_up_const / Real.log 2 + c_up_log) * Real.log (R / r) =
    (c_up_const / Real.log 2) * Real.log (R / r) + c_up_log * Real.log (R / r) by ring]

/-- **Refutation of `\label{eq:ugi2}` at $r = R$**: without the condition $2 r \le R$, taking
$R = 2$, $x_0 = 0$, $x = (-1, 0)$, and $y = (1, 0)$ gives $x, y \in B(0, 1)$ and
$r = d(x, y) = 2 = R$, so $\log(R / r) = \log 1 = 0$ while
$g_{B(0, 2)}(x, y) \ge p_2^{B(0, 2)}(x, y) = 1 / 16 > 0$. -/
theorem not_forall_ugi2_at_eq_radius :
    ¬ ∃ G₁ > 0, ∃ G₂ > 0, ∀ ⦃R : ℝ⦄, 2 ≤ R → ∀ (x₀ : Fin 2 → ℤ) {x y : Fin 2 → ℤ},
      x ∈ latticeBall x₀ (R / 2) → y ∈ latticeBall x₀ (R / 2) →
      let r : ℝ := max 1 (intL1Dist x y)
      G₁ * Real.log (R / r) ≤ killedGreen 2 (latticeBall x₀ R : Set (Fin 2 → ℤ)) x y ∧
        killedGreen 2 (latticeBall x₀ R : Set (Fin 2 → ℤ)) x y ≤ G₂ * Real.log (R / r) := by
  rintro ⟨_, _, G₂, _, hbound⟩
  let x : Fin 2 → ℤ := ![-1, 0]
  let y : Fin 2 → ℤ := ![1, 0]
  let B : Finset (Fin 2 → ℤ) := latticeBall 0 2
  have hx_half : x ∈ latticeBall (0 : Fin 2 → ℤ) ((2 : ℝ) / 2) := by
    rw [mem_latticeBall, intL1Dist_zero_right, intL1Norm_def, Fin.sum_univ_two]; dsimp [x]; norm_num
  have hy_half : y ∈ latticeBall (0 : Fin 2 → ℤ) ((2 : ℝ) / 2) := by
    rw [mem_latticeBall, intL1Dist_zero_right, intL1Norm_def, Fin.sum_univ_two]; dsimp [y]; norm_num
  have hxy_dist : intL1Dist x y = 2 := by
    rw [intL1Dist_def, intL1Norm_def, Fin.sum_univ_two]; dsimp [x, y]
  have hr_eq : (max 1 (intL1Dist x y) : ℝ) = 2 := by rw [hxy_dist]; norm_num
  have hupp := (hbound le_rfl 0 hx_half hy_half).2
  rw [hr_eq, div_self (by norm_num), Real.log_one, mul_zero] at hupp
  let z : Fin 2 → ℤ := 0
  have hz_B : z ∈ B := self_mem_latticeBall 0 (by norm_num)
  have hx_B : x ∈ B := latticeBall_mono 0 (by norm_num) hx_half
  have hy_B : y ∈ B := latticeBall_mono 0 (by norm_num) hy_half
  have hadj1 : (SimpleGraph.latticeGraph 2).Adj x z := by
    rw [latticeGraph_eq_intLatticeGraph, SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one,
      intL1Dist_zero_right, intL1Norm_def, Fin.sum_univ_two]; dsimp [x]
  have hadj2 : (SimpleGraph.latticeGraph 2).Adj z y := by
    rw [latticeGraph_eq_intLatticeGraph, SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one,
      intL1Dist_zero_left, intL1Norm_def, Fin.sum_univ_two]; dsimp [y]
  have h2_split : killedSrwProb 2 (B : Set (Fin 2 → ℤ)) (1 + 1) x y =
      ∑ w ∈ B, killedSrwProb 2 (B : Set (Fin 2 → ℤ)) 1 x w *
        killedSrwProb 2 (B : Set (Fin 2 → ℤ)) 1 w y :=
    killedSrwProb_add_eq_sum 2 B 1 1 x y
  have hp2_ge : (1 / 16 : ℝ) ≤ killedSrwProb 2 (B : Set (Fin 2 → ℤ)) 2 x y := by
    have h2_eq : killedSrwProb 2 (B : Set (Fin 2 → ℤ)) 2 x y =
        killedSrwProb 2 (B : Set (Fin 2 → ℤ)) (1 + 1) x y := rfl
    rw [h2_eq, h2_split]
    refine (Finset.single_le_sum (fun w _ ↦ mul_nonneg (killedSrwProb_nonneg _ _ _ _ _)
      (killedSrwProb_nonneg _ _ _ _ _)) hz_B).trans' ?_
    classical
    rw [killedSrwProb_one, ite_eq_left ⟨hx_B, hz_B⟩, srwProb_one, ite_eq_left hadj1,
      killedSrwProb_one, ite_eq_left ⟨hz_B, hy_B⟩, srwProb_one, ite_eq_left hadj2]
    norm_num
  have hgreen_ge : (1 / 16 : ℝ) ≤ killedGreen 2 (B : Set (Fin 2 → ℤ)) x y := by
    rw [killedGreen_def]
    exact hp2_ge.trans ((summable_killedSrwProb_of_finite 2 B.finite_toSet x y).le_tsum 2
      fun _ _ ↦ killedSrwProb_nonneg _ _ _ _ _)
  linarith

/-- **Uniform $\log(2 R / r)$ Green inequality for $d = 2$**: replacing $\log(R / r)$ by
$\log(2 R / r)$ yields a two-sided Green function estimate valid for all $R \ge 2$,
$x_0 \in \mathbb{Z}^2$, and $x, y \in B(x_0, R / 2)$ without restricting $2 r \le R$. -/
theorem exists_killedGreen_latticeBall_bounds_two :
    ∃ G₁ > 0, ∃ G₂ > 0, ∀ ⦃R : ℝ⦄, 2 ≤ R → ∀ (x₀ : Fin 2 → ℤ) {x y : Fin 2 → ℤ},
      x ∈ latticeBall x₀ (R / 2) → y ∈ latticeBall x₀ (R / 2) →
      let r : ℝ := max 1 (intL1Dist x y)
      G₁ * Real.log (2 * R / r) ≤ killedGreen 2 (latticeBall x₀ R : Set (Fin 2 → ℤ)) x y ∧
        killedGreen 2 (latticeBall x₀ R : Set (Fin 2 → ℤ)) x y ≤ G₂ * Real.log (2 * R / r) := by
  obtain ⟨A, hA, C, hC, hklow⟩ := exists_killedSrwProb_gaussian_lower (by omega : 1 ≤ 2)
  obtain ⟨c_low, c_up_log, c_up_const, hc_low, hc_up_log, hc_up_const, hcore⟩ :=
    exists_killedGreen_two_core
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let c_pt_small : ℝ := ((1 / 1352) * (A * Real.exp (-C))) / Real.log 4
  let K₀ : ℝ :=
    (((2 : ℝ) ^ (-(2 : ℤ)) * (2 : ℝ) ^ (-(2 : ℤ)) * (A * Real.exp (-25 * C))) ^ 5 *
      (A * Real.exp (-25 * C)) / 64)
  let c_pt_large : ℝ := ((3 / 28) * K₀) / Real.log 4
  have hK₀_pos : 0 < K₀ := by dsimp [K₀]; positivity
  have hc_pt_small_pos : 0 < c_pt_small := by dsimp [c_pt_small]; positivity
  have hc_pt_large_pos : 0 < c_pt_large := by dsimp [c_pt_large]; positivity
  let G₁ : ℝ := min (c_low / 2) (min c_pt_small c_pt_large)
  let G₂ : ℝ := c_up_const / Real.log 2 + c_up_log
  refine ⟨G₁, lt_min (by positivity) (lt_min hc_pt_small_pos hc_pt_large_pos), G₂, by positivity,
    fun {R} hR x₀ {x y} hx hy ↦ ?_⟩
  intro r
  let B : Finset (Fin 2 → ℤ) := latticeBall x₀ R
  let D : Set (Fin 2 → ℤ) := (B : Set (Fin 2 → ℤ))
  let rn : ℕ := max 1 (intL1Dist x y)
  have hrn1 : 1 ≤ rn := le_max_left 1 _
  have hr_eq : r = (rn : ℝ) := by dsimp [r, rn]; rw [Nat.cast_max, Nat.cast_one]
  have hr_pos : 0 < r := hr_eq ▸ Nat.cast_pos.mpr hrn1
  have hr_le_R : r ≤ R := by dsimp [r]; exact max_one_intL1Dist_le_of_mem_half_ball hR hx hy
  have hlog2R_ge : Real.log 2 ≤ Real.log (2 * R / r) :=
    Real.log_le_log zero_lt_two ((le_div_iff₀ hr_pos).mpr (by linarith))
  obtain ⟨hlow_core, hupp_core⟩ := hcore hR x₀ hx hy
  refine ⟨?_, ?_⟩
  · by_cases h2r : 2 * r ≤ R
    · have hlog_double : Real.log (2 * R / r) ≤ 2 * Real.log (R / r) := by
        have h1 : Real.log (2 * R / r) = Real.log 2 + Real.log (R / r) := by
          rw [mul_div_assoc, Real.log_mul two_ne_zero (div_ne_zero (by positivity) hr_pos.ne')]
        have h2 : Real.log 2 ≤ Real.log (R / r) :=
          Real.log_le_log zero_lt_two ((le_div_iff₀ hr_pos).mpr (by linarith))
        linarith
      calc G₁ * Real.log (2 * R / r)
          ≤ (c_low / 2) * Real.log (2 * R / r) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
        _ ≤ (c_low / 2) * (2 * Real.log (R / r)) :=
            mul_le_mul_of_nonneg_left hlog_double (by positivity)
        _ = c_low * Real.log (R / r) := by ring
        _ ≤ killedGreen 2 D x y := hlow_core
    · push Not at h2r
      have hlog_le4 : Real.log (2 * R / r) ≤ Real.log 4 :=
        Real.log_le_log (by positivity) ((div_le_iff₀ hr_pos).mpr (by linarith))
      by_cases hR26 : R ≤ 26
      · have hr2_le_R2 : ((rn ^ 2 : ℕ) : ℝ) ≤ R ^ 2 := by
          push_cast; rw [← hr_eq]; exact pow_le_pow_left₀ hr_pos.le hr_le_R 2
        have hmax_n : max 1 (intL1Dist x y) ≤ rn ^ 2 := Nat.le_self_pow (by omega) rn
        have hkl := hklow hR x₀ hx hy hmax_n hr2_le_R2
        have hrn2_eq : ((rn ^ 2 : ℕ) : ℝ) = r ^ 2 := by push_cast; rw [hr_eq]
        rw [show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one, hrn2_eq] at hkl
        have hexp : Real.exp (-C) ≤ Real.exp (-C * (intL1Dist x y : ℝ) ^ 2 / r ^ 2) := by
          refine Real.exp_le_exp.mpr ?_
          have hsq : (intL1Dist x y : ℝ) ^ 2 ≤ r ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (hr_eq ▸ Nat.cast_le.mpr (le_max_right 1 _)) 2
          have h1 : (intL1Dist x y : ℝ) ^ 2 / r ^ 2 ≤ 1 :=
            (div_le_one (sq_pos_of_pos hr_pos)).mpr hsq
          have h2 := mul_le_mul_of_nonneg_left h1 hC.le
          rw [neg_mul, neg_div]; linarith [mul_div_assoc C ((intL1Dist x y : ℝ) ^ 2) (r ^ 2)]
        have hsum2 : killedSrwProb 2 D (rn ^ 2) x y + killedSrwProb 2 D (rn ^ 2 + 1) x y ≤
            2 * killedGreen 2 D x y := by
          dsimp [D]
          have h1 :=
            sum_Icc_killedSrwProb_add_succ_le (by omega) B.finite_toSet x y (rn ^ 2) (rn ^ 2)
          rw [Finset.Icc_self, Finset.sum_singleton] at h1
          exact h1
        have hdiv_r2 : (A * Real.exp (-C)) / 676 ≤
            A / r ^ 2 * Real.exp (-C * (intL1Dist x y : ℝ) ^ 2 / r ^ 2) :=
          calc (A * Real.exp (-C)) / 676
              ≤ (A * Real.exp (-C)) / r ^ 2 :=
                div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hr_pos) (by nlinarith)
            _ = (A / r ^ 2) * Real.exp (-C) := by ring
            _ ≤ A / r ^ 2 * Real.exp (-C * (intL1Dist x y : ℝ) ^ 2 / r ^ 2) :=
                mul_le_mul_of_nonneg_left hexp (by positivity)
        calc G₁ * Real.log (2 * R / r)
            ≤ c_pt_small * Real.log (2 * R / r) :=
              mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
          _ ≤ c_pt_small * Real.log 4 := mul_le_mul_of_nonneg_left hlog_le4 hc_pt_small_pos.le
          _ = (1 / 1352) * (A * Real.exp (-C)) := by
              dsimp [c_pt_small]; field_simp [hlog4_pos.ne']
          _ ≤ killedGreen 2 D x y := by
              dsimp [D, B] at hsum2 ⊢; linarith [hdiv_r2, hkl, hsum2]
      · push Not at hR26
        have hsum_range : ∑ n ∈ Finset.Icc (rn ^ 2) (4 * rn ^ 2),
            ∑ j ∈ Finset.range 7, killedSrwProb 2 D (n + j) x y ≤ 7 * killedGreen 2 D x y := by
          rw [Finset.sum_comm]
          have hterm (j : ℕ) : ∑ n ∈ Finset.Icc (rn ^ 2) (4 * rn ^ 2),
              killedSrwProb 2 D (n + j) x y ≤ killedGreen 2 D x y := by
            have hshift : ∑ n ∈ Finset.Icc (rn ^ 2) (4 * rn ^ 2),
                killedSrwProb 2 D (n + j) x y =
                ∑ m ∈ Finset.Icc (rn ^ 2 + j) (4 * rn ^ 2 + j), killedSrwProb 2 D m x y := by
              refine Finset.sum_nbij (· + j)
                (fun n hn ↦ by
                  have := Finset.mem_Icc.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
                (fun _ _ _ _ h ↦ Nat.add_right_cancel h)
                (fun m hm ↦ ⟨m - j,
                  by have := Finset.mem_Icc.mp hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
                  by dsimp only; have := Finset.mem_Icc.mp hm; omega⟩)
                (fun _ _ ↦ rfl)
            rw [hshift, killedGreen_def]
            exact (summable_killedSrwProb_of_finite 2 B.finite_toSet x y).sum_le_tsum
              (Finset.Icc (rn ^ 2 + j) (4 * rn ^ 2 + j))
              (fun _ _ ↦ killedSrwProb_nonneg 2 D _ x y)
          calc ∑ j ∈ Finset.range 7,
                ∑ n ∈ Finset.Icc (rn ^ 2) (4 * rn ^ 2), killedSrwProb 2 D (n + j) x y
              ≤ ∑ _j ∈ Finset.range 7, killedGreen 2 D x y := Finset.sum_le_sum fun j _ ↦ hterm j
            _ = 7 * killedGreen 2 D x y := by rw [Finset.sum_const, Finset.card_range]; norm_num
        have hstep_tube (n : ℕ) (hn : n ∈ Finset.Icc (rn ^ 2) (4 * rn ^ 2)) :
            K₀ / R ^ 2 ≤ ∑ j ∈ Finset.range 7, killedSrwProb 2 D (n + j) x y := by
          have hn1 : ((rn ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1
          have hn2 : (n : ℝ) ≤ ((4 * rn ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2
          have hrn_sq_eq : ((rn ^ 2 : ℕ) : ℝ) = r ^ 2 := by push_cast; rw [hr_eq]
          have h4rn_sq_eq : ((4 * rn ^ 2 : ℕ) : ℝ) = 4 * r ^ 2 := by push_cast; rw [hr_eq]
          have hn_low : R ^ 2 / 4 ≤ (n : ℝ) := by nlinarith
          have hn_high : (n : ℝ) ≤ 4 * R ^ 2 := by nlinarith
          have h7 := killedSrwProb_sum_seven_ge_of_four_sq (by omega : 1 ≤ 2) hA hC hklow
            hR26.le x₀ hx hy hn_low hn_high
          simpa only [Nat.cast_ofNat] using h7
        have hcard_ge : (3 / 4) * R ^ 2 ≤ (#(Finset.Icc (rn ^ 2) (4 * rn ^ 2)) : ℝ) := by
          rw [Nat.card_Icc]
          have h1 : 3 * rn ^ 2 ≤ 4 * rn ^ 2 + 1 - rn ^ 2 := by omega
          have h2 : ((3 * rn ^ 2 : ℕ) : ℝ) = 3 * r ^ 2 := by push_cast; rw [hr_eq]
          have h3 : (3 * rn ^ 2 : ℝ) ≤ ((4 * rn ^ 2 + 1 - rn ^ 2 : ℕ) : ℝ) := by
            exact_mod_cast h1
          nlinarith
        have hR2_ne : R ^ 2 ≠ 0 := pow_ne_zero 2 (by positivity)
        calc G₁ * Real.log (2 * R / r)
            ≤ c_pt_large * Real.log (2 * R / r) :=
              mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
          _ ≤ c_pt_large * Real.log 4 := mul_le_mul_of_nonneg_left hlog_le4 hc_pt_large_pos.le
          _ = (3 / 28) * K₀ := by dsimp [c_pt_large]; field_simp [hlog4_pos.ne']
          _ = (1 / 7) * (((3 / 4) * R ^ 2) * (K₀ / R ^ 2)) := by field_simp [hR2_ne]; ring
          _ ≤ killedGreen 2 D x y := by
              have h1 : ((3 / 4) * R ^ 2) * (K₀ / R ^ 2) ≤ 7 * killedGreen 2 D x y :=
                calc ((3 / 4) * R ^ 2) * (K₀ / R ^ 2)
                    ≤ (#(Finset.Icc (rn ^ 2) (4 * rn ^ 2)) : ℝ) * (K₀ / R ^ 2) :=
                      mul_le_mul_of_nonneg_right hcard_ge (by positivity)
                  _ = ∑ _n ∈ Finset.Icc (rn ^ 2) (4 * rn ^ 2), (K₀ / R ^ 2) := by
                      rw [Finset.sum_const, nsmul_eq_mul]
                  _ ≤ ∑ n ∈ Finset.Icc (rn ^ 2) (4 * rn ^ 2),
                        ∑ j ∈ Finset.range 7, killedSrwProb 2 D (n + j) x y :=
                      Finset.sum_le_sum hstep_tube
                  _ ≤ 7 * killedGreen 2 D x y := hsum_range
              linarith
  · have hlog_mono : Real.log (R / r) ≤ Real.log (2 * R / r) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hr_pos.le)
    have h1 : c_up_const ≤ (c_up_const / Real.log 2) * Real.log (2 * R / r) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      linarith [mul_le_mul_of_nonneg_left hlog2R_ge hc_up_const.le]
    have h2 : c_up_log * Real.log (R / r) ≤ c_up_log * Real.log (2 * R / r) :=
      mul_le_mul_of_nonneg_left hlog_mono hc_up_log.le
    calc killedGreen 2 D x y
        ≤ c_up_const + c_up_log * Real.log (R / r) := hupp_core
      _ ≤ (c_up_const / Real.log 2) * Real.log (2 * R / r) +
            c_up_log * Real.log (2 * R / r) := add_le_add h1 h2
      _ = G₂ * Real.log (2 * R / r) := by dsimp [G₂]; ring

end GreenDimTwo

/-! ### 2. Quarter-Ball Green Ratio Comparison (`\label{eq:gh}`) -/

section QuarterBallRatio

/-- **Counterexample to line 396 (`R / 4 ≤ d(x₁, y)`)**: for $d = 2$, $R = 32.8 > 32$, $x_0 = 0$,
$x_1 = (8, 0) \in B(0, R / 4)$, and $y = (16, 0) \in \partial_i B(0, R / 2)$, one has
$d(x_1, y) = 8 < 8.2 = R / 4$. -/
theorem not_forall_quarterBall_dist_ge_quarter_radius :
    ¬ ∀ {d : ℕ}, 2 ≤ d → ∀ {R : ℝ}, 32 < R → ∀ (x₀ x₁ y : Fin d → ℤ),
      x₁ ∈ latticeBall x₀ (R / 4) → y ∈ finsetIntBoundary (latticeBall x₀ (R / 2)) →
      R / 4 ≤ (intL1Dist x₁ y : ℝ) := by
  intro hall
  let R : ℝ := 164 / 5
  let x₁ : Fin 2 → ℤ := ![8, 0]
  let y : Fin 2 → ℤ := ![16, 0]
  let w : Fin 2 → ℤ := ![17, 0]
  have hx₁ : x₁ ∈ latticeBall (0 : Fin 2 → ℤ) (R / 4) := by
    rw [mem_latticeBall, intL1Dist_zero_right, intL1Norm_def, Fin.sum_univ_two]
    dsimp [x₁, R]; norm_num
  have hy_in : y ∈ latticeBall (0 : Fin 2 → ℤ) (R / 2) := by
    rw [mem_latticeBall, intL1Dist_zero_right, intL1Norm_def, Fin.sum_univ_two]
    dsimp [y, R]; norm_num
  have hw_not : w ∉ latticeBall (0 : Fin 2 → ℤ) (R / 2) := by
    rw [mem_latticeBall, intL1Dist_zero_right, intL1Norm_def, Fin.sum_univ_two]
    dsimp [w, R]; norm_num
  have hadj : (SimpleGraph.latticeGraph 2).Adj w y := by
    rw [latticeGraph_eq_intLatticeGraph, SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one,
      intL1Dist_def, intL1Norm_def, Fin.sum_univ_two]
    dsimp [w, y]
  have hy_bdry : y ∈ finsetIntBoundary (latticeBall (0 : Fin 2 → ℤ) (R / 2)) :=
    mem_finsetIntBoundary.mpr ⟨hy_in, w, hw_not, hadj⟩
  have hbound := hall (by omega : 2 ≤ 2) (by dsimp [R]; norm_num : 32 < R) 0 x₁ y hx₁ hy_bdry
  have hdist : (intL1Dist x₁ y : ℝ) = 8 := by
    rw [intL1Dist_def, intL1Norm_def, Fin.sum_univ_two]; dsimp [x₁, y]
  rw [hdist] at hbound
  dsimp [R] at hbound; norm_num at hbound

/-- **Counterexample to the inverted Green ratio in `\label{eq:gh}` (line 398)**: taking
$x_1 = x_2 = 0 \in B(0, R / 4)$ and $y = (17, 0) \in \partial_i B(0, 34 / 2)$ in $d = 2$ ($R = 34$),
$g_B(0, y) > 0$, so $g_B(x_1, y) \le (3^{d - 2} G_1 / G_2) g_B(x_2, y)$ fails whenever
$3^{d - 2} G_1 < G_2$. -/
theorem not_forall_inv_ratio_quarterBall_green :
    ¬ ∀ {d : ℕ}, 2 ≤ d → ∀ (G₁ G₂ : ℝ), 0 < G₁ → 0 < G₂ → 3 ^ (d - 2) * G₁ < G₂ →
      ∀ ⦃R : ℝ⦄, 32 < R → ∀ (x₀ : Fin d → ℤ) {x₁ x₂ y : Fin d → ℤ},
        x₁ ∈ latticeBall x₀ (R / 4) → x₂ ∈ latticeBall x₀ (R / 4) →
        y ∈ finsetIntBoundary (latticeBall x₀ (R / 2)) →
        killedGreen d (latticeBall x₀ R : Set (Fin d → ℤ)) x₁ y ≤
          (3 ^ (d - 2) * G₁ / G₂) *
            killedGreen d (latticeBall x₀ R : Set (Fin d → ℤ)) x₂ y := by
  intro hall
  let B : Finset (Fin 2 → ℤ) := latticeBall (0 : Fin 2 → ℤ) 34
  let y : Fin 2 → ℤ := ![17, 0]
  let w : Fin 2 → ℤ := ![18, 0]
  have hx₀ : (0 : Fin 2 → ℤ) ∈ latticeBall (0 : Fin 2 → ℤ) ((34 : ℝ) / 4) :=
    self_mem_latticeBall 0 (by norm_num)
  have hy_in : y ∈ latticeBall (0 : Fin 2 → ℤ) ((34 : ℝ) / 2) := by
    rw [mem_latticeBall, intL1Dist_zero_right, intL1Norm_def, Fin.sum_univ_two]; dsimp [y]; norm_num
  have hw_not : w ∉ latticeBall (0 : Fin 2 → ℤ) ((34 : ℝ) / 2) := by
    rw [mem_latticeBall, intL1Dist_zero_right, intL1Norm_def, Fin.sum_univ_two]; dsimp [w]; norm_num
  have hadj : (SimpleGraph.latticeGraph 2).Adj w y := by
    rw [latticeGraph_eq_intLatticeGraph, SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one,
      intL1Dist_def, intL1Norm_def, Fin.sum_univ_two]
    dsimp [w, y]
  have hy_bdry : y ∈ finsetIntBoundary (latticeBall (0 : Fin 2 → ℤ) ((34 : ℝ) / 2)) :=
    mem_finsetIntBoundary.mpr ⟨hy_in, w, hw_not, hadj⟩
  have hratio := hall (by omega : 2 ≤ 2) 1 2 zero_lt_one zero_lt_two (by norm_num)
    (by norm_num : (32 : ℝ) < 34) 0 hx₀ hx₀ hy_bdry
  have hy_half : y ∈ latticeBall (0 : Fin 2 → ℤ) ((34 : ℝ) / 2) := hy_in
  have hmax_le : max 1 (intL1Dist 0 y) ≤ 17 := by
    rw [intL1Dist_zero_left, intL1Norm_def, Fin.sum_univ_two]; dsimp [y]; decide
  have hpos_step := killedSrwProb_add_succ_ge_of_mem_half_latticeBall 2 (by norm_num : (2 : ℝ) ≤ 34)
    (self_mem_latticeBall 0 (by norm_num)) hy_half hmax_le
  have hsum2 : killedSrwProb 2 (B : Set (Fin 2 → ℤ)) 17 0 y +
      killedSrwProb 2 (B : Set (Fin 2 → ℤ)) 18 0 y ≤
      2 * killedGreen 2 (B : Set (Fin 2 → ℤ)) 0 y := by
    have h1 := sum_Icc_killedSrwProb_add_succ_le (by omega) B.finite_toSet 0 y 17 17
    rw [Finset.Icc_self, Finset.sum_singleton] at h1; exact h1
  have hgreen_pos : 0 < killedGreen 2 (B : Set (Fin 2 → ℤ)) 0 y := by
    have hpow : (0 : ℝ) < (2 * (2 : ℕ)) ^ (-((17 + 1 : ℕ) : ℤ)) := by positivity
    dsimp [B] at hsum2 ⊢; linarith
  dsimp [B] at hgreen_pos; norm_num at hratio; linarith

/-- **Green function ratio comparison on quarter-balls (`\label{eq:gh}`)**: for every dimension
$d \ge 2$, there exists a scale-invariant constant $C > 0$ such that for all $R > 32$,
$x_0 \in \mathbb{Z}^d$, $x_1, x_2 \in B(x_0, R / 4)$, and $y \in \partial_i B(x_0, R / 2)$,
$g_{B(x_0, R)}(x_1, y) \le C \, g_{B(x_0, R)}(x_2, y)$. -/
theorem exists_killedGreen_quarterBall_ratio {d : ℕ} (hd : 2 ≤ d) :
    ∃ C > 0, ∀ ⦃R : ℝ⦄, 32 < R → ∀ (x₀ : Fin d → ℤ) {x₁ x₂ y : Fin d → ℤ},
      x₁ ∈ latticeBall x₀ (R / 4) → x₂ ∈ latticeBall x₀ (R / 4) →
      y ∈ finsetIntBoundary (latticeBall x₀ (R / 2)) →
      killedGreen d (latticeBall x₀ R : Set (Fin d → ℤ)) x₁ y ≤
        C * killedGreen d (latticeBall x₀ R : Set (Fin d → ℤ)) x₂ y := by
  have hy_props {R : ℝ} (hR : 32 < R) (x₀ : Fin d → ℤ) {x₁ x₂ y : Fin d → ℤ}
      (hx₁ : x₁ ∈ latticeBall x₀ (R / 4)) (hx₂ : x₂ ∈ latticeBall x₀ (R / 4))
      (hy : y ∈ finsetIntBoundary (latticeBall x₀ (R / 2))) :
      x₁ ∈ latticeBall x₀ (R / 2) ∧ x₂ ∈ latticeBall x₀ (R / 2) ∧
        y ∈ latticeBall x₀ (R / 2) ∧
        R / 8 ≤ (max 1 (intL1Dist x₁ y) : ℝ) ∧
        (max 1 (intL1Dist x₂ y) : ℝ) ≤ 3 * R / 4 := by
    rw [mem_finsetIntBoundary] at hy
    obtain ⟨hy_half, w, hw_not, hadj⟩ := hy
    have hx₁_half : x₁ ∈ latticeBall x₀ (R / 2) := latticeBall_mono x₀ (by linarith) hx₁
    have hx₂_half : x₂ ∈ latticeBall x₀ (R / 2) := latticeBall_mono x₀ (by linarith) hx₂
    have hw_gt : R / 2 < (intL1Dist w x₀ : ℝ) := not_le.mp (hw_not ∘ mem_latticeBall.mpr)
    have hwy : intL1Dist y w = 1 := by
      rw [← SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one,
        ← latticeGraph_eq_intLatticeGraph]
      exact hadj.symm
    have hy_gt : R / 2 - 1 < (intL1Dist y x₀ : ℝ) := by
      have htri : (intL1Dist w x₀ : ℝ) ≤ (intL1Dist w y : ℝ) + (intL1Dist y x₀ : ℝ) := by
        exact_mod_cast intL1Dist_triangle w y x₀
      rw [intL1Dist_comm w y, hwy, Nat.cast_one] at htri; linarith
    have hd₁_ge : R / 8 ≤ (intL1Dist x₁ y : ℝ) := by
      have htri : (intL1Dist y x₀ : ℝ) ≤ (intL1Dist y x₁ : ℝ) + (intL1Dist x₁ x₀ : ℝ) := by
        exact_mod_cast intL1Dist_triangle y x₁ x₀
      rw [intL1Dist_comm y x₁] at htri
      linarith [mem_latticeBall.mp hx₁]
    have hd₂_le : (intL1Dist x₂ y : ℝ) ≤ 3 * R / 4 := by
      have htri : (intL1Dist x₂ y : ℝ) ≤ (intL1Dist x₂ x₀ : ℝ) + (intL1Dist y x₀ : ℝ) := by
        rw [intL1Dist_comm y x₀]; exact_mod_cast intL1Dist_triangle x₂ x₀ y
      linarith [mem_latticeBall.mp hx₂, mem_latticeBall.mp hy_half]
    have hr₁_ge : R / 8 ≤ (max 1 (intL1Dist x₁ y) : ℝ) := hd₁_ge.trans (le_max_right _ _)
    have hr₂_le : (max 1 (intL1Dist x₂ y) : ℝ) ≤ 3 * R / 4 := max_le (by linarith) hd₂_le
    exact ⟨hx₁_half, hx₂_half, hy_half, hr₁_ge, hr₂_le⟩
  rcases eq_or_lt_of_le hd with rfl | hd3
  · obtain ⟨G₁, hG₁, G₂, hG₂, hb2⟩ := exists_killedGreen_latticeBall_bounds_two
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    refine ⟨4 * G₂ / G₁, by positivity, fun {R} hR x₀ {x₁ x₂ y} hx₁ hx₂ hy ↦ ?_⟩
    obtain ⟨hx₁_h, hx₂_h, hy_h, hr₁_ge, hr₂_le⟩ := hy_props hR x₀ hx₁ hx₂ hy
    have hR2 : 2 ≤ R := by linarith
    let r₁ : ℝ := max 1 (intL1Dist x₁ y)
    let r₂ : ℝ := max 1 (intL1Dist x₂ y)
    have hr₁_pos : 0 < r₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hr₂_pos : 0 < r₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hupp := (hb2 hR2 x₀ hx₁_h hy_h).2
    have hlow := (hb2 hR2 x₀ hx₂_h hy_h).1
    have hlog_ub : Real.log (2 * R / r₁) ≤ 4 * Real.log 2 := by
      have h1 : 2 * R / r₁ ≤ 2 ^ 4 := by
        rw [div_le_iff₀ hr₁_pos]; dsimp [r₁]; linarith
      calc Real.log (2 * R / r₁) ≤ Real.log ((2 : ℝ) ^ 4) := Real.log_le_log (by positivity) h1
        _ = 4 * Real.log 2 := by rw [Real.log_pow]; ring
    have hlog_lb : Real.log 2 ≤ Real.log (2 * R / r₂) := by
      have h1 : 2 ≤ 2 * R / r₂ := by
        rw [le_div_iff₀ hr₂_pos]; dsimp [r₂]; linarith
      exact Real.log_le_log zero_lt_two h1
    calc killedGreen 2 (latticeBall x₀ R : Set (Fin 2 → ℤ)) x₁ y
        ≤ G₂ * Real.log (2 * R / r₁) := hupp
      _ ≤ G₂ * (4 * Real.log 2) := mul_le_mul_of_nonneg_left hlog_ub hG₂.le
      _ ≤ G₂ * (4 * Real.log (2 * R / r₂)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_lb (by norm_num)) hG₂.le
      _ = (4 * G₂ / G₁) * (G₁ * Real.log (2 * R / r₂)) := by field_simp [hG₁.ne']
      _ ≤ (4 * G₂ / G₁) * killedGreen 2 (latticeBall x₀ R : Set (Fin 2 → ℤ)) x₂ y :=
          mul_le_mul_of_nonneg_left hlow (by positivity)
  · obtain ⟨G₁, hG₁, G₂, hG₂, hbd⟩ := exists_killedGreen_latticeBall_bounds_ge_three hd3
    refine ⟨(6 : ℝ) ^ (d - 2) * G₂ / G₁, by positivity, fun {R} hR x₀ {x₁ x₂ y} hx₁ hx₂ hy ↦ ?_⟩
    obtain ⟨hx₁_h, hx₂_h, hy_h, hr₁_ge, hr₂_le⟩ := hy_props hR x₀ hx₁ hx₂ hy
    have hR2 : 2 ≤ R := by linarith
    let r₁ : ℝ := max 1 (intL1Dist x₁ y)
    let r₂ : ℝ := max 1 (intL1Dist x₂ y)
    have hr₁_pos : 0 < r₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hr₂_pos : 0 < r₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hr₂_6r₁ : r₂ ≤ 6 * r₁ := by dsimp [r₁, r₂]; linarith
    have hupp := (hbd hR2 x₀ hx₁_h hy_h).2
    have hlow := (hbd hR2 x₀ hx₂_h hy_h).1
    have hpow_le : r₂ ^ (d - 2) ≤ (6 : ℝ) ^ (d - 2) * r₁ ^ (d - 2) :=
      (pow_le_pow_left₀ hr₂_pos.le hr₂_6r₁ (d - 2)).trans_eq (mul_pow 6 r₁ (d - 2))
    calc killedGreen d (latticeBall x₀ R : Set (Fin d → ℤ)) x₁ y
        ≤ G₂ / r₁ ^ (d - 2) := hupp
      _ = ((6 : ℝ) ^ (d - 2) * G₂ / G₁) * (G₁ / ((6 : ℝ) ^ (d - 2) * r₁ ^ (d - 2))) := by
          field_simp [hG₁.ne', pow_ne_zero (d - 2) (by norm_num : (6 : ℝ) ≠ 0),
            pow_ne_zero (d - 2) hr₁_pos.ne']
      _ ≤ ((6 : ℝ) ^ (d - 2) * G₂ / G₁) * (G₁ / r₂ ^ (d - 2)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left hG₁.le (pow_pos hr₂_pos _) hpow_le) (by positivity)
      _ ≤ ((6 : ℝ) ^ (d - 2) * G₂ / G₁) *
            killedGreen d (latticeBall x₀ R : Set (Fin d → ℤ)) x₂ y :=
          mul_le_mul_of_nonneg_left hlow (by positivity)

end QuarterBallRatio

end Papers.arxiv_2201_11947
end
end
