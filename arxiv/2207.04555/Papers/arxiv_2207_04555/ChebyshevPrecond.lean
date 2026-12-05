module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rogozin, Demyan Yarmoshik, Ksenia
   Kopylova, Alexander Gasnikov, "Decentralized Strongly-Convex Optimization with Affine
   Constraints: Primal and Dual Approaches", arXiv:2207.04555, https://arxiv.org/abs/2207.04555,
   DOI: https://doi.org/10.1007/978-3-031-22990-9_7. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_04555.SpectralKronecker
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Optimal Penalty Scaling Balance and Chebyshev Filter Polynomial Preconditioning

Optimal penalty scaling `\gamma_*` balancing stacked affine and consensus condition numbers, and
Chebyshev filter polynomial preconditioning `P_K(S)` compressing `\chi(S)` to `O(1)` in
`K = O(\sqrt{\chi(S)})` matrix-vector products (`arXiv:2207.04555`, Sections 4–6).

## Main declarations

* `Papers.arxiv_2207_04555.gamma_balance_lower_bound`,
  `Papers.arxiv_2207_04555.gamma_balance_attained`.
* `Papers.arxiv_2207_04555.chebyshevFilterPoly`,
  `Papers.arxiv_2207_04555.chebyshevFilterPoly_eval_zero`,
  `Papers.arxiv_2207_04555.chebyshevFilterPoly_natDegree_le`,
  `Papers.arxiv_2207_04555.chebyshevFilterPoly_eval_mem_Icc_half_three_halves`,
  `Papers.arxiv_2207_04555.isSymm_aeval_of_isSymm`,
  `Papers.arxiv_2207_04555.chebyshevFilterPoly_cond_le_three`.

## Source correspondence

* `main.tex` (, lines 208–230;
  , lines 249–294;
  , lines 370–376).

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Set
open scoped InnerProductSpace

namespace Papers.arxiv_2207_04555

/-! ### 1. Optimal Penalty Scaling Balance (`\gamma_*`) -/

section Balance

/-- Lower bound
`(a_max + γ^2 w_max^2) / min(a_min, γ^2 w_min^2) ≥ a_max / a_min + (w_max / w_min)^2`
for every `γ > 0` (`main.tex:208–212`, `main.tex:250–253`). -/
theorem gamma_balance_lower_bound {aMin aMax wMin wMax γ : ℝ} (haMin : 0 < aMin)
    (haMax : 0 ≤ aMax) (hwMin : 0 < wMin) (hγ : 0 < γ) :
    aMax / aMin + (wMax / wMin) ^ 2 ≤
      (aMax + γ ^ 2 * wMax ^ 2) / min aMin (γ ^ 2 * wMin ^ 2) := by
  have hm_pos : 0 < min aMin (γ ^ 2 * wMin ^ 2) := lt_min haMin (by positivity)
  have h1 : aMax / aMin ≤ aMax / min aMin (γ ^ 2 * wMin ^ 2) :=
    div_le_div_of_nonneg_left haMax hm_pos (min_le_left _ _)
  have h2 : (wMax / wMin) ^ 2 ≤ (γ ^ 2 * wMax ^ 2) / min aMin (γ ^ 2 * wMin ^ 2) := by
    have hγ2 : 0 < γ ^ 2 := sq_pos_of_pos hγ
    calc (wMax / wMin) ^ 2 = (γ ^ 2 * wMax ^ 2) / (γ ^ 2 * wMin ^ 2) := by
          have := hγ2.ne'; have := hwMin.ne'; field_simp
      _ ≤ (γ ^ 2 * wMax ^ 2) / min aMin (γ ^ 2 * wMin ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) hm_pos (min_le_right _ _)
  rw [add_div]; exact add_le_add h1 h2

/-- Attainment of `a_max / a_min + (w_max / w_min)^2` at `γ_* = √a_min / w_min`. -/
theorem gamma_balance_attained {aMin aMax wMin wMax : ℝ} (haMin : 0 < aMin) (hwMin : 0 < wMin) :
    let γStar := Real.sqrt aMin / wMin
    (aMax + γStar ^ 2 * wMax ^ 2) / min aMin (γStar ^ 2 * wMin ^ 2) =
      aMax / aMin + (wMax / wMin) ^ 2 := by
  intro γStar
  have hγ2 : γStar ^ 2 = aMin / wMin ^ 2 := by
    dsimp only [γStar]; rw [div_pow, Real.sq_sqrt haMin.le]
  have hprod : γStar ^ 2 * wMin ^ 2 = aMin := by
    rw [hγ2]; exact div_mul_cancel₀ aMin (pow_ne_zero 2 hwMin.ne')
  rw [hprod, min_self, add_div, hγ2]
  congr 1
  have := haMin.ne'; have := hwMin.ne'; field_simp

end Balance

/-! ### 2. Shifted Chebyshev Filter Polynomials -/

section ChebyshevFilter

/-- Shifted Chebyshev filter polynomial `P_K(t)` mapping `0 ↦ 0` and compressing `[α, β]`
around `1`. -/
noncomputable def chebyshevFilterPoly (α β : ℝ) (K : ℕ) : Polynomial ℝ :=
  if α = β then
    Polynomial.C (1 / β) * Polynomial.X
  else
    let xStar := (β + α) / (β - α)
    let denom := (Polynomial.Chebyshev.T ℝ (K : ℤ)).eval xStar
    if denom = 0 then
      Polynomial.C (1 / β) * Polynomial.X
    else
      1 - Polynomial.C denom⁻¹ *
        (Polynomial.Chebyshev.T ℝ (K : ℤ)).comp
          (Polynomial.C xStar - Polynomial.C (2 / (β - α)) * Polynomial.X)

theorem chebyshevFilterPoly_eval_zero (α β : ℝ) (K : ℕ) :
    (chebyshevFilterPoly α β K).eval 0 = 0 := by
  dsimp only [chebyshevFilterPoly]
  split_ifs with h h0
  · simp
  · simp
  · simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_X, mul_zero, sub_zero]
    rw [inv_mul_cancel₀ h0, sub_self]

theorem chebyshevFilterPoly_natDegree_le (α β : ℝ) {K : ℕ} (hK1 : 1 ≤ K) :
    (chebyshevFilterPoly α β K).natDegree ≤ K := by
  dsimp only [chebyshevFilterPoly]
  split_ifs with h h0
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp [hK1])
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp [hK1])
  · refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_comp_le).trans ?_
    have hlin : (Polynomial.C ((β + α) / (β - α)) -
        Polynomial.C (2 / (β - α)) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    calc (Polynomial.Chebyshev.T ℝ (K : ℤ)).natDegree *
          (Polynomial.C ((β + α) / (β - α)) -
            Polynomial.C (2 / (β - α)) * Polynomial.X).natDegree
        ≤ K * 1 := Nat.mul_le_mul (by simp) hlin
      _ = K := mul_one K

private lemma nat_two_step_induction {P : ℕ → Prop} (h0 : P 0) (h1 : P 1)
    (hs : ∀ n : ℕ, P n → P (n + 1) → P (n + 2)) (n : ℕ) : P n := by
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | m
    · exact h0
    · exact h1
    · exact hs m (ih m (by omega)) (ih (m + 1) (by omega))

private lemma chebyshev_T_eval_cos (K : ℕ) (θ : ℝ) :
    (Polynomial.Chebyshev.T ℝ (K : ℤ)).eval (Real.cos θ) = Real.cos ((K : ℝ) * θ) := by
  induction K using nat_two_step_induction with
  | h0 => simp
  | h1 => simp
  | hs n ih1 ih2 =>
    have hT : (Polynomial.Chebyshev.T ℝ ((n + 2 : ℕ) : ℤ)) =
        2 * Polynomial.X * Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ) -
          Polynomial.Chebyshev.T ℝ (n : ℤ) := by
      simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using
        Polynomial.Chebyshev.T_add_two ℝ (n : ℤ)
    rw [hT]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      ih1, ih2]
    push_cast
    have hcos1 : Real.cos (((n : ℝ) + 2) * θ) =
        Real.cos (((n : ℝ) + 1) * θ) * Real.cos θ - Real.sin (((n : ℝ) + 1) * θ) * Real.sin θ := by
      rw [show ((n : ℝ) + 2) * θ = ((n : ℝ) + 1) * θ + θ by ring, Real.cos_add]
    have hcos2 : Real.cos ((n : ℝ) * θ) =
        Real.cos (((n : ℝ) + 1) * θ) * Real.cos θ + Real.sin (((n : ℝ) + 1) * θ) * Real.sin θ := by
      rw [show (n : ℝ) * θ = ((n : ℝ) + 1) * θ - θ by ring, Real.cos_sub]
    linarith

private lemma abs_chebyshev_T_eval_le_one (K : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.T ℝ (K : ℤ)).eval x| ≤ 1 := by
  rw [← Real.cos_arccos hx.1 hx.2, chebyshev_T_eval_cos]
  exact Real.abs_cos_le_one _

private lemma chebyshev_T_eval_half_add_inv (K : ℕ) {q : ℝ} (hq : q ≠ 0) :
    (Polynomial.Chebyshev.T ℝ (K : ℤ)).eval ((q + q⁻¹) / 2) = (q ^ K + (q⁻¹) ^ K) / 2 := by
  induction K using nat_two_step_induction with
  | h0 => simp
  | h1 => simp
  | hs n ih1 ih2 =>
    have hT : (Polynomial.Chebyshev.T ℝ ((n + 2 : ℕ) : ℤ)) =
        2 * Polynomial.X * Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ) -
          Polynomial.Chebyshev.T ℝ (n : ℤ) := by
      simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using
        Polynomial.Chebyshev.T_add_two ℝ (n : ℤ)
    rw [hT]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      ih1, ih2]
    have hq_inv : q * q⁻¹ = 1 := mul_inv_cancel₀ hq
    calc 2 * ((q + q⁻¹) / 2) * ((q ^ (n + 1) + (q⁻¹) ^ (n + 1)) / 2) -
          (q ^ n + (q⁻¹) ^ n) / 2
        = (q ^ (n + 2) + (q ^ n * (q * q⁻¹)) + ((q⁻¹) ^ n * (q * q⁻¹)) + (q⁻¹) ^ (n + 2) -
            (q ^ n + (q⁻¹) ^ n)) / 2 := by ring
      _ = (q ^ (n + 2) + (q⁻¹) ^ (n + 2)) / 2 := by rw [hq_inv]; ring

/-- For `0 < α ≤ β` and `K ≥ 1` with `Real.sqrt (β / α) ≤ K`, `chebyshevFilterPoly α β K` sends
every `t ∈ [α, β]` into `[1 / 2, 3 / 2]`. -/
theorem chebyshevFilterPoly_eval_mem_Icc_half_three_halves {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    {K : ℕ} (hK1 : 1 ≤ K) (hK : Real.sqrt (β / α) ≤ (K : ℝ)) {t : ℝ}
    (ht : t ∈ Set.Icc α β) :
    (chebyshevFilterPoly α β K).eval t ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := by
  dsimp only [chebyshevFilterPoly]
  split_ifs with heq hdenom
  · subst heq
    have ht_eq : t = α := le_antisymm ht.2 ht.1
    subst ht_eq
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      one_div_mul_cancel hα.ne', Set.mem_Icc]
    norm_num
  · exfalso
    have hlt : α < β := lt_of_le_of_ne hαβ heq
    have hχ : 1 < β / α := (one_lt_div hα).2 hlt
    set χ := β / α
    set r := Real.sqrt χ
    have hr1 : 1 < r := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hχ
    have hr_sq : r ^ 2 = χ := Real.sq_sqrt (by positivity)
    set q := (r - 1) / (r + 1)
    have hq_pos : 0 < q := div_pos (by linarith) (by linarith)
    have hq_inv : q⁻¹ = (r + 1) / (r - 1) := inv_div _ _
    have hxStar : (β + α) / (β - α) = (q + q⁻¹) / 2 := by
      have h1 : (β + α) / (β - α) = (r ^ 2 + 1) / (r ^ 2 - 1) := by
        rw [hr_sq]; dsimp only [χ]; have := hα.ne'; field_simp
      rw [h1, hq_inv]
      dsimp only [q]
      have hrm1 : r - 1 ≠ 0 := by linarith
      have hrp1 : r + 1 ≠ 0 := by linarith
      have hrm2 : r ^ 2 - 1 ≠ 0 := by nlinarith
      field_simp; ring
    have hTK_xStar : (Polynomial.Chebyshev.T ℝ (K : ℤ)).eval ((β + α) / (β - α)) =
        (q ^ K + (q⁻¹) ^ K) / 2 := by
      rw [hxStar, chebyshev_T_eval_half_add_inv K hq_pos.ne']
    rw [hTK_xStar] at hdenom
    have hqK_pos : 0 < q ^ K := pow_pos hq_pos K
    have hqinvK_pos : 0 < (q⁻¹) ^ K := pow_pos (inv_pos.2 hq_pos) K
    linarith
  · have hlt : α < β := lt_of_le_of_ne hαβ heq
    have hba : 0 < β - α := sub_pos.2 hlt
    have hχ : 1 < β / α := (one_lt_div hα).2 hlt
    set χ := β / α
    set r := Real.sqrt χ
    have hr1 : 1 < r := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hχ
    have hr_sq : r ^ 2 = χ := Real.sq_sqrt (by positivity)
    set q := (r - 1) / (r + 1)
    have hq_pos : 0 < q := div_pos (by linarith) (by linarith)
    have hq_inv : q⁻¹ = (r + 1) / (r - 1) := inv_div _ _
    have hxStar : (β + α) / (β - α) = (q + q⁻¹) / 2 := by
      have h1 : (β + α) / (β - α) = (r ^ 2 + 1) / (r ^ 2 - 1) := by
        rw [hr_sq]; dsimp only [χ]; have := hα.ne'; field_simp
      rw [h1, hq_inv]
      dsimp only [q]
      have hrm1 : r - 1 ≠ 0 := by linarith
      have hrp1 : r + 1 ≠ 0 := by linarith
      have hrm2 : r ^ 2 - 1 ≠ 0 := by nlinarith
      field_simp; ring
    have hTK_xStar : (Polynomial.Chebyshev.T ℝ (K : ℤ)).eval ((β + α) / (β - α)) =
        (q ^ K + (q⁻¹) ^ K) / 2 := by
      rw [hxStar, chebyshev_T_eval_half_add_inv K hq_pos.ne']
    have hrm1_pos : 0 < r - 1 := by linarith
    have hq_inv_eq : q⁻¹ = 1 + 2 / (r - 1) := by
      rw [hq_inv]; have := hrm1_pos.ne'; field_simp; ring
    have hbern : 4 ≤ (q⁻¹) ^ K := by
      set u := 2 / (r - 1)
      have hu_pos : 0 < u := by positivity
      rw [hq_inv_eq]
      have hbern2 : ∀ m : ℕ, 1 ≤ m →
          1 + (m : ℝ) * u + ((m : ℝ) * ((m : ℝ) - 1) / 2) * u ^ 2 ≤ (1 + u) ^ m := by
        intro m hm
        induction m with
        | zero => omega
        | succ m' ih =>
          cases m' with
          | zero => simp
          | succ m'' =>
            have hih := ih (by omega)
            push_cast at hih ⊢
            have hbase : 0 ≤ 1 + ((m'' : ℝ) + 1) * u +
                (((m'' : ℝ) + 1) * (m'' : ℝ) / 2) * u ^ 2 := by positivity
            calc 1 + ((m'' : ℝ) + 1 + 1) * u +
                  (((m'' : ℝ) + 1 + 1) * ((m'' : ℝ) + 1 + 1 - 1) / 2) * u ^ 2
                ≤ (1 + ((m'' : ℝ) + 1) * u +
                    (((m'' : ℝ) + 1) * ((m'' : ℝ) + 1 - 1) / 2) * u ^ 2) * (1 + u) := by
                  nlinarith [sq_nonneg u, mul_nonneg (by positivity : (0 : ℝ) ≤ (m'' : ℝ) + 1)
                    (pow_nonneg hu_pos.le 3)]
              _ ≤ (1 + u) ^ (m'' + 1) * (1 + u) :=
                  mul_le_mul_of_nonneg_right hih (by linarith)
              _ = (1 + u) ^ (m'' + 1 + 1) := (pow_succ _ _).symm
      have hK_ge : r ≤ (K : ℝ) := hK
      have hterm1 : 2 * r / (r - 1) ≤ (K : ℝ) * u := by
        dsimp only [u]; calc 2 * r / (r - 1) = r * (2 / (r - 1)) := by ring
          _ ≤ (K : ℝ) * (2 / (r - 1)) := mul_le_mul_of_nonneg_right hK_ge hu_pos.le
      have hterm2 : 2 * r * (r - 1) / (r - 1) ^ 2 ≤
          ((K : ℝ) * ((K : ℝ) - 1) / 2) * u ^ 2 := by
        dsimp only [u]
        have hnum : r * (r - 1) ≤ (K : ℝ) * ((K : ℝ) - 1) := by nlinarith
        calc 2 * r * (r - 1) / (r - 1) ^ 2 = (r * (r - 1) / 2) * (2 / (r - 1)) ^ 2 := by
              have := hrm1_pos.ne'; field_simp
          _ ≤ ((K : ℝ) * ((K : ℝ) - 1) / 2) * (2 / (r - 1)) ^ 2 :=
              mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have hsum_id : 2 * r / (r - 1) + 2 * r * (r - 1) / (r - 1) ^ 2 = 4 * r / (r - 1) := by
        have := hrm1_pos.ne'; field_simp; ring
      have h4 : 4 ≤ 4 * r / (r - 1) := (le_div_iff₀ hrm1_pos).2 (by linarith)
      exact (by linarith : (4 : ℝ) ≤ 1 + (K : ℝ) * u +
        ((K : ℝ) * ((K : ℝ) - 1) / 2) * u ^ 2).trans (hbern2 K hK1)
    have hTK_ge : 2 ≤ (Polynomial.Chebyshev.T ℝ (K : ℤ)).eval ((β + α) / (β - α)) := by
      rw [hTK_xStar]
      have hqK_nn : 0 ≤ q ^ K := pow_nonneg hq_pos.le K
      linarith
    have hTK_pos : 0 < (Polynomial.Chebyshev.T ℝ (K : ℤ)).eval ((β + α) / (β - α)) := by linarith
    have hscale_pos : 0 < ((Polynomial.Chebyshev.T ℝ (K : ℤ)).eval ((β + α) / (β - α)))⁻¹ :=
      inv_pos.2 hTK_pos
    have hscale_le : ((Polynomial.Chebyshev.T ℝ (K : ℤ)).eval ((β + α) / (β - α)))⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div, div_le_div_iff₀ hTK_pos two_pos]
      linarith
    set z := (β + α) / (β - α) - 2 / (β - α) * t
    have hz_mem : z ∈ Set.Icc (-1 : ℝ) 1 := by
      dsimp only [z]
      constructor
      · have h_id : (β + α) / (β - α) + 1 = 2 / (β - α) * β := by
          have := hba.ne'; field_simp; ring
        have h_le : 2 / (β - α) * t ≤ 2 / (β - α) * β :=
          mul_le_mul_of_nonneg_left ht.2 (by positivity)
        linarith
      · have h_id : (β + α) / (β - α) - 1 = 2 / (β - α) * α := by
          have := hba.ne'; field_simp; ring
        have h_le : 2 / (β - α) * α ≤ 2 / (β - α) * t :=
          mul_le_mul_of_nonneg_left ht.1 (by positivity)
        linarith
    have hTz_bounds := abs_le.1 (abs_chebyshev_T_eval_le_one K hz_mem)
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_X, Set.mem_Icc]
    have hprod_le : ((Polynomial.Chebyshev.T ℝ (K : ℤ)).eval ((β + α) / (β - α)))⁻¹ *
        (Polynomial.Chebyshev.T ℝ (K : ℤ)).eval z ≤ 1 / 2 := by nlinarith
    have hprod_ge : -(1 / 2 : ℝ) ≤
        ((Polynomial.Chebyshev.T ℝ (K : ℤ)).eval ((β + α) / (β - α)))⁻¹ *
          (Polynomial.Chebyshev.T ℝ (K : ℤ)).eval z := by nlinarith
    exact ⟨by linarith, by linarith⟩

/-- Symmetry of polynomial evaluation `Polynomial.aeval S p` for symmetric `S`. -/
theorem isSymm_aeval_of_isSymm {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (p : Polynomial ℝ) : (Polynomial.aeval S p).IsSymm := by
  rw [IsSymm]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, transpose_add]
    rw [hp, hq]
  | monomial m c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, transpose_smul,
      transpose_pow, smul_mul_assoc, one_mul, hS.eq]

private lemma ofLp_toEuclideanLin_apply' {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    (M.toEuclideanLin x).ofLp = M *ᵥ x.ofLp := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin]

private lemma aeval_toEuclideanLin_eigenvector {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (p : Polynomial ℝ) (i : n) :
    let hH := isHermitian_iff_isSymm.mpr hS
    (Polynomial.aeval S p).toEuclideanLin (hH.eigenvectorBasis i) =
      (p.eval (hH.eigenvalues i)) • (hH.eigenvectorBasis i) := by
  intro hH
  let b := hH.eigenvectorBasis
  have hpow : ∀ m : ℕ, (S ^ m).toEuclideanLin (b i) = (hH.eigenvalues i ^ m) • b i := fun m ↦ by
    induction m with
    | zero => ext j; simp
    | succ m ihm =>
      have hvec : S ^ m *ᵥ (b i).ofLp = hH.eigenvalues i ^ m • (b i).ofLp := by
        ext k
        have hk := congrFun (congrArg WithLp.ofLp ihm) k
        rw [ofLp_toEuclideanLin_apply', WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hk
        exact hk
      ext j
      rw [ofLp_toEuclideanLin_apply', pow_succ', ← mulVec_mulVec, hvec, mulVec_smul,
        Pi.smul_apply, smul_eq_mul, hH.mulVec_eigenvectorBasis i]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; ring
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.eval_add, add_smul, LinearMap.add_apply]
    ext j
    have h1 := congrFun (congrArg WithLp.ofLp hp) j
    have h2 := congrFun (congrArg WithLp.ofLp hq) j
    rw [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_add, Pi.add_apply, h1, h2]
  | monomial m c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Polynomial.eval_monomial,
      smul_mul_assoc, one_mul]
    ext j
    have h1 := congrFun (congrArg WithLp.ofLp (hpow m)) j
    rw [ofLp_toEuclideanLin_apply', smul_mulVec, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [ofLp_toEuclideanLin_apply', WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at h1
    rw [h1, mul_assoc]

/-- **Chebyshev preconditioning of a nonzero symmetric PSD matrix `S`**:
for `S.PosSemidef`, `S ≠ 0`, and `K ≥ max 1 ⌈√χ(S)⌉`, `P_K(S)` is symmetric PSD with the same
kernel as `S`, `1 / 2 ≤ symmMinPosEig P_K(S) ≤ symmMaxEig P_K(S) ≤ 3 / 2`, and
`symmPosCond P_K(S) ≤ 3`. -/
theorem chebyshevFilterPoly_cond_le_three {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosSemidef) (hS0 : S ≠ 0) {K : ℕ} (hK1 : 1 ≤ K)
    (hK : Real.sqrt (symmPosCond S hS.isHermitian.isSymm) ≤ (K : ℝ)) :
    let α := symmMinPosEig S hS.isHermitian.isSymm
    let β := symmMaxEig S hS.isHermitian.isSymm
    let PS := Polynomial.aeval S (chebyshevFilterPoly α β K)
    PS.PosSemidef ∧
      (∀ v : EuclideanSpace ℝ n, PS.toEuclideanLin v = 0 ↔ S.toEuclideanLin v = 0) ∧
      1 / 2 ≤ symmMinPosEig PS (isSymm_aeval_of_isSymm hS.isHermitian.isSymm _) ∧
      symmMaxEig PS (isSymm_aeval_of_isSymm hS.isHermitian.isSymm _) ≤ 3 / 2 := by
  intro α β PS
  have hne : Nonempty n := by
    by_contra h
    have _ : IsEmpty n := not_nonempty_iff.mp h
    exact hS0 (Subsingleton.elim _ _)
  have _ : Nonempty n := hne
  have hα : 0 < α := symmMinPosEig_pos_of_ne_zero hS hS0
  have hαβ : α ≤ β := symmMinPosEig_le_symmMaxEig hS
  have hSsym : S.IsSymm := hS.isHermitian.isSymm
  have hPS_symm : PS.IsSymm := isSymm_aeval_of_isSymm hSsym _
  have hH := isHermitian_iff_isSymm.mpr hSsym
  let b := hH.eigenvectorBasis
  have hbdd : BddBelow {r : ℝ | 0 < r ∧ ∃ i : n, hH.eigenvalues i = r} := ⟨0, fun _ h ↦ h.1.le⟩
  have hPS_eig : ∀ i : n,
      PS.toEuclideanLin (b i) = ((chebyshevFilterPoly α β K).eval (hH.eigenvalues i)) • b i :=
    aeval_toEuclideanLin_eigenvector hSsym _
  have hsymPS : LinearMap.IsSymmetric PS.toEuclideanLin :=
    isSymmetric_toEuclideanLin_iff.mpr hPS_symm
  have hsymS : LinearMap.IsSymmetric S.toEuclideanLin := isSymmetric_toEuclideanLin_iff.mpr hSsym
  have hrepPS : ∀ (v : EuclideanSpace ℝ n) (i : n),
      b.repr (PS.toEuclideanLin v) i =
        (chebyshevFilterPoly α β K).eval (hH.eigenvalues i) * b.repr v i := fun v i ↦ by
    calc b.repr (PS.toEuclideanLin v) i = ⟪b i, PS.toEuclideanLin v⟫_ℝ := b.repr_apply_apply _ i
      _ = ⟪PS.toEuclideanLin (b i), v⟫_ℝ := (hsymPS (b i) v).symm
      _ = (chebyshevFilterPoly α β K).eval (hH.eigenvalues i) * b.repr v i := by
          rw [hPS_eig i, real_inner_smul_left, b.repr_apply_apply]
  have hrepS : ∀ (v : EuclideanSpace ℝ n) (i : n),
      b.repr (S.toEuclideanLin v) i = hH.eigenvalues i * b.repr v i := fun v i ↦ by
    calc b.repr (S.toEuclideanLin v) i = ⟪b i, S.toEuclideanLin v⟫_ℝ := b.repr_apply_apply _ i
      _ = ⟪S.toEuclideanLin (b i), v⟫_ℝ := (hsymS (b i) v).symm
      _ = ⟪hH.eigenvalues i • b i, v⟫_ℝ := by
          congr 1; ext j; exact congrFun (hH.mulVec_eigenvectorBasis i) j
      _ = hH.eigenvalues i * b.repr v i := by
          rw [real_inner_smul_left, b.repr_apply_apply]
  have hPS_psd : PS.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hPS_symm, fun x ↦ ?_⟩
    let vx := WithLp.toLp 2 x
    have h1 : star x ⬝ᵥ PS *ᵥ x = ⟪vx, PS.toEuclideanLin vx⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        ofLp_toEuclideanLin_apply', dotProduct_comm]
    rw [h1, ← b.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [hrepPS vx i]
    have heig_nn : 0 ≤ hH.eigenvalues i := hH.posSemidef_iff_eigenvalues_nonneg.mp hS i
    have hval_nn : 0 ≤ (chebyshevFilterPoly α β K).eval (hH.eigenvalues i) := by
      rcases eq_or_lt_of_le heig_nn with h0 | hpos
      · rw [← h0, chebyshevFilterPoly_eval_zero]
      · have hmem : hH.eigenvalues i ∈ Set.Icc α β :=
          ⟨csInf_le hbdd ⟨hpos, i, rfl⟩,
           by dsimp only [β]; rw [symmMaxEig_of_nonempty]; exact hH.eigenvalues_le_maxEigenvalue i⟩
        exact (by norm_num : (0 : ℝ) ≤ 1 / 2).trans
          (chebyshevFilterPoly_eval_mem_Icc_half_three_halves hα hαβ hK1 hK hmem).1
    nlinarith [sq_nonneg (b.repr vx i)]
  have hker : ∀ v : EuclideanSpace ℝ n, PS.toEuclideanLin v = 0 ↔ S.toEuclideanLin v = 0 := by
    intro v
    have hiff : ∀ T : Matrix n n ℝ,
        T.toEuclideanLin v = 0 ↔ ∀ i : n, b.repr (T.toEuclideanLin v) i = 0 := fun T ↦
      ⟨fun h i ↦ by rw [h, map_zero]; rfl,
       fun h ↦ b.repr.injective (by ext i; simp [h i])⟩
    rw [hiff PS, hiff S]
    refine forall_congr' fun i ↦ ?_
    rw [hrepPS v i, hrepS v i, mul_eq_zero, mul_eq_zero]
    refine or_congr_left ?_
    have heig_nn : 0 ≤ hH.eigenvalues i := hH.posSemidef_iff_eigenvalues_nonneg.mp hS i
    rcases eq_or_lt_of_le heig_nn with h0 | hpos
    · simp [← h0, chebyshevFilterPoly_eval_zero]
    · have hmem : hH.eigenvalues i ∈ Set.Icc α β :=
        ⟨csInf_le hbdd ⟨hpos, i, rfl⟩,
         by dsimp only [β]; rw [symmMaxEig_of_nonempty]; exact hH.eigenvalues_le_maxEigenvalue i⟩
      have hge := (chebyshevFilterPoly_eval_mem_Icc_half_three_halves hα hαβ hK1 hK hmem).1
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hHPS := isHermitian_iff_isSymm.mpr hPS_symm
  have hPS_eig_eval : ∀ r : ℝ,
      (∃ p : n, hHPS.eigenvalues p = r) →
        ∃ i : n, r = (chebyshevFilterPoly α β K).eval (hH.eigenvalues i) := by
    rintro r ⟨p, hp⟩
    let w := hHPS.eigenvectorBasis p
    have hw1 : ‖w‖ = 1 := hHPS.eigenvectorBasis.norm_eq_one p
    have hw : PS.toEuclideanLin w = r • w := by
      rw [← hp]; ext j; exact congrFun (hHPS.mulVec_eigenvectorBasis p) j
    have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw1
    obtain ⟨i, hi⟩ : ∃ i : n, b.repr w i ≠ 0 := by
      by_contra hall; push Not at hall
      apply hw0; apply b.repr.injective; ext i; simp [hall i]
    refine ⟨i, ?_⟩
    have h1 : ⟪b i, PS.toEuclideanLin w⟫_ℝ = r * b.repr w i := by
      rw [hw, real_inner_smul_right, b.repr_apply_apply]
    have h2 : ⟪b i, PS.toEuclideanLin w⟫_ℝ =
        (chebyshevFilterPoly α β K).eval (hH.eigenvalues i) * b.repr w i := by
      calc ⟪b i, PS.toEuclideanLin w⟫_ℝ = ⟪PS.toEuclideanLin (b i), w⟫_ℝ := (hsymPS (b i) w).symm
        _ = (chebyshevFilterPoly α β K).eval (hH.eigenvalues i) * b.repr w i := by
            rw [hPS_eig i, real_inner_smul_left, b.repr_apply_apply]
    exact mul_right_cancel₀ hi (h1.symm.trans h2)
  refine ⟨hPS_psd, hker, ?_, ?_⟩
  · have hPS0 : PS ≠ 0 := by
      obtain ⟨i₀, hi₀⟩ : ∃ i : n, 0 < hH.eigenvalues i := by
        by_contra hall; push Not at hall
        have h0 : hH.eigenvalues = 0 := funext fun i ↦
          le_antisymm (hall i) (hH.posSemidef_iff_eigenvalues_nonneg.mp hS i)
        exact hS0 (hH.eigenvalues_eq_zero_iff.mp h0)
      intro h0
      have h1 := hPS_eig i₀
      rw [h0, map_zero, LinearMap.zero_apply] at h1
      have hmem : hH.eigenvalues i₀ ∈ Set.Icc α β :=
        ⟨csInf_le hbdd ⟨hi₀, i₀, rfl⟩,
         by dsimp only [β]; rw [symmMaxEig_of_nonempty]; exact hH.eigenvalues_le_maxEigenvalue i₀⟩
      have hge := (chebyshevFilterPoly_eval_mem_Icc_half_three_halves hα hαβ hK1 hK hmem).1
      have hnorm := congrArg norm h1
      rw [norm_zero, norm_smul, b.norm_eq_one, mul_one, Real.norm_eq_abs,
        abs_of_pos (by linarith)] at hnorm
      linarith
    have hpos_PS : 0 < symmMinPosEig PS hPS_symm := symmMinPosEig_pos_of_ne_zero hPS_psd hPS0
    let sPS : Finset ℝ := Finset.univ.image hHPS.eigenvalues |>.filter (0 < ·)
    have hsPS_ne : sPS.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hempSet : {r : ℝ | 0 < r ∧ ∃ p : n, hHPS.eigenvalues p = r} = ∅ := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
        intro hr p hp
        have hmem : r ∈ sPS := Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp⟩, hr⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty r hmem
      rw [symmMinPosEig_def, hempSet, Real.sInf_empty] at hpos_PS
      linarith
    have hsetPS_eq : {r : ℝ | 0 < r ∧ ∃ p : n, hHPS.eigenvalues p = r} = (sPS : Set ℝ) := by
      ext r
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, sPS, Finset.mem_filter, Finset.mem_image,
        Finset.mem_univ, true_and]
      tauto
    obtain ⟨hp_mem, hr_pos⟩ := Finset.mem_filter.mp (Finset.min'_mem sPS hsPS_ne)
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hp_mem
    have hr_eq : symmMinPosEig PS hPS_symm = sPS.min' hsPS_ne := by
      rw [symmMinPosEig_def, hsetPS_eq]
      exact le_antisymm
        (csInf_le ⟨0, fun _ h ↦ (Finset.mem_filter.mp h).2.le⟩ (Finset.min'_mem sPS hsPS_ne))
        (le_csInf hsPS_ne fun r hr ↦ Finset.min'_le sPS r hr)
    obtain ⟨i, hi_eq⟩ := hPS_eig_eval (sPS.min' hsPS_ne) ⟨p, hp⟩
    rw [hi_eq] at hr_pos hr_eq
    have heig_nn : 0 ≤ hH.eigenvalues i := hH.posSemidef_iff_eigenvalues_nonneg.mp hS i
    rcases eq_or_lt_of_le heig_nn with h0 | hpos
    · rw [← h0, chebyshevFilterPoly_eval_zero] at hr_pos; linarith
    · have hmem : hH.eigenvalues i ∈ Set.Icc α β :=
        ⟨csInf_le hbdd ⟨hpos, i, rfl⟩,
         by dsimp only [β]; rw [symmMaxEig_of_nonempty]; exact hH.eigenvalues_le_maxEigenvalue i⟩
      rw [hr_eq]
      exact (chebyshevFilterPoly_eval_mem_Icc_half_three_halves hα hαβ hK1 hK hmem).1
  · rw [symmMaxEig_of_nonempty]
    obtain ⟨p, hp⟩ := hHPS.isGreatest_range_eigenvalues_maxEigenvalue.1
    obtain ⟨i, hi_eq⟩ := hPS_eig_eval hHPS.maxEigenvalue ⟨p, hp⟩
    rw [hi_eq]
    have heig_nn : 0 ≤ hH.eigenvalues i := hH.posSemidef_iff_eigenvalues_nonneg.mp hS i
    rcases eq_or_lt_of_le heig_nn with h0 | hpos
    · rw [← h0, chebyshevFilterPoly_eval_zero]; norm_num
    · have hmem : hH.eigenvalues i ∈ Set.Icc α β :=
        ⟨csInf_le hbdd ⟨hpos, i, rfl⟩,
         by dsimp only [β]; rw [symmMaxEig_of_nonempty]; exact hH.eigenvalues_le_maxEigenvalue i⟩
      exact (chebyshevFilterPoly_eval_mem_Icc_half_three_halves hα hαβ hK1 hK hmem).2

end ChebyshevFilter

end Papers.arxiv_2207_04555

end
