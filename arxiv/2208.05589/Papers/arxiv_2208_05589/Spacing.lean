module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Stucky, "Certain floor function sums
   over powers", arXiv:2208.05589, https://arxiv.org/abs/2208.05589. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExponentialSum.HuxleyNair
public import Papers.arxiv_2208_05589.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Log

/-!
# The Huxley--Nair Spacing Lemma for Floor Sums over Powers

Formalization of the Section 2 spacing estimates from Joshua Stucky, *Certain floor function sums
over powers* (`arXiv:2208.05589`), in Lean with standard Lean axioms.

## Main declarations

- `huxleyNair_paper_lemma`
- `spacing_lemma`
- `spacing_lemma_critical`
- `norm_floorClosedTruncSum_le_of_spacing`
- `spacing_lemma_benchmark_two_two`
- `not_spacing_lemma_at_critical_one_one`

## Source correspondence

- `Fractional_Sums_over_Powers.tex`: `\label{lem:HuxleyNair}`
  (`huxleyNair_paper_lemma`), `\label{lem:Spacing}` (`spacing_lemma`, `spacing_lemma_critical`,
  `norm_floorClosedTruncSum_le_of_spacing`).

## Formalization Notes

Two source discrepancies in `\label{lem:Spacing}` are repaired:
1. The hypothesis `h(d) ≤ C d^α` omitted norm bars; repaired to `‖h d‖ ≤ C * (d : ℝ) ^ α`.
2. At `α = (r + 1 - l) / (2 * l - 1)`, dyadic summation yields `1 + Real.log (max 1 A)`
   (`spacing_lemma_critical`), so `spacing_lemma` requires `α ≠ (r + 1 - l) / (2 * l - 1)`
   (shown sharp at `(1, 1, 1)` by `not_spacing_lemma_at_critical_one_one`).
-/

public section

namespace Papers.arxiv_2208_05589

section HuxleyNairPaperLemma

/-- The Huxley--Nair Padé approximation lemma for $(1 - x)^r$: for $1 \le l \le r$,
there exist integer polynomials $P, Q$ of degree $l - 1$ with all coefficients of degree $< l$
nonzero such that $|P(x)(1 - x)^r - Q(x)| \ll |x|^{2l - 1}$ on $[-1, 1]$. -/
theorem huxleyNair_paper_lemma {r l : ℕ} (hl : 1 ≤ l) (hlr : l ≤ r) :
    ∃ P Q : Polynomial ℤ, P.natDegree = l - 1 ∧ Q.natDegree = l - 1 ∧
      (∀ j < l, P.coeff j ≠ 0 ∧ Q.coeff j ≠ 0) ∧
      (∃ C > 0, ∀ x : ℝ, |x| ≤ 1 →
        |Polynomial.eval x (P.map (Int.castRingHom ℝ)) * (1 - x) ^ r -
          Polynomial.eval x (Q.map (Int.castRingHom ℝ))| ≤ C * |x| ^ (2 * l - 1)) :=
  ⟨Polynomial.huxleyNairP r l, Polynomial.huxleyNairQ r l,
    Polynomial.natDegree_huxleyNairP hl, Polynomial.natDegree_huxleyNairQ hl,
    fun _ hj ↦ ⟨(Polynomial.coeff_huxleyNairP_pos hj).ne',
      Polynomial.coeff_huxleyNairQ_ne_zero hj⟩,
    Polynomial.exists_pos_abs_eval_huxleyNairP_mul_sub_le hl hlr⟩

end HuxleyNairPaperLemma

section DyadicSummationHelpers

private lemma floorTruncSum_eq_zero_of_le_one (f : ℕ → ℂ) {x A : ℝ} (hA : A ≤ 1) :
    floorTruncSum f x A = 0 := by
  have hceil : ⌈A⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using hA)
  rw [floorTruncSum_def, Finset.Ico_eq_empty (by omega), Finset.sum_empty]

private lemma rpow_one_div_pow {a : ℝ} (ha : 0 ≤ a) {r : ℕ} (hr : 1 ≤ r) :
    (a ^ (1 / (r : ℝ))) ^ r = a := by
  have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  rw [← Real.rpow_natCast _ r, ← Real.rpow_mul ha, one_div_mul_cancel hr_ne, Real.rpow_one]

private lemma two_pow_rpow_eq {γ : ℝ} (k : ℕ) : ((2 ^ k : ℕ) : ℝ) ^ γ = (2 ^ γ) ^ k := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
    mul_comm (k : ℝ) γ, Real.rpow_mul (by norm_num), Real.rpow_natCast]

private lemma sum_Icc_two_pow_rpow_pos {γ : ℝ} (hγ : 0 < γ) (kmin kmax : ℕ) :
    ∑ k ∈ Finset.Icc kmin kmax, ((2 ^ k : ℕ) : ℝ) ^ γ ≤
      (2 ^ γ / (2 ^ γ - 1)) * ((2 ^ kmax : ℕ) : ℝ) ^ γ := by
  let q : ℝ := 2 ^ γ
  have hq1 : 1 < q := Real.one_lt_rpow (by norm_num) hγ
  have hq0 : 0 < q := by linarith
  have hsub_pos : 0 < q - 1 := sub_pos.mpr hq1
  simp_rw [two_pow_rpow_eq]
  by_cases hle : kmin ≤ kmax
  · refine ((Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_range.mpr
        (by have := (Finset.mem_Icc.mp hk).2; omega))
        (fun _ _ _ ↦ pow_nonneg hq0.le _)).trans_eq (geom_sum_eq hq1.ne' (kmax + 1))).trans ?_
    rw [show (q / (q - 1)) * q ^ kmax = q ^ (kmax + 1) / (q - 1) by rw [pow_succ']; ring]
    exact div_le_div_of_nonneg_right (by linarith) hsub_pos.le
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact mul_nonneg (div_nonneg hq0.le hsub_pos.le) (pow_nonneg hq0.le _)

private lemma sum_Icc_two_pow_rpow_neg {γ : ℝ} (hγ : γ < 0) (kmin kmax : ℕ) :
    ∑ k ∈ Finset.Icc kmin kmax, ((2 ^ k : ℕ) : ℝ) ^ γ ≤
      (1 / (1 - 2 ^ γ)) * ((2 ^ kmin : ℕ) : ℝ) ^ γ := by
  let q : ℝ := 2 ^ γ
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) γ
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hγ
  have hsub_pos : 0 < 1 - q := sub_pos.mpr hq1
  simp_rw [two_pow_rpow_eq]
  by_cases hle : kmin ≤ kmax
  · have himg : Finset.Icc kmin kmax = (Finset.range (kmax - kmin + 1)).image (kmin + ·) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - kmin, by omega, by omega⟩, fun ⟨j, hj, heq⟩ ↦ by omega⟩
    rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_left_cancel h)]
    simp_rw [pow_add]; rw [← Finset.mul_sum, geom_sum_eq hq1.ne (kmax - kmin + 1)]
    have hgeo : (q ^ (kmax - kmin + 1) - 1) / (q - 1) ≤ 1 / (1 - q) := by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0.le (kmax - kmin + 1)])
        hsub_pos.le
    exact (mul_le_mul_of_nonneg_left hgeo (pow_nonneg hq0.le _)).trans_eq (mul_comm _ _)
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact mul_nonneg (div_nonneg zero_le_one hsub_pos.le) (pow_nonneg hq0.le _)

private lemma card_Icc_le_of_two_pow_ratio (kmin kmax M : ℕ)
    (hk : kmin ≤ kmax) {R : ℝ} (hR : 1 ≤ R)
    (hratio : ((2 ^ kmax : ℕ) : ℝ) ≤ (M : ℝ) * ((2 ^ kmin : ℕ) : ℝ) * R) (hM : 1 ≤ M) :
    ((Finset.Icc kmin kmax).card : ℝ) ≤
      (1 + Real.log (M : ℝ) / Real.log 2 + 1 / Real.log 2) * (1 + Real.log R) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2pow : ((2 ^ (kmax - kmin) : ℕ) : ℝ) ≤ (M : ℝ) * R := by
    have hmul : ((2 ^ kmax : ℕ) : ℝ) =
        ((2 ^ kmin : ℕ) : ℝ) * ((2 ^ (kmax - kmin) : ℕ) : ℝ) := by
      norm_cast; rw [← pow_add, Nat.add_sub_of_le hk]
    rw [hmul] at hratio; nlinarith [show (0 : ℝ) < ((2 ^ kmin : ℕ) : ℝ) by positivity]
  have hlog_le : ((kmax - kmin : ℕ) : ℝ) * Real.log 2 ≤ Real.log (M : ℝ) + Real.log R := by
    have h1 := Real.log_le_log (by positivity) h2pow
    rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
      Real.log_mul (by positivity) (by positivity)] at h1
  have hcard : ((Finset.Icc kmin kmax).card : ℝ) = ((kmax - kmin : ℕ) : ℝ) + 1 := by
    rw [Nat.card_Icc, show kmax + 1 - kmin = (kmax - kmin) + 1 by omega]; push_cast; ring
  have hdiv : ((kmax - kmin : ℕ) : ℝ) ≤
      Real.log (M : ℝ) / Real.log 2 + Real.log R / Real.log 2 := by
    rw [← add_div]; exact (le_div_iff₀ hlog2).mpr hlog_le
  have hlogR_nonneg : 0 ≤ Real.log R := Real.log_nonneg hR
  have hlogM_nonneg : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  nlinarith [show 0 ≤ 1 / Real.log 2 by positivity,
    show 0 ≤ (Real.log (M : ℝ) / Real.log 2) * Real.log R by positivity,
    show 0 ≤ (1 / Real.log 2) * Real.log R by positivity,
    show (1 + Real.log (M : ℝ) / Real.log 2 + 1 / Real.log 2) * (1 + Real.log R) =
      1 + Real.log (M : ℝ) / Real.log 2 + 1 / Real.log 2 +
        (1 + Real.log (M : ℝ) / Real.log 2 + 1 / Real.log 2) * Real.log R by ring,
    show Real.log R / Real.log 2 = (1 / Real.log 2) * Real.log R by ring]

private lemma two_pow_natLog_floor_lb {y : ℝ} (hy : 0 < y) :
    (1 / 2) * y ≤ ((2 ^ (Nat.log 2 ⌊y⌋₊) : ℕ) : ℝ) := by
  by_cases hy1 : y < 1
  · simp [Nat.floor_eq_zero.mpr hy1]; linarith
  · push Not at hy1
    have hlt : y < ((2 ^ (Nat.log 2 ⌊y⌋₊ + 1) : ℕ) : ℝ) := (Nat.lt_floor_add_one y).trans_le
      (by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) ⌊y⌋₊)
    rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat] at hlt; linarith

private lemma two_pow_natLog_floor_ub {y : ℝ} (hy : 1 ≤ y) :
    ((2 ^ (Nat.log 2 ⌊y⌋₊) : ℕ) : ℝ) ≤ y := by
  have hfl : ⌊y⌋₊ ≠ 0 := by have := Nat.floor_pos.mpr hy; omega
  exact (Nat.cast_le.mpr (Nat.pow_log_le_self 2 hfl)).trans (Nat.floor_le (by linarith))

end DyadicSummationHelpers

section SpacingCaseOne

private lemma spacing_case_one_aux {α C : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C)
    (h : ℕ → ℂ) (hh : ∀ d : ℕ, 1 ≤ d → ‖h d‖ ≤ C * (d : ℝ) ^ α)
    {x A : ℝ} (hx : 1 ≤ x) (hA : 1 < A) (hAx : A ≤ x ^ (1 / 2 : ℝ)) :
    ‖floorTruncSum (powerSupported 1 h) x A‖ ≤
      (C + 1) * x ^ α *
        ∑ k ∈ Finset.Icc 0 (Nat.log 2 (⌈A⌉₊ - 1)), ((2 ^ k : ℕ) : ℝ) ^ (1 - α) := by
  have hceil2 : 2 ≤ ⌈A⌉₊ := by have : 1 < ⌈A⌉₊ := Nat.lt_ceil.mpr (by simpa using hA); omega
  let N : ℕ := ⌈A⌉₊ - 1
  have hNA : (N : ℝ) < A := Nat.lt_ceil.mp (by omega)
  have hIco : Finset.Ico 1 ⌈A⌉₊ = Finset.Icc 1 N := by
    ext n; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have hterm : ∀ n ∈ Finset.Icc 1 N, ‖powerSupported 1 h ⌊x / (n : ℝ)⌋₊‖ ≤
      (C + 1) * x ^ α * (n : ℝ) ^ (-α) := fun n hn ↦ by
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnx : (n : ℝ) < x :=
      (lt_of_le_of_lt (by exact_mod_cast (Finset.mem_Icc.mp hn).2) hNA).trans_le
        (hAx.trans ((Real.rpow_le_rpow_of_exponent_le hx (by norm_num)).trans_eq (Real.rpow_one x)))
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hfl_ge : 1 ≤ ⌊x / (n : ℝ)⌋₊ :=
      by have := Nat.floor_pos.mpr ((one_lt_div hn_pos).mpr hnx).le; omega
    rw [← pow_one ⌊x / (n : ℝ)⌋₊, powerSupported_pow le_rfl hfl_ge]
    calc ‖h ⌊x / (n : ℝ)⌋₊‖ ≤ C * (⌊x / (n : ℝ)⌋₊ : ℝ) ^ α := hh _ hfl_ge
      _ ≤ C * (x / (n : ℝ)) ^ α := by gcongr; exact Nat.floor_le (by positivity)
      _ = C * x ^ α * (n : ℝ) ^ (-α) := by
          rw [Real.div_rpow (by linarith) hn_pos.le, Real.rpow_neg hn_pos.le,
            div_eq_mul_inv, mul_assoc]
      _ ≤ (C + 1) * x ^ α * (n : ℝ) ^ (-α) := by gcongr; linarith
  have hsum1 : ‖floorTruncSum (powerSupported 1 h) x A‖ ≤
      (C + 1) * x ^ α * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-α) := by
    rw [floorTruncSum_def, hIco]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm)
  refine hsum1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hmap : ∀ n ∈ Finset.Icc 1 N, Nat.log 2 n ∈ Finset.Icc 0 (Nat.log 2 N) := fun n hn ↦
    Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.log_mono_right (Finset.mem_Icc.mp hn).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]; refine Finset.sum_le_sum fun k _ ↦ ?_
  let S := (Finset.Icc 1 N).filter fun n ↦ Nat.log 2 n = k
  have hS_sub : S ⊆ Finset.Ico (2 ^ k) (2 ^ (k + 1)) := fun n hn ↦ by
    rw [Finset.mem_filter, Finset.mem_Icc] at hn; rw [Finset.mem_Ico, ← hn.2]
    exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) n⟩
  have hS_card : S.card ≤ 2 ^ k := by
    have := (Finset.card_le_card hS_sub).trans_eq (Nat.card_Ico (2 ^ k) (2 ^ (k + 1)))
    rwa [pow_succ, mul_two, Nat.add_sub_cancel] at this
  have hterm_le : ∀ n ∈ S, (n : ℝ) ^ (-α) ≤ ((2 ^ k : ℕ) : ℝ) ^ (-α) := fun n hn ↦
    Real.rpow_le_rpow_of_nonpos (by positivity)
      (by exact_mod_cast (Finset.mem_Ico.mp (hS_sub hn)).1) (by linarith)
  calc ∑ n ∈ S, (n : ℝ) ^ (-α) ≤ ∑ _n ∈ S, ((2 ^ k : ℕ) : ℝ) ^ (-α) := Finset.sum_le_sum hterm_le
    _ = (S.card : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ (-α) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 ^ k : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ (-α) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hS_card) (by positivity)
    _ = ((2 ^ k : ℕ) : ℝ) ^ (1 - α) := by
        nth_rw 1 [← Real.rpow_one ((2 ^ k : ℕ) : ℝ)]
        rw [← Real.rpow_add (by positivity), sub_eq_add_neg]

private lemma spacing_case_one_noncrit {α C : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C) (hα1 : α ≠ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (h : ℕ → ℂ), (∀ d : ℕ, 1 ≤ d → ‖h d‖ ≤ C * (d : ℝ) ^ α) →
      ∀ (x A : ℝ), 1 ≤ x → 0 ≤ A → A ≤ x ^ (1 / 2 : ℝ) →
        ‖floorTruncSum (powerSupported 1 h) x A‖ ≤ K * x ^ α * (A ^ (1 - α) + 1) := by
  rcases lt_trichotomy α 1 with hlt | heq | hgt
  · have hγ : 0 < 1 - α := sub_pos.mpr hlt
    let M : ℝ := 2 ^ (1 - α) / (2 ^ (1 - α) - 1)
    have hM : 0 < M := div_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hγ))
    refine ⟨(C + 1) * M, by positivity, fun h hh x A hx _ hAx ↦ ?_⟩
    by_cases hA1 : A ≤ 1
    · rw [floorTruncSum_eq_zero_of_le_one _ hA1, norm_zero]; positivity
    · push Not at hA1
      have hceil2 : 2 ≤ ⌈A⌉₊ := by have : 1 < ⌈A⌉₊ := Nat.lt_ceil.mpr (by simpa using hA1); omega
      have hN_le : ((2 ^ Nat.log 2 (⌈A⌉₊ - 1) : ℕ) : ℝ) ≤ A := (Nat.cast_le.mpr
        (Nat.pow_log_le_self 2 (by omega))).trans (Nat.lt_ceil.mp (by omega : ⌈A⌉₊ - 1 < ⌈A⌉₊)).le
      have hpowA := Real.rpow_le_rpow (by positivity) hN_le hγ.le
      calc ‖floorTruncSum (powerSupported 1 h) x A‖
          ≤ (C + 1) * x ^ α * (M * ((2 ^ Nat.log 2 (⌈A⌉₊ - 1) : ℕ) : ℝ) ^ (1 - α)) :=
            (spacing_case_one_aux hα hC h hh hx hA1 hAx).trans
              (mul_le_mul_of_nonneg_left (sum_Icc_two_pow_rpow_pos hγ 0 _) (by positivity))
        _ ≤ (C + 1) * x ^ α * (M * (A ^ (1 - α) + 1)) := by gcongr; linarith
        _ = _ := by ring
  · exact absurd heq hα1
  · have hγ : 1 - α < 0 := sub_neg.mpr hgt
    let M : ℝ := 1 / (1 - 2 ^ (1 - α))
    have hM : 0 < M := div_pos zero_lt_one
      (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hγ))
    refine ⟨(C + 1) * M, by positivity, fun h hh x A hx hA hAx ↦ ?_⟩
    by_cases hA1 : A ≤ 1
    · rw [floorTruncSum_eq_zero_of_le_one _ hA1, norm_zero]; positivity
    · push Not at hA1
      have h2 := sum_Icc_two_pow_rpow_neg hγ 0 (Nat.log 2 (⌈A⌉₊ - 1))
      simp only [pow_zero, Nat.cast_one, Real.one_rpow, mul_one] at h2
      refine ((spacing_case_one_aux hα hC h hh hx hA1 hAx).trans
        (mul_le_mul_of_nonneg_left h2 (by positivity))).trans ?_
      nlinarith [mul_nonneg (by positivity : 0 ≤ (C + 1) * x ^ α) hM.le,
        Real.rpow_nonneg hA (1 - α)]

private lemma spacing_case_one_crit {C : ℝ} (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (h : ℕ → ℂ), (∀ d : ℕ, 1 ≤ d → ‖h d‖ ≤ C * (d : ℝ) ^ (1 : ℝ)) →
      ∀ (x A : ℝ), 1 ≤ x → 0 ≤ A → A ≤ x ^ (1 / 2 : ℝ) →
        ‖floorTruncSum (powerSupported 1 h) x A‖ ≤ K * x ^ (1 : ℝ) * (1 + Real.log (max 1 A)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let M : ℝ := 1 + Real.log ((1 : ℕ) : ℝ) / Real.log 2 + 1 / Real.log 2
  have hM : 0 < M := by simp only [M, Nat.cast_one, Real.log_one, zero_div, add_zero]; positivity
  refine ⟨(C + 1) * M, by positivity, fun h hh x A hx _ hAx ↦ ?_⟩
  by_cases hA1 : A ≤ 1
  · rw [floorTruncSum_eq_zero_of_le_one _ hA1, norm_zero]
    exact mul_nonneg (by positivity) (by linarith [Real.log_nonneg (le_max_left 1 A)])
  · push Not at hA1
    have hceil2 : 2 ≤ ⌈A⌉₊ := by have : 1 < ⌈A⌉₊ := Nat.lt_ceil.mpr (by simpa using hA1); omega
    have h1 := spacing_case_one_aux zero_le_one hC h hh hx hA1 hAx
    simp only [sub_self, Real.rpow_zero, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    have hpow : ((2 ^ Nat.log 2 (⌈A⌉₊ - 1) : ℕ) : ℝ) ≤
        ((1 : ℕ) : ℝ) * ((2 ^ 0 : ℕ) : ℝ) * max 1 A := by
      have hp : 2 ^ Nat.log 2 (⌈A⌉₊ - 1) ≤ ⌈A⌉₊ - 1 := Nat.pow_log_le_self 2 (by omega)
      have hNA : ((⌈A⌉₊ - 1 : ℕ) : ℝ) < A := Nat.lt_ceil.mp (by omega)
      simpa using ((Nat.cast_le.mpr hp).trans hNA.le).trans (le_max_right 1 A)
    exact (h1.trans (mul_le_mul_of_nonneg_left (card_Icc_le_of_two_pow_ratio 0
      (Nat.log 2 (⌈A⌉₊ - 1)) 1 (Nat.zero_le _) (le_max_left 1 A) hpow le_rfl)
      (by positivity))).trans_eq (by ring)

end SpacingCaseOne

section SpacingCaseGeTwo

private lemma card_filter_natFloor_div_eq_pow_le_two
    {x A : ℝ} (hAx : A ≤ x ^ (1 / 2 : ℝ)) {r d : ℕ} (hd : 1 ≤ d) :
    ((Finset.Ico 1 ⌈A⌉₊).filter fun (n : ℕ) ↦ ⌊x / (n : ℝ)⌋₊ = d ^ r).card ≤ 2 := by
  let F := (Finset.Ico 1 ⌈A⌉₊).filter fun (n : ℕ) ↦ ⌊x / (n : ℝ)⌋₊ = d ^ r
  by_cases hF : F.Nonempty
  · let m := F.min' hF
    have hm := Finset.mem_filter.mp (F.min'_mem hF); have hm_ico := Finset.mem_Ico.mp hm.1
    have hF_sub : F ⊆ Finset.Icc m (m + 1) := fun n hn ↦ by
      rw [Finset.mem_Icc]; refine ⟨F.min'_le n hn, ?_⟩
      by_contra hgt; push Not at hgt
      have hn_mem := Finset.mem_filter.mp hn; have hn_ico := Finset.mem_Ico.mp hn_mem.1
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm_ico.1
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn_ico.1
      have hnA : (n : ℝ) < A := Nat.lt_ceil.mp hn_ico.2; have hA_pos : 0 < A := by linarith
      have hm_eq : ⌊x / (m : ℝ)⌋₊ = d ^ r := hm.2
      have hx_pos : 0 < x := by
        by_contra hx0; push Not at hx0
        have hfl0 : ⌊x / (m : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr
          ((div_nonpos_of_nonpos_of_nonneg hx0 hm_pos.le).trans_lt zero_lt_one)
        have h1 : 1 ≤ d ^ r := Nat.one_le_pow _ _ hd; omega
      have hn_le : (n : ℝ) ≤ x / ((d ^ r : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast Nat.pow_pos hd), mul_comm]
        exact (le_div_iff₀ hn_pos).mp (hn_mem.2 ▸ Nat.floor_le (by positivity))
      have hm_gt : x / ((d ^ r + 1 : ℕ) : ℝ) < m := by
        rw [div_lt_iff₀ (by positivity), mul_comm]
        have hlt : x / (m : ℝ) < ((d ^ r + 1 : ℕ) : ℝ) := by
          rw [← hm_eq]; exact_mod_cast Nat.lt_floor_add_one (x / (m : ℝ))
        exact (div_lt_iff₀ hm_pos).mp hlt
      have hdr_gt : x / A < ((d ^ r + 1 : ℕ) : ℝ) :=
        (div_lt_div_of_pos_left hx_pos hn_pos hnA).trans
          (by rw [← hn_mem.2]; exact_mod_cast Nat.lt_floor_add_one (x / (n : ℝ)))
      have hAsq : A ^ 2 ≤ x := (pow_le_pow_left₀ hA_pos.le hAx 2).trans_eq
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num)
      have h1 : x / 2 < ((d ^ r + 1 : ℕ) : ℝ) ^ 2 / 2 := by
        have hsq := pow_lt_pow_left₀ hdr_gt (by positivity) (by norm_num : 2 ≠ 0)
        have h3 : x / 2 ≤ x ^ 2 / (2 * A ^ 2) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith [hAsq]
        rw [div_pow] at hsq; linarith [show x ^ 2 / (2 * A ^ 2) = (x ^ 2 / A ^ 2) / 2 by ring]
      have h2 : ((d ^ r + 1 : ℕ) : ℝ) ^ 2 / 2 ≤ ((d ^ r : ℕ) : ℝ) * ((d ^ r + 1 : ℕ) : ℝ) := by
        have : 1 ≤ d ^ r := Nat.one_le_pow _ _ hd
        have : ((d ^ r + 1 : ℕ) : ℝ) ≤ 2 * ((d ^ r : ℕ) : ℝ) := by norm_cast; omega
        nlinarith [show (0 : ℝ) < (d ^ r + 1 : ℕ) by positivity]
      have hdiv_lt2 : x / (((d ^ r : ℕ) : ℝ) * ((d ^ r + 1 : ℕ) : ℝ)) < 2 := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      have hdiff_eq : x / ((d ^ r : ℕ) : ℝ) - x / ((d ^ r + 1 : ℕ) : ℝ) =
          x / (((d ^ r : ℕ) : ℝ) * ((d ^ r + 1 : ℕ) : ℝ)) := by
        field_simp [(by positivity : ((d ^ r : ℕ) : ℝ) ≠ 0),
          (by positivity : ((d ^ r + 1 : ℕ) : ℝ) ≠ 0)]; push_cast; ring
      have hmn : (m : ℝ) + 2 ≤ n := by exact_mod_cast (by omega : m + 2 ≤ n)
      linarith [hn_le, hm_gt, hdiff_eq, hdiv_lt2, hmn]
    exact (Finset.card_le_card hF_sub).trans (by rw [Nat.card_Icc]; omega)
  · rw [Finset.not_nonempty_iff_eq_empty] at hF; simp [F, hF]

private lemma active_d_bounds {r : ℕ} (hr : 1 ≤ r) {x A : ℝ} (hx : 1 ≤ x)
    {d n : ℕ} (hd : 1 ≤ d) (hn : n ∈ Finset.Ico 1 ⌈A⌉₊) (hfl : ⌊x / (n : ℝ)⌋₊ = d ^ r) :
    (x / (2 * A)) ^ (1 / (r : ℝ)) < (d : ℝ) ∧ (d : ℝ) ≤ x ^ (1 / (r : ℝ)) := by
  have hn_ico := Finset.mem_Ico.mp hn; have hnA : (n : ℝ) < A := Nat.lt_ceil.mp hn_ico.2
  have hn_pos : (0 : ℝ) < n := (by exact_mod_cast hn_ico.1); have hA_pos : 0 < A := by linarith
  have hdr_le : ((d ^ r : ℕ) : ℝ) ≤ x :=
    (by rw [← hfl]; exact Nat.floor_le (by positivity) : ((d ^ r : ℕ) : ℝ) ≤ x / (n : ℝ)).trans
      (div_le_self (by positivity) (by exact_mod_cast hn_ico.1))
  have hdr_gt : x / (2 * A) < ((d ^ r : ℕ) : ℝ) := by
    have h1 : x / A < x / (n : ℝ) := div_lt_div_of_pos_left (by positivity) hn_pos hnA
    have h2 : x / (n : ℝ) < ((d ^ r + 1 : ℕ) : ℝ) := by
      rw [← hfl]; exact_mod_cast Nat.lt_floor_add_one (x / (n : ℝ))
    have h3 : ((d ^ r + 1 : ℕ) : ℝ) ≤ 2 * ((d ^ r : ℕ) : ℝ) := by
      have : 1 ≤ d ^ r := Nat.one_le_pow _ _ hd; norm_cast; omega
    linarith [show x / (2 * A) = (x / A) / 2 by ring]
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hd_eq : (d : ℝ) = ((d ^ r : ℕ) : ℝ) ^ (1 / (r : ℝ)) := by
    push_cast; rw [← Real.rpow_natCast (d : ℝ) r, ← Real.rpow_mul (Nat.cast_nonneg d),
      mul_one_div_cancel hr_pos.ne', Real.rpow_one]
  exact ⟨hd_eq ▸ Real.rpow_lt_rpow (by positivity) hdr_gt (one_div_pos.mpr hr_pos),
    hd_eq ▸ Real.rpow_le_rpow (by positivity) hdr_le (one_div_pos.mpr hr_pos).le⟩

private lemma floor_div_sub_bounds {r D w nw : ℕ} {x : ℝ} (hx : 1 ≤ x) (hD : 1 ≤ D) (hwD : D ≤ w)
    (hnw : 1 ≤ nw) (hfl : ⌊x / (nw : ℝ)⌋₊ = w ^ r) :
    0 ≤ x / (w : ℝ) ^ r - (nw : ℝ) ∧ x / (w : ℝ) ^ r - (nw : ℝ) ≤ x / (D : ℝ) ^ (2 * r) := by
  have hx0 : 0 < x := by linarith
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
  have hwr_pos : (0 : ℝ) < (w : ℝ) ^ r := pow_pos (by exact_mod_cast hD.trans hwD) r
  have hnw_pos : (0 : ℝ) < nw := by exact_mod_cast hnw
  have hnw_le : (nw : ℝ) ≤ x / (w : ℝ) ^ r := by
    rw [le_div_iff₀ hwr_pos]
    have := (le_div_iff₀ hnw_pos).mp (hfl ▸ Nat.floor_le (div_nonneg hx0.le hnw_pos.le) :
      ((w ^ r : ℕ) : ℝ) ≤ x / (nw : ℝ))
    push_cast at this; linarith
  have hnw_gt : x / ((w : ℝ) ^ r + 1) < (nw : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]
    have hlt : x / (nw : ℝ) < ((w ^ r : ℕ) : ℝ) + 1 := by
      rw [← hfl]; exact Nat.lt_floor_add_one (x / (nw : ℝ))
    have := (div_lt_iff₀ hnw_pos).mp hlt
    push_cast at this; linarith
  refine ⟨sub_nonneg.mpr hnw_le, ?_⟩
  have hDv : (D : ℝ) ^ r ≤ (w : ℝ) ^ r := pow_le_pow_left₀ hD_pos.le (by exact_mod_cast hwD) r
  have hden : (D : ℝ) ^ (2 * r) ≤ (w : ℝ) ^ r * ((w : ℝ) ^ r + 1) :=
    (show (D : ℝ) ^ (2 * r) = (D : ℝ) ^ r * (D : ℝ) ^ r by rw [two_mul, pow_add]).trans_le
      ((mul_le_mul hDv hDv (by positivity) (by positivity)).trans (by nlinarith))
  exact (by linarith : x / (w : ℝ) ^ r - (nw : ℝ) ≤ x / (w : ℝ) ^ r - x / ((w : ℝ) ^ r + 1)).trans
    ((show x / (w : ℝ) ^ r - x / ((w : ℝ) ^ r + 1) = x / ((w : ℝ) ^ r * ((w : ℝ) ^ r + 1)) by
      field_simp [hwr_pos.ne', (by positivity : (w : ℝ) ^ r + 1 ≠ 0)]; ring) ▸
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden)

private lemma abs_homogenize2_le (P : Polynomial ℤ) {l u v D : ℕ} (hl : 1 ≤ l)
    (hu : u ≤ 2 * D) (hv : v ≤ 2 * D) :
    |(Polynomial.homogenize2 P (l - 1) (u : ℤ) (v : ℤ) : ℝ)| ≤
      ∑ j ∈ Finset.range l, |(P.coeff j : ℝ)| * (2 * (D : ℝ)) ^ (l - 1) := by
  rw [Polynomial.homogenize2_def]; push_cast; rw [show l - 1 + 1 = l by omega]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hjl : j < l := Finset.mem_range.mp hj
  have hu_abs : |(u : ℝ)| = (u : ℝ) := abs_of_nonneg (Nat.cast_nonneg u)
  have hv_abs : |(v : ℝ)| = (v : ℝ) := abs_of_nonneg (Nat.cast_nonneg v)
  rw [abs_mul, abs_mul, abs_pow, abs_pow, hu_abs, hv_abs]
  have hu_le : (u : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast hu
  have hv_le : (v : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast hv
  calc |(P.coeff j : ℝ)| * (u : ℝ) ^ j * (v : ℝ) ^ (l - 1 - j)
      ≤ |(P.coeff j : ℝ)| * (2 * (D : ℝ)) ^ j * (2 * (D : ℝ)) ^ (l - 1 - j) := by gcongr
    _ = |(P.coeff j : ℝ)| * (2 * (D : ℝ)) ^ (l - 1) := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : j ≤ l - 1)]

private noncomputable def huxleyNairCoeffSum (r l : ℕ) : ℝ :=
  ∑ j ∈ Finset.range l,
    (|((Polynomial.huxleyNairP r l).coeff j : ℝ)| + |((Polynomial.huxleyNairQ r l).coeff j : ℝ)|)

private lemma one_le_huxleyNairCoeffSum {r l : ℕ} (hl : 1 ≤ l) : 1 ≤ huxleyNairCoeffSum r l := by
  have hp := Polynomial.coeff_huxleyNairP_pos (r := r) (l := l) (j := 0) (by omega)
  have hP0 : (1 : ℝ) ≤ |((Polynomial.huxleyNairP r l).coeff 0 : ℝ)| :=
    (show (1 : ℝ) ≤ ((Polynomial.huxleyNairP r l).coeff 0 : ℝ) by exact_mod_cast hp).trans
      (le_abs_self _)
  dsimp [huxleyNairCoeffSum]
  linarith [abs_nonneg ((Polynomial.huxleyNairQ r l).coeff 0 : ℝ), Finset.single_le_sum
    (f := fun j ↦ |((Polynomial.huxleyNairP r l).coeff j : ℝ)| +
      |((Polynomial.huxleyNairQ r l).coeff j : ℝ)|)
    (fun j _ ↦ by positivity) (Finset.mem_range.mpr (by omega : 0 < l))]

private noncomputable def spacingThreshRL (r l : ℕ) : ℝ :=
  min 1 (1 / (2 ^ (r + 1) * (2 * (huxleyNairCoeffSum r l * 2 ^ (l - 1)))))

private lemma spacingThreshRL_pos {r l : ℕ} (hl : 1 ≤ l) : 0 < spacingThreshRL r l := by
  have := one_le_huxleyNairCoeffSum (r := r) hl; exact lt_min zero_lt_one (by positivity)

private noncomputable def huxleyNairConst (r l : ℕ) : ℝ :=
  if h : 1 ≤ l ∧ l ≤ r then
    (Polynomial.exists_pos_abs_eval_huxleyNairP_mul_sub_le h.1 h.2).choose else 1

private lemma huxleyNairConst_pos {r l : ℕ} (hl : 1 ≤ l) (hlr : l ≤ r) :
    0 < huxleyNairConst r l := by
  dsimp [huxleyNairConst]; split_ifs with h
  · exact (Polynomial.exists_pos_abs_eval_huxleyNairP_mul_sub_le h.1 h.2).choose_spec.1
  · exact absurd ⟨hl, hlr⟩ h

private lemma abs_eval_huxleyNair_le {r l : ℕ} (hl : 1 ≤ l) (hlr : l ≤ r) {t : ℝ} (ht : |t| ≤ 1) :
    |Polynomial.eval t ((Polynomial.huxleyNairP r l).map (Int.castRingHom ℝ)) * (1 - t) ^ r -
      Polynomial.eval t ((Polynomial.huxleyNairQ r l).map (Int.castRingHom ℝ))| ≤
        huxleyNairConst r l * |t| ^ (2 * l - 1) := by
  dsimp [huxleyNairConst]; split_ifs with h
  · exact (Polynomial.exists_pos_abs_eval_huxleyNairP_mul_sub_le h.1 h.2).choose_spec.2 t ht
  · exact absurd ⟨hl, hlr⟩ h

private noncomputable def spacingWidthConst (r l : ℕ) : ℝ :=
  min (1 / 2) ((1 / (4 * (huxleyNairConst r l * 2 ^ (r - l)))) ^ (1 / ((2 * l - 1 : ℕ) : ℝ)))

private lemma spacingWidthConst_pos {r l : ℕ} (hl : 1 ≤ l) (hlr : l ≤ r) :
    0 < spacingWidthConst r l :=
  have := huxleyNairConst_pos hl hlr
  lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)

private lemma spacingWidthConst_pow_le {r l : ℕ} (hl : 1 ≤ l) (hlr : l ≤ r) :
    spacingWidthConst r l ^ (2 * l - 1) ≤ 1 / (4 * (huxleyNairConst r l * 2 ^ (r - l))) := by
  have := huxleyNairConst_pos hl hlr; have hpos := spacingWidthConst_pos hl hlr
  exact (pow_le_pow_left₀ hpos.le (min_le_right _ _) (2 * l - 1)).trans_eq
    (rpow_one_div_pow (by positivity) (by omega : 1 ≤ 2 * l - 1))

private lemma abs_homogenize2_step_diff_le {r l : ℕ} (hl : 1 ≤ l) (hlr : l ≤ r)
    {D u v n_v n_vu : ℕ} {x : ℝ} (hx : 1 ≤ x) (hD : 1 ≤ D)
    (hu : 1 ≤ u) (huD : u < D) (hvD : D ≤ v) (hv2D : v < 2 * D) (hvuD : D ≤ v - u)
    (hn_v : 1 ≤ n_v) (hn_vu : 1 ≤ n_vu)
    (hfl_v : ⌊x / (n_v : ℝ)⌋₊ = v ^ r) (hfl_vu : ⌊x / (n_vu : ℝ)⌋₊ = (v - u) ^ r) :
    let P := Polynomial.huxleyNairP r l; let Q := Polynomial.huxleyNairQ r l
    |(Polynomial.homogenize2 P (l - 1) (u : ℤ) (v : ℤ) : ℝ) * (n_v : ℝ) -
        (Polynomial.homogenize2 Q (l - 1) (u : ℤ) (v : ℤ) : ℝ) * (n_vu : ℝ)| ≤
      (huxleyNairConst r l * 2 ^ (r - l)) * x * (u : ℝ) ^ (2 * l - 1) / (D : ℝ) ^ (r + l) +
        (huxleyNairCoeffSum r l * 2 ^ (l - 1)) * x / (D : ℝ) ^ (2 * r + 1 - l) := by
  intro P Q; have hHN_pos := huxleyNairConst_pos hl hlr
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
  have hv_pos : (0 : ℝ) < v := by exact_mod_cast (hD.trans hvD)
  have hvr_pos : (0 : ℝ) < (v : ℝ) ^ r := pow_pos hv_pos r
  have hvur_pos : (0 : ℝ) < ((v - u : ℕ) : ℝ) ^ r := pow_pos (by exact_mod_cast hD.trans hvuD) r
  have h_θv := floor_div_sub_bounds hx hD hvD hn_v hfl_v
  have h_θvu := floor_div_sub_bounds hx hD hvuD hn_vu hfl_vu
  let P0 : ℝ := (Polynomial.homogenize2 P (l - 1) (u : ℤ) (v : ℤ) : ℝ)
  let Q0 : ℝ := (Polynomial.homogenize2 Q (l - 1) (u : ℤ) (v : ℤ) : ℝ)
  let θ₁ : ℝ := x / (v : ℝ) ^ r - (n_v : ℝ); let θ₂ : ℝ := x / ((v - u : ℕ) : ℝ) ^ r - (n_vu : ℝ)
  have hP0_eq : P0 = Polynomial.eval ((u : ℝ) / (v : ℝ)) (P.map (Int.castRingHom ℝ)) *
      (v : ℝ) ^ (l - 1) := by
    simpa [P0] using Polynomial.homogenize2_eq_eval_real
      (le_of_eq (Polynomial.natDegree_huxleyNairP hl)) (u : ℤ) (by omega : (v : ℤ) ≠ 0)
  have hQ0_eq : Q0 = Polynomial.eval ((u : ℝ) / (v : ℝ)) (Q.map (Int.castRingHom ℝ)) *
      (v : ℝ) ^ (l - 1) := by
    simpa [Q0] using Polynomial.homogenize2_eq_eval_real
      (le_of_eq (Polynomial.natDegree_huxleyNairQ hl)) (u : ℤ) (by omega : (v : ℤ) ≠ 0)
  have huv_le : |(u : ℝ) / (v : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one hv_pos]; exact_mod_cast (huD.le.trans hvD)
  have hpoly_id : P0 * ((v - u : ℕ) : ℝ) ^ r - Q0 * (v : ℝ) ^ r =
      (Polynomial.eval ((u : ℝ) / (v : ℝ)) (P.map (Int.castRingHom ℝ)) *
          (1 - (u : ℝ) / (v : ℝ)) ^ r -
        Polynomial.eval ((u : ℝ) / (v : ℝ)) (Q.map (Int.castRingHom ℝ))) *
          (v : ℝ) ^ (r + l - 1) := by
    rw [hP0_eq, hQ0_eq, Nat.cast_sub (by omega)]
    have h1sub : (1 - (u : ℝ) / (v : ℝ)) ^ r * (v : ℝ) ^ r = ((v : ℝ) - (u : ℝ)) ^ r := by
      rw [← mul_pow]; congr 1; field_simp [hv_pos.ne']
    rw [show (v : ℝ) ^ (r + l - 1) = (v : ℝ) ^ r * (v : ℝ) ^ (l - 1) by
      rw [← pow_add]; congr 1; omega, ← h1sub]; ring
  have hpoly_bd : |P0 * ((v - u : ℕ) : ℝ) ^ r - Q0 * (v : ℝ) ^ r| ≤
      (huxleyNairConst r l * 2 ^ (r - l)) * (u : ℝ) ^ (2 * l - 1) * (D : ℝ) ^ (r - l) := by
    have hpow_v : (v : ℝ) ^ (r + l - 1) = (v : ℝ) ^ (2 * l - 1) * (v : ℝ) ^ (r - l) := by
      rw [← pow_add]; congr 1; omega
    have hv_le_2D : (v : ℝ) ^ (r - l) ≤ (2 * (D : ℝ)) ^ (r - l) :=
      pow_le_pow_left₀ hv_pos.le (by exact_mod_cast hv2D.le) (r - l)
    have h1 := mul_le_mul_of_nonneg_right (abs_eval_huxleyNair_le hl hlr huv_le)
      (pow_nonneg hv_pos.le (r + l - 1))
    rw [hpoly_id, abs_mul, abs_of_nonneg (pow_nonneg hv_pos.le _), hpow_v]
    rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg u) hv_pos.le), div_pow, hpow_v] at h1
    have h2 : huxleyNairConst r l * ((u : ℝ) ^ (2 * l - 1) / (v : ℝ) ^ (2 * l - 1)) *
        ((v : ℝ) ^ (2 * l - 1) * (v : ℝ) ^ (r - l)) =
        huxleyNairConst r l * (u : ℝ) ^ (2 * l - 1) * (v : ℝ) ^ (r - l) := by
      field_simp [(pow_pos hv_pos (2 * l - 1)).ne']
    exact ((h1.trans_eq h2).trans (mul_le_mul_of_nonneg_left hv_le_2D (by positivity))).trans_eq
      (by rw [mul_pow]; ring)
  have hP0Q0_bd : |P0| + |Q0| ≤ huxleyNairCoeffSum r l * 2 ^ (l - 1) * (D : ℝ) ^ (l - 1) := by
    refine (add_le_add (abs_homogenize2_le P hl (by omega) hv2D.le)
      (abs_homogenize2_le Q hl (by omega) hv2D.le)).trans_eq ?_
    rw [← Finset.sum_add_distrib, show huxleyNairCoeffSum r l * 2 ^ (l - 1) * (D : ℝ) ^ (l - 1) =
        huxleyNairCoeffSum r l * (2 * (D : ℝ)) ^ (l - 1) by rw [mul_pow]; ring,
      show huxleyNairCoeffSum r l * (2 * (D : ℝ)) ^ (l - 1) =
        ∑ j ∈ Finset.range l, (|(P.coeff j : ℝ)| + |(Q.coeff j : ℝ)|) * (2 * (D : ℝ)) ^ (l - 1)
      by dsimp [huxleyNairCoeffSum, P, Q]; rw [Finset.sum_mul]]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsplit : P0 * (n_v : ℝ) - Q0 * (n_vu : ℝ) = (x / ((v : ℝ) ^ r * ((v - u : ℕ) : ℝ) ^ r)) *
      (P0 * ((v - u : ℕ) : ℝ) ^ r - Q0 * (v : ℝ) ^ r) + (Q0 * θ₂ - P0 * θ₁) := by
    dsimp [θ₁, θ₂]; field_simp [hvr_pos.ne', hvur_pos.ne']; ring
  have hden2r : (D : ℝ) ^ (2 * r) ≤ (v : ℝ) ^ r * ((v - u : ℕ) : ℝ) ^ r :=
    (show (D : ℝ) ^ (2 * r) = (D : ℝ) ^ r * (D : ℝ) ^ r by rw [two_mul, pow_add]).trans_le
      (mul_le_mul (pow_le_pow_left₀ hD_pos.le (by exact_mod_cast hvD) r)
        (pow_le_pow_left₀ hD_pos.le (by exact_mod_cast hvuD) r) (by positivity) (by positivity))
  have hterm1 : |(x / ((v : ℝ) ^ r * ((v - u : ℕ) : ℝ) ^ r)) *
      (P0 * ((v - u : ℕ) : ℝ) ^ r - Q0 * (v : ℝ) ^ r)| ≤
      (huxleyNairConst r l * 2 ^ (r - l)) * x * (u : ℝ) ^ (2 * l - 1) / (D : ℝ) ^ (r + l) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hpow_rl : (D : ℝ) ^ (2 * r) = (D : ℝ) ^ (r + l) * (D : ℝ) ^ (r - l) := by
      rw [← pow_add]; congr 1; omega
    refine (mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity) hden2r) hpoly_bd
      (by positivity) (by positivity)).trans_eq ?_
    rw [hpow_rl]; field_simp [(pow_pos hD_pos (r + l)).ne', (pow_pos hD_pos (r - l)).ne']
  have hterm2 : |Q0 * θ₂ - P0 * θ₁| ≤
      (huxleyNairCoeffSum r l * 2 ^ (l - 1)) * x / (D : ℝ) ^ (2 * r + 1 - l) := by
    have hpow_2rl : (D : ℝ) ^ (2 * r) = (D : ℝ) ^ (2 * r + 1 - l) * (D : ℝ) ^ (l - 1) := by
      rw [← pow_add]; congr 1; omega
    have h1 : |Q0 * θ₂ - P0 * θ₁| ≤ (|P0| + |Q0|) * (x / (D : ℝ) ^ (2 * r)) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg h_θvu.1, abs_of_nonneg h_θv.1]
      exact (add_le_add (mul_le_mul_of_nonneg_left h_θvu.2 (abs_nonneg Q0))
        (mul_le_mul_of_nonneg_left h_θv.2 (abs_nonneg P0))).trans_eq (by ring)
    refine (h1.trans (mul_le_mul_of_nonneg_right hP0Q0_bd (by positivity))).trans_eq ?_
    rw [hpow_2rl]; field_simp [(pow_pos hD_pos (2 * r + 1 - l)).ne', (pow_pos hD_pos (l - 1)).ne']
  rw [hsplit]; exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)

private lemma width_L_le_half_D {r l D : ℕ} (hl : 1 ≤ l) (hlr : l ≤ r) {C3 x : ℝ}
    (hx : 1 ≤ x) (hD : 1 ≤ D) (hDx : (D : ℝ) ^ r ≤ x) (hC3_pos : 0 ≤ C3) (hC3_half : C3 ≤ 1 / 2) :
    C3 * (D : ℝ) ^ (((l + r : ℕ) : ℝ) / ((2 * l - 1 : ℕ) : ℝ)) *
        x ^ (-((1 : ℝ) / ((2 * l - 1 : ℕ) : ℝ))) ≤ (1 / 2) * (D : ℝ) := by
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
  have h2l_pos : (0 : ℝ) < ((2 * l - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * l - 1)
  have hratio : ((D : ℝ) ^ (r + 1 - l) / x) ^ (1 / ((2 * l - 1 : ℕ) : ℝ)) ≤ 1 :=
    Real.rpow_le_one (by positivity) ((div_le_one (by positivity)).mpr
      ((pow_le_pow_right₀ (by exact_mod_cast hD) (by omega)).trans hDx)) (by positivity)
  have hD_split : (D : ℝ) * (D : ℝ) ^ ((r + 1 - l : ℕ) * (1 / ((2 * l - 1 : ℕ) : ℝ))) =
      (D : ℝ) ^ (((l + r : ℕ) : ℝ) / ((2 * l - 1 : ℕ) : ℝ)) := by
    nth_rw 1 [← Real.rpow_one (D : ℝ)]; rw [← Real.rpow_add hD_pos]; congr 1
    rw [show (l + r : ℕ) = (2 * l - 1) + (r + 1 - l) by omega, Nat.cast_add, add_div,
      div_self h2l_pos.ne']; ring
  rw [mul_assoc, show (D : ℝ) ^ (((l + r : ℕ) : ℝ) / ((2 * l - 1 : ℕ) : ℝ)) *
      x ^ (-((1 : ℝ) / ((2 * l - 1 : ℕ) : ℝ))) =
      (D : ℝ) * ((D : ℝ) ^ (r + 1 - l) / x) ^ (1 / ((2 * l - 1 : ℕ) : ℝ)) by
    rw [← hD_split, mul_assoc, Real.rpow_neg (by linarith), ← div_eq_mul_inv,
      Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast (D : ℝ) (r + 1 - l),
      ← Real.rpow_mul hD_pos.le]]
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hratio) hC3_pos).trans
    (mul_le_mul_of_nonneg_right hC3_half hD_pos.le)

private lemma homogenize2_step_diff_eq_zero {r l : ℕ} (hr : 2 ≤ r) (hl : 1 ≤ l) (hlr : l ≤ r)
    {C_rl : ℝ} (hCr_pos : 0 < C_rl) (hCr_le : C_rl ≤ spacingThreshRL r l)
    {x A : ℝ} (hx : 1 ≤ x) (hA : 1 < A)
    (hAx : A ≤ C_rl * x ^ (((r + 1 - l : ℕ) : ℝ) / ((2 * r + 1 - l : ℕ) : ℝ)))
    {D u v n_v n_vu : ℕ} (hD : 1 ≤ D) (hu : 1 ≤ u) (hvD : D ≤ v) (hv2D : v < 2 * D)
    (hvuD : D ≤ v - u)
    (hL : (u : ℝ) ≤ spacingWidthConst r l *
      (D : ℝ) ^ (((l + r : ℕ) : ℝ) / ((2 * l - 1 : ℕ) : ℝ)) *
      x ^ (-((1 : ℝ) / ((2 * l - 1 : ℕ) : ℝ))))
    (hn_v : n_v ∈ Finset.Ico 1 ⌈A⌉₊) (hn_vu : n_vu ∈ Finset.Ico 1 ⌈A⌉₊)
    (hfl_v : ⌊x / (n_v : ℝ)⌋₊ = v ^ r) (hfl_vu : ⌊x / (n_vu : ℝ)⌋₊ = (v - u) ^ r) :
    Polynomial.homogenize2 (Polynomial.huxleyNairP r l) (l - 1) (u : ℤ) (v : ℤ) * (n_v : ℤ) =
      Polynomial.homogenize2 (Polynomial.huxleyNairQ r l) (l - 1) (u : ℤ) (v : ℤ) * (n_vu : ℤ) := by
  let P := Polynomial.huxleyNairP r l; let Q := Polynomial.huxleyNairQ r l
  let C1 : ℝ := huxleyNairConst r l * 2 ^ (r - l)
  let C2 : ℝ := huxleyNairCoeffSum r l * 2 ^ (l - 1)
  let C3 : ℝ := spacingWidthConst r l
  have hHN_pos := huxleyNairConst_pos hl hlr; have hC3_pos := spacingWidthConst_pos hl hlr
  have hC3_half : C3 ≤ 1 / 2 := min_le_left _ _
  have hC3_pow : C3 ^ (2 * l - 1) ≤ 1 / (4 * C1) := spacingWidthConst_pow_le hl hlr
  have hCr_le2 : C_rl ≤ 1 / (2 ^ (r + 1) * (2 * C2)) := hCr_le.trans (min_le_right _ _)
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
  have hC2_ge1 : 1 ≤ C2 :=
    one_le_mul_of_one_le_of_one_le (one_le_huxleyNairCoeffSum hl) (one_le_pow₀ (by norm_num))
  have hv_act := active_d_bounds (by omega : 1 ≤ r) hx (hD.trans hvD) hn_v hfl_v
  have hDr_gt : x / (2 ^ (r + 1) * A) < (D : ℝ) ^ r := by
    have h2 := pow_lt_pow_left₀ (hv_act.1.trans (by exact_mod_cast hv2D : (v : ℝ) < 2 * (D : ℝ)))
      (by positivity) (by omega : r ≠ 0)
    rw [rpow_one_div_pow (by positivity) (by omega), mul_pow] at h2
    rw [show x / (2 ^ (r + 1) * A) = (x / (2 * A)) / 2 ^ r by rw [pow_succ']; ring,
      div_lt_iff₀ (by positivity)]; linarith
  have hD_le_x : (D : ℝ) ^ r ≤ x :=
    (pow_le_pow_left₀ hD_pos.le ((by exact_mod_cast hvD : (D : ℝ) ≤ v).trans hv_act.2)
      r).trans_eq (rpow_one_div_pow (by linarith) (by omega))
  have hu_lt_D : u < D := by
    have hL_le := width_L_le_half_D hl hlr hx hD hD_le_x hC3_pos.le hC3_half
    exact_mod_cast (show (u : ℝ) < (D : ℝ) by linarith [hL.trans hL_le])
  have hmain := abs_homogenize2_step_diff_le hl hlr hx hD hu hu_lt_D hvD hv2D hvuD
    (Finset.mem_Ico.mp hn_v).1 (Finset.mem_Ico.mp hn_vu).1 hfl_v hfl_vu
  have hterm1_lt : C1 * x * (u : ℝ) ^ (2 * l - 1) / (D : ℝ) ^ (r + l) < 1 / 2 := by
    have h2l_pos : (0 : ℝ) < ((2 * l - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * l - 1)
    have hC1_pos : 0 < C1 := mul_pos hHN_pos (by positivity)
    have hu_pow : (u : ℝ) ^ (2 * l - 1) ≤ C3 ^ (2 * l - 1) * (D : ℝ) ^ (l + r) / x :=
      (pow_le_pow_left₀ (Nat.cast_nonneg u) hL (2 * l - 1)).trans_eq (by
        rw [mul_pow, mul_pow,
          ← Real.rpow_natCast ((D : ℝ) ^ (((l + r : ℕ) : ℝ) / ((2 * l - 1 : ℕ) : ℝ))) (2 * l - 1),
          ← Real.rpow_natCast (x ^ (-((1 : ℝ) / ((2 * l - 1 : ℕ) : ℝ)))) (2 * l - 1),
          ← Real.rpow_mul hD_pos.le, ← Real.rpow_mul (by linarith),
          div_mul_cancel₀ _ h2l_pos.ne', Real.rpow_natCast, neg_mul,
          one_div_mul_cancel h2l_pos.ne', Real.rpow_neg_one, div_eq_mul_inv])
    calc _ ≤ C1 * x * (C3 ^ (2 * l - 1) * (D : ℝ) ^ (l + r) / x) / (D : ℝ) ^ (r + l) := by gcongr
      _ = C1 * C3 ^ (2 * l - 1) := by
          rw [add_comm r l]; field_simp [(by linarith : x ≠ 0), (pow_pos hD_pos (l + r)).ne']
      _ ≤ C1 * (1 / (4 * C1)) := by gcongr
      _ < 1 / 2 := by rw [show C1 * (1 / (4 * C1)) = 1 / 4 by field_simp [hC1_pos.ne']]; norm_num
  have hterm2_lt : C2 * x / (D : ℝ) ^ (2 * r + 1 - l) < 1 / 2 := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have h2rl_ne : ((2 * r + 1 - l : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * r + 1 - l ≠ 0)
    have h1 : 2 * C2 ≤ 1 / (2 ^ (r + 1) * C_rl) := by
      rw [le_div_iff₀ (mul_pos (by positivity) hCr_pos)]
      calc 2 * C2 * (2 ^ (r + 1) * C_rl) = (2 ^ (r + 1) * (2 * C2)) * C_rl := by ring
        _ ≤ (2 ^ (r + 1) * (2 * C2)) * (1 / (2 ^ (r + 1) * (2 * C2))) :=
            mul_le_mul_of_nonneg_left hCr_le2 (by positivity)
        _ = 1 := by field_simp [(by positivity : (2 : ℝ) ^ (r + 1) ≠ 0), (by positivity : C2 ≠ 0)]
    have haddR : ((r + 1 - l : ℕ) : ℝ) + (r : ℝ) = ((2 * r + 1 - l : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (r + 1 - l) + r = 2 * r + 1 - l)
    have hDr_ge : (2 * C2) * x ^ ((r : ℝ) / ((2 * r + 1 - l : ℕ) : ℝ)) < (D : ℝ) ^ r :=
      calc _ ≤ (1 / (2 ^ (r + 1) * C_rl)) * x ^ ((r : ℝ) / ((2 * r + 1 - l : ℕ) : ℝ)) := by
            gcongr
        _ = x / (2 ^ (r + 1) * (C_rl *
              x ^ (((r + 1 - l : ℕ) : ℝ) / ((2 * r + 1 - l : ℕ) : ℝ)))) := by
            rw [show x ^ ((r : ℝ) / ((2 * r + 1 - l : ℕ) : ℝ)) =
                x ^ (1 : ℝ) * x ^ (-(((r + 1 - l : ℕ) : ℝ) / ((2 * r + 1 - l : ℕ) : ℝ))) by
              rw [← Real.rpow_add (by linarith)]; congr 2
              rw [show (r : ℝ) = ((2 * r + 1 - l : ℕ) : ℝ) - ((r + 1 - l : ℕ) : ℝ) by linarith]
              field_simp [h2rl_ne]; ring, Real.rpow_one, Real.rpow_neg (by linarith)]; ring
        _ ≤ x / (2 ^ (r + 1) * A) := by gcongr
        _ < (D : ℝ) ^ r := hDr_gt
    have hexp : 1 ≤ ((2 * r + 1 - l : ℕ) : ℝ) / (r : ℝ) :=
      (one_le_div hr_pos).mpr (by exact_mod_cast (by omega : r ≤ 2 * r + 1 - l))
    have hpow_2rl := (Real.rpow_lt_rpow (by positivity) hDr_ge (by positivity :
      0 < ((2 * r + 1 - l : ℕ) : ℝ) / (r : ℝ))).trans_eq (by
        rw [← Real.rpow_natCast (D : ℝ) r, ← Real.rpow_mul hD_pos.le,
          mul_div_cancel₀ _ hr_pos.ne', Real.rpow_natCast])
    have hlhs_ge : (2 * C2) * x ≤ ((2 * C2) * x ^ ((r : ℝ) / ((2 * r + 1 - l : ℕ) : ℝ))) ^
          (((2 * r + 1 - l : ℕ) : ℝ) / (r : ℝ)) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by linarith),
        show ((r : ℝ) / ((2 * r + 1 - l : ℕ) : ℝ)) * (((2 * r + 1 - l : ℕ) : ℝ) / (r : ℝ)) = 1
          by field_simp [hr_pos.ne', h2rl_ne], Real.rpow_one]
      exact mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_one_le (by linarith) hexp)
        (by linarith)
    rw [div_lt_iff₀ (by positivity)]; linarith [hlhs_ge.trans_lt hpow_2rl]
  have hlt1 : (((Polynomial.homogenize2 P (l - 1) (u : ℤ) (v : ℤ) * (n_v : ℤ) -
      Polynomial.homogenize2 Q (l - 1) (u : ℤ) (v : ℤ) * (n_vu : ℤ) : ℤ) : ℝ)) ∈
      Set.Ioo (-1 : ℝ) 1 := by
    rw [Set.mem_Ioo, ← abs_lt]; push_cast; exact hmain.trans_lt (by linarith)
  exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp (by exact_mod_cast abs_lt.mpr hlt1))

private lemma card_block_le_two_mul {r l : ℕ} (hr : 2 ≤ r) (hl : 1 ≤ l) (hlr : l ≤ r)
    {C_rl : ℝ} (hCr_pos : 0 < C_rl) (hCr_le : C_rl ≤ spacingThreshRL r l)
    {x A : ℝ} (hx : 1 ≤ x) (hA : 1 < A)
    (hAx : A ≤ C_rl * x ^ (((r + 1 - l : ℕ) : ℝ) / ((2 * r + 1 - l : ℕ) : ℝ)))
    {D : ℕ} (hD : 1 ≤ D) {S : Finset ℕ}
    (hS_ico : ∀ d ∈ S, d ∈ Finset.Ico D (2 * D))
    (hS_mem : ∀ d ∈ S, ∃ n ∈ Finset.Ico 1 ⌈A⌉₊, ⌊x / (n : ℝ)⌋₊ = d ^ r)
    (hS_diam : ∀ d₁ ∈ S, ∀ d₂ ∈ S, d₂ < d₁ →
      ((d₁ - d₂ : ℕ) : ℝ) ≤ spacingWidthConst r l *
        (D : ℝ) ^ (((l + r : ℕ) : ℝ) / ((2 * l - 1 : ℕ) : ℝ)) *
        x ^ (-((1 : ℝ) / ((2 * l - 1 : ℕ) : ℝ)))) :
    S.card ≤ 2 * l := by
  by_cases hcard2 : S.card ≤ 2
  · exact hcard2.trans (by omega)
  · push Not at hcard2
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    let d := S.max' hS_ne; have hd_mem : d ∈ S := S.max'_mem hS_ne
    let S' := S.erase d; have hS'_card : S'.card = S.card - 1 := Finset.card_erase_of_mem hd_mem
    have hS'_ne : S'.Nonempty := Finset.card_pos.mp (by omega)
    let d₂ := S'.max' hS'_ne; have hd₂_mem' : d₂ ∈ S' := S'.max'_mem hS'_ne
    have hd₂_mem : d₂ ∈ S := Finset.mem_of_mem_erase hd₂_mem'
    have hd₂_lt : d₂ < d := lt_of_le_of_ne (Finset.le_max' S d₂ hd₂_mem)
      (Finset.ne_of_mem_erase hd₂_mem')
    let S'' := S'.erase d₂
    have hS''_card : S''.card = S.card - 2 := by
      rw [Finset.card_erase_of_mem hd₂_mem', hS'_card]; omega
    choose n_fn hn_fn_mem hfl_fn using fun t (ht : t ∈ S) ↦ hS_mem t ht
    let n₂ : ℕ := n_fn d hd_mem; let n₁ : ℕ := n_fn d₂ hd₂_mem
    have hn_ne : (n₁ : ℤ) ≠ (n₂ : ℤ) := fun heq ↦ by
      have hnat : n_fn d₂ hd₂_mem = n_fn d hd_mem := Int.ofNat.inj heq
      have hpow : d₂ ^ r = d ^ r := by rw [← hfl_fn d₂ hd₂_mem, hnat, hfl_fn d hd_mem]
      have := (Nat.pow_left_strictMono (by omega : r ≠ 0)).injective hpow; omega
    let a : ℕ := d - d₂; let f_inj : ℕ → ℤ := fun d₃ ↦ (d₂ - d₃ : ℤ)
    have hS''_inj : Set.InjOn f_inj S'' := fun t₁ ht₁ t₂ ht₂ heq ↦ by
      have h1 := Finset.le_max' S' t₁ (Finset.mem_of_mem_erase ht₁)
      have h2 := Finset.le_max' S' t₂ (Finset.mem_of_mem_erase ht₂)
      have : (d₂ - t₁ : ℤ) = (d₂ - t₂ : ℤ) := heq; omega
    let img := S''.image f_inj
    have hcard_img : S''.card = img.card := (Finset.card_image_of_injOn hS''_inj).symm
    have hsub_filter : img ⊆ img.filter fun b ↦
        Polynomial.homogenize2 (Polynomial.huxleyNairP r l) (l - 1) ((a : ℤ) + b) (d : ℤ) *
            Polynomial.homogenize2 (Polynomial.huxleyNairQ r l) (l - 1) b ((d : ℤ) - (a : ℤ)) *
              (n₂ : ℤ) =
          Polynomial.homogenize2 (Polynomial.huxleyNairP r l) (l - 1) b ((d : ℤ) - (a : ℤ)) *
            Polynomial.homogenize2 (Polynomial.huxleyNairQ r l) (l - 1) ((a : ℤ) + b) (d : ℤ) *
              (n₁ : ℤ) := by
      intro b hb; rw [Finset.mem_filter]; refine ⟨hb, ?_⟩
      rw [Finset.mem_image] at hb; obtain ⟨d₃, hd₃_S'', rfl⟩ := hb
      have hd₃_S' : d₃ ∈ S' := Finset.mem_of_mem_erase hd₃_S''
      have hd₃_S : d₃ ∈ S := Finset.mem_of_mem_erase hd₃_S'
      have hd₃_lt : d₃ < d₂ := lt_of_le_of_ne (Finset.le_max' S' d₃ hd₃_S')
        (Finset.ne_of_mem_erase hd₃_S'')
      let b_nat : ℕ := d₂ - d₃
      have hd_ico := Finset.mem_Ico.mp (hS_ico d hd_mem)
      have hd₂_ico := Finset.mem_Ico.mp (hS_ico d₂ hd₂_mem)
      have hd₃_ico := Finset.mem_Ico.mp (hS_ico d₃ hd₃_S)
      have heq1 := homogenize2_step_diff_eq_zero hr hl hlr hCr_pos hCr_le hx hA hAx hD
        (by omega : 1 ≤ a + b_nat) hd_ico.1 hd_ico.2
        (by rw [show d - (a + b_nat) = d₃ by omega]; exact hd₃_ico.1)
        (by rw [show a + b_nat = d - d₃ by omega]
            exact hS_diam d hd_mem d₃ hd₃_S (hd₃_lt.trans hd₂_lt))
        (hn_fn_mem d hd_mem) (hn_fn_mem d₃ hd₃_S) (hfl_fn d hd_mem)
        (by rw [show d - (a + b_nat) = d₃ by omega]; exact hfl_fn d₃ hd₃_S)
      have heq2 := homogenize2_step_diff_eq_zero hr hl hlr hCr_pos hCr_le hx hA hAx hD
        (by omega : 1 ≤ b_nat) hd₂_ico.1 hd₂_ico.2
        (by rw [show d₂ - b_nat = d₃ by omega]; exact hd₃_ico.1)
        (hS_diam d₂ hd₂_mem d₃ hd₃_S hd₃_lt) (hn_fn_mem d₂ hd₂_mem) (hn_fn_mem d₃ hd₃_S)
        (hfl_fn d₂ hd₂_mem) (by rw [show d₂ - b_nat = d₃ by omega]; exact hfl_fn d₃ hd₃_S)
      rw [show f_inj d₃ = (b_nat : ℤ) by dsimp [f_inj, b_nat]; omega,
        show (a : ℤ) + (b_nat : ℤ) = ((a + b_nat : ℕ) : ℤ) by omega,
        show (d : ℤ) - (a : ℤ) = (d₂ : ℤ) by dsimp [a]; omega]
      let P0 := Polynomial.homogenize2 (Polynomial.huxleyNairP r l) (l - 1)
      let Q0 := Polynomial.homogenize2 (Polynomial.huxleyNairQ r l) (l - 1)
      linear_combination (Q0 (b_nat : ℤ) (d₂ : ℤ)) * heq1 -
        (Q0 ((a + b_nat : ℕ) : ℤ) (d : ℤ)) * heq2
    have hcard_bound := (Finset.card_le_card hsub_filter).trans
      (Polynomial.card_filter_huxleyNair_homogenize2_step_eq_le hl (a : ℤ) (d : ℤ) hn_ne img)
    omega

private lemma card_dyadic_T_le {r l : ℕ} (hr : 2 ≤ r) (hl : 1 ≤ l) (hlr : l ≤ r)
    {C_rl : ℝ} (hCr_pos : 0 < C_rl) (hCr_le : C_rl ≤ spacingThreshRL r l)
    {x A : ℝ} (hx : 1 ≤ x) (hA : 1 < A)
    (hAx : A ≤ C_rl * x ^ (((r + 1 - l : ℕ) : ℝ) / ((2 * r + 1 - l : ℕ) : ℝ)))
    {D : ℕ} (hD : 1 ≤ D) (hDx : (D : ℝ) ^ r ≤ x) {T : Finset ℕ}
    (hT_ico : ∀ d ∈ T, d ∈ Finset.Ico D (2 * D))
    (hT_mem : ∀ d ∈ T, ∃ n ∈ Finset.Ico 1 ⌈A⌉₊, ⌊x / (n : ℝ)⌋₊ = d ^ r) :
    (T.card : ℝ) ≤
      (4 * (l : ℝ) / spacingWidthConst r l) * x ^ ((1 : ℝ) / ((2 * l - 1 : ℕ) : ℝ)) *
        (D : ℝ) ^ (-(((r + 1 - l : ℕ) : ℝ) / ((2 * l - 1 : ℕ) : ℝ))) := by
  let C3 : ℝ := spacingWidthConst r l; have hC3_pos := spacingWidthConst_pos hl hlr
  have hC3_half : C3 ≤ 1 / 2 := min_le_left _ _; have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
  let L : ℝ := C3 * (D : ℝ) ^ (((l + r : ℕ) : ℝ) / ((2 * l - 1 : ℕ) : ℝ)) *
    x ^ (-((1 : ℝ) / ((2 * l - 1 : ℕ) : ℝ)))
  have hL_pos : 0 < L := mul_pos (mul_pos hC3_pos (by positivity)) (by positivity)
  have hL_le_halfD : L ≤ (1 / 2) * (D : ℝ) :=
    width_L_le_half_D hl hlr hx hD hDx hC3_pos.le hC3_half
  have hDL_eq : (D : ℝ) / L = (1 / C3) * x ^ ((1 : ℝ) / ((2 * l - 1 : ℕ) : ℝ)) *
      (D : ℝ) ^ (-(((r + 1 - l : ℕ) : ℝ) / ((2 * l - 1 : ℕ) : ℝ))) := by
    have hDpow_pos : 0 < (D : ℝ) ^ (((l + r : ℕ) : ℝ) / ((2 * l - 1 : ℕ) : ℝ)) := by positivity
    have hxpow_pos : 0 < x ^ ((1 : ℝ) / ((2 * l - 1 : ℕ) : ℝ)) := by positivity
    have hsumR : ((2 * l - 1 : ℕ) : ℝ) + ((r + 1 - l : ℕ) : ℝ) = ((l + r : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (2 * l - 1) + (r + 1 - l) = l + r)
    have heq1 : (D : ℝ) / (D : ℝ) ^ (((l + r : ℕ) : ℝ) / ((2 * l - 1 : ℕ) : ℝ)) =
        (D : ℝ) ^ (-(((r + 1 - l : ℕ) : ℝ) / ((2 * l - 1 : ℕ) : ℝ))) := by
      nth_rw 1 [← Real.rpow_one (D : ℝ)]
      rw [← Real.rpow_sub hD_pos, one_sub_div (by exact_mod_cast (by omega : 2 * l - 1 ≠ 0)),
        show ((2 * l - 1 : ℕ) : ℝ) - ((l + r : ℕ) : ℝ) = -((r + 1 - l : ℕ) : ℝ) by linarith,
        neg_div]
    dsimp [L]; rw [Real.rpow_neg (by linarith), ← heq1]
    field_simp [hC3_pos.ne', hDpow_pos.ne', hxpow_pos.ne']
  rw [show (4 * (l : ℝ) / C3) * x ^ ((1 : ℝ) / ((2 * l - 1 : ℕ) : ℝ)) *
      (D : ℝ) ^ (-(((r + 1 - l : ℕ) : ℝ) / ((2 * l - 1 : ℕ) : ℝ))) = 4 * (l : ℝ) * ((D : ℝ) / L)
      by rw [hDL_eq]; ring]
  by_cases hL1 : L < 1
  · have hT_card : T.card ≤ D :=
      (Finset.card_le_card (fun d hd ↦ hT_ico d hd : T ⊆ Finset.Ico D (2 * D))).trans_eq
        (by rw [Nat.card_Ico]; omega)
    have h4l : (1 : ℝ) ≤ 4 * (l : ℝ) := by exact_mod_cast (by omega : 1 ≤ 4 * l)
    exact ((Nat.cast_le.mpr hT_card).trans (le_div_self (Nat.cast_nonneg D) hL_pos hL1.le)).trans
      (le_mul_of_one_le_left (by positivity) h4l)
  · push Not at hL1
    let m : ℕ := ⌊L⌋₊; let w : ℕ := m + 1; have hw_pos : 1 ≤ w := by omega
    have hL_lt_w : L < (w : ℝ) := by simpa [w] using Nat.lt_floor_add_one L
    have hm_le_L : (m : ℝ) ≤ L := Nat.floor_le hL_pos.le
    let key : ℕ → ℕ := fun d ↦ (d - D) / w
    have hmap : ∀ d ∈ T, key d ∈ Finset.range (D / w + 1) := fun d hd ↦ by
      have hd_ico := Finset.mem_Ico.mp (hT_ico d hd)
      have hmul : D < w * (D / w + 1) := by have := Nat.lt_div_mul_add hw_pos (a := D); nlinarith
      exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul ((by omega : d - D < D).trans hmul))
    have hfiber : ∀ q ∈ Finset.range (D / w + 1), (T.filter fun d ↦ key d = q).card ≤ 2 * l :=
      fun q _ ↦ card_block_le_two_mul hr hl hlr hCr_pos hCr_le hx hA hAx hD
        (fun d hd ↦ hT_ico d (Finset.mem_filter.mp hd).1)
        (fun d hd ↦ hT_mem d (Finset.mem_filter.mp hd).1) fun d₁ hd₁ d₂ hd₂ _ ↦ by
      have hd₁_f := Finset.mem_filter.mp hd₁; have hd₂_f := Finset.mem_filter.mp hd₂
      have hd₁_ico := Finset.mem_Ico.mp (hT_ico d₁ hd₁_f.1)
      have hd₂_ico := Finset.mem_Ico.mp (hT_ico d₂ hd₂_f.1)
      have hmod1 : d₁ - D < q * w + w := by
        have hdm := Nat.div_add_mod (d₁ - D) w; have hlt := Nat.mod_lt (d₁ - D) hw_pos
        dsimp only [key] at hd₁_f; rw [hd₁_f.2, mul_comm] at hdm; omega
      have hmod2 : q * w ≤ d₂ - D := by
        have hdm := Nat.div_add_mod (d₂ - D) w
        dsimp only [key] at hd₂_f; rw [hd₂_f.2, mul_comm] at hdm; omega
      exact (Nat.cast_le.mpr (by omega : d₁ - d₂ ≤ m)).trans hm_le_L
    have hsum_le : (T.card : ℝ) ≤ ((D / w + 1 : ℕ) : ℝ) * (2 * (l : ℝ)) := by
      rw [show T.card = ∑ q ∈ Finset.range (D / w + 1), (T.filter fun d ↦ key d = q).card by
        simpa using Finset.card_eq_sum_card_fiberwise hmap]
      exact_mod_cast (Finset.sum_le_sum hfiber).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, smul_eq_mul])
    have hDw_le : ((D / w : ℕ) : ℝ) ≤ (D : ℝ) / L :=
      (Nat.cast_div_le : ((D / w : ℕ) : ℝ) ≤ (D : ℝ) / (w : ℝ)).trans
        (div_le_div_of_nonneg_left (Nat.cast_nonneg D) hL_pos hL_lt_w.le)
    have h1_le_DL : 1 ≤ (D : ℝ) / L := (one_le_div hL_pos).mpr (by linarith)
    calc (T.card : ℝ) ≤ ((D / w + 1 : ℕ) : ℝ) * (2 * (l : ℝ)) := hsum_le
      _ ≤ ((D : ℝ) / L + (D : ℝ) / L) * (2 * (l : ℝ)) := by push_cast; gcongr
      _ = 4 * (l : ℝ) * ((D : ℝ) / L) := by ring

private lemma spacing_ge_two_dyadic_sum {r l : ℕ} (hr : 2 ≤ r) (hl : 1 ≤ l) (hlr : l ≤ r)
    {C_rl : ℝ} (hCr_pos : 0 < C_rl) (hCr_le : C_rl ≤ spacingThreshRL r l)
    {α C : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C)
    (h : ℕ → ℂ) (hh : ∀ d : ℕ, 1 ≤ d → ‖h d‖ ≤ C * (d : ℝ) ^ α)
    {x A : ℝ} (hx : 1 ≤ x) (hA : 1 < A)
    (hAx : A ≤ C_rl * x ^ (((r + 1 - l : ℕ) : ℝ) / ((2 * r + 1 - l : ℕ) : ℝ))) :
    let kmin : ℕ := Nat.log 2 ⌊(x / (2 * A)) ^ (1 / (r : ℝ))⌋₊
    let kmax : ℕ := Nat.log 2 ⌊x ^ (1 / (r : ℝ))⌋₊
    ‖floorTruncSum (powerSupported r h) x A‖ ≤
      (2 * C * 2 ^ α * (4 * (l : ℝ) / spacingWidthConst r l)) *
        x ^ ((1 : ℝ) / ((2 * l - 1 : ℕ) : ℝ)) *
        ∑ k ∈ Finset.Icc kmin kmax,
          ((2 ^ k : ℕ) : ℝ) ^ (α - ((r + 1 - l : ℕ) : ℝ) / ((2 * l - 1 : ℕ) : ℝ)) := by
  intro kmin kmax
  let C3 : ℝ := spacingWidthConst r l
  have hC_rl1 : C_rl ≤ 1 := hCr_le.trans (min_le_left _ _)
  have hAx_half : A ≤ x ^ (1 / 2 : ℝ) := by
    have hle : (((r + 1 - l : ℕ) : ℝ) / ((2 * r + 1 - l : ℕ) : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < 2 * r + 1 - l)) (by norm_num)]
      exact_mod_cast (by omega : (r + 1 - l) * 2 ≤ 1 * (2 * r + 1 - l))
    exact hAx.trans ((mul_le_mul hC_rl1 (Real.rpow_le_rpow_of_exponent_le hx hle)
      (by positivity) (by norm_num)).trans_eq (one_mul _))
  let I : Finset ℕ := Finset.Ico 1 ⌈A⌉₊
  let Dact : Finset ℕ :=
    (Finset.Icc 1 ⌊x ^ (1 / (r : ℝ))⌋₊).filter fun (d : ℕ) ↦ ∃ n ∈ I, ⌊x / (n : ℝ)⌋₊ = d ^ r
  have hsplit_zero : floorTruncSum (powerSupported r h) x A =
      ∑ n ∈ I.filter (fun (n : ℕ) ↦ ∃ d ∈ Dact, ⌊x / (n : ℝ)⌋₊ = d ^ r),
        powerSupported r h ⌊x / (n : ℝ)⌋₊ := by
    have hrest :
        ∑ n ∈ I.filter (fun (n : ℕ) ↦ ¬ ∃ d ∈ Dact, ⌊x / (n : ℝ)⌋₊ = d ^ r),
          powerSupported r h ⌊x / (n : ℝ)⌋₊ = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        rw [Finset.mem_filter] at hn
        exact powerSupported_eq_zero_of_not_exists r h fun ⟨d, hd1, hdr⟩ ↦ hn.2 ⟨d,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1,
            Nat.le_floor (active_d_bounds (by omega) hx hd1 hn.1 hdr.symm).2⟩,
            ⟨n, hn.1, hdr.symm⟩⟩, hdr.symm⟩
    rw [floorTruncSum_def, ← Finset.sum_filter_add_sum_filter_not I
      (fun (n : ℕ) ↦ ∃ d ∈ Dact, ⌊x / (n : ℝ)⌋₊ = d ^ r), hrest, add_zero]
  have hfiber_sum :
      ‖floorTruncSum (powerSupported r h) x A‖ ≤ ∑ d ∈ Dact, 2 * (C * ((d : ℝ) ^ α)) := by
    rw [hsplit_zero]
    let dmap : ℕ → ℕ := fun n ↦ ∑ d ∈ Dact, if ⌊x / (n : ℝ)⌋₊ = d ^ r then d else 0
    have hdmap_eq : ∀ (n d : ℕ), d ∈ Dact → ⌊x / (n : ℝ)⌋₊ = d ^ r → dmap n = d :=
      fun n d hd hdr ↦
        (Finset.sum_eq_single d
          (fun b _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd
            ((Nat.pow_left_strictMono (by omega : r ≠ 0)).injective (hdr.symm.trans h)).symm hne)
          (fun hnot ↦ absurd hd hnot)).trans
          (ite_eq_left_iff.mpr fun hnot ↦ absurd hdr hnot)
    have hmaps : ∀ n ∈ I.filter (fun (n : ℕ) ↦ ∃ d ∈ Dact, ⌊x / (n : ℝ)⌋₊ = d ^ r),
        dmap n ∈ Dact := fun n hn ↦ by
      obtain ⟨d, hd, hdr⟩ := (Finset.mem_filter.mp hn).2; rwa [hdmap_eq n d hd hdr]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    let F := (I.filter fun (n : ℕ) ↦ ∃ d' ∈ Dact, ⌊x / (n : ℝ)⌋₊ = d' ^ r).filter
      fun (n : ℕ) ↦ dmap n = d
    have hF_sub : F ⊆ I.filter fun (n : ℕ) ↦ ⌊x / (n : ℝ)⌋₊ = d ^ r := fun n hn ↦ by
      rw [Finset.mem_filter] at hn ⊢; obtain ⟨d', hd', hdr'⟩ := (Finset.mem_filter.mp hn.1).2
      exact ⟨(Finset.mem_filter.mp hn.1).1, by rw [← hn.2, hdmap_eq n d' hd' hdr', hdr']⟩
    have hF_bd : ∀ n ∈ F, ‖powerSupported r h ⌊x / (n : ℝ)⌋₊‖ ≤ C * (d : ℝ) ^ α := fun n hn ↦ by
      rw [(Finset.mem_filter.mp (hF_sub hn)).2, powerSupported_pow (by omega) hd1]
      exact hh d hd1
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hF_bd).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]; gcongr
    exact_mod_cast (Finset.card_le_card hF_sub).trans
      (card_filter_natFloor_div_eq_pow_le_two hAx_half hd1)
  have hk_maps : ∀ d ∈ Dact, Nat.log 2 d ∈ Finset.Icc kmin kmax := fun d hd ↦ by
    have hd_f := Finset.mem_filter.mp hd; have hd_icc := Finset.mem_Icc.mp hd_f.1
    obtain ⟨n, hnI, hfl⟩ := hd_f.2
    exact Finset.mem_Icc.mpr ⟨Nat.log_mono_right (Nat.floor_le_of_le (by exact_mod_cast
      (active_d_bounds (by omega) hx hd_icc.1 hnI hfl).1.le)), Nat.log_mono_right hd_icc.2⟩
  refine hfiber_sum.trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to hk_maps, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  let Dk := Dact.filter fun d ↦ Nat.log 2 d = k
  have hDk_ico : ∀ d ∈ Dk, d ∈ Finset.Ico (2 ^ k) (2 * (2 ^ k)) := fun d hd ↦ by
    have hd1 := Finset.mem_filter.mp hd
    have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd1.1).1).1
    rw [Finset.mem_Ico, ← hd1.2, ← pow_succ']
    exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) d⟩
  have hDk_x : ((2 ^ k : ℕ) : ℝ) ^ r ≤ x :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) ((Nat.cast_le.mpr (Nat.pow_le_pow_right (by norm_num)
      (Finset.mem_Icc.mp hk).2)).trans (two_pow_natLog_floor_ub
        (Real.one_le_rpow hx (by positivity)))) r).trans_eq
      (rpow_one_div_pow (by linarith) (by omega))
  have hT_card := card_dyadic_T_le hr hl hlr hCr_pos hCr_le hx hA hAx
    (Nat.one_le_pow k 2 (by norm_num)) hDk_x hDk_ico
    (fun d hd ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2)
  have hDk_term : ∀ d ∈ Dk, 2 * (C * (d : ℝ) ^ α) ≤ 2 * C * 2 ^ α * ((2 ^ k : ℕ) : ℝ) ^ α :=
    fun d hd ↦ by
      have hd_le : (d : ℝ) ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by
        exact_mod_cast (Finset.mem_Ico.mp (hDk_ico d hd)).2.le
      exact (show 2 * (C * (d : ℝ) ^ α) ≤ 2 * (C * (2 * ((2 ^ k : ℕ) : ℝ)) ^ α) by gcongr).trans_eq
        (by rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]; ring)
  refine ((Finset.sum_le_sum hDk_term).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans ?_
  refine (mul_le_mul_of_nonneg_right hT_card (by positivity)).trans_eq ?_
  rw [show ((4 * (l : ℝ) / C3) * x ^ ((1 : ℝ) / ((2 * l - 1 : ℕ) : ℝ)) *
      ((2 ^ k : ℕ) : ℝ) ^ (-(((r + 1 - l : ℕ) : ℝ) / ((2 * l - 1 : ℕ) : ℝ)))) *
      (2 * C * 2 ^ α * ((2 ^ k : ℕ) : ℝ) ^ α) = (2 * C * 2 ^ α * (4 * (l : ℝ) / C3)) *
      x ^ ((1 : ℝ) / ((2 * l - 1 : ℕ) : ℝ)) * (((2 ^ k : ℕ) : ℝ) ^
      (-(((r + 1 - l : ℕ) : ℝ) / ((2 * l - 1 : ℕ) : ℝ))) * ((2 ^ k : ℕ) : ℝ) ^ α) by ring,
    ← Real.rpow_add (by positivity), neg_add_eq_sub]

private lemma spacing_ge_two_rl {r l : ℕ} (hr : 2 ≤ r) (hl : 1 ≤ l) (hlr : l ≤ r)
    {C_r : ℝ} (hCr_pos : 0 < C_r) (hCr_le : C_r ≤ spacingThreshRL r l)
    {α C : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C) :
    (α ≠ ((r + 1 - l : ℕ) : ℝ) / ((2 * l - 1 : ℕ) : ℝ) →
      ∃ K : ℝ, 0 < K ∧ ∀ (h : ℕ → ℂ), (∀ d : ℕ, 1 ≤ d → ‖h d‖ ≤ C * (d : ℝ) ^ α) →
        ∀ (x A : ℝ), 1 ≤ x → 0 ≤ A →
          A ≤ C_r * x ^ (((r + 1 - l : ℕ) : ℝ) / ((2 * r + 1 - l : ℕ) : ℝ)) →
          ‖floorTruncSum (powerSupported r h) x A‖ ≤
            K * x ^ (((l - 1 : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ) + α / (r : ℝ)) *
              (A ^ (((r + 1 - l : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ) - α / (r : ℝ)) + 1)) ∧
    (α = ((r + 1 - l : ℕ) : ℝ) / ((2 * l - 1 : ℕ) : ℝ) →
      ∃ K : ℝ, 0 < K ∧ ∀ (h : ℕ → ℂ), (∀ d : ℕ, 1 ≤ d → ‖h d‖ ≤ C * (d : ℝ) ^ α) →
        ∀ (x A : ℝ), 1 ≤ x → 0 ≤ A →
          A ≤ C_r * x ^ (((r + 1 - l : ℕ) : ℝ) / ((2 * r + 1 - l : ℕ) : ℝ)) →
          ‖floorTruncSum (powerSupported r h) x A‖ ≤
            K * x ^ ((1 : ℝ) / ((2 * l - 1 : ℕ) : ℝ)) * (1 + Real.log (max 1 A))) := by
  let C3 : ℝ := spacingWidthConst r l
  have hC3_pos : 0 < C3 := spacingWidthConst_pos hl hlr
  let K0 : ℝ := 2 * (C + 1) * 2 ^ α * (4 * (l : ℝ) / C3)
  have hK0_pos : 0 < K0 := mul_pos (mul_pos (by positivity) (by positivity))
    (div_pos (by exact_mod_cast (by omega : 0 < 4 * l)) hC3_pos)
  let γ : ℝ := α - ((r + 1 - l : ℕ) : ℝ) / ((2 * l - 1 : ℕ) : ℝ)
  have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have h2l_ne : ((2 * l - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * l - 1 ≠ 0)
  have hE1_eq : (1 : ℝ) / ((2 * l - 1 : ℕ) : ℝ) + γ / (r : ℝ) =
      ((l - 1 : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ) + α / (r : ℝ) := by
    have hsub : (r : ℝ) - ((r + 1 - l : ℕ) : ℝ) = ((l - 1 : ℕ) : ℝ) := by
      have hnat : (r + 1 - l) + (l - 1) = r := by omega
      have hreal : ((r + 1 - l : ℕ) : ℝ) + ((l - 1 : ℕ) : ℝ) = (r : ℝ) := by exact_mod_cast hnat
      linarith
    dsimp [γ]; rw [Nat.cast_mul, sub_div, ← hsub]; field_simp [hr_ne, h2l_ne]; ring
  have hE2_eq : -(γ / (r : ℝ)) =
      ((r + 1 - l : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ) - α / (r : ℝ) := by
    dsimp [γ]; rw [Nat.cast_mul, sub_div, neg_sub]; field_simp [hr_ne, h2l_ne]
  have hdyadic : ∀ (h : ℕ → ℂ), (∀ d : ℕ, 1 ≤ d → ‖h d‖ ≤ C * (d : ℝ) ^ α) →
      ∀ {x A : ℝ}, 1 ≤ x → 1 < A →
        A ≤ C_r * x ^ (((r + 1 - l : ℕ) : ℝ) / ((2 * r + 1 - l : ℕ) : ℝ)) →
        ‖floorTruncSum (powerSupported r h) x A‖ ≤
          K0 * x ^ ((1 : ℝ) / ((2 * l - 1 : ℕ) : ℝ)) *
            ∑ k ∈ Finset.Icc (Nat.log 2 ⌊(x / (2 * A)) ^ (1 / (r : ℝ))⌋₊)
                (Nat.log 2 ⌊x ^ (1 / (r : ℝ))⌋₊), ((2 ^ k : ℕ) : ℝ) ^ γ := fun h hh x A hx hA1 hAx ↦
    spacing_ge_two_dyadic_sum hr hl hlr hCr_pos hCr_le hα (by linarith) h
      (fun d hd ↦ (hh d hd).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
      hx hA1 hAx
  constructor
  · intro hne; rcases lt_trichotomy γ 0 with hγ_neg | hγ_zero | hγ_pos
    · let M : ℝ := 1 / (1 - 2 ^ γ)
      have hM_pos : 0 < M := div_pos zero_lt_one
        (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hγ_neg))
      let K : ℝ := K0 * M * (2 : ℝ) ^ (-γ * (1 + 1 / (r : ℝ)))
      refine ⟨K, by positivity, fun h hh x A hx hA hAx ↦ ?_⟩
      by_cases hA1 : A ≤ 1
      · rw [floorTruncSum_eq_zero_of_le_one _ hA1, norm_zero]; positivity
      · push Not at hA1
        have h1 := hdyadic h hh hx hA1 hAx
        have h2 := sum_Icc_two_pow_rpow_neg hγ_neg
          (Nat.log 2 ⌊(x / (2 * A)) ^ (1 / (r : ℝ))⌋₊) (Nat.log 2 ⌊x ^ (1 / (r : ℝ))⌋₊)
        have hpow_kmin : ((2 ^ Nat.log 2 ⌊(x / (2 * A)) ^ (1 / (r : ℝ))⌋₊ : ℕ) : ℝ) ^ γ ≤
            (2 : ℝ) ^ (-γ * (1 + 1 / (r : ℝ))) * x ^ (γ / (r : ℝ)) * A ^ (-(γ / (r : ℝ))) := by
          refine (Real.rpow_le_rpow_of_nonpos (by positivity) (two_pow_natLog_floor_lb
            (by positivity : 0 < (x / (2 * A)) ^ (1 / (r : ℝ)))) hγ_neg.le).trans_eq ?_
          have hA_pos : 0 < A := by linarith
          have h2A_pos : 0 < 2 * A := by linarith
          rw [Real.mul_rpow (by positivity) (by positivity), one_div, Real.inv_rpow (by norm_num),
            ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by positivity), one_div_mul_eq_div,
            Real.div_rpow (by linarith) h2A_pos.le, Real.mul_rpow (by norm_num) hA_pos.le,
            div_eq_mul_inv, mul_inv, (Real.rpow_neg (by norm_num) (γ / (r : ℝ))).symm,
            (Real.rpow_neg hA_pos.le _).symm,
            show (2 : ℝ) ^ (-γ) * (x ^ (γ / (r : ℝ)) * ((2 : ℝ) ^ (-(γ / (r : ℝ))) *
              A ^ (-(γ / (r : ℝ))))) = ((2 : ℝ) ^ (-γ) * (2 : ℝ) ^ (-(γ / (r : ℝ)))) *
              x ^ (γ / (r : ℝ)) * A ^ (-(γ / (r : ℝ))) by ring,
            ← Real.rpow_add (by norm_num),
            show -γ + -(γ / (r : ℝ)) = -γ * (1 + 1 / (r : ℝ)) by ring]
        have hstep := h1.trans (mul_le_mul_of_nonneg_left
          (h2.trans (mul_le_mul_of_nonneg_left hpow_kmin hM_pos.le)) (by positivity))
        rw [show K0 * x ^ ((1 : ℝ) / ((2 * l - 1 : ℕ) : ℝ)) * (M * ((2 : ℝ) ^ (-γ * (1 + 1 /
            (r : ℝ))) * x ^ (γ / (r : ℝ)) * A ^ (-(γ / (r : ℝ))))) = K * (x ^ ((1 : ℝ) /
            ((2 * l - 1 : ℕ) : ℝ)) * x ^ (γ / (r : ℝ))) * A ^ (-(γ / (r : ℝ))) by dsimp [K]; ring,
          ← Real.rpow_add (by linarith), hE1_eq, hE2_eq] at hstep
        exact hstep.trans (by gcongr; linarith)
    · exact absurd (sub_eq_zero.mp hγ_zero) hne
    · let M : ℝ := 2 ^ γ / (2 ^ γ - 1)
      have hM_pos : 0 < M := div_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hγ_pos))
      refine ⟨K0 * M, by positivity, fun h hh x A hx hA hAx ↦ ?_⟩
      by_cases hA1 : A ≤ 1
      · rw [floorTruncSum_eq_zero_of_le_one _ hA1, norm_zero]; positivity
      · push Not at hA1
        have h1 := hdyadic h hh hx hA1 hAx
        have h2 := sum_Icc_two_pow_rpow_pos hγ_pos
          (Nat.log 2 ⌊(x / (2 * A)) ^ (1 / (r : ℝ))⌋₊) (Nat.log 2 ⌊x ^ (1 / (r : ℝ))⌋₊)
        have hpow_kmax : ((2 ^ Nat.log 2 ⌊x ^ (1 / (r : ℝ))⌋₊ : ℕ) : ℝ) ^ γ ≤ x ^ (γ / (r : ℝ)) :=
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (two_pow_natLog_floor_ub
            (Real.one_le_rpow hx (by positivity : 0 ≤ 1 / (r : ℝ)))) hγ_pos.le).trans_eq
            (by rw [← Real.rpow_mul (by linarith), one_div_mul_eq_div])
        have hA_nn : 0 ≤ A ^ (((r + 1 - l : ℕ) : ℝ) /
            ((r * (2 * l - 1) : ℕ) : ℝ) - α / (r : ℝ)) := Real.rpow_nonneg hA _
        have hstep := h1.trans (mul_le_mul_of_nonneg_left
          (h2.trans (mul_le_mul_of_nonneg_left hpow_kmax hM_pos.le)) (by positivity))
        rw [show K0 * x ^ ((1 : ℝ) / ((2 * l - 1 : ℕ) : ℝ)) * (M * x ^ (γ / (r : ℝ))) =
            K0 * M * (x ^ ((1 : ℝ) / ((2 * l - 1 : ℕ) : ℝ)) * x ^ (γ / (r : ℝ))) * 1 by ring,
          ← Real.rpow_add (by linarith), hE1_eq] at hstep
        exact hstep.trans (by gcongr; linarith)
  · intro heq; have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let M : ℝ := 1 + Real.log (4 : ℝ) / Real.log 2 + 1 / Real.log 2
    have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (add_nonneg zero_le_one
      (div_nonneg (Real.log_nonneg (by norm_num)) hlog2.le)) (div_pos zero_lt_one hlog2)
    refine ⟨K0 * M, by positivity, fun h hh x A hx hA hAx ↦ ?_⟩
    by_cases hA1 : A ≤ 1
    · rw [floorTruncSum_eq_zero_of_le_one _ hA1, norm_zero]
      exact mul_nonneg (by positivity) (by linarith [Real.log_nonneg (le_max_left 1 A)])
    · push Not at hA1
      let kmin := Nat.log 2 ⌊(x / (2 * A)) ^ (1 / (r : ℝ))⌋₊
      let kmax := Nat.log 2 ⌊x ^ (1 / (r : ℝ))⌋₊
      have h1 := hdyadic h hh hx hA1 hAx
      simp only [show γ = 0 from sub_eq_zero.mpr heq, Real.rpow_zero, Finset.sum_const,
        nsmul_eq_mul, mul_one] at h1
      by_cases hk_le : kmin ≤ kmax
      · have hratio : ((2 ^ kmax : ℕ) : ℝ) ≤ ((4 : ℕ) : ℝ) * ((2 ^ kmin : ℕ) : ℝ) * max 1 A := by
          have hle1 : 1 / (r : ℝ) ≤ 1 :=
            div_le_self zero_le_one (by exact_mod_cast (by omega : 1 ≤ r))
          have h2A : (2 * A) ^ (1 / (r : ℝ)) ≤ 2 * max 1 A := by
            rw [Real.mul_rpow (by norm_num) (by linarith)]
            exact mul_le_mul ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hle1).trans_eq
              (Real.rpow_one 2)) (((Real.rpow_le_rpow_of_exponent_le hA1.le hle1).trans_eq
              (Real.rpow_one A)).trans (le_max_right 1 A)) (by positivity) (by norm_num)
          have hsub_lb : (x / (2 * A)) ^ (1 / (r : ℝ)) ≤ 2 * ((2 ^ kmin : ℕ) : ℝ) := by
            linarith [two_pow_natLog_floor_lb (by positivity : 0 < (x / (2 * A)) ^ (1 / (r : ℝ)))]
          calc ((2 ^ kmax : ℕ) : ℝ) ≤ x ^ (1 / (r : ℝ)) :=
                two_pow_natLog_floor_ub (Real.one_le_rpow hx (by positivity : 0 ≤ 1 / (r : ℝ)))
            _ = (x / (2 * A)) ^ (1 / (r : ℝ)) * (2 * A) ^ (1 / (r : ℝ)) := by
                rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1
                field_simp [(by linarith : A ≠ 0)]
            _ ≤ (2 * ((2 ^ kmin : ℕ) : ℝ)) * (2 * max 1 A) := by gcongr
            _ = _ := by norm_num; ring
        exact (h1.trans (mul_le_mul_of_nonneg_left (card_Icc_le_of_two_pow_ratio kmin kmax 4 hk_le
          (le_max_left 1 A) hratio (by norm_num)) (by positivity))).trans_eq (by dsimp [M]; ring)
      · rw [Finset.Icc_eq_empty (by omega), Finset.card_empty, Nat.cast_zero, mul_zero] at h1
        exact h1.trans (mul_nonneg (by positivity)
          (by linarith [Real.log_nonneg (le_max_left 1 A)]))

end SpacingCaseGeTwo

section SpacingMainTheorems

private lemma spacing_C_r_exists {r : ℕ} (hr : 1 ≤ r) :
    ∃ C_r : ℝ, 0 < C_r ∧ ∀ l, 1 ≤ l → l ≤ r → C_r ≤ spacingThreshRL r l := by
  have hne : (Finset.Icc 1 r).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hr⟩⟩
  refine ⟨(Finset.Icc 1 r).inf' hne (spacingThreshRL r),
    (Finset.lt_inf'_iff hne).mpr fun l hl ↦ spacingThreshRL_pos (Finset.mem_Icc.mp hl).1,
    fun l hl1 hlr ↦ Finset.inf'_le (spacingThreshRL r) (Finset.mem_Icc.mpr ⟨hl1, hlr⟩)⟩

/-- Repaired spacing lemma: for $r \ge 1$, there exists a threshold $C_r > 0$ depending only on
$r$ such that for all $1 \le l \le r$, $\alpha \ge 0$, $C \ge 0$ with
$\alpha \ne (r + 1 - l)/(2l - 1)$, there exists $K > 0$ such that for every arithmetic function
$h$ satisfying $\|h(d)\| \le C d^\alpha$ ($d \ge 1$), every $x \ge 1$, and every $A$ with
$0 \le A \le C_r x^{(r+1-l)/(2r+1-l)}$, the truncated floor sum satisfies
$\|S_f^\dagger(x; A)\| \le K x^{\frac{l-1}{r(2l-1)} + \frac{\alpha}{r}}
(A^{\frac{r+1-l}{r(2l-1)} - \frac{\alpha}{r}} + 1)$. -/
theorem spacing_lemma {r : ℕ} (hr : 1 ≤ r) :
    ∃ C_r : ℝ, 0 < C_r ∧
      ∀ (l : ℕ), 1 ≤ l → l ≤ r →
        ∀ (α C : ℝ), 0 ≤ α → 0 ≤ C →
          α ≠ ((r + 1 - l : ℕ) : ℝ) / ((2 * l - 1 : ℕ) : ℝ) →
            ∃ K : ℝ, 0 < K ∧
              ∀ (h : ℕ → ℂ), (∀ d : ℕ, 1 ≤ d → ‖h d‖ ≤ C * (d : ℝ) ^ α) →
                ∀ (x A : ℝ), 1 ≤ x → 0 ≤ A →
                  A ≤ C_r * x ^ (((r + 1 - l : ℕ) : ℝ) / ((2 * r + 1 - l : ℕ) : ℝ)) →
                  ‖floorTruncSum (powerSupported r h) x A‖ ≤
                    K * x ^ (((l - 1 : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ) + α / (r : ℝ)) *
                      (A ^ (((r + 1 - l : ℕ) : ℝ) /
                        ((r * (2 * l - 1) : ℕ) : ℝ) - α / (r : ℝ)) + 1) := by
  by_cases hr1 : r = 1
  · subst hr1; refine ⟨1, one_pos, fun l hl1 hlr α C hα hC hne ↦ ?_⟩
    have hl_eq : l = 1 := by omega
    subst hl_eq
    obtain ⟨K, hK, hbd⟩ := spacing_case_one_noncrit hα hC (by simpa using hne)
    exact ⟨K, hK, fun h hh x A hx hA hAx ↦ by
      simpa [Nat.cast_one] using hbd h hh x A hx hA (by simpa using hAx)⟩
  · obtain ⟨C_r, hCr_pos, hCr_le⟩ := spacing_C_r_exists hr
    exact ⟨C_r, hCr_pos, fun l hl1 hlr α C hα hC hne ↦
      (spacing_ge_two_rl (by omega) hl1 hlr hCr_pos (hCr_le l hl1 hlr) hα hC).1 hne⟩

/-- Critical-exponent companion to `spacing_lemma` when $\alpha = (r + 1 - l) / (2l - 1)$,
retaining the logarithmic factor $1 + \log(\max(1, A))$. -/
theorem spacing_lemma_critical {r : ℕ} (hr : 1 ≤ r) :
    ∃ C_r : ℝ, 0 < C_r ∧
      ∀ (l : ℕ), 1 ≤ l → l ≤ r →
        ∀ (C : ℝ), 0 ≤ C →
          ∃ K : ℝ, 0 < K ∧
            let α : ℝ := ((r + 1 - l : ℕ) : ℝ) / ((2 * l - 1 : ℕ) : ℝ)
            ∀ (h : ℕ → ℂ), (∀ d : ℕ, 1 ≤ d → ‖h d‖ ≤ C * (d : ℝ) ^ α) →
              ∀ (x A : ℝ), 1 ≤ x → 0 ≤ A →
                A ≤ C_r * x ^ (((r + 1 - l : ℕ) : ℝ) / ((2 * r + 1 - l : ℕ) : ℝ)) →
                ‖floorTruncSum (powerSupported r h) x A‖ ≤
                  K * x ^ ((1 : ℝ) / ((2 * l - 1 : ℕ) : ℝ)) * (1 + Real.log (max 1 A)) := by
  by_cases hr1 : r = 1
  · subst hr1; refine ⟨1, one_pos, fun l hl1 hlr C hC ↦ ?_⟩
    have hl_eq : l = 1 := by omega
    subst hl_eq
    obtain ⟨K, hK, hbd⟩ := spacing_case_one_crit hC
    exact ⟨K, hK, fun h hh x A hx hA hAx ↦ by
      simpa [Nat.cast_one] using hbd h (by simpa using hh) x A hx hA (by simpa using hAx)⟩
  · obtain ⟨C_r, hCr_pos, hCr_le⟩ := spacing_C_r_exists hr
    exact ⟨C_r, hCr_pos, fun l hl1 hlr C hC ↦
      (spacing_ge_two_rl (by omega) hl1 hlr hCr_pos (hCr_le l hl1 hlr) (by positivity) hC).2 rfl⟩

/-- Closed-range variant of `spacing_lemma` for `floorClosedTruncSum` ($\sum_{1 \le n \le B}$). -/
theorem norm_floorClosedTruncSum_le_of_spacing {r : ℕ} (hr : 1 ≤ r) :
    ∃ C_r : ℝ, 0 < C_r ∧
      ∀ (l : ℕ), 1 ≤ l → l ≤ r →
        ∀ (α C : ℝ), 0 ≤ α → 0 ≤ C →
          α ≠ ((r + 1 - l : ℕ) : ℝ) / ((2 * l - 1 : ℕ) : ℝ) →
            ∃ K : ℝ, 0 < K ∧
              ∀ (h : ℕ → ℂ), (∀ d : ℕ, 1 ≤ d → ‖h d‖ ≤ C * (d : ℝ) ^ α) →
                ∀ (x B : ℝ), 1 ≤ x → 0 ≤ B →
                  B ≤ C_r * x ^ (((r + 1 - l : ℕ) : ℝ) / ((2 * r + 1 - l : ℕ) : ℝ)) →
                  ‖floorClosedTruncSum (powerSupported r h) x B‖ ≤
                    K * x ^ (((l - 1 : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ) + α / (r : ℝ)) *
                      (B ^ (((r + 1 - l : ℕ) : ℝ) /
                        ((r * (2 * l - 1) : ℕ) : ℝ) - α / (r : ℝ)) + 1) := by
  obtain ⟨C_r, hCr_pos, hsp⟩ := spacing_lemma hr
  refine ⟨C_r, hCr_pos, fun l hl1 hlr α C hα hC hne ↦ ?_⟩
  obtain ⟨K, hK, hbd⟩ := hsp l hl1 hlr α C hα hC hne
  refine ⟨K + C, by linarith, fun h hh x B hx hB hBx ↦ ?_⟩
  by_cases hB1 : B < 1
  · rw [floorClosedTruncSum_def, Nat.floor_eq_zero.mpr hB1, Finset.Icc_eq_empty (by norm_num),
      Finset.sum_empty, norm_zero]; positivity
  · push Not at hB1
    have hfl_ge1 : 1 ≤ ⌊B⌋₊ := by have := Nat.floor_pos.mpr hB1; omega
    have hdiff : floorClosedTruncSum (powerSupported r h) x B =
        floorTruncSum (powerSupported r h) x B +
          (if (⌊B⌋₊ : ℝ) = B then powerSupported r h ⌊x / (⌊B⌋₊ : ℝ)⌋₊ else 0) := by
      rw [floorClosedTruncSum_def, floorTruncSum_def]; split_ifs with hBint
      · rw [show ⌈B⌉₊ = ⌊B⌋₊ by nth_rw 1 [← hBint]; exact Nat.ceil_natCast ⌊B⌋₊,
          Finset.Icc_eq_cons_Ico hfl_ge1, Finset.sum_cons, add_comm]
      · rw [show ⌈B⌉₊ = ⌊B⌋₊ + 1 from le_antisymm
            (Nat.ceil_le.mpr (by exact_mod_cast (Nat.lt_floor_add_one B).le))
            (Nat.lt_ceil.mpr (lt_of_le_of_ne (Nat.floor_le hB) hBint)),
          show Finset.Ico 1 (⌊B⌋₊ + 1) = Finset.Icc 1 ⌊B⌋₊ from
            Finset.ext fun n ↦ by simp only [Finset.mem_Ico, Finset.mem_Icc]; omega, add_zero]
    have hlast : ‖if (⌊B⌋₊ : ℝ) = B then powerSupported r h ⌊x / (⌊B⌋₊ : ℝ)⌋₊ else 0‖ ≤
        C * x ^ (((l - 1 : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ) + α / (r : ℝ)) *
          (B ^ (((r + 1 - l : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ) - α / (r : ℝ)) + 1) := by
      split_ifs with hBint
      · have hfl_le : (⌊x / (⌊B⌋₊ : ℝ)⌋₊ : ℝ) ≤ x / B := by
          rw [show x / B = x / (⌊B⌋₊ : ℝ) by rw [hBint]]
          exact Nat.floor_le (div_nonneg (zero_le_one.trans hx) (Nat.cast_nonneg _))
        have hpow_le : (⌊x / (⌊B⌋₊ : ℝ)⌋₊ : ℝ) ^ (α / (r : ℝ)) ≤
            x ^ (α / (r : ℝ)) * B ^ (-(α / (r : ℝ))) :=
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hfl_le (by positivity)).trans_eq
            (by rw [Real.div_rpow (zero_le_one.trans hx) hB, Real.rpow_neg hB, div_eq_mul_inv])
        have hx_le : x ^ (α / (r : ℝ)) ≤
            x ^ (((l - 1 : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ) + α / (r : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hx (le_add_of_nonneg_left (by positivity))
        have hB_le : B ^ (-(α / (r : ℝ))) ≤
            B ^ (((r + 1 - l : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ) - α / (r : ℝ)) + 1 := by
          have hnn : 0 ≤ ((r + 1 - l : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ) := by positivity
          linarith [Real.rpow_le_rpow_of_exponent_le hB1 (by linarith :
            -(α / (r : ℝ)) ≤ ((r + 1 - l : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ) - α / (r : ℝ))]
        have hbd_step : C * (⌊x / (⌊B⌋₊ : ℝ)⌋₊ : ℝ) ^ (α / (r : ℝ)) ≤
            C * (x ^ (((l - 1 : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ) + α / (r : ℝ)) *
              (B ^ (((r + 1 - l : ℕ) : ℝ) / ((r * (2 * l - 1) : ℕ) : ℝ) - α / (r : ℝ)) + 1)) :=
          (mul_le_mul_of_nonneg_left hpow_le hC).trans (by gcongr)
        exact ((norm_powerSupported_le hr h hh _).trans hbd_step).trans_eq (by ring)
      · rw [norm_zero]; positivity
    exact ((hdiff ▸ norm_add_le _ _).trans (add_le_add (hbd h hh x B hx hB hBx) hlast)).trans_eq
      (by ring)

end SpacingMainTheorems

section Benchmarks

/-- Concrete positive benchmark witness demonstrating joint non-vacuous satisfiability of
`spacing_lemma` at $(r, l, \alpha) = (2, 2, 0)$ and $h \equiv 1$ with a nonzero sum. -/
theorem spacing_lemma_benchmark_two_two :
    ∃ C_2 K x A : ℝ, 0 < C_2 ∧ 0 < K ∧ 1 ≤ x ∧ 0 ≤ A ∧
      A ≤ C_2 * x ^ (((2 + 1 - 2 : ℕ) : ℝ) / ((2 * 2 + 1 - 2 : ℕ) : ℝ)) ∧
      floorTruncSum (powerSupported 2 (fun _ ↦ (1 : ℂ))) x A ≠ 0 ∧
      ‖floorTruncSum (powerSupported 2 (fun _ ↦ (1 : ℂ))) x A‖ ≤
        K * x ^ (((2 - 1 : ℕ) : ℝ) / ((2 * (2 * 2 - 1) : ℕ) : ℝ) + (0 : ℝ) / (2 : ℝ)) *
          (A ^ (((2 + 1 - 2 : ℕ) : ℝ) /
            ((2 * (2 * 2 - 1) : ℕ) : ℝ) - (0 : ℝ) / (2 : ℝ)) + 1) := by
  obtain ⟨C_2, hC2, hsp⟩ := spacing_lemma (r := 2) (by decide)
  obtain ⟨K, hK, hbd⟩ := hsp 2 (by decide) (by decide) 0 1 le_rfl zero_le_one (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_gt ((2 / C_2) ^ 5); let m : ℕ := k + 1; have hm1 : 1 ≤ m := by omega
  let x : ℝ := ((m ^ 2 : ℕ) : ℝ)
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast Nat.one_le_pow 2 m hm1
  have hpow_ge : (2 / C_2) ^ 5 < x :=
    (hk.trans (by exact_mod_cast (by omega : k < m) : (k : ℝ) < m)).trans_le
      (by dsimp [x]; exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) m)
  have hA_le : (2 : ℝ) ≤ C_2 * x ^ (((2 + 1 - 2 : ℕ) : ℝ) / ((2 * 2 + 1 - 2 : ℕ) : ℝ)) := by
    rw [show (((2 + 1 - 2 : ℕ) : ℝ) / ((2 * 2 + 1 - 2 : ℕ) : ℝ)) = 1 / 3 by norm_num]
    have hpow3 : (2 / C_2) ^ 3 ≤ x := by
      by_cases h1 : 2 / C_2 ≤ 1
      · exact (pow_le_one₀ (by positivity) h1).trans hx1
      · push Not at h1; exact (pow_le_pow_right₀ h1.le (by decide : 3 ≤ 5)).trans hpow_ge.le
    have h13 : 2 / C_2 ≤ x ^ (1 / 3 : ℝ) := by
      have := Real.rpow_le_rpow (by positivity) hpow3 (by positivity : (0 : ℝ) ≤ 1 / 3)
      rwa [← Real.rpow_natCast (2 / C_2) 3, ← Real.rpow_mul (by positivity),
        show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at this
    calc (2 : ℝ) = C_2 * (2 / C_2) := by field_simp [hC2.ne']
      _ ≤ _ := by gcongr
  have hsum_val : floorTruncSum (powerSupported 2 (fun _ ↦ (1 : ℂ))) x 2 = 1 := by
    rw [floorTruncSum_def, show ⌈(2 : ℝ)⌉₊ = 2 by norm_num, show Finset.Ico 1 2 = {1} from rfl,
      Finset.sum_singleton, show ⌊x / ((1 : ℕ) : ℝ)⌋₊ = m ^ 2 by
        simp only [Nat.cast_one, div_one, x]; exact Nat.floor_natCast (m ^ 2),
      powerSupported_pow (by decide) hm1]
  exact ⟨C_2, K, x, 2, hC2, hK, hx1, by norm_num, hA_le, by rw [hsum_val]; exact one_ne_zero,
    hbd (fun _ ↦ 1) (fun d _ ↦ by simp) x 2 hx1 (by norm_num) hA_le⟩

private lemma harmonic_two_pow_ge (M : ℕ) :
    1 + (M : ℝ) / 2 ≤ ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ M), (1 : ℝ) / (n : ℝ) := by
  induction M with
  | zero => simp
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    have hsplit : Finset.Icc (1 : ℕ) (2 ^ (k + 1)) =
        Finset.Icc (1 : ℕ) (2 ^ k) ∪ Finset.Ioc (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ k)) (Finset.Ioc (2 ^ k : ℕ) (2 ^ (k + 1))) :=
      Finset.disjoint_left.mpr fun n h1 h2 ↦ by
        rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
    have htail : (1 : ℝ) / 2 ≤ ∑ n ∈ Finset.Ioc (2 ^ k : ℕ) (2 ^ (k + 1)), (1 : ℝ) / (n : ℝ) := by
      refine (show (1 : ℝ) / 2 = ((2 ^ k : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ)) by
        rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat]
        field_simp [(by positivity : ((2 ^ k : ℕ) : ℝ) ≠ 0)]).trans_le ?_
      nth_rw 1 [← show (Finset.Ioc (2 ^ k : ℕ) (2 ^ (k + 1))).card = 2 ^ k by
        rw [Nat.card_Ioc, pow_succ]; omega]
      rw [← nsmul_eq_mul, ← Finset.sum_const]; refine Finset.sum_le_sum fun n hn ↦ ?_
      have hn_mem := Finset.mem_Ioc.mp hn
      exact one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < n))
        (by exact_mod_cast hn_mem.2)
    rw [hsplit, Finset.sum_union hdisj]; push_cast; linarith

/-- Sharpness witness for the critical-exponent exclusion `α ≠ (r + 1 - l) / (2 * l - 1)` in
`spacing_lemma`: at `(r, l, α) = (1, 1, 1)`, the growth bound holds for `h d = d` with `C = 1`,
yet no `log`-free bound `‖floorTruncSum (powerSupported 1 h) x A‖ ≤ K * x * (A ^ 0 + 1)` can hold
uniformly for `A ≤ C₁ * x ^ (1/2)`. -/
theorem not_spacing_lemma_at_critical_one_one :
    ¬ ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ K : ℝ, 0 < K ∧
      ∀ (h : ℕ → ℂ), (∀ d : ℕ, 1 ≤ d → ‖h d‖ ≤ 1 * (d : ℝ) ^ (1 : ℝ)) →
        ∀ (x A : ℝ), 1 ≤ x → 0 ≤ A → A ≤ C₁ * x ^ (1 / 2 : ℝ) →
          ‖floorTruncSum (powerSupported 1 h) x A‖ ≤ K * x ^ (1 : ℝ) * (A ^ (0 : ℝ) + 1) := by
  rintro ⟨C₁, hC1, K, hK, hbd⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * K + 2)
  let N : ℕ := 2 ^ M
  have hN1 : 1 ≤ N := Nat.one_le_pow M 2 (by norm_num)
  let x : ℝ := (max ((2 * N : ℕ) : ℝ) (((N + 1 : ℕ) : ℝ) / C₁)) ^ 2
  have h2N_real : (2 : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * N)
  have hx1 : 1 ≤ x := one_le_pow₀
    (by linarith [le_max_left ((2 * N : ℕ) : ℝ) (((N + 1 : ℕ) : ℝ) / C₁)])
  let A : ℝ := C₁ * x ^ (1 / 2 : ℝ)
  have hA_ge : ((N + 1 : ℕ) : ℝ) ≤ A := by
    have hm0 : 0 ≤ max ((2 * N : ℕ) : ℝ) (((N + 1 : ℕ) : ℝ) / C₁) := by positivity
    rw [show A = C₁ * max ((2 * N : ℕ) : ℝ) (((N + 1 : ℕ) : ℝ) / C₁) by
      dsimp [A, x]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hm0]; norm_num]
    calc ((N + 1 : ℕ) : ℝ) = C₁ * (((N + 1 : ℕ) : ℝ) / C₁) := by field_simp [hC1.ne']
      _ ≤ C₁ * max ((2 * N : ℕ) : ℝ) (((N + 1 : ℕ) : ℝ) / C₁) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hC1.le
  have h2N_le_x : ((2 * N : ℕ) : ℝ) ≤ x := by
    have hm : ((2 * N : ℕ) : ℝ) ≤ max ((2 * N : ℕ) : ℝ) (((N + 1 : ℕ) : ℝ) / C₁) := le_max_left _ _
    exact (le_self_pow₀ ((by exact_mod_cast (by omega : 1 ≤ 2 * N) : (1 : ℝ) ≤ _).trans hm)
      (by decide : 2 ≠ 0)).trans' hm
  let h : ℕ → ℂ := fun d ↦ (d : ℂ)
  have hineq := hbd h (fun d _ ↦ by simp [h]) x A hx1 (by positivity) le_rfl
  have hIcc_sub : Finset.Icc 1 N ⊆ Finset.Ico 1 ⌈A⌉₊ := fun n hn ↦ by
    rw [Finset.mem_Icc] at hn; rw [Finset.mem_Ico, Nat.lt_ceil]
    exact ⟨hn.1, by linarith [hA_ge, (by exact_mod_cast hn.2 : (n : ℝ) ≤ N),
      show (N : ℝ) + 1 = ((N + 1 : ℕ) : ℝ) by push_cast; ring]⟩
  have hterm_val : ∀ n ∈ Finset.Ico 1 ⌈A⌉₊,
      powerSupported 1 h ⌊x / (n : ℝ)⌋₊ = (⌊x / (n : ℝ)⌋₊ : ℂ) := fun n _ ↦ by
    by_cases hfl : ⌊x / (n : ℝ)⌋₊ = 0
    · simp [hfl]
    · rw [← pow_one ⌊x / (n : ℝ)⌋₊, powerSupported_pow le_rfl (Nat.pos_of_ne_zero hfl)]; simp [h]
  have hnorm_eq : ‖floorTruncSum (powerSupported 1 h) x A‖ =
      ∑ n ∈ Finset.Ico 1 ⌈A⌉₊, (⌊x / (n : ℝ)⌋₊ : ℝ) := by
    rw [show floorTruncSum (powerSupported 1 h) x A =
      ((∑ n ∈ Finset.Ico 1 ⌈A⌉₊, (⌊x / (n : ℝ)⌋₊ : ℝ) : ℝ) : ℂ) by
      rw [floorTruncSum_def, Finset.sum_congr rfl hterm_val]; push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  have hlb : x * (1 + (M : ℝ) / 2) - (N : ℝ) ≤ ‖floorTruncSum (powerSupported 1 h) x A‖ := by
    rw [hnorm_eq]
    calc x * (1 + (M : ℝ) / 2) - (N : ℝ)
        ≤ x * (∑ n ∈ Finset.Icc (1 : ℕ) N, (1 : ℝ) / (n : ℝ)) - (N : ℝ) := by
          gcongr; exact harmonic_two_pow_ge M
      _ = ∑ n ∈ Finset.Icc 1 N, (x / (n : ℝ) - 1) := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
            show N + 1 - 1 = N by omega, nsmul_eq_mul, mul_one]
          congr 1; exact Finset.sum_congr rfl fun n _ ↦ by ring
      _ ≤ ∑ n ∈ Finset.Icc 1 N, (⌊x / (n : ℝ)⌋₊ : ℝ) :=
          Finset.sum_le_sum fun n _ ↦ by linarith [Nat.lt_floor_add_one (x / (n : ℝ))]
      _ ≤ ∑ n ∈ Finset.Ico 1 ⌈A⌉₊, (⌊x / (n : ℝ)⌋₊ : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hIcc_sub (fun _ _ _ ↦ by positivity)
  have hN_half : (N : ℝ) ≤ x / 2 := by
    linarith [show 2 * (N : ℝ) ≤ x by simpa [Nat.cast_mul] using h2N_le_x]
  have hlt : x * (2 * K + 1 / 2) < x * (1 + (M : ℝ) / 2) :=
    mul_lt_mul_of_pos_left (by linarith) (by linarith)
  have hcontra : 2 * K * x < ‖floorTruncSum (powerSupported 1 h) x A‖ :=
    (show 2 * K * x = x * (2 * K + 1 / 2) - x / 2 by ring).symm ▸
      (sub_lt_sub_right hlt (x / 2)).trans_le ((sub_le_sub_left hN_half _).trans hlb)
  exact not_lt_of_ge (hineq.trans_eq (by simp only [Real.rpow_one, Real.rpow_zero]; ring)) hcontra

end Benchmarks

end Papers.arxiv_2208_05589
