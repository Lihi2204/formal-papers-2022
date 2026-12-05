module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Sibbertsen, Timm Lampert, Karsten
   Müller, Michael Taktikos, "Roth's Theorem implies a Weakened Version of the ABC Conjecture
   for Special Cases", arXiv:2208.14354 (v1), https://arxiv.org/abs/2208.14354. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Papers.arxiv_2208_14354.ContinuedFractionIdentities
import Mathlib.Algebra.Polynomial.Div

/-!
# Bombieri–van der Poorten Estimates and `√[3]{2}` Continued Fraction Bounds

Bombieri–van der Poorten rational approximations for algebraic numbers and `s`-th roots,
together with sharp continued-fraction estimates for `√[3]{2}` from Section 3 of
`arXiv:2208.14354v1` (`main.tex:332-463`), proved under standard Lean axioms.

## Main declarations

* `completeQuot_rootVal_add_ratio_eq`: exact identity for `α_{n+1} + q_{n-1}/q_n`.
* `bombieri_van_der_poorten_poly_bound`: general `O(1 / qₙ²)` bound for roots of `f : ℤ[X]`.
* `bombieri_van_der_poorten_rootVal_bound`: `O(1 / qₙ²)` bound for `k ^ (1 / s)`.
* `cubeRootTwo_irrational`, `cubeRootTwo_isAlgebraic`, `cubeRootTwo_n0_values`,
  `cubeRootTwo_n1_values`, `cubeRootTwo_partQuot_lt_of_pos`, `cubeRootTwo_partQuot_le`,
  `cubeRootTwo_partQuot_lt_of_neg_discriminant`, `cubeRootTwo_three_mul_sq_div_lt_add_two`:
  exact `√[3]{2}` bounds (`main.tex:366, 389, 396`).
-/

public section

namespace Papers.arxiv_2208_14354

open Filter GenContFract
open scoped Polynomial

/-- Exact complete-quotient identity for `k ^ (1 / s)` in terms of `discriminantTerm s k n`. -/
theorem completeQuot_rootVal_add_ratio_eq {s k : ℕ} (hs : 2 ≤ s) (hk : 2 ≤ k)
    (hirr : Irrational (rootVal s k)) (n : ℕ) :
    completeQuot (rootVal s k) (n + 1) +
        (prevConvDen (rootVal s k) n : ℝ) / (convDen (rootVal s k) n : ℝ) =
      (convDen (rootVal s k) n : ℝ) ^ (s - 2) *
        (∑ j ∈ Finset.range s,
          (rootVal s k) ^ (s - 1 - j) * ((rootVal s k).convergent n : ℝ) ^ j) /
        |(discriminantTerm s k n : ℝ)| := by
  have hs1 : 1 ≤ s := by omega
  have hq : (0 : ℝ) < convDen (rootVal s k) n := by exact_mod_cast convDen_pos (rootVal s k) n
  have ha := rootVal_pos hk (s := s)
  have hr : 0 < ((rootVal s k).convergent n : ℝ) :=
    lt_of_lt_of_le zero_lt_one (rootVal_convergent_ge_one hs1 hk hirr n)
  have hsum : 0 < ∑ j ∈ Finset.range s,
      (rootVal s k) ^ (s - 1 - j) * ((rootVal s k).convergent n : ℝ) ^ j :=
    Finset.sum_pos (fun j _ ↦ by positivity) ⟨0, Finset.mem_range.mpr hs1⟩
  have habs_ne : |rootVal s k - ((rootVal s k).convergent n : ℝ)| ≠ 0 :=
    abs_ne_zero.mpr (sub_ne_zero.mpr (hirr.ne_rat _))
  have hd_abs : |(discriminantTerm s k n : ℝ)| =
      (convDen (rootVal s k) n : ℝ) ^ s * |rootVal s k - ((rootVal s k).convergent n : ℝ)| *
        ∑ j ∈ Finset.range s,
          (rootVal s k) ^ (s - 1 - j) * ((rootVal s k).convergent n : ℝ) ^ j := by
    rw [discriminantTerm_eq_prod hs1 n, abs_mul, abs_mul, abs_of_pos (pow_pos hq s),
      abs_of_pos hsum]
  have hs_split : (convDen (rootVal s k) n : ℝ) ^ s =
      (convDen (rootVal s k) n : ℝ) ^ 2 * (convDen (rootVal s k) n : ℝ) ^ (s - 2) := by
    rw [← pow_add]; congr 1; omega
  rw [completeQuot_succ_add_ratio_eq_inv_abs_sub hirr n, hd_abs, hs_split]
  set S := ∑ j ∈ Finset.range s, (rootVal s k) ^ (s - 1 - j) * ((rootVal s k).convergent n : ℝ) ^ j
  field_simp [hq.ne', habs_ne, hsum.ne']

/-- General Bombieri–van der Poorten `O(1 / qₙ²)` approximation to `α_{n+1} + q_{n-1}/q_n` for
an irrational simple root `α` of `f : ℤ[X]`. -/
theorem bombieri_van_der_poorten_poly_bound {α : ℝ} (hirr : Irrational α) {f : ℤ[X]}
    (hroot : Polynomial.aeval α f = 0)
    (hderiv : Polynomial.aeval α (Polynomial.derivative f) ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Polynomial.aeval (α.convergent n : ℝ) f ≠ 0 ∧
      |(completeQuot α (n + 1) + (prevConvDen α n : ℝ) / (convDen α n : ℝ)) -
        |Polynomial.aeval (α.convergent n : ℝ) (Polynomial.derivative f)| /
          ((convDen α n : ℝ) ^ 2 * |Polynomial.aeval (α.convergent n : ℝ) f|)| ≤
        C / (convDen α n : ℝ) ^ 2 := by
  let fR : ℝ[X] := f.map (Int.castRingHom ℝ)
  have hfR_root : fR.IsRoot α := by
    change (f.map (algebraMap ℤ ℝ)).eval α = 0
    rw [Polynomial.eval_map_algebraMap]; exact hroot
  let g : ℝ[X] := fR /ₘ (Polynomial.X - Polynomial.C α)
  have hfac : (Polynomial.X - Polynomial.C α) * g = fR :=
    Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hfR_root
  have hderiv_fac : fR.derivative = g + (Polynomial.X - Polynomial.C α) * g.derivative := by
    rw [← hfac, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul]
  have hdm : fR.derivative = (Polynomial.derivative f).map (Int.castRingHom ℝ) := by
    simp [fR, Polynomial.derivative_map]
  have hgα : g.eval α ≠ 0 := by
    have hev : fR.derivative.eval α = g.eval α := by simp [hderiv_fac]
    rw [← hev, hdm]
    change ((Polynomial.derivative f).map (algebraMap ℤ ℝ)).eval α ≠ 0
    rw [Polynomial.eval_map_algebraMap]; exact hderiv
  let h : ℝ[X] := (g - Polynomial.C (g.eval α)) /ₘ (Polynomial.X - Polynomial.C α)
  have hh_fac : (Polynomial.X - Polynomial.C α) * h = g - Polynomial.C (g.eval α) :=
    Polynomial.mul_divByMonic_eq_iff_isRoot.mpr (by simp [Polynomial.IsRoot])
  have poly_bd : ∀ p : ℝ[X], ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, |x - α| ≤ 1 → |p.eval x| ≤ B := fun p ↦ by
    refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i| * (|α| + 1) ^ i,
      Finset.sum_nonneg (fun i _ ↦ by positivity), fun x hx ↦ ?_⟩
    have hxa := abs_add_le α (x - α); rw [add_sub_cancel] at hxa
    have hx_le : |x| ≤ |α| + 1 := by linarith
    rw [Polynomial.eval_eq_sum_range]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, abs_pow]; gcongr
  obtain ⟨Bh, _, hBh⟩ := poly_bd h
  obtain ⟨Bg, _, hBg⟩ := poly_bd g.derivative
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Real.tendsto_den_convergent hirr).eventually_gt_atTop
    (Nat.ceil (2 * (Bh + 1) / |g.eval α|)))
  have hga_pos : 0 < |g.eval α| := abs_pos.mpr hgα
  refine ⟨max 1 (2 * Bg / |g.eval α|), by positivity, N, fun n hn ↦ ?_⟩
  have hq : (0 : ℝ) < convDen α n := by exact_mod_cast convDen_pos α n
  have herr_le := abs_sub_convergent_le_inv_den α n
  have herr1 : |(α.convergent n : ℝ) - α| ≤ 1 := by
    rw [abs_sub_comm]; exact abs_sub_convergent_le_one α n
  have hq_gt : 2 * (Bh + 1) / |g.eval α| < (convDen α n : ℝ) := by
    have h1 : (Nat.ceil (2 * (Bh + 1) / |g.eval α|) : ℝ) < convDen α n := by
      rw [convDen_def]; exact_mod_cast hN n hn
    exact (Nat.le_ceil _).trans_lt h1
  have hgr_diff : |g.eval (α.convergent n : ℝ) - g.eval α| < |g.eval α| / 2 := by
    have hev : g.eval (α.convergent n : ℝ) - g.eval α =
        ((α.convergent n : ℝ) - α) * h.eval (α.convergent n : ℝ) := by
      simpa using (congrArg (Polynomial.eval (α.convergent n : ℝ)) hh_fac).symm
    rw [hev, abs_mul]
    have hrα : |(α.convergent n : ℝ) - α| ≤ 1 / (convDen α n : ℝ) := by
      rw [abs_sub_comm]; exact herr_le
    calc |(α.convergent n : ℝ) - α| * |h.eval (α.convergent n : ℝ)|
      _ ≤ (1 / (convDen α n : ℝ)) * (Bh + 1) := by
          gcongr; linarith [hBh (α.convergent n : ℝ) herr1]
      _ < |g.eval α| / 2 := by
          rw [one_div_mul_eq_div, div_lt_div_iff₀ hq two_pos]
          linarith [(div_lt_iff₀ hga_pos).mp hq_gt]
  have hgr_ge : |g.eval α| / 2 ≤ |g.eval (α.convergent n : ℝ)| := by
    linarith [abs_sub_abs_le_abs_sub (g.eval α) (g.eval (α.convergent n : ℝ)),
      abs_sub_comm (g.eval α) (g.eval (α.convergent n : ℝ))]
  have hgr_pos : 0 < |g.eval (α.convergent n : ℝ)| := by linarith
  have hf_eval : Polynomial.aeval (α.convergent n : ℝ) f =
      ((α.convergent n : ℝ) - α) * g.eval (α.convergent n : ℝ) := by
    have hmap : fR.eval (α.convergent n : ℝ) = Polynomial.aeval (α.convergent n : ℝ) f :=
      Polynomial.eval_map_algebraMap f _
    simpa [hmap] using (congrArg (Polynomial.eval (α.convergent n : ℝ)) hfac).symm
  refine ⟨?_, ?_⟩
  · rw [hf_eval]
    exact mul_ne_zero (sub_ne_zero.mpr (hirr.ne_rat _).symm) (abs_pos.mp hgr_pos)
  have hfd_eval : Polynomial.aeval (α.convergent n : ℝ) (Polynomial.derivative f) =
      g.eval (α.convergent n : ℝ) +
        ((α.convergent n : ℝ) - α) * g.derivative.eval (α.convergent n : ℝ) := by
    have hmap : fR.derivative.eval (α.convergent n : ℝ) =
        Polynomial.aeval (α.convergent n : ℝ) (Polynomial.derivative f) := by
      rw [hdm]; exact Polynomial.eval_map_algebraMap (Polynomial.derivative f) _
    simpa [hmap] using congrArg (Polynomial.eval (α.convergent n : ℝ)) hderiv_fac
  have hαr_pos : 0 < |α - (α.convergent n : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr (hirr.ne_rat _))
  have hf_abs : |Polynomial.aeval (α.convergent n : ℝ) f| =
      |α - (α.convergent n : ℝ)| * |g.eval (α.convergent n : ℝ)| := by
    rw [hf_eval, abs_mul, abs_sub_comm]
  have hdiff_id : (completeQuot α (n + 1) + (prevConvDen α n : ℝ) / (convDen α n : ℝ)) -
      |Polynomial.aeval (α.convergent n : ℝ) (Polynomial.derivative f)| /
        ((convDen α n : ℝ) ^ 2 * |Polynomial.aeval (α.convergent n : ℝ) f|) =
      (|g.eval (α.convergent n : ℝ)| -
          |Polynomial.aeval (α.convergent n : ℝ) (Polynomial.derivative f)|) /
        ((convDen α n : ℝ) ^ 2 * |α - (α.convergent n : ℝ)| *
          |g.eval (α.convergent n : ℝ)|) := by
    rw [completeQuot_succ_add_ratio_eq_inv_abs_sub hirr n, hf_abs]; field_simp
  rw [hdiff_id, abs_div, abs_of_pos (mul_pos (mul_pos (pow_pos hq 2) hαr_pos) hgr_pos)]
  have hnum_le : |(|g.eval (α.convergent n : ℝ)| -
        |Polynomial.aeval (α.convergent n : ℝ) (Polynomial.derivative f)|)| ≤
      |α - (α.convergent n : ℝ)| * |g.derivative.eval (α.convergent n : ℝ)| := by
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    have : g.eval (α.convergent n : ℝ) -
        Polynomial.aeval (α.convergent n : ℝ) (Polynomial.derivative f) =
        -(((α.convergent n : ℝ) - α) * g.derivative.eval (α.convergent n : ℝ)) := by
      rw [hfd_eval]; ring
    rw [this, abs_neg, abs_mul, abs_sub_comm]
  calc |(|g.eval (α.convergent n : ℝ)| -
          |Polynomial.aeval (α.convergent n : ℝ) (Polynomial.derivative f)|)| /
        ((convDen α n : ℝ) ^ 2 * |α - (α.convergent n : ℝ)| * |g.eval (α.convergent n : ℝ)|)
    _ ≤ (|α - (α.convergent n : ℝ)| * |g.derivative.eval (α.convergent n : ℝ)|) /
        ((convDen α n : ℝ) ^ 2 * |α - (α.convergent n : ℝ)| * |g.eval (α.convergent n : ℝ)|) := by
        gcongr
    _ = |g.derivative.eval (α.convergent n : ℝ)| /
        ((convDen α n : ℝ) ^ 2 * |g.eval (α.convergent n : ℝ)|) := by field_simp
    _ ≤ Bg / ((convDen α n : ℝ) ^ 2 * (|g.eval α| / 2)) := by
        gcongr; exact hBg (α.convergent n : ℝ) herr1
    _ = (2 * Bg / |g.eval α|) / (convDen α n : ℝ) ^ 2 := by ring
    _ ≤ max 1 (2 * Bg / |g.eval α|) / (convDen α n : ℝ) ^ 2 := by gcongr; exact le_max_right _ _

/-- Explicit Bombieri–van der Poorten `O(1 / qₙ²)` bound for `k ^ (1 / s)` valid for all `n`. -/
theorem bombieri_van_der_poorten_rootVal_bound {s k : ℕ} (hs : 2 ≤ s) (hk : 2 ≤ k)
    (hirr : Irrational (rootVal s k)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |(completeQuot (rootVal s k) (n + 1) +
          (prevConvDen (rootVal s k) n : ℝ) / (convDen (rootVal s k) n : ℝ)) -
        (s : ℝ) * (convNum (rootVal s k) n : ℝ) ^ (s - 1) /
          ((convDen (rootVal s k) n : ℝ) * |(discriminantTerm s k n : ℝ)|)| ≤
        C / (convDen (rootVal s k) n : ℝ) ^ 2 := by
  have hs1 : 1 ≤ s := by omega
  have h1α := one_lt_rootVal hs1 hk
  have hα_pos := rootVal_pos hk (s := s)
  refine ⟨(s : ℝ) * (rootVal s k + 1) ^ (s - 2), by positivity, fun n ↦ ?_⟩
  have hq : (0 : ℝ) < convDen (rootVal s k) n := by exact_mod_cast convDen_pos (rootVal s k) n
  have hr_ge := rootVal_convergent_ge_one hs1 hk hirr n
  have hr_pos : 0 < ((rootVal s k).convergent n : ℝ) := lt_of_lt_of_le zero_lt_one hr_ge
  have hr_le : ((rootVal s k).convergent n : ℝ) ≤ rootVal s k + 1 := by
    linarith [(abs_sub_le_iff.mp (abs_sub_convergent_le_one (rootVal s k) n)).2]
  set r : ℝ := ((rootVal s k).convergent n : ℝ)
  set S : ℝ := ∑ j ∈ Finset.range s, (rootVal s k) ^ (s - 1 - j) * r ^ j
  have hS_ge : (s : ℝ) ≤ S := by
    calc (s : ℝ) = ∑ _j ∈ Finset.range s, (1 : ℝ) := by simp
      _ ≤ S := Finset.sum_le_sum fun j _ ↦
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1α.le) (one_le_pow₀ hr_ge)
  have hS_pos : 0 < S := lt_of_lt_of_le (by positivity) hS_ge
  have habs_pos : 0 < |rootVal s k - r| := abs_pos.mpr (sub_ne_zero.mpr (hirr.ne_rat _))
  have hd_abs : |(discriminantTerm s k n : ℝ)| =
      (convDen (rootVal s k) n : ℝ) ^ s * |rootVal s k - r| * S := by
    rw [discriminantTerm_eq_prod hs1 n, abs_mul, abs_mul, abs_of_pos (pow_pos hq s),
      abs_of_pos hS_pos]
  have hmain_eq : (s : ℝ) * (convNum (rootVal s k) n : ℝ) ^ (s - 1) /
        ((convDen (rootVal s k) n : ℝ) * |(discriminantTerm s k n : ℝ)|) =
      (convDen (rootVal s k) n : ℝ) ^ (s - 2) * ((s : ℝ) * r ^ (s - 1)) /
        |(discriminantTerm s k n : ℝ)| := by
    have hrp : r ^ (s - 1) =
        (convNum (rootVal s k) n : ℝ) ^ (s - 1) / (convDen (rootVal s k) n : ℝ) ^ (s - 1) := by
      have hrc := convergent_cast (rootVal s k) n
      dsimp only [r]
      rw [hrc, div_pow]
    have hq_exp : (convDen (rootVal s k) n : ℝ) ^ (s - 1) =
        (convDen (rootVal s k) n : ℝ) ^ (s - 2) * (convDen (rootVal s k) n : ℝ) := by
      rw [← pow_succ]; congr 1; omega
    have hd0 : |(discriminantTerm s k n : ℝ)| ≠ 0 :=
      abs_ne_zero.mpr (by exact_mod_cast discriminantTerm_ne_zero hs1 hirr n)
    rw [hrp, hq_exp]; field_simp [hq.ne', hd0]
  have hcq := completeQuot_rootVal_add_ratio_eq hs hk hirr n
  have hs_split : (convDen (rootVal s k) n : ℝ) ^ s =
      (convDen (rootVal s k) n : ℝ) ^ 2 * (convDen (rootVal s k) n : ℝ) ^ (s - 2) := by
    rw [← pow_add]; congr 1; omega
  have hdiff : (completeQuot (rootVal s k) (n + 1) +
        (prevConvDen (rootVal s k) n : ℝ) / (convDen (rootVal s k) n : ℝ)) -
      (s : ℝ) * (convNum (rootVal s k) n : ℝ) ^ (s - 1) /
        ((convDen (rootVal s k) n : ℝ) * |(discriminantTerm s k n : ℝ)|) =
      (S - (s : ℝ) * r ^ (s - 1)) /
        ((convDen (rootVal s k) n : ℝ) ^ 2 * |rootVal s k - r| * S) := by
    rw [hcq, hmain_eq, div_sub_div_same, ← mul_sub, hd_abs, hs_split]
    have hpow0 : (convDen (rootVal s k) n : ℝ) ^ (s - 2) ≠ 0 := pow_ne_zero _ hq.ne'
    calc (convDen (rootVal s k) n : ℝ) ^ (s - 2) * (S - (s : ℝ) * r ^ (s - 1)) /
          ((convDen (rootVal s k) n : ℝ) ^ 2 * (convDen (rootVal s k) n : ℝ) ^ (s - 2) *
            |rootVal s k - r| * S)
      _ = ((convDen (rootVal s k) n : ℝ) ^ (s - 2) * (S - (s : ℝ) * r ^ (s - 1))) /
          ((convDen (rootVal s k) n : ℝ) ^ (s - 2) *
            ((convDen (rootVal s k) n : ℝ) ^ 2 * |rootVal s k - r| * S)) := by ring
      _ = (S - (s : ℝ) * r ^ (s - 1)) /
          ((convDen (rootVal s k) n : ℝ) ^ 2 * |rootVal s k - r| * S) :=
          mul_div_mul_left _ _ hpow0
  have hS_bd : |S - (s : ℝ) * r ^ (s - 1)| ≤
      |rootVal s k - r| * ((s : ℝ) * (s : ℝ) * (rootVal s k + 1) ^ (s - 2)) := by
    have hsr : (s : ℝ) * r ^ (s - 1) = ∑ _j ∈ Finset.range s, r ^ (s - 1) := by simp
    rw [hsr, show S = ∑ j ∈ Finset.range s, (rootVal s k) ^ (s - 1 - j) * r ^ j from rfl,
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm_j : ∀ j ∈ Finset.range s,
        |(rootVal s k) ^ (s - 1 - j) * r ^ j - r ^ (s - 1)| ≤
          |rootVal s k - r| * ((s : ℝ) * (rootVal s k + 1) ^ (s - 2)) := fun j hj ↦ by
      have hj_le : j ≤ s - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hj)
      have hexp : r ^ (s - 1) = r ^ (s - 1 - j) * r ^ j := by rw [← pow_add]; congr 1; omega
      rw [hexp, ← sub_mul, ← geom_sum₂_reflect_eq (rootVal s k) r (s - 1 - j), abs_mul, abs_mul,
        abs_of_pos (pow_pos hr_pos j)]
      by_cases hj_eq : j = s - 1
      · subst hj_eq; simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, abs_zero,
          mul_zero, zero_mul]; positivity
      · have hterm_t : ∀ t ∈ Finset.range (s - 1 - j),
            |(rootVal s k) ^ (s - 1 - j - 1 - t) * r ^ t| ≤
              (rootVal s k + 1) ^ (s - 2 - j) := fun t ht ↦ by
          have ht_lt : t < s - 1 - j := Finset.mem_range.mp ht
          rw [abs_of_pos (mul_pos (pow_pos hα_pos _) (pow_pos hr_pos _))]
          calc (rootVal s k) ^ (s - 1 - j - 1 - t) * r ^ t
            _ ≤ (rootVal s k + 1) ^ (s - 1 - j - 1 - t) * (rootVal s k + 1) ^ t := by
                gcongr; linarith
            _ = (rootVal s k + 1) ^ (s - 2 - j) := by rw [← pow_add]; congr 1; omega
        have hinner : |∑ t ∈ Finset.range (s - 1 - j),
            (rootVal s k) ^ (s - 1 - j - 1 - t) * r ^ t| ≤
            (s : ℝ) * (rootVal s k + 1) ^ (s - 2 - j) :=
          (Finset.abs_sum_le_sum_abs _ _).trans <|
            (Finset.sum_le_sum hterm_t).trans <| by
              simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              gcongr; exact_mod_cast (show s - 1 - j ≤ s by omega)
        calc |rootVal s k - r| * |∑ t ∈ Finset.range (s - 1 - j),
              (rootVal s k) ^ (s - 1 - j - 1 - t) * r ^ t| * r ^ j
          _ ≤ |rootVal s k - r| * ((s : ℝ) * (rootVal s k + 1) ^ (s - 2 - j)) *
              (rootVal s k + 1) ^ j := by gcongr
          _ = |rootVal s k - r| * ((s : ℝ) *
              ((rootVal s k + 1) ^ (s - 2 - j) * (rootVal s k + 1) ^ j)) := by ring
          _ = |rootVal s k - r| * ((s : ℝ) * (rootVal s k + 1) ^ (s - 2)) := by
              rw [← pow_add]; congr 3; omega
    calc ∑ j ∈ Finset.range s, |(rootVal s k) ^ (s - 1 - j) * r ^ j - r ^ (s - 1)|
      _ ≤ ∑ _j ∈ Finset.range s, |rootVal s k - r| * ((s : ℝ) * (rootVal s k + 1) ^ (s - 2)) :=
          Finset.sum_le_sum hterm_j
      _ = |rootVal s k - r| * ((s : ℝ) * (s : ℝ) * (rootVal s k + 1) ^ (s - 2)) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hden_pos : 0 < (convDen (rootVal s k) n : ℝ) ^ 2 * |rootVal s k - r| * S :=
    mul_pos (mul_pos (pow_pos hq 2) habs_pos) hS_pos
  rw [hdiff, abs_div, abs_of_pos hden_pos]
  calc |S - (s : ℝ) * r ^ (s - 1)| /
        ((convDen (rootVal s k) n : ℝ) ^ 2 * |rootVal s k - r| * S)
    _ ≤ |rootVal s k - r| * ((s : ℝ) * (s : ℝ) * (rootVal s k + 1) ^ (s - 2)) /
        ((convDen (rootVal s k) n : ℝ) ^ 2 * |rootVal s k - r| * (s : ℝ)) := by gcongr
    _ = (s : ℝ) * (rootVal s k + 1) ^ (s - 2) / (convDen (rootVal s k) n : ℝ) ^ 2 := by
        field_simp [habs_pos.ne']

/-! ### Exact Bombieri–van der Poorten Bounds for `√[3]{2}` (`main.tex:366, 389, 396, 449`) -/

private theorem cubeRootTwo_bounds : (5 / 4 : ℝ) < rootVal 3 2 ∧ rootVal 3 2 < 9 / 7 := by
  have hα3 : (rootVal 3 2) ^ 3 = 2 := rootVal_pow_self (by decide)
  have hα_pos : 0 < rootVal 3 2 := rootVal_pos (by decide)
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    linarith [pow_le_pow_left₀ hα_pos.le hle 3, show (5 / 4 : ℝ) ^ 3 = 125 / 64 by norm_num]
  · by_contra hge; push Not at hge
    linarith [pow_le_pow_left₀ (by norm_num) hge 3, show (9 / 7 : ℝ) ^ 3 = 729 / 343 by norm_num]

private theorem cubeRootTwo_floor : ⌊rootVal 3 2⌋ = 1 := by
  obtain ⟨hlo, hhi⟩ := cubeRootTwo_bounds
  exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩

/-- Irrationality of `2 ^ (1 / 3)`. -/
theorem cubeRootTwo_irrational : Irrational (rootVal 3 2) := by
  have hα3 : (rootVal 3 2) ^ 3 = ((2 : ℤ) : ℝ) := by
    simpa using rootVal_pow_self (s := 3) (k := 2) (by decide)
  refine irrational_nrt_of_notint_nrt 3 2 hα3 ?_ (by decide)
  rintro ⟨y, hy⟩
  obtain ⟨hlo, hhi⟩ := cubeRootTwo_bounds; rw [hy] at hlo hhi
  have hy1 : (1 : ℤ) < y := by exact_mod_cast lt_trans (by norm_num : (1 : ℝ) < 5 / 4) hlo
  have hy2 : y < (2 : ℤ) := by exact_mod_cast lt_trans hhi (by norm_num : (9 / 7 : ℝ) < 2)
  omega

/-- Algebraicity of `2 ^ (1 / 3)` over `ℚ`. -/
theorem cubeRootTwo_isAlgebraic : IsAlgebraic ℚ (rootVal 3 2) := by
  refine ⟨Polynomial.X ^ 3 - Polynomial.C 2, ?_, ?_⟩
  · intro h0; have hc := congrArg (fun p : ℚ[X] ↦ p.coeff 3) h0; simp at hc
  · have hα3 : (rootVal 3 2) ^ 3 = 2 := rootVal_pow_self (by decide); simp [hα3]

private theorem cubeRootTwo_stream_one :
    IntFractPair.stream (rootVal 3 2) 1 = some ⟨3, (rootVal 3 2 - 1)⁻¹ - 3⟩ := by
  obtain ⟨hlo, hhi⟩ := cubeRootTwo_bounds
  have h0 : IntFractPair.stream (rootVal 3 2) 0 = some ⟨1, rootVal 3 2 - 1⟩ := by
    rw [IntFractPair.stream_zero, IntFractPair.of, Int.fract, cubeRootTwo_floor, Int.cast_one]
  have hfr_pos : (0 : ℝ) < rootVal 3 2 - 1 := by linarith
  have hinv_lo : (3 : ℝ) < (rootVal 3 2 - 1)⁻¹ := by rw [← one_div, lt_div_iff₀ hfr_pos]; linarith
  have hinv_hi : (rootVal 3 2 - 1)⁻¹ < 4 := by rw [← one_div, div_lt_iff₀ hfr_pos]; linarith
  have hfl1 : ⌊(rootVal 3 2 - 1)⁻¹⌋ = 3 :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [IntFractPair.stream_succ_of_some h0 hfr_pos.ne', IntFractPair.of, Int.fract, hfl1]; norm_num

private theorem cubeRootTwo_stream_two :
    ∃ fr₂ : ℝ, IntFractPair.stream (rootVal 3 2) 2 = some ⟨1, fr₂⟩ := by
  obtain ⟨hlo, hhi⟩ := cubeRootTwo_bounds
  have hfr_pos : (0 : ℝ) < rootVal 3 2 - 1 := by linarith
  have hinv_lo : (7 / 2 : ℝ) < (rootVal 3 2 - 1)⁻¹ := by
    rw [← one_div, lt_div_iff₀ hfr_pos]; linarith
  have hinv_hi : (rootVal 3 2 - 1)⁻¹ < 4 := by rw [← one_div, div_lt_iff₀ hfr_pos]; linarith
  have hfr1_pos : (0 : ℝ) < (rootVal 3 2 - 1)⁻¹ - 3 := by linarith
  have hinv2_lo : (1 : ℝ) < ((rootVal 3 2 - 1)⁻¹ - 3)⁻¹ := by
    rw [← one_div, lt_div_iff₀ hfr1_pos]; linarith
  have hinv2_hi : ((rootVal 3 2 - 1)⁻¹ - 3)⁻¹ < 2 := by
    rw [← one_div, div_lt_iff₀ hfr1_pos]; linarith
  have hfl2 : ⌊((rootVal 3 2 - 1)⁻¹ - 3)⁻¹⌋ = 1 :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  refine ⟨Int.fract ((rootVal 3 2 - 1)⁻¹ - 3)⁻¹, ?_⟩
  rw [IntFractPair.stream_succ_of_some cubeRootTwo_stream_one hfr1_pos.ne', IntFractPair.of, hfl2]

/-- Exact values at `n = 0` for `2 ^ (1 / 3)`: `p₀ = 1`, `q₀ = 1`, `d₀ = 1`, `b₁ = 3`. -/
theorem cubeRootTwo_n0_values :
    convNum (rootVal 3 2) 0 = 1 ∧ convDen (rootVal 3 2) 0 = 1 ∧
    discriminantTerm 3 2 0 = 1 ∧ partQuot (rootVal 3 2) 1 = 3 := by
  have hp0 : convNum (rootVal 3 2) 0 = 1 := by
    have : (convNum (rootVal 3 2) 0 : ℝ) = 1 := by
      rw [convNum_def, Real.num_convergent, zeroth_num_eq_h, of_h_eq_floor, cubeRootTwo_floor,
        Int.cast_one]
    exact_mod_cast this
  have hq0 : convDen (rootVal 3 2) 0 = 1 := by
    have : (convDen (rootVal 3 2) 0 : ℝ) = 1 := by
      rw [convDen_def, Real.den_convergent, zeroth_den_eq_one]
    exact_mod_cast this
  have hd0 : discriminantTerm 3 2 0 = 1 := by rw [discriminantTerm_def, hp0, hq0]; norm_num
  have hb1 : partQuot (rootVal 3 2) 1 = 3 := by rw [partQuot_def, cubeRootTwo_stream_one]; rfl
  exact ⟨hp0, hq0, hd0, hb1⟩

/-- Exact values at `n = 1` for `2 ^ (1 / 3)`: `p₁ = 4`, `q₁ = 3`, `d₁ = -10`, `b₂ = 1`. -/
theorem cubeRootTwo_n1_values :
    convNum (rootVal 3 2) 1 = 4 ∧ convDen (rootVal 3 2) 1 = 3 ∧
    discriminantTerm 3 2 1 = -10 ∧ partQuot (rootVal 3 2) 2 = 1 := by
  have hs0 : (GenContFract.of (rootVal 3 2)).s.get? 0 = some ⟨1, (3 : ℝ)⟩ := by
    simpa using get?_of_eq_some_of_succ_get?_intFractPair_stream cubeRootTwo_stream_one
  have hp1 : convNum (rootVal 3 2) 1 = 4 := by
    have : (convNum (rootVal 3 2) 1 : ℝ) = 4 := by
      rw [convNum_def, Real.num_convergent, first_num_eq hs0, of_h_eq_floor,
        cubeRootTwo_floor]; norm_num
    exact_mod_cast this
  have hq1 : convDen (rootVal 3 2) 1 = 3 := by
    have : (convDen (rootVal 3 2) 1 : ℝ) = 3 := by
      rw [convDen_def, Real.den_convergent, first_den_eq hs0]
    exact_mod_cast this
  have hd1 : discriminantTerm 3 2 1 = -10 := by rw [discriminantTerm_def, hp1, hq1]; norm_num
  obtain ⟨fr₂, hfr₂⟩ := cubeRootTwo_stream_two
  have hb2 : partQuot (rootVal 3 2) 2 = 1 := by rw [partQuot_def, hfr₂]; rfl
  exact ⟨hp1, hq1, hd1, hb2⟩

private theorem cubeRootTwo_main_err_lt (n : ℕ) :
    |(completeQuot (rootVal 3 2) (n + 1) +
        (prevConvDen (rootVal 3 2) n : ℝ) / (convDen (rootVal 3 2) n : ℝ)) -
      3 * (convNum (rootVal 3 2) n : ℝ) ^ 2 /
        ((convDen (rootVal 3 2) n : ℝ) * |(discriminantTerm 3 2 n : ℝ)|)| <
      1 / (convDen (rootVal 3 2) n : ℝ) ^ 2 := by
  have hirr := cubeRootTwo_irrational
  have hlo := cubeRootTwo_bounds.1
  have hq : (0 : ℝ) < convDen (rootVal 3 2) n := by exact_mod_cast convDen_pos (rootVal 3 2) n
  have hr_ge := rootVal_convergent_ge_one (s := 3) (k := 2) (by decide) (by decide) hirr n
  set r : ℝ := ((rootVal 3 2).convergent n : ℝ)
  set S : ℝ := (rootVal 3 2) ^ 2 + rootVal 3 2 * r + r ^ 2
  have hsum_eq : ∑ j ∈ Finset.range 3, (rootVal 3 2) ^ (3 - 1 - j) * r ^ j = S := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, S]; ring
  have hcq := completeQuot_rootVal_add_ratio_eq (s := 3) (k := 2) (by decide) (by decide) hirr n
  rw [hsum_eq, show (3 - 2 : ℕ) = 1 by rfl, pow_one] at hcq
  have hd_abs_sign : |(discriminantTerm 3 2 n : ℝ)| =
      (-1 : ℝ) ^ n * (discriminantTerm 3 2 n : ℝ) := by
    have hsign := sign_discriminantTerm (s := 3) (k := 2) (by decide) (by decide) hirr n
    have h1 : |(discriminantTerm 3 2 n : ℝ)| =
        |(-1 : ℝ) ^ n * (discriminantTerm 3 2 n : ℝ)| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [h1, abs_of_pos hsign]
  have hd_eq := discriminantTerm_eq_prod (s := 3) (k := 2) (by decide) n
  rw [hsum_eq] at hd_eq
  have hd_abs_prod : |(discriminantTerm 3 2 n : ℝ)| =
      (convDen (rootVal 3 2) n : ℝ) ^ 3 * ((-1 : ℝ) ^ n * (rootVal 3 2 - r)) * S := by
    rw [hd_abs_sign, hd_eq]; ring
  have hsign_ar : 0 < (-1 : ℝ) ^ n * (rootVal 3 2 - r) := sign_sub_convergent hirr n
  have hS_pos : 0 < S := by dsimp [S]; positivity
  have hmain_eq : 3 * (convNum (rootVal 3 2) n : ℝ) ^ 2 /
        ((convDen (rootVal 3 2) n : ℝ) * |(discriminantTerm 3 2 n : ℝ)|) =
      (convDen (rootVal 3 2) n : ℝ) * (3 * r ^ 2) / |(discriminantTerm 3 2 n : ℝ)| := by
    have hrp : r ^ 2 = (convNum (rootVal 3 2) n : ℝ) ^ 2 / (convDen (rootVal 3 2) n : ℝ) ^ 2 := by
      have hrc := convergent_cast (rootVal 3 2) n
      dsimp only [r]
      rw [hrc, div_pow]
    have hd0 : |(discriminantTerm 3 2 n : ℝ)| ≠ 0 :=
      abs_ne_zero.mpr (by exact_mod_cast discriminantTerm_ne_zero (by decide) hirr n)
    rw [hrp]; field_simp [hq.ne', hd0]
  have har0 : rootVal 3 2 - r ≠ 0 := sub_ne_zero.mpr (hirr.ne_rat _)
  have hS_sub : S - 3 * r ^ 2 = (rootVal 3 2 - r) * (rootVal 3 2 + 2 * r) := by dsimp [S]; ring
  have hsign2 : (-1 : ℝ) ^ (n * 2) = 1 := by rw [mul_comm, pow_mul]; norm_num
  have hdiff : (completeQuot (rootVal 3 2) (n + 1) +
        (prevConvDen (rootVal 3 2) n : ℝ) / (convDen (rootVal 3 2) n : ℝ)) -
      3 * (convNum (rootVal 3 2) n : ℝ) ^ 2 /
        ((convDen (rootVal 3 2) n : ℝ) * |(discriminantTerm 3 2 n : ℝ)|) =
      (-1 : ℝ) ^ n * (rootVal 3 2 + 2 * r) / ((convDen (rootVal 3 2) n : ℝ) ^ 2 * S) := by
    rw [hcq, hmain_eq, hd_abs_prod, div_sub_div_same, ← mul_sub, hS_sub]
    field_simp [hq.ne', har0, hS_pos.ne']
    rw [← pow_mul, hsign2]
  have hnum_lt : rootVal 3 2 + 2 * r < S := by dsimp [S]; nlinarith
  rw [hdiff, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (by linarith), abs_of_pos (mul_pos (pow_pos hq 2) hS_pos),
    div_lt_div_iff₀ (mul_pos (pow_pos hq 2) hS_pos) (pow_pos hq 2)]
  nlinarith [pow_pos hq 2]

private theorem two_le_convDen_cubeRootTwo {n : ℕ} (hn : 2 ≤ n) :
    (2 : ℝ) ≤ convDen (rootVal 3 2) n := by
  have h3 : 2 ≤ Nat.fib (n + 1) := (by decide : 2 ≤ Nat.fib 3).trans (Nat.fib_mono (by omega))
  rw [convDen_def]
  exact_mod_cast h3.trans (Real.fib_succ_le_den_convergent cubeRootTwo_irrational n)

/-- Strict upper bound `b_{n+1} < 3 pₙ² / (qₙ |dₙ|)` for `2 ^ (1 / 3)` when `1 ≤ n`. -/
theorem cubeRootTwo_partQuot_lt_of_pos {n : ℕ} (hn : 1 ≤ n) :
    (partQuot (rootVal 3 2) (n + 1) : ℝ) <
      3 * (convNum (rootVal 3 2) n : ℝ) ^ 2 /
        ((convDen (rootVal 3 2) n : ℝ) * |(discriminantTerm 3 2 n : ℝ)|) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · obtain ⟨hp1, hq1, hd1, hb2⟩ := cubeRootTwo_n1_values
    rw [hp1, hq1, hd1, hb2]; norm_num
  · have hq_ge := two_le_convDen_cubeRootTwo hn2
    have hq'_ge : (1 : ℝ) ≤ prevConvDen (rootVal 3 2) n := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [prevConvDen_succ]; exact_mod_cast convDen_pos (rootVal 3 2) m
    have hq_pos : (0 : ℝ) < convDen (rootVal 3 2) n := by linarith
    have h1 : 1 / (convDen (rootVal 3 2) n : ℝ) ^ 2 < 1 / (convDen (rootVal 3 2) n : ℝ) :=
      one_div_lt_one_div_of_lt hq_pos (by nlinarith)
    have h2 : 1 / (convDen (rootVal 3 2) n : ℝ) ≤
        (prevConvDen (rootVal 3 2) n : ℝ) / (convDen (rootVal 3 2) n : ℝ) :=
      div_le_div_of_nonneg_right hq'_ge hq_pos.le
    have hlt := (cubeRootTwo_main_err_lt n).trans_le (h1.le.trans h2)
    have hM : completeQuot (rootVal 3 2) (n + 1) <
        3 * (convNum (rootVal 3 2) n : ℝ) ^ 2 /
          ((convDen (rootVal 3 2) n : ℝ) * |(discriminantTerm 3 2 n : ℝ)|) := by
      linarith [(abs_sub_lt_iff.mp hlt).1]
    exact (partQuot_succ_lt_completeQuot_succ cubeRootTwo_irrational n).trans hM

/-- Non-strict upper bound `b_{n+1} ≤ 3 pₙ² / (qₙ |dₙ|)` for `2 ^ (1 / 3)` valid for all `n`. -/
theorem cubeRootTwo_partQuot_le (n : ℕ) :
    (partQuot (rootVal 3 2) (n + 1) : ℝ) ≤
      3 * (convNum (rootVal 3 2) n : ℝ) ^ 2 /
        ((convDen (rootVal 3 2) n : ℝ) * |(discriminantTerm 3 2 n : ℝ)|) := by
  cases n with
  | zero =>
    obtain ⟨hp0, hq0, hd0, hb1⟩ := cubeRootTwo_n0_values
    rw [hp0, hq0, hd0, hb1]; norm_num
  | succ m => exact (cubeRootTwo_partQuot_lt_of_pos (by omega)).le

/-- Strict upper bound `b_{n+1} < 3 pₙ² / (qₙ |dₙ|)` whenever `dₙ < 0` for `2 ^ (1 / 3)`. -/
theorem cubeRootTwo_partQuot_lt_of_neg_discriminant {n : ℕ}
    (hd : discriminantTerm 3 2 n < 0) :
    (partQuot (rootVal 3 2) (n + 1) : ℝ) <
      3 * (convNum (rootVal 3 2) n : ℝ) ^ 2 /
        ((convDen (rootVal 3 2) n : ℝ) * |(discriminantTerm 3 2 n : ℝ)|) := by
  have hn : 1 ≤ n := by
    by_contra h0; have hn0 : n = 0 := by omega
    rw [hn0, cubeRootTwo_n0_values.2.2.1] at hd; omega
  exact cubeRootTwo_partQuot_lt_of_pos hn

/-- Sharp upper bound `3 pₙ² / (qₙ |dₙ|) < b_{n+1} + 2` for `2 ^ (1 / 3)` valid for all `n`. -/
theorem cubeRootTwo_three_mul_sq_div_lt_add_two (n : ℕ) :
    3 * (convNum (rootVal 3 2) n : ℝ) ^ 2 /
        ((convDen (rootVal 3 2) n : ℝ) * |(discriminantTerm 3 2 n : ℝ)|) <
      (partQuot (rootVal 3 2) (n + 1) : ℝ) + 2 := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have hn : n = 0 := by omega
    rw [hn]; obtain ⟨hp0, hq0, hd0, hb1⟩ := cubeRootTwo_n0_values
    rw [hp0, hq0, hd0, hb1]; norm_num
  · obtain ⟨hp1, hq1, hd1, hb2⟩ := cubeRootTwo_n1_values
    rw [hp1, hq1, hd1, hb2]; norm_num
  · have hirr := cubeRootTwo_irrational
    have hq_ge := two_le_convDen_cubeRootTwo hn2
    have hq_pos : (0 : ℝ) < convDen (rootVal 3 2) n := by linarith
    have hq'_lt : (prevConvDen (rootVal 3 2) n : ℝ) + 1 ≤ convDen (rootVal 3 2) n := by
      exact_mod_cast prevConvDen_lt_convDen hirr hn2
    have h1 : 1 / (convDen (rootVal 3 2) n : ℝ) ^ 2 < 1 / (convDen (rootVal 3 2) n : ℝ) :=
      one_div_lt_one_div_of_lt hq_pos (by nlinarith)
    have hq'q : (prevConvDen (rootVal 3 2) n : ℝ) / (convDen (rootVal 3 2) n : ℝ) ≤
        1 - 1 / (convDen (rootVal 3 2) n : ℝ) := by
      rw [div_le_iff₀ hq_pos]
      have : (1 - 1 / (convDen (rootVal 3 2) n : ℝ)) * (convDen (rootVal 3 2) n : ℝ) =
          (convDen (rootVal 3 2) n : ℝ) - 1 := by field_simp
      linarith
    have hlt := cubeRootTwo_main_err_lt n
    have hM_lt : 3 * (convNum (rootVal 3 2) n : ℝ) ^ 2 /
          ((convDen (rootVal 3 2) n : ℝ) * |(discriminantTerm 3 2 n : ℝ)|) <
        completeQuot (rootVal 3 2) (n + 1) + 1 := by
      linarith [(abs_sub_lt_iff.mp hlt).2]
    exact hM_lt.trans (by linarith [completeQuot_succ_lt_partQuot_succ_add_one hirr n])

end Papers.arxiv_2208_14354

end
