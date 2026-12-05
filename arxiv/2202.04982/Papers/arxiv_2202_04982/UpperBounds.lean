module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Srikanth Srinivasan, "A Robust Version of
   Hegedűs's Lemma, with Applications", arXiv:2202.04982, https://arxiv.org/abs/2202.04982, DOI:
   https://doi.org/10.46298/theoretics.23.5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04982.LowWeightFilter
public import Papers.arxiv_2202_04982.SpecialCase

import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Degree Upper Bounds for Symmetric Functions (`arXiv:2202.04982`, Section 2.2)

Proves `theorem_ubd_stv_periodic`, `theorem_ubd_stv_bounded`, and `theorem_ubd_stv` (all three
items of Theorem 2.5, `thm:ubd-STV`, `main.tex:298–316`) solely under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2202_04982

open Finset Real MvPolynomial Cslib Cslib.BitString PaperLib PaperLib.BooleanCube
open scoped BigOperators

/-- Telescoping block-sum approximation of ANY symmetric function `f` on `{x ∈ {0, 1}^n | |x| ≤ B}`
with error at most `δ ∈ (0, 1 / 2)` and degree `O(√(B (1 + log(1 / δ))))`. -/
private lemma exists_lowWeight_sym_probPoly (F : Type*) [Field F] {n B : ℕ} (hB : 1 ≤ B)
    {f : BooleanFunction n} (hf : f.IsSymmetric) {δ : ℝ} (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2) :
    let K := max (1000 : ℝ) (2 * Real.log (1 / δ))
    ∃ Ψ : ProbPoly F n,
      (Ψ.degree : ℝ) ≤ 6000000 * Real.sqrt ((B : ℝ) * K) ∧
      ∀ x : BitString n, weight x ≤ B →
        Ψ.prob (fun P ↦ evalBitString P x ≠ if f x then 1 else 0) ≤ δ := by
  classical
  intro K
  have hK : 1000 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := by linarith
  have hexp_K2 : Real.exp (-K / 2) ≤ δ := by
    have : Real.log (1 / δ) ≤ K / 2 := by linarith [le_max_right (1000 : ℝ) (2 * Real.log (1 / δ))]
    calc Real.exp (-K / 2) ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr (by linarith)
      _ = δ := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div, div_one]
  have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  set S := Real.sqrt ((B : ℝ) * K)
  have hS1 : (1 : ℝ) ≤ S := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)
  -- If `B ≤ 4 * K`, exact Alman-Williams on `[0, B]` already has degree `B ≤ 2 √(B K)`
  by_cases hB_tiny : (B : ℝ) ≤ 4 * K
  · obtain ⟨Q, _, hQd, hQev⟩ := exists_multilinear_interp_interval F n 0 B (spec f)
    refine ⟨ProbPoly.ofUniform (fun _ : Unit ↦ Q), ?_, fun x hx ↦ ?_⟩
    · have hB_2S : (B : ℝ) ≤ 2 * S := by
        conv_lhs => rw [← Real.sqrt_sq hB0]
        rw [show 2 * S = Real.sqrt (4 * ((B : ℝ) * K)) by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
            show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]]
        exact Real.sqrt_le_sqrt (by nlinarith)
      have hd : ((ProbPoly.ofUniform (fun _ : Unit ↦ Q)).degree : ℝ) ≤ (B : ℝ) := by
        exact_mod_cast (ProbPoly.degree_ofUniform_le _ fun _ ↦ le_rfl).trans hQd
      exact hd.trans (by linarith)
    · have hfx : f x = spec f (weight x) := (spec_weight_eq hf x).symm
      have hev : evalBitString Q x = if f x then 1 else 0 := by
        simpa [hfx, bitVal] using hQev x (Nat.zero_le _) (by simpa using hx)
      have h0 : 0 ≤ δ := hδ0.le
      simpa [ProbPoly.prob_ofUniform, hev] using h0
  have hB_gt : 4 * K < (B : ℝ) := not_le.mp hB_tiny
  have h2S_lt_B : 2 * S < (B : ℝ) := by
    have : (2 * S) ^ 2 < (B : ℝ) ^ 2 := by
      rw [mul_pow, show S ^ 2 = (B : ℝ) * K from Real.sq_sqrt (by positivity)]
      nlinarith
    nlinarith [Real.sqrt_nonneg ((B : ℝ) * K)]
  set W := Nat.ceil S
  have hW_pos : 1 ≤ W := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hW_lo : S ≤ (W : ℝ) := Nat.le_ceil S
  have hW_hi : (W : ℝ) < S + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  set J := B / W + 1
  have hJW_gt : B < J * W := by
    dsimp [J]; rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hW_pos
  have hJW_2B : J * W ≤ 2 * B := by
    have h1 : (B / W) * W ≤ B := Nat.div_mul_le_self B W
    have h2 : W ≤ B := by exact_mod_cast (show (W : ℝ) ≤ (B : ℝ) by linarith)
    dsimp [J]; rw [add_mul, one_mul]; omega
  -- Graded threshold `T j` at threshold `j * W` for each `j : Fin (J + 1)`
  have hT_ex : ∀ j : Fin (J + 1), ∃ Tj : ProbPoly F n,
      (Tj.degree : ℝ) ≤ 5000000 * S ∧
      ∀ x : BitString n, weight x ≤ B →
        Tj.prob (fun P ↦ evalBitString P x ≠ if j.1 * W ≤ weight x then 1 else 0) ≤
          gradedErr K B |(weight x : ℝ) - ((j.1 * W : ℕ) : ℝ)| := fun j ↦ by
    obtain ⟨Tj, hd, he⟩ := exists_graded_threshold_probPoly F hK B hB n (j.1 * W)
      (le_trans (Nat.mul_le_mul_right W (Nat.le_of_lt_succ j.2)) hJW_2B)
    exact ⟨Tj, hd, fun x hx ↦ he x (by omega)⟩
  obtain ⟨Tf, hTf⟩ := Classical.axiomOfChoice hT_ex
  have hTf_deg : ∀ j, ((Tf j).degree : ℝ) ≤ 5000000 * S := fun j ↦ (hTf j).1
  have hTf_err : ∀ j (x : BitString n), weight x ≤ B →
      (Tf j).prob (fun P ↦ evalBitString P x ≠ if j.1 * W ≤ weight x then 1 else 0) ≤
        gradedErr K B |(weight x : ℝ) - ((j.1 * W : ℕ) : ℝ)| := fun j ↦ (hTf j).2
  -- Exact Alman-Williams block polynomials `Q j` on `[j * W, j * W + W]` for `j < J`
  have hQ_ex : ∀ j : Fin J, ∃ Qj : MvPolynomial (Fin n) F,
      Qj.totalDegree ≤ W ∧
      ∀ x : BitString n, j.1 * W ≤ weight x → weight x < (j.1 + 1) * W →
        evalBitString Qj x = if spec f (weight x) then 1 else 0 := fun j ↦ by
    obtain ⟨Qj, _, hd, he⟩ := exists_multilinear_interp_interval F n (j.1 * W) W (spec f)
    exact ⟨Qj, hd, fun x h1 h2 ↦ by
      simpa [bitVal] using he x h1 (by rw [add_mul, one_mul] at h2; omega)⟩
  obtain ⟨Qf, hQf⟩ := Classical.axiomOfChoice hQ_ex
  have hQf_deg : ∀ j, (Qf j).totalDegree ≤ W := fun j ↦ (hQf j).1
  have hQf_eval : ∀ j (x : BitString n), j.1 * W ≤ weight x → weight x < (j.1 + 1) * W →
      evalBitString (Qf j) x = if spec f (weight x) then 1 else 0 := fun j ↦ (hQf j).2
  -- Couple all `Tf j` independently via `ProbPoly.indepCombine`
  let sumPoly (Q : (j : Fin (J + 1)) → MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
    ∑ j : Fin J, (Q ⟨j.1, by omega⟩ - Q ⟨j.1 + 1, by omega⟩) * Qf j
  set Ψ := ProbPoly.indepCombine (m := fun _ : Fin (J + 1) ↦ n) Tf sumPoly
  refine ⟨Ψ, ?_, fun x hx ↦ ?_⟩
  · have hnat : Ψ.degree ≤ Nat.floor (5000000 * S) + W := by
      refine ProbPoly.degree_indepCombine_le (m := fun _ : Fin (J + 1) ↦ n) Tf sumPoly
        fun Q hQ ↦ ?_
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦ ?_)
      refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ (hQf_deg j))
      rw [sub_eq_add_neg]; refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact Nat.le_floor ((show (_ : ℝ) ≤ _ from by
          exact_mod_cast hQ ⟨j.1, by omega⟩).trans (hTf_deg _))
      · rw [totalDegree_neg]
        exact Nat.le_floor ((show (_ : ℝ) ≤ _ from by
          exact_mod_cast hQ ⟨j.1 + 1, by omega⟩).trans (hTf_deg _))
    calc (Ψ.degree : ℝ)
        ≤ (Nat.floor (5000000 * S) : ℝ) + (W : ℝ) := by exact_mod_cast hnat
      _ ≤ 5000000 * S + (S + 1) := add_le_add (Nat.floor_le (by positivity)) hW_hi.le
      _ ≤ 6000000 * S := by linarith
  · -- Union bound over `j : Fin (J + 1)`
    set w := weight x
    have hfx : f x = spec f w := (spec_weight_eq hf x).symm
    set j₀ : ℕ := w / W
    have hj₀_lt : j₀ < J := by dsimp [j₀, J]; exact Nat.lt_succ_of_le (Nat.div_le_div_right hx)
    have htel : ∀ Q : (j : Fin (J + 1)) → MvPolynomial (Fin n) F,
        (∀ j : Fin (J + 1), evalBitString (Q j) x =
          if j.1 * W ≤ w then 1 else 0) →
        evalBitString (sumPoly Q) x = if f x then 1 else 0 := by
      intro Q hall
      dsimp [sumPoly]; rw [evalBitString_sum, sum_eq_single ⟨j₀, hj₀_lt⟩]
      · have hlo : j₀ * W ≤ w := Nat.div_mul_le_self w W
        have hhi : w < (j₀ + 1) * W := by rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hW_pos
        rw [evalBitString_mul, evalBitString_sub, hall ⟨j₀, by omega⟩, hall ⟨j₀ + 1, by omega⟩]
        have hnhi : ¬((j₀ + 1) * W ≤ w) := not_le.mpr hhi
        simp only [hlo, hnhi, ↓reduceIte, sub_zero, one_mul, hfx]
        exact hQf_eval ⟨j₀, hj₀_lt⟩ x hlo hhi
      · intro j _ hne
        have hjne : j.1 ≠ j₀ := fun h' ↦ hne (Fin.ext h')
        rw [evalBitString_mul, evalBitString_sub, hall ⟨j.1, by omega⟩, hall ⟨j.1 + 1, by omega⟩]
        by_cases hlt : j.1 < j₀
        · have h1 : (j.1 + 1) * W ≤ w :=
            le_trans (Nat.mul_le_mul_right W hlt) (Nat.div_mul_le_self w W)
          have h0 : j.1 * W ≤ w := (Nat.mul_le_mul_right W (Nat.le_succ _)).trans h1
          simp only [h0, h1, ↓reduceIte, sub_self, zero_mul]
        · have h1 : w < j.1 * W := lt_of_lt_of_le
            (show w < (j₀ + 1) * W by rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hW_pos)
            (Nat.mul_le_mul_right W (by omega))
          have hn1 : ¬(j.1 * W ≤ w) := not_le.mpr h1
          have hn2 : ¬((j.1 + 1) * W ≤ w) :=
            not_le.mpr (lt_of_lt_of_le h1 (Nat.mul_le_mul_right W (Nat.le_succ _)))
          simp only [hn1, hn2, ↓reduceIte, sub_self, zero_mul]
      · intro h; exact (h (mem_univ _)).elim
    let evBad (j : Fin (J + 1)) (P : MvPolynomial (Fin n) F) : Prop :=
      evalBitString P x ≠ if j.1 * W ≤ w then 1 else 0
    have hunion : Ψ.prob (fun P ↦ evalBitString P x ≠ if f x then 1 else 0) ≤
        ∑ j : Fin (J + 1), gradedErr K B |(w : ℝ) - ((j.1 * W : ℕ) : ℝ)| :=
      (ProbPoly.prob_indepCombine_le_sum_of_imp (m := fun _ : Fin (J + 1) ↦ n) Tf sumPoly
        _ evBad fun Q _ hne ↦ by
          by_contra hnot; push Not at hnot
          exact hne (htel Q fun j ↦ not_not.mp (hnot j))).trans
        (sum_le_sum fun j _ ↦ hTf_err j x hx)
    -- Bound the graded error sum by `exp (-K / 2) ≤ δ`
    refine hunion.trans (le_trans ?_ hexp_K2)
    set Near := (univ : Finset (Fin (J + 1))).filter
      (fun j ↦ j.1 = j₀ ∨ j.1 = j₀ + 1)
    set Far := (univ : Finset (Fin (J + 1))).filter
      (fun j ↦ ¬(j.1 = j₀ ∨ j.1 = j₀ + 1))
    rw [← sum_filter_add_sum_filter_not univ (fun j : Fin (J + 1) ↦ j.1 = j₀ ∨ j.1 = j₀ + 1)]
    have hNear : ∑ j ∈ Near, gradedErr K B |(w : ℝ) - ((j.1 * W : ℕ) : ℝ)| ≤
        (2 / 200) * Real.exp (-K / 2) := by
      have hc : #Near ≤ 2 := by
        have hsub : Near.image Fin.val ⊆ {j₀, j₀ + 1} := fun k hk ↦ by
          obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
          rcases (mem_filter.mp hj).2 with h | h <;> simp [h]
        rw [← card_image_of_injective Near Fin.val_injective]
        exact (card_le_card hsub).trans (card_insert_le _ _)
      calc
        ∑ j ∈ Near, gradedErr K B |(w : ℝ) - ((j.1 * W : ℕ) : ℝ)|
          ≤ ∑ _j ∈ Near, (1 / 200) * Real.exp (-K / 2) := sum_le_sum fun j _ ↦ by
            rw [neg_div]
            exact gradedErr_le_of_le_gradedPsi
              (by linarith [gradedPsi_ge_K hK_pos hB |(w : ℝ) - ((j.1 * W : ℕ) : ℝ)|])
        _ = (#Near : ℝ) * ((1 / 200) * Real.exp (-K / 2)) := by simp
        _ ≤ (2 / 200) * Real.exp (-K / 2) := by
            have : (#Near : ℝ) ≤ 2 := by exact_mod_cast hc
            nlinarith [Real.exp_nonneg (-K / 2)]
    have hFar_term : ∀ j ∈ Far,
        let d := if j.1 < j₀ then j₀ - j.1 else j.1 - (j₀ + 1)
        1 ≤ d ∧ gradedErr K B |(w : ℝ) - ((j.1 * W : ℕ) : ℝ)| ≤
          (1 / 200) * Real.exp (-K / 2) * (1 / (d : ℝ) ^ 2) := by
      intro j hj
      have hnot := (mem_filter.mp hj).2
      intro d
      have hd1 : 1 ≤ d := by dsimp [d]; split_ifs <;> omega
      refine ⟨hd1, ?_⟩
      have hΔ_ge : (d : ℝ) * S ≤ |(w : ℝ) - ((j.1 * W : ℕ) : ℝ)| := by
        have hlo : j₀ * W ≤ w := Nat.div_mul_le_self w W
        have hhi : w < (j₀ + 1) * W := by rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hW_pos
        have hdW : d * W ≤ if j.1 < j₀ then w - j.1 * W else j.1 * W - w := by
          dsimp [d]; split_ifs with hlt
          · rw [Nat.sub_mul]; omega
          · have : j₀ + 1 < j.1 := by omega
            rw [Nat.sub_mul]; omega
        calc (d : ℝ) * S ≤ (d : ℝ) * (W : ℝ) := mul_le_mul_of_nonneg_left hW_lo (Nat.cast_nonneg d)
          _ ≤ |(w : ℝ) - ((j.1 * W : ℕ) : ℝ)| := by
              split_ifs at hdW with hlt
              · have hle : j.1 * W ≤ w := by nlinarith
                rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle))]
                exact_mod_cast hdW
              · have hle : w ≤ j.1 * W := by
                  have : j₀ + 1 ≤ j.1 := by omega
                  nlinarith
                rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hle)), neg_sub]
                exact_mod_cast hdW
      have hψ_d : K / 2 + 500 * (d : ℝ) ^ (1 / 4 : ℝ) ≤
          gradedPsi K B |(w : ℝ) - ((j.1 * W : ℕ) : ℝ)| := by
        have h1 : K * (d : ℝ) ^ (1 / 4 : ℝ) ≤
            gradedPsi K B |(w : ℝ) - ((j.1 * W : ℕ) : ℝ)| := by
          have hrat : (d : ℝ) * Real.sqrt K = ((d : ℝ) * S) / Real.sqrt (B : ℝ) := by
            rw [eq_div_iff (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hB)).ne', mul_assoc]
            have : Real.sqrt K * Real.sqrt (B : ℝ) = S := by
              dsimp [S]; rw [Real.sqrt_mul (Nat.cast_nonneg B), mul_comm]
            rw [this]
          calc
            K * (d : ℝ) ^ (1 / 4 : ℝ)
              = K ^ (7 / 8 : ℝ) * ((d : ℝ) * Real.sqrt K) ^ (1 / 4 : ℝ) := by
                rw [Real.mul_rpow (Nat.cast_nonneg d) (Real.sqrt_nonneg K), Real.sqrt_eq_rpow,
                  ← Real.rpow_mul hK_pos.le, mul_left_comm, ← Real.rpow_add hK_pos]
                norm_num; ring
            _ = K ^ (7 / 8 : ℝ) * (((d : ℝ) * S) / Real.sqrt (B : ℝ)) ^ (1 / 4 : ℝ) := by
                rw [hrat]
            _ ≤ _ := gradedPsi_ge_of_le hK_pos.le (by positivity) hΔ_ge
        have hd_1 : (1 : ℝ) ≤ (d : ℝ) ^ (1 / 4 : ℝ) :=
          Real.one_le_rpow (by exact_mod_cast hd1) (by norm_num)
        nlinarith
      have hd2_exp : (d : ℝ) ^ 2 ≤ Real.exp (500 * (d : ℝ) ^ (1 / 4 : ℝ)) := by
        have hp := Real.sum_le_exp_of_nonneg (show 0 ≤ 500 * (d : ℝ) ^ (1 / 4 : ℝ) by positivity) 9
        have h8 : (500 * (d : ℝ) ^ (1 / 4 : ℝ)) ^ 8 / (Nat.factorial 8 : ℝ) ≤
            ∑ k ∈ range 9, (500 * (d : ℝ) ^ (1 / 4 : ℝ)) ^ k / (k.factorial : ℝ) :=
          single_le_sum (f := fun k : ℕ ↦ (500 * (d : ℝ) ^ (1 / 4 : ℝ)) ^ k / (k.factorial : ℝ))
            (fun _ _ ↦ by positivity) (mem_range.mpr (by omega))
        have hpow8 : (500 * (d : ℝ) ^ (1 / 4 : ℝ)) ^ 8 / (Nat.factorial 8 : ℝ) =
            ((500 : ℝ) ^ 8 / 40320) * (d : ℝ) ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg d),
            show (1 / 4 : ℝ) * ((8 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            show (Nat.factorial 8 : ℝ) = 40320 by norm_num [Nat.factorial]]
          ring
        have hc : (1 : ℝ) ≤ (500 : ℝ) ^ 8 / 40320 := by norm_num
        rw [hpow8] at h8; nlinarith [sq_nonneg (d : ℝ)]
      calc
        gradedErr K B |(w : ℝ) - ((j.1 * W : ℕ) : ℝ)|
          ≤ (1 / 200) * Real.exp (-(K / 2 + 500 * (d : ℝ) ^ (1 / 4 : ℝ))) :=
            gradedErr_le_of_le_gradedPsi hψ_d
        _ = (1 / 200) * Real.exp (-K / 2) * (1 / Real.exp (500 * (d : ℝ) ^ (1 / 4 : ℝ))) := by
            rw [neg_add, Real.exp_add, Real.exp_neg (500 * _), neg_div]; ring
        _ ≤ (1 / 200) * Real.exp (-K / 2) * (1 / (d : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hd2_exp)
              (by positivity)
    -- Telescoping sum `∑_{d = 1}^{J + 1} 1 / d² ≤ 2`
    have hbasel : ∀ M : ℕ, ∑ d ∈ range M, (1 / ((d + 1 : ℕ) : ℝ) ^ 2) ≤ 2 := by
      suffices hstrong : ∀ M : ℕ, 1 ≤ M →
          ∑ d ∈ range M, (1 / ((d + 1 : ℕ) : ℝ) ^ 2) ≤ 2 - 1 / (M : ℝ) by
        intro M; rcases M with _ | M
        · simp
        · exact (hstrong (M + 1) (by omega)).trans (sub_le_self 2 (by positivity))
      intro M hM
      induction M with
      | zero => omega
      | succ M ih =>
        rcases M with _ | M
        · norm_num
        · rw [sum_range_succ]
          have hprev := ih (by omega)
          have hstep : 1 / ((M + 1 + 1 : ℕ) : ℝ) ^ 2 ≤
              1 / ((M + 1 : ℕ) : ℝ) - 1 / ((M + 1 + 1 : ℕ) : ℝ) := by
            set a : ℝ := ((M + 1 : ℕ) : ℝ)
            have ha : 0 < a := by positivity
            have h1 : 1 / a - 1 / (a + 1) = 1 / (a * (a + 1)) := by field_simp; ring
            have h2 : ((M + 1 + 1 : ℕ) : ℝ) = a + 1 := by dsimp [a]; push_cast; ring
            rw [h2, h1]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
          linarith
    have hFar : ∑ j ∈ Far, gradedErr K B |(w : ℝ) - ((j.1 * W : ℕ) : ℝ)| ≤
        (4 / 200) * Real.exp (-K / 2) := by
      set FarL := Far.filter (fun j ↦ j.1 < j₀)
      set FarR := Far.filter (fun j ↦ ¬(j.1 < j₀))
      have hL : ∑ j ∈ FarL, gradedErr K B |(w : ℝ) - ((j.1 * W : ℕ) : ℝ)| ≤
          (2 / 200) * Real.exp (-K / 2) := by
        calc
          _ ≤ ∑ j ∈ FarL, (1 / 200) * Real.exp (-K / 2) * (1 / ((j₀ - j.1 : ℕ) : ℝ) ^ 2) :=
              sum_le_sum fun j hj ↦ by
                have h := (hFar_term j (mem_filter.mp hj).1).2
                have hlt := (mem_filter.mp hj).2
                simpa only [hlt, ↓reduceIte] using h
          _ = (1 / 200) * Real.exp (-K / 2) *
                ∑ d ∈ FarL.image (fun j ↦ j₀ - j.1 - 1), (1 / ((d + 1 : ℕ) : ℝ) ^ 2) := by
              rw [← mul_sum, sum_image (fun j₁ h₁ j₂ h₂ heq ↦ by
                have l₁ := (mem_filter.mp h₁).2; have l₂ := (mem_filter.mp h₂).2
                exact Fin.ext (by omega))]
              congr 1; exact sum_congr rfl fun j hj ↦ by
                have l := (mem_filter.mp hj).2; rw [show j₀ - j.1 - 1 + 1 = j₀ - j.1 by omega]
          _ ≤ (1 / 200) * Real.exp (-K / 2) * ∑ d ∈ range (J + 1), (1 / ((d + 1 : ℕ) : ℝ) ^ 2) := by
              refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_
                fun _ _ _ ↦ by positivity) (by positivity)
              intro d hd; obtain ⟨j, _, rfl⟩ := mem_image.mp hd
              exact mem_range.mpr (lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.sub_le _ _))
                (hj₀_lt.trans (Nat.lt_succ_self J)))
          _ ≤ (2 / 200) * Real.exp (-K / 2) := by
              have := hbasel (J + 1); nlinarith [Real.exp_nonneg (-K / 2)]
      have hR : ∑ j ∈ FarR, gradedErr K B |(w : ℝ) - ((j.1 * W : ℕ) : ℝ)| ≤
          (2 / 200) * Real.exp (-K / 2) := by
        calc
          _ ≤ ∑ j ∈ FarR, (1 / 200) * Real.exp (-K / 2) *
                (1 / ((j.1 - (j₀ + 1) : ℕ) : ℝ) ^ 2) :=
              sum_le_sum fun j hj ↦ by
                have h := (hFar_term j (mem_filter.mp hj).1).2
                have hnlt := (mem_filter.mp hj).2
                simpa only [hnlt, ↓reduceIte] using h
          _ = (1 / 200) * Real.exp (-K / 2) *
                ∑ d ∈ FarR.image (fun j ↦ j.1 - (j₀ + 1) - 1), (1 / ((d + 1 : ℕ) : ℝ) ^ 2) := by
              rw [← mul_sum, sum_image (fun j₁ h₁ j₂ h₂ heq ↦ by
                have n₁ := (mem_filter.mp (mem_filter.mp h₁).1).2
                have l₁ := (mem_filter.mp h₁).2
                have n₂ := (mem_filter.mp (mem_filter.mp h₂).1).2
                have l₂ := (mem_filter.mp h₂).2
                exact Fin.ext (by omega))]
              congr 1; exact sum_congr rfl fun j hj ↦ by
                have nj := (mem_filter.mp (mem_filter.mp hj).1).2
                have lj := (mem_filter.mp hj).2
                rw [show j.1 - (j₀ + 1) - 1 + 1 = j.1 - (j₀ + 1) by omega]
          _ ≤ (1 / 200) * Real.exp (-K / 2) * ∑ d ∈ range (J + 1), (1 / ((d + 1 : ℕ) : ℝ) ^ 2) := by
              refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_
                fun _ _ _ ↦ by positivity) (by positivity)
              intro d hd; obtain ⟨j, _, rfl⟩ := mem_image.mp hd
              exact mem_range.mpr (lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) j.2)
          _ ≤ (2 / 200) * Real.exp (-K / 2) := by
              have := hbasel (J + 1); nlinarith [Real.exp_nonneg (-K / 2)]
      rw [← sum_filter_add_sum_filter_not Far (fun j ↦ j.1 < j₀)]
      exact (add_le_add hL hR).trans_eq (by ring)
    exact (add_le_add hNear hFar).trans (by
      have h0 : 0 ≤ Real.exp (-K / 2) := Real.exp_nonneg _; linarith only [h0])

/-- Combining the low-weight filter `Φ` and graded telescoping approximant `Ψ`: any symmetric
`f ∈ sB_n` supported on Hamming weights `< b` (`b ≥ 1`) has
`pdeg_ε^F(f) ≤ 10^{10} p (√(b ln (1 / ε)) + ln (1 / ε))` for every `ε ∈ (0, 1 / 2)`. -/
private lemma probDegree_lowSupport_le {F : Type*} [Field F] {p : ℕ} (hp : p.Prime) [CharP F p]
    {n b : ℕ} (hb : 1 ≤ b) {f : BooleanFunction n} (hf : f.IsSymmetric)
    (hsupp : ∀ x : BitString n, b ≤ weight x → f x = false)
    {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2) :
    (probDegree F ε f : ℝ) ≤
      (10 ^ 10 * (p : ℝ)) * (Real.sqrt ((b : ℝ) * Real.log (1 / ε)) + Real.log (1 / ε)) := by
  classical
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hlog_ge : (69 / 100 : ℝ) ≤ Real.log (1 / ε) :=
    (show (69 / 100 : ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9]).trans
      (Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε0]; linarith))
  have hlog2_hi : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
  set δ := ε / 2
  set L := Nat.ceil (Real.log (16 / δ))
  have hL10 : (L : ℝ) ≤ 10 * Real.log (1 / ε) := by
    have h16 : Real.log (16 / δ) = 5 * Real.log 2 + Real.log (1 / ε) := by
      rw [show 16 / δ = (2 : ℝ) ^ 5 * (1 / ε) by dsimp [δ]; ring,
        Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast; rfl
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hc : (L : ℝ) < Real.log (16 / δ) + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  set B₀ := max b (20 * L)
  obtain ⟨Φ, hΦ_deg, hΦ_01, hΦ_lo, hΦ_hi⟩ :=
    exists_charP_lowWeight_filter (F := F) hp n B₀ (δ := δ) (by positivity) (by dsimp [δ]; linarith)
      (le_max_right _ _)
  obtain ⟨Ψ, hΨ_deg, hΨ_err⟩ :=
    exists_lowWeight_sym_probPoly F (B := 32 * B₀) (by omega) hf (δ := δ) (by positivity)
      (by dsimp [δ]; linarith)
  -- Product probabilistic polynomial `Φ · Ψ` via `ProbPoly.indepCombine`
  let pair : Fin 2 → ProbPoly F n := fun i ↦ if i = 0 then Φ else Ψ
  let P := ProbPoly.indepCombine (m := fun _ : Fin 2 ↦ n) pair (fun Q ↦ Q 0 * Q 1)
  have hP_deg : P.degree ≤ Φ.degree + Ψ.degree :=
    ProbPoly.degree_indepCombine_le (m := fun _ : Fin 2 ↦ n) pair _ fun Q hQ ↦
      (totalDegree_mul _ _).trans (Nat.add_le_add (by simpa [pair] using hQ 0)
        (by simpa [pair] using hQ 1))
  have hP_app : P.Approximates ε f := by
    intro x
    change P.prob (fun R ↦ evalBitString R x ≠ bitVal F (f x)) ≤ ε
    have hbit : bitVal F (f x) = if f x then 1 else 0 := by cases f x <;> rfl
    simp only [hbit]
    by_cases hw1 : weight x ≤ B₀
    · let ev : Fin 2 → MvPolynomial (Fin n) F → Prop := fun i Q ↦
        if i = 0 then evalBitString Q x ≠ 1 else evalBitString Q x ≠ if f x then 1 else 0
      calc P.prob (fun R ↦ evalBitString R x ≠ if f x then 1 else 0)
          ≤ ∑ i : Fin 2, (pair i).prob (ev i) :=
            ProbPoly.prob_indepCombine_le_sum_of_imp (m := fun _ : Fin 2 ↦ n) pair _ _ ev
              fun Q _ hne ↦ by
                by_contra hnot; push Not at hnot
                have h0 : evalBitString (Q 0) x = 1 := not_not.mp (by simpa [ev] using hnot 0)
                have h1 : evalBitString (Q 1) x = if f x then 1 else 0 :=
                  not_not.mp (by simpa [ev] using hnot 1)
                exact hne (by rw [evalBitString_mul, h0, h1, one_mul])
        _ = Φ.prob (fun Q ↦ evalBitString Q x ≠ 1) +
              Ψ.prob (fun Q ↦ evalBitString Q x ≠ if f x then 1 else 0) := by
            simp [Fin.sum_univ_two, pair, ev]
        _ ≤ δ + δ := add_le_add (hΦ_lo x hw1) (hΨ_err x (by omega))
        _ = ε := by dsimp [δ]; ring
    · have hfx : f x = false := hsupp x (le_trans (le_max_left b (20 * L)) (by omega))
      by_cases hw2 : weight x ≤ 32 * B₀
      · let ev : Fin 2 → MvPolynomial (Fin n) F → Prop := fun i Q ↦
          if i = 0 then False else evalBitString Q x ≠ 0
        have hfalse : Φ.prob (fun _ ↦ False) ≤ 0 := by
          rw [ProbPoly.prob_eq_expect]; simp
        calc P.prob (fun R ↦ evalBitString R x ≠ if f x then 1 else 0)
            ≤ ∑ i : Fin 2, (pair i).prob (ev i) :=
              ProbPoly.prob_indepCombine_le_sum_of_imp (m := fun _ : Fin 2 ↦ n) pair _ _ ev
                fun Q _ hne ↦ ⟨1, fun h0 ↦ hne (by simp [hfx, evalBitString_mul, h0])⟩
          _ = Φ.prob (fun _ ↦ False) + Ψ.prob (fun Q ↦ evalBitString Q x ≠ 0) := by
              simp [Fin.sum_univ_two, pair, ev]
          _ ≤ 0 + δ := add_le_add hfalse (by simpa [hfx] using hΨ_err x hw2)
          _ ≤ ε := by dsimp [δ]; linarith
      · let ev : Fin 2 → MvPolynomial (Fin n) F → Prop := fun i Q ↦
          if i = 0 then evalBitString Q x ≠ 0 else False
        have hfalse : Ψ.prob (fun _ ↦ False) ≤ 0 := by
          rw [ProbPoly.prob_eq_expect]; simp
        calc P.prob (fun R ↦ evalBitString R x ≠ if f x then 1 else 0)
            ≤ ∑ i : Fin 2, (pair i).prob (ev i) :=
              ProbPoly.prob_indepCombine_le_sum_of_imp (m := fun _ : Fin 2 ↦ n) pair _ _ ev
                fun Q _ hne ↦ ⟨0, fun h0 ↦ hne (by simp [hfx, evalBitString_mul, h0])⟩
          _ = Φ.prob (fun Q ↦ evalBitString Q x ≠ 0) + Ψ.prob (fun _ ↦ False) := by
              simp [Fin.sum_univ_two, pair, ev]
          _ ≤ δ + 0 := add_le_add (hΦ_hi x (by omega)) hfalse
          _ ≤ ε := by dsimp [δ]; linarith
  have hdeg_le : (probDegree F ε f : ℝ) ≤ (Φ.degree : ℝ) + (Ψ.degree : ℝ) := by
    exact_mod_cast (probDegree_le_of_approximates le_rfl hP_app).trans hP_deg
  -- Bound `(Φ.degree : ℝ) + (Ψ.degree : ℝ) ≤ 10^{10} p (√(b log(1/ε)) + log(1/ε))`
  set K := max (1000 : ℝ) (2 * Real.log (1 / δ))
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hK1500 : K ≤ 1500 * Real.log (1 / ε) := by
    refine max_le (by linarith) ?_
    rw [show 1 / δ = 2 * (1 / ε) by dsimp [δ]; ring,
      Real.log_mul (by norm_num) (by positivity)]
    linarith
  have hB₀_200 : (B₀ : ℝ) ≤ (b : ℝ) + 200 * Real.log (1 / ε) := by
    rw [show (B₀ : ℝ) = max (b : ℝ) (20 * (L : ℝ)) by dsimp [B₀]; push_cast; rfl]
    exact max_le (by linarith) (by linarith)
  have hsq2 : Real.sqrt (((32 * B₀ : ℕ) : ℝ) * K) ≤
      220 * Real.sqrt ((b : ℝ) * Real.log (1 / ε)) + 3100 * Real.log (1 / ε) := by
    set R := 220 * Real.sqrt ((b : ℝ) * Real.log (1 / ε)) + 3100 * Real.log (1 / ε)
    rw [← Real.sqrt_sq (show 0 ≤ R by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have hprod : ((32 * B₀ : ℕ) : ℝ) * K ≤
        48000 * ((b : ℝ) * Real.log (1 / ε)) + 9600000 * Real.log (1 / ε) ^ 2 := by
      push_cast
      calc 32 * (B₀ : ℝ) * K ≤ 32 * ((b : ℝ) + 200 * Real.log (1 / ε)) *
              (1500 * Real.log (1 / ε)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hB₀_200 (by norm_num)) hK1500
              (by dsimp [K]; positivity) (by positivity)
        _ = _ := by ring
    have hsq : Real.sqrt ((b : ℝ) * Real.log (1 / ε)) ^ 2 = (b : ℝ) * Real.log (1 / ε) :=
      Real.sq_sqrt (by positivity)
    have hcross : 0 ≤ Real.sqrt ((b : ℝ) * Real.log (1 / ε)) * Real.log (1 / ε) := by positivity
    have hbL_nn : 0 ≤ (b : ℝ) * Real.log (1 / ε) := by positivity
    dsimp [R]; nlinarith [sq_nonneg (Real.log (1 / ε))]
  have hΦ_r : (Φ.degree : ℝ) ≤ 4000 * (p : ℝ) * Real.log (1 / ε) := by
    have h1 : (Φ.degree : ℝ) ≤ 400 * (p : ℝ) * (L : ℝ) := by exact_mod_cast hΦ_deg
    nlinarith
  have hΨ2 := hΨ_deg.trans (mul_le_mul_of_nonneg_left hsq2 (by norm_num))
  nlinarith [Real.sqrt_nonneg ((b : ℝ) * Real.log (1 / ε))]

/-! ### Theorem 2.5 (`thm:ubd-STV`, `main.tex:298–316`) -/

/-- **Theorem 2.5, Item 1 (`thm:ubd-STV`, `main.tex:302–304`)**: over any field `F` of prime
characteristic `p`, for any `g ∈ sB_n` and `ε ≥ 0`:
* if `per(g) = 1`, then `g` is constant and `pdeg_ε^F(g) = 0`;
* if `per(g)` is a power of `p`, then `g` is represented *exactly* by a multilinear polynomial
  `Q ∈ F[x₁, …, xₙ]` of degree at most `per(g)`, and hence `pdeg_ε^F(g) ≤ per(g)`. -/
theorem theorem_ubd_stv_periodic {F : Type*} [Field F] {p : ℕ} (hp : p.Prime) [CharP F p]
    {n : ℕ} {g : BooleanFunction n} (hg : g.IsSymmetric) {ε : ℝ} (hε : 0 ≤ ε) :
    (symPeriod g = 1 → (∃ b : Bool, g = fun _ ↦ b) ∧ probDegree F ε g = 0) ∧
    ((∃ a : ℕ, symPeriod g = p ^ a) →
      (∃ Q : MvPolynomial (Fin n) F,
        Q ∈ restrictDegree (Fin n) F 1 ∧ Q.totalDegree ≤ symPeriod g ∧
        ∀ x : BitString n, evalBitString Q x = if g x then 1 else 0) ∧
      probDegree F ε g ≤ symPeriod g) := by
  have hg_mod : ∀ x : BitString n, g x = spec g (weight x % symPeriod g) := fun x ↦
    (spec_weight_eq hg x).symm.trans (spec_eq_spec_mod_symPeriod g (weight_le_dim x))
  refine ⟨fun h1 ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
  · have hconst : g = fun _ ↦ spec g 0 := funext fun x ↦ by rw [hg_mod x, h1, Nat.mod_one]
    exact ⟨⟨spec g 0, hconst⟩, by rw [hconst]; exact probDegree_const hε (spec g 0)⟩
  · obtain ⟨Q, hml, hdeg, hev⟩ := exists_periodic_prime_pow_poly F hp (ℓ := a)
      (g := g) (s := spec g) (fun x ↦ (spec_weight_eq hg x).symm)
      (fun i hi ↦ ha ▸ spec_eq_spec_add_symPeriod g (ha.symm ▸ hi))
    have hQ : ∀ x : BitString n, evalBitString Q x = if g x then 1 else 0 := hev
    have hd : Q.totalDegree ≤ symPeriod g := hdeg.trans (by omega)
    exact ⟨⟨Q, hml, hd, hQ⟩,
      probDegree_le_of_approximates ((ProbPoly.degree_pure Q).le.trans hd)
        (ProbPoly.approximates_pure hev hε)⟩

/-- **Theorem 2.5, Item 2 (`thm:ubd-STV`, `main.tex:305`)**: over any field `F` of prime
characteristic `p`, for any `h ∈ sB_n` and `ε ∈ (0, 1]`:
* if `B(h) = 0`, then `pdeg_ε^F(h) = 0`;
* if `B(h) ≥ 1`, then `pdeg_ε^F(h) ≤ (10^{11} p) (√(B(h) ln (1 / ε)) + ln (1 / ε))`
  (`= O_p(√(B(h) log(1 / ε)) + log(1 / ε))`). -/
theorem theorem_ubd_stv_bounded {F : Type*} [Field F] {p : ℕ} (hp : p.Prime) [CharP F p]
    {n : ℕ} {h : BooleanFunction n} (hh : h.IsSymmetric)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (boundedness h = 0 → probDegree F ε h = 0) ∧
    (1 ≤ boundedness h →
      (probDegree F ε h : ℝ) ≤
        (10 ^ 11 * (p : ℝ)) *
          (Real.sqrt ((boundedness h : ℝ) * Real.log (1 / ε)) + Real.log (1 / ε))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hlog_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (one_le_div hε0 |>.mpr hε1)
  refine ⟨fun h0 ↦ ?_, fun hb ↦ ?_⟩
  · have hbd : IsKBounded n h 0 := by simpa [h0] using isKBounded_boundedness h
    have hconst : h = fun _ ↦ spec h 0 := funext fun x ↦
      (spec_weight_eq hh x).symm.trans (hbd (weight x) 0 (Nat.zero_le _)
        (by simpa using weight_le_dim x) (Nat.zero_le _) (Nat.zero_le _))
    rw [hconst]; exact probDegree_const hε0.le (spec h 0)
  · by_cases hhalf : 1 / 2 ≤ ε
    · rw [probDegree_eq_zero_of_half_le hhalf h, Nat.cast_zero]; positivity
    have hε_lt : ε < 1 / 2 := not_le.mp hhalf
    set b := boundedness h
    have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    have hbd : IsKBounded n h b := isKBounded_boundedness h
    have hlog2_1 : Real.log 2 ≤ 1 := by
      simpa using Real.log_le_log (by norm_num)
        (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp (1 : ℝ)])
    have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (1 / ε) := by
      have : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      exact this.trans (Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε0]; linarith))
    have hwt_not : ∀ x : BitString n, weight (fun i ↦ !x i) = n - weight x := fun x ↦ by
      have hp' := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
        (fun i ↦ x i = true)
      have hc' : univ.filter (fun i : Fin n ↦ ¬(x i = true)) =
          univ.filter (fun i : Fin n ↦ (!x i) = true) := by ext i; cases x i <;> simp
      rw [hc', card_univ, Fintype.card_fin] at hp'
      change weight x + weight (fun i ↦ !x i) = n at hp'; omega
    by_cases hn2b : n < 2 * b
    · have hlbd := probDegree_lowSupport_le (F := F) hp (b := 2 * b) (by omega) hh
        (fun x hx ↦ by have := weight_le_dim x; omega) hε0 hε_lt
      have hsq2 : Real.sqrt (((2 * b : ℕ) : ℝ) * Real.log (1 / ε)) ≤
          2 * Real.sqrt ((b : ℝ) * Real.log (1 / ε)) := by
        rw [show 2 * Real.sqrt ((b : ℝ) * Real.log (1 / ε)) =
          Real.sqrt (4 * ((b : ℝ) * Real.log (1 / ε))) by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
            show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]]
        exact Real.sqrt_le_sqrt (by push_cast; nlinarith)
      nlinarith [Real.sqrt_nonneg ((b : ℝ) * Real.log (1 / ε))]
    · let h₀ : BooleanFunction n := if spec h b then fun x ↦ !(h x) else h
      have hh₀_sym : h₀.IsSymmetric := fun x y hxy ↦ by
        dsimp [h₀]; split_ifs <;> simp [hh x y hxy]
      have hh₀_mid : ∀ w, b ≤ w → w ≤ n - b → spec h₀ w = false := fun w hw1 hw2 ↦ by
        have heq : spec h w = spec h b := hbd w b hw1 hw2 le_rfl (by omega)
        have hwn : w ≤ n := by omega
        have hbn : b ≤ n := by omega
        dsimp [h₀]; split_ifs with hsb
        · rw [spec_of_le _ hwn] at heq ⊢; rw [spec_of_le _ hbn] at heq hsb; simp [heq, hsb]
        · rw [heq]; cases hx : spec h b <;> simp_all
      have hpdeg_not : ∀ f' : BooleanFunction n,
          probDegree F ε (fun x ↦ !(f' x)) ≤ probDegree F ε f' := fun f' ↦ by
        obtain ⟨P, hPd, hPf⟩ := exists_probPoly_probDegree (R := F) hε0.le f'
        refine probDegree_le_of_approximates (P := P.mapPoly (fun Q ↦ 1 - Q))
          ((P.degree_mapPoly_le _ fun Q hQ ↦ by
            rw [sub_eq_add_neg]
            refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
            rw [totalDegree_neg]; exact P.totalDegree_le_degree hQ).trans hPd) fun x ↦ ?_
        change (P.mapPoly (fun Q ↦ 1 - Q)).prob _ ≤ ε
        rw [ProbPoly.prob_mapPoly]
        refine (P.prob_mono fun Q _ hne hQ ↦ hne ?_).trans (hPf x)
        rw [evalBitString_sub, evalBitString_one, hQ]
        by_cases hfx : f' x = true <;> simp [hfx, bitVal]
      have hh_le_h₀ : probDegree F ε h ≤ probDegree F ε h₀ := by
        dsimp [h₀]; split_ifs
        · simpa using hpdeg_not (fun x ↦ !(h x))
        · exact le_rfl
      let hLow : BooleanFunction n := fun x ↦ h₀ x && decide (weight x < b)
      let hHigh : BooleanFunction n := fun x ↦ h₀ x && decide (n - b < weight x)
      let hHighFlip : BooleanFunction n := fun x ↦ hHigh (fun j ↦ !x j)
      have hLow_sym : hLow.IsSymmetric := fun x y hxy ↦ by simp [hLow, hh₀_sym x y hxy, hxy]
      have hFlip_sym : hHighFlip.IsSymmetric := fun x y hxy ↦ by
        have hcomp : h₀ (fun j ↦ !x j) = h₀ (fun j ↦ !y j) :=
          hh₀_sym _ _ (by rw [hwt_not, hwt_not, hxy])
        simp only [hHighFlip, hHigh, hcomp, hwt_not, hxy]
      have hFlip_supp : ∀ x : BitString n, b ≤ weight x → hHighFlip x = false := fun x hx ↦ by
        simp only [hHighFlip, hHigh, hwt_not, decide_eq_false (show ¬(n - b < n - weight x) by
          omega), Bool.and_false]
      have hFlip_eq : hHigh = fun x ↦ hHighFlip (fun j ↦ !x j) := funext fun x ↦ by
        dsimp only [hHighFlip]; congr 1; funext j; exact (Bool.not_not (x j)).symm
      have hsum := fact_pdeg_sum F (k := 2) (m := n) h₀
        (fun i : Fin 2 ↦ if i = 0 then hLow else hHigh)
        (fun x i j hij ⟨hi, hj⟩ ↦ by
          have h2b : 2 * b ≤ n := not_lt.mp hn2b
          fin_cases i <;> fin_cases j
          · exact hij rfl
          · simp only [Fin.zero_eta, ↓reduceIte, Fin.mk_one, one_ne_zero, hLow, hHigh,
              Bool.and_eq_true, decide_eq_true_eq] at hi hj
            omega
          · simp only [Fin.zero_eta, ↓reduceIte, Fin.mk_one, one_ne_zero, hLow, hHigh,
              Bool.and_eq_true, decide_eq_true_eq] at hi hj
            omega
          · exact hij rfl)
        (fun x ↦ by
          constructor
          · intro hx
            by_cases h1 : weight x < b
            · exact ⟨0, by simp [hLow, hx, h1]⟩
            by_cases h2 : n - b < weight x
            · exact ⟨1, by simp [hHigh, hx, h2]⟩
            · have h0 : h₀ x = false :=
                (spec_weight_eq hh₀_sym x).symm.trans (hh₀_mid (weight x) (by omega) (by omega))
              rw [h0] at hx; cases hx
          · rintro ⟨i, hi⟩
            fin_cases i <;>
              simp only [Fin.zero_eta, ↓reduceIte, Fin.mk_one, one_ne_zero, hLow, hHigh,
                Bool.and_eq_true] at hi <;> exact hi.1)
        (δ := ε / 2) (by positivity)
      have hsup_le : univ.sup (fun i : Fin 2 ↦ pdeg F (ε / 2) (if i = 0 then hLow else hHigh)) ≤
          max (probDegree F (ε / 2) hLow) (probDegree F (ε / 2) hHighFlip) := by
        refine Finset.sup_le fun i _ ↦ ?_
        fin_cases i <;> simp only [Fin.zero_eta, ↓reduceIte, Fin.mk_one, one_ne_zero]
        · exact le_max_left _ _
        · rw [hFlip_eq]; change probDegree F (ε / 2) _ ≤ _
          rw [probDegree_comp_not (by positivity)]; exact le_max_right _ _
      have hdeg_max : (probDegree F ε h : ℝ) ≤
          max (probDegree F (ε / 2) hLow : ℝ) (probDegree F (ε / 2) hHighFlip : ℝ) := by
        rw [← Nat.cast_max]
        have h2e : (2 : ℝ) * (ε / 2) = ε := by ring
        have hnat : probDegree F ε h₀ ≤
            max (probDegree F (ε / 2) hLow) (probDegree F (ε / 2) hHighFlip) := by
          have hs := hsum.trans hsup_le
          change probDegree F ((2 : ℝ) * (ε / 2)) h₀ ≤ _ at hs
          rwa [h2e] at hs
        exact_mod_cast hh_le_h₀.trans hnat
      have hL2 : Real.log (1 / (ε / 2)) ≤ 3 * Real.log (1 / ε) := by
        rw [show 1 / (ε / 2) = 2 * (1 / ε) by ring,
          Real.log_mul (by norm_num) (by positivity)]
        linarith
      have hsq3 : Real.sqrt ((b : ℝ) * Real.log (1 / (ε / 2))) ≤
          2 * Real.sqrt ((b : ℝ) * Real.log (1 / ε)) := by
        rw [show 2 * Real.sqrt ((b : ℝ) * Real.log (1 / ε)) =
          Real.sqrt (4 * ((b : ℝ) * Real.log (1 / ε))) by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
            show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]]
        exact Real.sqrt_le_sqrt (by nlinarith)
      have hu1 := probDegree_lowSupport_le (F := F) hp hb hLow_sym
        (fun x hx ↦ by simp [hLow, not_lt.mpr hx]) (ε := ε / 2) (by positivity) (by linarith)
      have hu2 := probDegree_lowSupport_le (F := F) hp hb hFlip_sym hFlip_supp
        (ε := ε / 2) (by positivity) (by linarith)
      have hmax_le : max (probDegree F (ε / 2) hLow : ℝ) (probDegree F (ε / 2) hHighFlip : ℝ) ≤
          (10 ^ 10 * (p : ℝ)) *
            (Real.sqrt ((b : ℝ) * Real.log (1 / (ε / 2))) + Real.log (1 / (ε / 2))) :=
        max_le hu1 hu2
      nlinarith [Real.sqrt_nonneg ((b : ℝ) * Real.log (1 / ε))]

/-- The exact three-branch asymptotic quantity of Theorem 2.5 (`thm:ubd-STV`, `main.tex:306–314`)
and Theorem 4.3 (`thm:pdeglbd`) for a symmetric Boolean function `f ∈ sB_n` with standard
decomposition `(g, h)`. -/
noncomputable def symPdegUpperBound (p n : ℕ) (g h : BooleanFunction n) (ε : ℝ) : ℝ := by
  classical
  let S := Real.sqrt ((n : ℝ) * Real.log (1 / ε))
  exact
    if 1 < symPeriod g ∧ ¬ ∃ a : ℕ, symPeriod g = p ^ a then
      S
    else if (∃ a : ℕ, symPeriod g = p ^ a) ∧ boundedness h = 0 then
      min S (symPeriod g : ℝ)
    else
      min S ((symPeriod g : ℝ) +
        Real.sqrt ((boundedness h : ℝ) * Real.log (1 / ε)) + Real.log (1 / ε))

/-- **Theorem 2.5 (`thm:ubd-STV`, `main.tex:298–316`, STV probabilistic degree upper bounds for
symmetric Boolean functions over positive characteristic)**: over any field `F` of prime
characteristic `p`, for every `n : ℕ`, every `f ∈ sB_n` with standard decomposition `(g, h)`, and
every `ε ∈ (0, 1]`:
1. if `per(g) = 1`, `g` is constant and `pdeg_ε^F(g) = 0`; if `per(g)` is a power of `p`, `g` is
   represented *exactly* by a multilinear polynomial of degree at most `per(g)` and
   `pdeg_ε^F(g) ≤ per(g)`;
2. `pdeg_ε^F(h) = 0` if `B(h) = 0`, and `pdeg_ε^F(h) = O_p(√(B(h) log(1 / ε)) + log(1 / ε))` if
   `B(h) ≥ 1`;
3. `pdeg_ε^F(f)` satisfies the exact three-branch upper bound of `main.tex:306–314` matching
   Theorem 4.3 (`thm:pdeglbd`) up to constant factors depending only on `p`. -/
theorem theorem_ubd_stv {F : Type*} [Field F] {p : ℕ} (hp : p.Prime) [CharP F p]
    {n : ℕ} {f g h : BooleanFunction n} (hd : IsStandardDecomp f g h)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (symPeriod g = 1 → (∃ b : Bool, g = fun _ ↦ b) ∧ probDegree F ε g = 0) ∧
    ((∃ a : ℕ, symPeriod g = p ^ a) →
      (∃ Q : MvPolynomial (Fin n) F,
        Q ∈ restrictDegree (Fin n) F 1 ∧ Q.totalDegree ≤ symPeriod g ∧
        ∀ x : BitString n, evalBitString Q x = if g x then 1 else 0) ∧
      probDegree F ε g ≤ symPeriod g) ∧
    (boundedness h = 0 → probDegree F ε h = 0) ∧
    (1 ≤ boundedness h →
      (probDegree F ε h : ℝ) ≤
        (10 ^ 11 * (p : ℝ)) *
          (Real.sqrt ((boundedness h : ℝ) * Real.log (1 / ε)) + Real.log (1 / ε))) ∧
    (probDegree F ε f : ℝ) ≤ (10 ^ 12 * (p : ℝ)) * symPdegUpperBound p n g h ε := by
  classical
  let S := Real.sqrt ((n : ℝ) * Real.log (1 / ε))
  obtain ⟨h1a, h1b⟩ := theorem_ubd_stv_periodic (F := F) hp hd.g_symm hε0.le
  obtain ⟨h2a, h2b⟩ := theorem_ubd_stv_bounded (F := F) hp hd.h_symm hε0 hε1
  have hf_symm : f.IsSymmetric := hd.f_eq_xor ▸ isSymmetric_boolXor hd.g_symm hd.h_symm
  refine ⟨h1a, h1b, h2a, h2b, ?_⟩
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hlog_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr hε1)
  -- First prove the universal `O_p(√(n log(1/ε)))` bound for every symmetric `f ∈ sB_n`
  have hf_S : (probDegree F ε f : ℝ) ≤ (10 ^ 12 * (p : ℝ)) * S := by
    by_cases hhalf : 1 / 2 ≤ ε
    · rw [probDegree_eq_zero_of_half_le hhalf f, Nat.cast_zero]; positivity
    have hε_lt : ε < 1 / 2 := not_le.mp hhalf
    by_cases hn0 : n = 0
    · subst hn0
      have hconst : f = fun _ ↦ f Fin.elim0 := funext fun x ↦ congrArg f (Subsingleton.elim _ _)
      rw [hconst, probDegree_const hε0.le, Nat.cast_zero]; positivity
    have hn1 : 1 ≤ n := by omega
    have hn0' : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    by_cases hL_big : (n : ℝ) ≤ Real.log (1 / ε)
    · have hn_S : (n : ℝ) ≤ S := by
        conv_lhs => rw [← Real.sqrt_sq hn0']
        exact Real.sqrt_le_sqrt (by nlinarith)
      calc (probDegree F ε f : ℝ) ≤ (n : ℝ) := by exact_mod_cast probDegree_le_card hε0.le f
        _ ≤ S := hn_S
        _ ≤ (10 ^ 12 * (p : ℝ)) * S :=
            le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith)
    · have hL_lt : Real.log (1 / ε) < (n : ℝ) := not_le.mp hL_big
      have hL_S : Real.log (1 / ε) ≤ S := by
        conv_lhs => rw [← Real.sqrt_sq hlog_nn]
        exact Real.sqrt_le_sqrt (by nlinarith)
      have hlow := probDegree_lowSupport_le (F := F) hp (b := n + 1) (by omega) hf_symm
        (fun x hx ↦ by have := weight_le_dim x; omega) hε0 hε_lt
      have hsq : Real.sqrt (((n + 1 : ℕ) : ℝ) * Real.log (1 / ε)) ≤ 2 * S := by
        rw [show 2 * S = Real.sqrt (4 * ((n : ℝ) * Real.log (1 / ε))) by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
            show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]]
        have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        have hn2 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by push_cast; linarith
        exact Real.sqrt_le_sqrt (by nlinarith)
      nlinarith [Real.sqrt_nonneg ((n : ℝ) * Real.log (1 / ε))]
  unfold symPdegUpperBound; dsimp only
  change _ ≤ _ * (if 1 < symPeriod g ∧ ¬∃ a, symPeriod g = p ^ a then S else _)
  split_ifs with hc1 hc2
  · exact hf_S
  · rw [mul_min_of_nonneg _ _ (by positivity)]
    refine le_min hf_S ?_
    have h0 : h = fun _ ↦ spec h 0 := funext fun x ↦ by
      have hbd : IsKBounded n h 0 := by simpa [hc2.2] using isKBounded_boundedness h
      exact (spec_weight_eq hd.h_symm x).symm.trans
        (hbd (weight x) 0 (Nat.zero_le _) (by simpa using weight_le_dim x)
          (Nat.zero_le _) (Nat.zero_le _))
    have hfg_deg : probDegree F ε f ≤ symPeriod g := by
      cases hs0 : spec h 0
      · have hfg : f = g := funext fun x ↦ by rw [hd.f_eq_xor, boolXor_apply, h0, hs0]; simp
        rw [hfg]; exact (h1b hc2.1).2
      · obtain ⟨⟨Q, _, hQd, hQev⟩, _⟩ := h1b hc2.1
        have hfg : ∀ x, f x = !(g x) := fun x ↦ by rw [hd.f_eq_xor, boolXor_apply, h0, hs0]; simp
        refine probDegree_le_of_approximates (P := ProbPoly.pure (1 - Q)) ?_
          (ProbPoly.approximates_pure (fun x ↦ ?_) hε0.le)
        · rw [ProbPoly.degree_pure, sub_eq_add_neg]
          refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
          rw [totalDegree_neg]; exact hQd
        · rw [evalBitString_sub, evalBitString_one, hQev x, hfg x]
          cases g x <;> simp [bitVal]
    calc (probDegree F ε f : ℝ) ≤ (symPeriod g : ℝ) := by exact_mod_cast hfg_deg
      _ ≤ (10 ^ 12 * (p : ℝ)) * (symPeriod g : ℝ) :=
          le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)
  · rw [mul_min_of_nonneg _ _ (by positivity)]
    refine le_min hf_S ?_
    by_cases hhalf : 1 / 2 ≤ ε
    · rw [probDegree_eq_zero_of_half_le hhalf f, Nat.cast_zero]; positivity
    have hε_lt : ε < 1 / 2 := not_le.mp hhalf
    have hpow : ∃ a : ℕ, symPeriod g = p ^ a := by
      by_contra hnp
      have hne1 : symPeriod g ≠ 1 := fun h1 ↦ hnp ⟨0, by simp [h1]⟩
      exact hc1 ⟨by have := symPeriod_pos g; omega, hnp⟩
    have hBh1 : 1 ≤ boundedness h := by
      have : boundedness h ≠ 0 := fun h0 ↦ hc2 ⟨hpow, h0⟩
      omega
    -- Compose `f = g ⊕ h` with `xor2` of degree `≤ 2` at error `ε / 2`
    let xor2 : BooleanFunction 2 := fun y ↦ xor (y 0) (y 1)
    have hxor_deg : probDegree F 0 xor2 ≤ 2 := by
      let Qx : MvPolynomial (Fin 2) F := X 0 + X 1 - C 2 * (X 0 * X 1)
      have hQd : Qx.totalDegree ≤ 2 := by
        dsimp [Qx]; rw [sub_eq_add_neg]
        refine (totalDegree_add _ _).trans (max_le
          ((totalDegree_add _ _).trans (max_le
            ((MvPolynomial.totalDegree_X_le _).trans (by omega))
            ((MvPolynomial.totalDegree_X_le _).trans (by omega)))) ?_)
        rw [totalDegree_neg]
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, zero_add]
        exact (totalDegree_mul _ _).trans
          (Nat.add_le_add (MvPolynomial.totalDegree_X_le _) (MvPolynomial.totalDegree_X_le _))
      refine probDegree_le_of_approximates ((ProbPoly.degree_pure Qx).le.trans hQd)
        (ProbPoly.approximates_pure (fun y ↦ ?_) le_rfl)
      dsimp [Qx, xor2]; cases h0 : y 0 <;> cases h1 : y 1 <;> simp [h0, h1, bitVal]; ring
    have hf_eq : f = fun x ↦ xor2 (fun j : Fin 2 ↦ if j = 0 then g x else h x) :=
      funext fun x ↦ by rw [hd.f_eq_xor, boolXor_apply]; rfl
    have hcomp := probDegree_comp_le F (k := 2) (m := n)
      xor2 (fun j : Fin 2 ↦ if j = 0 then g else h) (ε := 0) (δ := ε / 2) le_rfl (by positivity)
    have hsup_le : univ.sup (fun j : Fin 2 ↦ probDegree F (ε / 2) (if j = 0 then g else h)) ≤
        probDegree F (ε / 2) g + probDegree F (ε / 2) h := by
      refine Finset.sup_le fun j _ ↦ ?_
      fin_cases j <;> simp only [Fin.zero_eta, ↓reduceIte, Fin.mk_one, one_ne_zero]
      · exact Nat.le_add_right _ _
      · exact Nat.le_add_left _ _
    have hf_le : (probDegree F ε f : ℝ) ≤
        2 * ((symPeriod g : ℝ) + (probDegree F (ε / 2) h : ℝ)) := by
      have hg2 : probDegree F (ε / 2) g ≤ symPeriod g :=
        (theorem_ubd_stv_periodic (F := F) hp hd.g_symm (by positivity)).2 hpow |>.2
      have hnat : probDegree F ε f ≤ 2 * (symPeriod g + probDegree F (ε / 2) h) := by
        rw [hf_eq]
        refine (probDegree_antitone (by positivity) (show 0 + (2 : ℝ) * (ε / 2) ≤ ε by linarith)
          _).trans (hcomp.trans ?_)
        exact (Nat.mul_le_mul hxor_deg hsup_le).trans
          (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hg2 _))
      exact_mod_cast hnat
    have hh2 := (theorem_ubd_stv_bounded (F := F) hp hd.h_symm (ε := ε / 2)
      (by positivity) (by linarith)).2 hBh1
    have hL2 : Real.log (1 / (ε / 2)) ≤ 3 * Real.log (1 / ε) := by
      rw [show 1 / (ε / 2) = 2 * (1 / ε) by ring, Real.log_mul (by norm_num) (by positivity)]
      have h1 : Real.log 2 ≤ 1 := by
        simpa using Real.log_le_log (by norm_num)
          (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp (1 : ℝ)])
      have h2 : (1 / 2 : ℝ) ≤ Real.log (1 / ε) :=
        (show (1 / 2 : ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9]).trans
          (Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε0]; linarith))
      linarith
    have hb0' : (0 : ℝ) ≤ (boundedness h : ℝ) := Nat.cast_nonneg _
    have hp0' : (0 : ℝ) ≤ (symPeriod g : ℝ) := Nat.cast_nonneg _
    have hsq2 : Real.sqrt ((boundedness h : ℝ) * Real.log (1 / (ε / 2))) ≤
        2 * Real.sqrt ((boundedness h : ℝ) * Real.log (1 / ε)) := by
      rw [show 2 * Real.sqrt ((boundedness h : ℝ) * Real.log (1 / ε)) =
        Real.sqrt (4 * ((boundedness h : ℝ) * Real.log (1 / ε))) by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]]
      exact Real.sqrt_le_sqrt (by nlinarith)
    nlinarith [Real.sqrt_nonneg ((boundedness h : ℝ) * Real.log (1 / ε))]

end Papers.arxiv_2202_04982
