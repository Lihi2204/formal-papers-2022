module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Kritzer, Onyekachi Osisiogu, "On a
   reduced digit-by-digit component-by-component construction of lattice point sets",
   arXiv:2211.12237, https://arxiv.org/abs/2211.12237v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12237.ReducedAlgorithm
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.NumericalAnalysis.QuasiMonteCarlo.UnanchoredSobolev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Error Convergence of the Reduced CBC-DBD Construction (`arXiv:2211.12237`, Subsect. 3.3 & 5.1)

Formalization of Subsection 3.3 (Theorems 3–4 and Corollary 1) and the weight-summability
criterion of Subsection 5.1 of Peter Kritzer and Onyekachi Osisiogu,
*"On a reduced digit-by-digit component-by-component construction of lattice point sets"*
(`arXiv:2211.12237`, `v1`, 2022-11-22), using standard Lean axioms.

## Main declarations

- `theorem_upper_bound_H`: Theorem 3, proving
  `totalTargetH m γ w s (redCBCDBDCoeff m γ w) ≤ 2^m * (-1 + ∏ j < s, (1 + γ j * log 4))`.
- `thm_optcoeff_dbd`: Theorem 4, bounding `T_γ(2^m, z, w)` for the
  generating vector constructed by Algorithm 1.
- `cor_main_result_red_dbd_part1`, `cor_main_result_red_dbd_part2`: both parts of Corollary 1,
  establishing dimension-independent worst-case error rates
  `O(N^{-α + δ})` for `e_{N, d, α, γ^α}(z)` and `e_{N, d, α, γ}(z_tilde)`.
- `floor_mul_logb_zero_and_monotone`, `summable_inv_cube_mul_two_pow_floor_iff`,
  `not_summable_inv_cube_two`, `not_summable_inv_cube_seven_halves`: the Subsection 5.1
  summability threshold `p < 2` for `γ_j = (j + 1)^(-3)` and
  `w_j = ⌊p log_2(j + 1)⌋`.

## Source correspondence

- `arXiv:2211.12237` `\label{theorem:upper_bound_H}` (Theorem 3): `theorem_upper_bound_H`.
- `arXiv:2211.12237` `\label{thm:optcoeff-dbd}` (Theorem 4): `thm_optcoeff_dbd`.
- `arXiv:2211.12237` `\label{cor:main-result-red_dbd}` (Corollary 1):
  `cor_main_result_red_dbd_part1` and `cor_main_result_red_dbd_part2`.
- `arXiv:2211.12237` `\label{eqn_cor}` (Subsection 5.1):
  `summable_inv_cube_mul_two_pow_floor_iff`, `not_summable_inv_cube_two`, and
  `not_summable_inv_cube_seven_halves`.

## Formalization Notes

- In the proof of Corollary 1 Part 2 (line 1423 of `Manuscript_Kritzer_Osisiogu.tex`), the
  printed formula for `F_1(γ)` writes `∏ (1 + γ_j 4 ζ(α) 2^{w_j})` without the factor `α` in the
  exponent of `2^{α w_j}` arising from Proposition 1;
  `cor_main_result_red_dbd_part2` establishes the valid statement with `F_1(γ)` obtained via
  Part 1 applied to `γ^{1 / α}`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2211_12237

/-! ### 1. Upper Bound on `H_{s, N, γ, w}` -/

/-- **Theorem 3**: for any `s` whose active coordinates satisfy
`w j < m` (`∀ j < s`), the target quantity along Algorithm 1 satisfies
`H_{s, N, γ, w}(z) ≤ 2^m * (-1 + ∏ j < s, (1 + γ j * log 4))`. -/
theorem theorem_upper_bound_H (m s : ℕ) {γ : ℕ → ℝ} (hγ : ∀ j, 0 < γ j)
    {w : ℕ → ℕ} (hw0 : w 0 = 0) (hw : Monotone w) (hs : ∀ j < s, w j < m) :
    totalTargetH m γ w s (redCBCDBDCoeff m γ w) ≤
      (2 ^ m : ℝ) * (-1 + ∏ j ∈ Finset.range s, (1 + γ j * Real.log 4)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hs' : ∀ j < s, w j < m := fun j hj ↦ hs j (Nat.lt_succ_of_lt hj)
    have hws : w s < m := hs s (Nat.lt_succ_self s)
    have hih := ih hs'
    have hind := theorem_H_induction m s hγ hw0 hw hws
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hfac_nn : 0 ≤ 1 + γ s * Real.log 4 := by
      have := mul_nonneg (hγ s).le hlog4_pos.le; linarith
    have h2ws_nn : (0 : ℝ) ≤ (2 ^ w s : ℝ) := by positivity
    have hstep1 :
        (1 + γ s * Real.log 4) * totalTargetH m γ w s (redCBCDBDCoeff m γ w) ≤
          (1 + γ s * Real.log 4) *
            ((2 ^ m : ℝ) * (-1 + ∏ j ∈ Finset.range s, (1 + γ j * Real.log 4))) :=
      mul_le_mul_of_nonneg_left hih hfac_nn
    have hstep2 :
        γ s * Real.log 4 * ((2 ^ m : ℝ) - (2 ^ w s : ℝ)) ≤ γ s * Real.log 4 * (2 ^ m : ℝ) := by
      exact mul_le_mul_of_nonneg_left (sub_le_self _ h2ws_nn)
        (mul_nonneg (hγ s).le hlog4_pos.le)
    rw [Finset.prod_range_succ]
    linarith [hind, hstep1, hstep2]

/-! ### 2. Quality Measure Bound for Algorithm 1 -/

private lemma two_le_six_mul_log_two_pow {m : ℕ} (hm : 1 ≤ m) :
    2 ≤ 6 * Real.log (2 ^ m : ℝ) := by
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hle : Real.log 2 ≤ Real.log (2 ^ m : ℝ) := by
    refine Real.log_le_log (by norm_num) ?_
    exact_mod_cast Nat.le_self_pow (by omega : m ≠ 0) 2
  linarith

private lemma one_add_log_le_six_mul_log_two_pow {m : ℕ} (hm : 1 ≤ m) :
    1 + Real.log (2 ^ m : ℝ) ≤ 6 * Real.log (2 ^ m : ℝ) := by
  linarith [two_le_six_mul_log_two_pow hm]

private lemma prod_effectiveDim_one_add_sub_one (d m : ℕ) (γ : ℕ → ℝ) {w : ℕ → ℕ}
    (hw : Monotone w) (c : ℝ) :
    (-1 + ∏ j ∈ Finset.range (effectiveDim d m w), (1 + γ j * c)) =
      ∑ u ∈ ((Finset.univ : Finset (Fin d)).powerset.erase ∅).filter
          (fun u ↦ ∀ j ∈ u, w j.1 < m),
        productWeight γ u * c ^ u.card := by
  let S_eff : Finset (Fin d) := (Finset.univ : Finset (Fin d)).filter (fun j ↦ w j.1 < m)
  have hprod_eq :
      (∏ j ∈ Finset.range (effectiveDim d m w), (1 + γ j * c)) =
        ∏ j ∈ S_eff, (1 + γ j.1 * c) := by
    refine Finset.prod_bij (fun (j : ℕ) hj ↦
      ⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) (effectiveDim_le d m w)⟩) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact (lt_effectiveDim_iff hw ⟨j, lt_of_lt_of_le hj (effectiveDim_le d m w)⟩).mp hj
    · intro _ _ _ _ heq
      exact congrArg Fin.val heq
    · intro j hj
      rw [Finset.mem_filter] at hj
      exact ⟨j.1, Finset.mem_range.mpr ((lt_effectiveDim_iff hw j).mpr hj.2), by ext; rfl⟩
    · intro _ _; rfl
  rw [hprod_eq, Finset.prod_one_add]
  have hmem_empty : (∅ : Finset (Fin d)) ∈ S_eff.powerset := Finset.empty_mem_powerset _
  rw [← Finset.add_sum_erase S_eff.powerset (fun u ↦ ∏ j ∈ u, (γ j.1 * c)) hmem_empty,
    Finset.prod_empty]
  have hset_eq : S_eff.powerset.erase ∅ =
      ((Finset.univ : Finset (Fin d)).powerset.erase ∅).filter
        (fun u ↦ ∀ j ∈ u, w j.1 < m) := by
    ext u
    simp only [S_eff, Finset.mem_erase, Finset.mem_powerset, Finset.mem_filter,
      Finset.subset_iff, Finset.mem_univ, true_and]
    tauto
  rw [hset_eq]
  have hsum_eq :
      (∑ u ∈ ((Finset.univ : Finset (Fin d)).powerset.erase ∅).filter
          (fun u ↦ ∀ j ∈ u, w j.1 < m), ∏ j ∈ u, (γ j.1 * c)) =
        ∑ u ∈ ((Finset.univ : Finset (Fin d)).powerset.erase ∅).filter
            (fun u ↦ ∀ j ∈ u, w j.1 < m),
          productWeight γ u * c ^ u.card := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, productWeight_def]
  rw [hsum_eq]
  ring

/-- **Theorem 4**: truncated quality measure bound for the
generating vector constructed by Algorithm 1. -/
theorem thm_optcoeff_dbd (d m : ℕ) (hm : 1 ≤ m) {γ : ℕ → ℝ} (hγ : ∀ j, 0 < γ j)
    {w : ℕ → ℕ} (hw0 : w 0 = 0) (hw : Monotone w) :
    truncQualityT (2 ^ m) d m γ w (redCBCDBD d m γ w) ≤
      ∑ u ∈ ((Finset.univ : Finset (Fin d)).powerset.erase ∅).filter
          (fun u ↦ ∀ j ∈ u, w j.1 < m),
        productWeight γ u *
          (2 * (6 * Real.log (2 ^ m : ℝ)) ^ (u.card + 1) /
            (2 : ℝ) ^ (m - u.sup (fun j ↦ w j.1))) := by
  let z : ℕ → ℤ := redCBCDBDCoeff m γ w
  have hz_odd : ∀ j : Fin d, Odd (z j.1) := fun j ↦ odd_redCBCDBDCoeff m γ w j.1
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [truncQualityT_eq_sum_powerset_charInd]
    refine Finset.sum_le_sum fun u hu ↦ ?_
    have hu_lt : ∀ j ∈ u, w j.1 < 1 := (Finset.mem_filter.mp hu).2
    have hγu_nn : 0 ≤ productWeight γ u := (productWeight_pos hγ u).le
    refine mul_le_mul_of_nonneg_left ?_ hγu_nn
    have hw_zero : ∀ j ∈ u, w j.1 = 0 := fun j hj ↦ Nat.lt_one_iff.mp (hu_lt j hj)
    have hsup0 : u.sup (fun j ↦ w j.1) = 0 :=
      Nat.eq_zero_of_le_zero (Finset.sup_le fun j hj ↦ by rw [hw_zero j hj])
    have h21 : (2 : ℝ) ^ (1 - u.sup (fun j ↦ w j.1)) = 2 := by
      rw [hsup0]
      norm_num
    rw [h21, mul_div_cancel_left₀ _ (by norm_num)]
    have hterm_le : ∀ ℓ ∈ truncProjBoxNonzero 1 w u,
        charInd (2 ^ 1) (∑ j : u, ℓ j * (redCBCDBD d 1 γ w j.1)) / ∏ j : u, |(ℓ j : ℝ)| ≤ 1 := by
      intro ℓ hℓ
      have hcoord : ∀ j : u, |ℓ j| = 1 := by
        intro j
        have hj := mem_truncProjBoxNonzero.mp hℓ j
        rw [mem_truncCoordBoxNonzero, hw_zero j.1 j.2, Nat.sub_zero, pow_one] at hj
        have h1 : ℓ j = 1 ∨ ℓ j = -1 := by omega
        rcases h1 with h1 | h1 <;> simp [h1]
      have hprod1 : (∏ j : u, |(ℓ j : ℝ)|) = 1 := by
        refine Finset.prod_eq_one fun j _ ↦ ?_
        exact_mod_cast hcoord j
      rw [hprod1, div_one]
      exact charInd_le_one _ _
    have hcard_le : (truncProjBoxNonzero 1 w u).card ≤ 2 ^ u.card := by
      have hsub : truncProjBoxNonzero 1 w u ⊆
          Fintype.piFinset (fun _ : u ↦ ({-1, 1} : Finset ℤ)) := by
        intro ℓ hℓ
        rw [Fintype.mem_piFinset]
        intro j
        have hj := mem_truncProjBoxNonzero.mp hℓ j
        rw [mem_truncCoordBoxNonzero, hw_zero j.1 j.2, Nat.sub_zero, pow_one] at hj
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hcard_target :
          (Fintype.piFinset (fun _ : u ↦ ({-1, 1} : Finset ℤ))).card = 2 ^ u.card := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
        simp
      exact (Finset.card_le_card hsub).trans_eq hcard_target
    have hsum_card :
        (∑ ℓ ∈ truncProjBoxNonzero 1 w u,
          charInd (2 ^ 1) (∑ j : u, ℓ j * (redCBCDBD d 1 γ w j.1)) / ∏ j : u, |(ℓ j : ℝ)|) ≤
          (2 : ℝ) ^ u.card := by
      calc (∑ ℓ ∈ truncProjBoxNonzero 1 w u,
              charInd (2 ^ 1) (∑ j : u, ℓ j * (redCBCDBD d 1 γ w j.1)) /
                ∏ j : u, |(ℓ j : ℝ)|)
          ≤ ∑ _ℓ ∈ truncProjBoxNonzero 1 w u, (1 : ℝ) := Finset.sum_le_sum hterm_le
        _ = ((truncProjBoxNonzero 1 w u).card : ℝ) := by simp
        _ ≤ (2 : ℝ) ^ u.card := by exact_mod_cast hcard_le
    have h6log2 : (2 : ℝ) ≤ 6 * Real.log (2 ^ 1 : ℝ) := two_le_six_mul_log_two_pow le_rfl
    have hpow_le : (2 : ℝ) ^ u.card ≤ (6 * Real.log (2 ^ 1 : ℝ)) ^ (u.card + 1) := by
      calc (2 : ℝ) ^ u.card
          ≤ (6 * Real.log (2 ^ 1 : ℝ)) ^ u.card := pow_le_pow_left₀ (by norm_num) h6log2 _
        _ = (6 * Real.log (2 ^ 1 : ℝ)) ^ u.card * 1 := (mul_one _).symm
        _ ≤ (6 * Real.log (2 ^ 1 : ℝ)) ^ u.card * (6 * Real.log (2 ^ 1 : ℝ)) := by
            gcongr; linarith
        _ = (6 * Real.log (2 ^ 1 : ℝ)) ^ (u.card + 1) := (pow_succ _ _).symm
    exact hsum_card.trans hpow_le
  · have hT := thm_T_target_CBCDBD_effectiveDim d m hm2 hγ hw hz_odd
    have hs_eff : ∀ j < effectiveDim d m w, w j < m := fun j hj ↦
      (lt_effectiveDim_iff hw ⟨j, lt_of_lt_of_le hj (effectiveDim_le d m w)⟩).mp hj
    have hH := theorem_upper_bound_H m (effectiveDim d m w) hγ hw0 hw hs_eff
    have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    have hH_div :
        totalTargetH m γ w (effectiveDim d m w) z / (2 ^ m : ℝ) ≤
          -1 + ∏ j ∈ Finset.range (effectiveDim d m w), (1 + γ j * Real.log 4) := by
      rw [div_le_iff₀ h2m_pos, mul_comm]
      exact hH
    have hcancel := prod_effectiveDim_one_add_sub_one d m γ hw (Real.log 4)
    have hred_eq : redCBCDBD d m γ w = fun j ↦ (2 ^ w j.1 : ℤ) * z j.1 := rfl
    rw [hred_eq]
    have hcomb :
        truncQualityT (2 ^ m) d m γ w (fun j ↦ (2 ^ w j.1 : ℤ) * z j.1) ≤
          ∑ u ∈ ((Finset.univ : Finset (Fin d)).powerset.erase ∅).filter
              (fun u ↦ ∀ j ∈ u, w j.1 < m),
            (productWeight γ u / (2 ^ m : ℝ)) *
              ((2 : ℝ) ^ (u.sup (fun j ↦ w j.1) + 1) * (6 * Real.log (2 ^ m : ℝ)) ^ u.card *
                (1 + Real.log (2 ^ m : ℝ))) := by
      linarith [hT, hH_div, hcancel]
    refine hcomb.trans (Finset.sum_le_sum fun u hu ↦ ?_)
    have hu_mem : u ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅ :=
      (Finset.mem_filter.mp hu).1
    have hu_lt : ∀ j ∈ u, w j.1 < m := (Finset.mem_filter.mp hu).2
    have hwmax_lt : u.sup (fun j ↦ w j.1) < m :=
      (Finset.sup_lt_iff (by omega : 0 < m)).mpr hu_lt
    have hγu_nn : 0 ≤ productWeight γ u := (productWeight_pos hγ u).le
    have h1log : 1 + Real.log (2 ^ m : ℝ) ≤ 6 * Real.log (2 ^ m : ℝ) :=
      one_add_log_le_six_mul_log_two_pow hm
    have hpow_eq :
        (2 : ℝ) ^ (u.sup (fun j ↦ w j.1) + 1) / (2 ^ m : ℝ) =
          (2 : ℝ) / (2 : ℝ) ^ (m - u.sup (fun j ↦ w j.1)) := by
      have hden : (2 : ℝ) ^ (m - u.sup (fun j ↦ w j.1)) ≠ 0 := by positivity
      have hpow_m : (2 ^ m : ℝ) =
          (2 : ℝ) ^ (m - u.sup (fun j ↦ w j.1)) * (2 : ℝ) ^ u.sup (fun j ↦ w j.1) := by
        conv_lhs => rw [← Nat.add_sub_cancel' hwmax_lt.le, add_comm, pow_add]
      rw [hpow_m, pow_succ]
      have hwpow : (2 : ℝ) ^ u.sup (fun j ↦ w j.1) ≠ 0 := by positivity
      field_simp [hden, hwpow]
    calc (productWeight γ u / (2 ^ m : ℝ)) *
            ((2 : ℝ) ^ (u.sup (fun j ↦ w j.1) + 1) * (6 * Real.log (2 ^ m : ℝ)) ^ u.card *
              (1 + Real.log (2 ^ m : ℝ)))
        ≤ (productWeight γ u / (2 ^ m : ℝ)) *
            ((2 : ℝ) ^ (u.sup (fun j ↦ w j.1) + 1) * (6 * Real.log (2 ^ m : ℝ)) ^ u.card *
              (6 * Real.log (2 ^ m : ℝ))) := by
            have h6log_nn : 0 ≤ (6 * Real.log (2 ^ m : ℝ)) ^ u.card := by
              have := two_le_six_mul_log_two_pow hm; positivity
            gcongr
      _ = productWeight γ u *
            (((2 : ℝ) ^ (u.sup (fun j ↦ w j.1) + 1) / (2 ^ m : ℝ)) *
              (6 * Real.log (2 ^ m : ℝ)) ^ (u.card + 1)) := by
            rw [pow_succ]; ring
      _ = productWeight γ u *
            (2 * (6 * Real.log (2 ^ m : ℝ)) ^ (u.card + 1) /
              (2 : ℝ) ^ (m - u.sup (fun j ↦ w j.1))) := by
            rw [hpow_eq]; ring

/-! ### 3. Main Error Convergence Result -/

private lemma summable_rpow_mul_two_pow {α : ℝ} (hα : 1 ≤ α) {γ : ℕ → ℝ} (hγ : ∀ j, 0 < γ j)
    (w : ℕ → ℕ) (hsumm : Summable (fun j ↦ γ j * (2 : ℝ) ^ w j)) :
    Summable (fun j ↦ (γ j) ^ α * (2 : ℝ) ^ (α * (w j : ℝ))) := by
  let b : ℕ → ℝ := fun j ↦ γ j * (2 : ℝ) ^ w j
  have hb_nn : ∀ j, 0 ≤ b j := fun j ↦ mul_nonneg (hγ j).le (by positivity)
  have hb_tend := hsumm.tendsto_cofinite_zero
  have hev : ∀ᶠ j : ℕ in Filter.atTop, b j ≤ 1 := by
    rw [← Nat.cofinite_eq_atTop]
    exact hb_tend.eventually (Iic_mem_nhds (zero_lt_one' ℝ))
  rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
  have hshift_le : Summable (fun k : ℕ ↦ (b (k + N)) ^ α) :=
    Summable.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (hb_nn (k + N)) α)
      (fun k ↦ Real.rpow_le_self_of_le_one (hb_nn (k + N)) (hN (k + N) (by omega)) hα)
      ((summable_nat_add_iff N).mpr hsumm)
  have hsumm_pow : Summable (fun j ↦ (b j) ^ α) := (summable_nat_add_iff N).mp hshift_le
  refine hsumm_pow.congr fun j ↦ ?_
  dsimp only [b]
  rw [Real.mul_rpow (hγ j).le (by positivity), ← Real.rpow_natCast (2 : ℝ) (w j),
    ← Real.rpow_mul (by norm_num), mul_comm ((w j : ℕ) : ℝ) α]

private lemma prod_truncError_le_tprod {d m : ℕ} {α : ℝ} (hα : 1 < α) {γ : ℕ → ℝ}
    (hγ : ∀ j, 0 < γ j) (w : ℕ → ℕ) (hsumm : Summable (fun j ↦ γ j * (2 : ℝ) ^ w j)) :
    (∑ u ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅,
        productWeight (fun j ↦ (γ j) ^ α) u * (4 * (riemannZeta α).re) ^ u.card /
          (2 : ℝ) ^ (α * ((m - u.sup (fun j ↦ w j.1) : ℕ) : ℝ))) ≤
      (1 / (2 ^ m : ℝ) ^ α) *
        ∏' j : ℕ, (1 + (γ j) ^ α * (4 * (riemannZeta α).re) * (2 : ℝ) ^ (α * (w j : ℝ))) := by
  let a : ℕ → ℝ := fun j ↦ (γ j) ^ α * (4 * (riemannZeta α).re) * (2 : ℝ) ^ (α * (w j : ℝ))
  have hzeta_pos : 0 < (riemannZeta α).re := riemannZeta_re_pos_of_one_lt hα
  have ha_nn : ∀ j, 0 ≤ a j := fun j ↦ by
    have := Real.rpow_pos_of_pos (hγ j) α
    positivity
  have ha_summ : Summable a := by
    have hbase := summable_rpow_mul_two_pow hα.le hγ w hsumm
    refine (hbase.mul_left (4 * (riemannZeta α).re)).congr fun j ↦ ?_
    dsimp only [a]; ring
  have hterm_le : ∀ u ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅,
      productWeight (fun j ↦ (γ j) ^ α) u * (4 * (riemannZeta α).re) ^ u.card /
        (2 : ℝ) ^ (α * ((m - u.sup (fun j ↦ w j.1) : ℕ) : ℝ)) ≤
        (1 / (2 ^ m : ℝ) ^ α) * ∏ j ∈ u, a j.1 := by
    intro u _
    let wmax : ℕ := u.sup (fun j ↦ w j.1)
    have hwmax_le : (wmax : ℝ) ≤ ∑ j ∈ u, (w j.1 : ℝ) := by
      exact_mod_cast Finset.sup_le fun j hj ↦
        Finset.single_le_sum (f := fun i : Fin d ↦ w i.1) (fun _ _ ↦ Nat.zero_le _) hj
    have hexp_sub : α * (m : ℝ) - α * ((m - wmax : ℕ) : ℝ) ≤ α * (wmax : ℝ) := by
      have hm_le : (m : ℝ) ≤ ((m - wmax : ℕ) : ℝ) + (wmax : ℝ) := by
        exact_mod_cast (by omega : m ≤ (m - wmax) + wmax)
      nlinarith [hα]
    have h2m_div :
        (2 ^ m : ℝ) ^ α / (2 : ℝ) ^ (α * ((m - wmax : ℕ) : ℝ)) ≤
          ∏ j ∈ u, (2 : ℝ) ^ (α * (w j.1 : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num), mul_comm (m : ℝ) α,
        ← Real.rpow_sub (by norm_num)]
      calc (2 : ℝ) ^ (α * (m : ℝ) - α * ((m - wmax : ℕ) : ℝ))
          ≤ (2 : ℝ) ^ (α * (wmax : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_sub
        _ ≤ (2 : ℝ) ^ (α * ∑ j ∈ u, (w j.1 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr)
        _ = (2 : ℝ) ^ (∑ j ∈ u, α * (w j.1 : ℝ)) := by rw [Finset.mul_sum]
        _ = ∏ j ∈ u, (2 : ℝ) ^ (α * (w j.1 : ℝ)) :=
            Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2) (fun j : Fin d ↦ α * (w j.1 : ℝ)) u
    have hprod_a :
        (∏ j ∈ u, a j.1) =
          productWeight (fun j ↦ (γ j) ^ α) u * (4 * (riemannZeta α).re) ^ u.card *
            ∏ j ∈ u, (2 : ℝ) ^ (α * (w j.1 : ℝ)) := by
      simp only [a, Finset.prod_mul_distrib, Finset.prod_const, productWeight_def, ← mul_pow]
    have h2m_ne : (2 ^ m : ℝ) ^ α ≠ 0 := by positivity
    calc productWeight (fun j ↦ (γ j) ^ α) u * (4 * (riemannZeta α).re) ^ u.card /
          (2 : ℝ) ^ (α * ((m - wmax : ℕ) : ℝ))
        = (1 / (2 ^ m : ℝ) ^ α) *
            (productWeight (fun j ↦ (γ j) ^ α) u * (4 * (riemannZeta α).re) ^ u.card *
              ((2 ^ m : ℝ) ^ α / (2 : ℝ) ^ (α * ((m - wmax : ℕ) : ℝ)))) := by
            field_simp [h2m_ne]
      _ ≤ (1 / (2 ^ m : ℝ) ^ α) *
            (productWeight (fun j ↦ (γ j) ^ α) u * (4 * (riemannZeta α).re) ^ u.card *
              ∏ j ∈ u, (2 : ℝ) ^ (α * (w j.1 : ℝ))) := by
            have : 0 ≤ productWeight (fun j ↦ (γ j) ^ α) u :=
              productWeight_nonneg (fun j ↦ Real.rpow_nonneg (hγ j).le α) u
            have : 0 ≤ (4 * (riemannZeta α).re) ^ u.card := pow_nonneg (by positivity) _
            gcongr
      _ = (1 / (2 ^ m : ℝ) ^ α) * ∏ j ∈ u, a j.1 := by rw [hprod_a]
  have hsum_fin :
      (∑ u ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅, ∏ j ∈ u, a j.1) ≤
        ∏ j ∈ Finset.range d, (1 + a j) := by
    have hsub : (Finset.univ : Finset (Fin d)).powerset.erase ∅ ⊆
        (Finset.univ : Finset (Fin d)).powerset := Finset.erase_subset _ _
    have hle1 :
        (∑ u ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅, ∏ j ∈ u, a j.1) ≤
          ∑ u ∈ (Finset.univ : Finset (Fin d)).powerset, ∏ j ∈ u, a j.1 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦
        Finset.prod_nonneg fun j _ ↦ ha_nn j.1
    have hprod_fin :
        (∑ u ∈ (Finset.univ : Finset (Fin d)).powerset, ∏ j ∈ u, a j.1) =
          ∏ j ∈ Finset.range d, (1 + a j) := by
      rw [← Finset.prod_one_add, ← Fin.prod_univ_eq_prod_range (fun j ↦ 1 + a j)]
    exact hle1.trans_eq hprod_fin
  calc (∑ u ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅,
          productWeight (fun j ↦ (γ j) ^ α) u * (4 * (riemannZeta α).re) ^ u.card /
            (2 : ℝ) ^ (α * ((m - u.sup (fun j ↦ w j.1) : ℕ) : ℝ)))
      ≤ ∑ u ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅,
          (1 / (2 ^ m : ℝ) ^ α) * ∏ j ∈ u, a j.1 := Finset.sum_le_sum hterm_le
    _ = (1 / (2 ^ m : ℝ) ^ α) *
          ∑ u ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅, ∏ j ∈ u, a j.1 :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / (2 ^ m : ℝ) ^ α) * ∏ j ∈ Finset.range d, (1 + a j) := by gcongr
    _ ≤ (1 / (2 ^ m : ℝ) ^ α) * ∏' j : ℕ, (1 + a j) := by
          gcongr; exact QMC.prod_one_add_le_tprod ha_nn ha_summ (Finset.range d)

private lemma truncQualityTAlpha_rpow_le (N d m : ℕ) {α : ℝ} (hα : 1 < α) {γ : ℕ → ℝ}
    (hγ : ∀ j, 0 < γ j) (w : ℕ → ℕ) (z : Fin d → ℤ) :
    truncQualityTAlpha N d m α (fun j ↦ (γ j) ^ α) w z ≤
      (truncQualityT N d m γ w z) ^ α := by
  rw [truncQualityTAlpha_def, truncQualityT_def]
  have hterm_eq : ∀ ℓ : Fin d → ℤ,
      charInd N (∑ j, ℓ j * z j) / decayWeight α (fun j ↦ (γ j) ^ α) ℓ =
        (charInd N (∑ j, ℓ j * z j) / decayWeight 1 γ ℓ) ^ α := by
    intro ℓ
    have hdec : decayWeight α (fun j ↦ (γ j) ^ α) ℓ = (decayWeight 1 γ ℓ) ^ α := by
      have hrhs : (∏ j ∈ ellSupp ℓ, (γ j.1)⁻¹ * |(ℓ j : ℝ)| ^ (1 : ℝ)) ^ α =
          ∏ j ∈ ellSupp ℓ, ((γ j.1)⁻¹ * |(ℓ j : ℝ)| ^ (1 : ℝ)) ^ α := by
        rw [← Real.finsetProd_rpow]
        intro j _
        exact mul_nonneg (inv_nonneg.mpr (hγ j.1).le) (by positivity)
      rw [decayWeight_def, decayWeight_def, hrhs]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Real.rpow_one, Real.mul_rpow (inv_nonneg.mpr (hγ j.1).le) (abs_nonneg _),
        Real.inv_rpow (hγ j.1).le]
    have hchar : charInd N (∑ j, ℓ j * z j) = (charInd N (∑ j, ℓ j * z j)) ^ α := by
      rw [charInd_def]
      split_ifs
      · simp
      · simp [Real.zero_rpow (by linarith : α ≠ 0)]
    rw [hdec, Real.div_rpow (charInd_nonneg _ _) (decayWeight_pos 1 hγ ℓ).le, ← hchar]
  simp_rw [hterm_eq]
  exact QMC.sum_rpow_le_rpow_sum _ (fun ℓ _ ↦
    div_nonneg (charInd_nonneg _ _) (decayWeight_pos 1 hγ ℓ).le) hα.le

/-- **Corollary 1, Part 1**: when
`∑ γ_j 2^{w_j} < ∞`, the generating vector constructed by Algorithm 1 using `γ` achieves
dimension-independent worst-case error `O(N^{-α + δ})` simultaneously for every `α > 1` and
every `δ > 0`. -/
theorem cor_main_result_red_dbd_part1 {γ : ℕ → ℝ} (hγ : ∀ j, 0 < γ j) {w : ℕ → ℕ}
    (hw0 : w 0 = 0) (hw : Monotone w) (hsumm : Summable (fun j ↦ γ j * (2 : ℝ) ^ w j))
    {α : ℝ} (hα : 1 < α) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {δ : ℝ}, 0 < δ → ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ (d m : ℕ), 1 ≤ m →
        worstCaseError (2 ^ m) d α (fun j ↦ (γ j) ^ α) (redCBCDBD d m γ w) ≤
          (1 / (2 ^ m : ℝ) ^ α) * (C₁ + C₂ * (2 ^ m : ℝ) ^ (α * δ)) := by
  let a₁ : ℕ → ℝ := fun j ↦ (γ j) ^ α * (4 * (riemannZeta α).re) * (2 : ℝ) ^ (α * (w j : ℝ))
  have hzeta_pos : 0 < (riemannZeta α).re := riemannZeta_re_pos_of_one_lt hα
  have ha₁_nn : ∀ j, 0 ≤ a₁ j := fun j ↦ by
    have := Real.rpow_pos_of_pos (hγ j) α; positivity
  have ha₁_summ : Summable a₁ := by
    refine ((summable_rpow_mul_two_pow hα.le hγ w hsumm).mul_left
      (4 * (riemannZeta α).re)).congr fun j ↦ ?_
    dsimp only [a₁]; ring
  refine ⟨∏' j, (1 + a₁ j),
    lt_of_lt_of_le zero_lt_one (QMC.one_le_tprod_one_add ha₁_nn ha₁_summ), fun {δ} hδ ↦ ?_⟩
  let a₂ : ℕ → ℝ := fun j ↦ 6 * γ j * (2 : ℝ) ^ w j
  have ha₂_nn : ∀ j, 0 ≤ a₂ j := fun j ↦ mul_nonneg (mul_nonneg (by norm_num) (hγ j).le)
    (by positivity)
  have ha₂_summ : Summable a₂ := (hsumm.mul_left 6).congr fun j ↦ by dsimp only [a₂]; ring
  obtain ⟨C_hn, hC_hn_pos, hC_hn⟩ := QMC.weighted_prod_log_le_rpow ha₂_nn ha₂_summ (half_pos hδ)
  let C_pre : ℝ := (24 / δ) * C_hn
  have hC_pre_pos : 0 < C_pre := by positivity
  refine ⟨C_pre ^ α, Real.rpow_pos_of_pos hC_pre_pos α, fun d m hm ↦ ?_⟩
  have hγ_α : ∀ j, 0 < (γ j) ^ α := fun j ↦ Real.rpow_pos_of_pos (hγ j) α
  have hz_odd : ∀ j : Fin d, Odd (redCBCDBDCoeff m γ w j.1) :=
    fun j ↦ odd_redCBCDBDCoeff m γ w j.1
  have htrunc := prop_trunc_error d m hα hγ_α w hz_odd
  rw [← redCBCDBD_def] at htrunc
  have htrunc_tprod := prod_truncError_le_tprod (d := d) (m := m) hα hγ w hsumm
  have hT_alpha := truncQualityTAlpha_rpow_le (2 ^ m) d m hα hγ w (redCBCDBD d m γ w)
  have hT_opt := thm_optcoeff_dbd d m hm hγ hw0 hw
  have hN_ge1 : (1 : ℝ) ≤ (2 ^ m : ℝ) := by
    exact_mod_cast Nat.one_le_two_pow (n := m)
  have hN_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hlogN_nn : 0 ≤ Real.log (2 ^ m : ℝ) := Real.log_nonneg hN_ge1
  have hT_bound : (2 ^ m : ℝ) * truncQualityT (2 ^ m) d m γ w (redCBCDBD d m γ w) ≤
      C_pre * (2 ^ m : ℝ) ^ δ := by
    let S_eff := ((Finset.univ : Finset (Fin d)).powerset.erase ∅).filter
      (fun u ↦ ∀ j ∈ u, w j.1 < m)
    have hterm_le : ∀ u ∈ S_eff,
        (2 ^ m : ℝ) * (productWeight γ u *
          (2 * (6 * Real.log (2 ^ m : ℝ)) ^ (u.card + 1) /
            (2 : ℝ) ^ (m - u.sup (fun j ↦ w j.1)))) ≤
          2 * (6 * Real.log (2 ^ m : ℝ)) *
            ∏ j ∈ u, (a₂ j.1 * Real.log (2 ^ m : ℝ)) := by
      intro u hu
      have hu_lt : ∀ j ∈ u, w j.1 < m := (Finset.mem_filter.mp hu).2
      have hwmax_lt : u.sup (fun j ↦ w j.1) < m :=
        (Finset.sup_lt_iff (by omega : 0 < m)).mpr hu_lt
      have hwmax_le : u.sup (fun j ↦ w j.1) ≤ ∑ j ∈ u, w j.1 :=
        Finset.sup_le fun j hj ↦
          Finset.single_le_sum (f := fun i : Fin d ↦ w i.1) (fun _ _ ↦ Nat.zero_le _) hj
      have h2m_div : (2 ^ m : ℝ) / (2 : ℝ) ^ (m - u.sup (fun j ↦ w j.1)) ≤
          ∏ j ∈ u, (2 : ℝ) ^ w j.1 := by
        have hden : (2 : ℝ) ^ (m - u.sup (fun j ↦ w j.1)) ≠ 0 := by positivity
        have hpow_m : (2 ^ m : ℝ) =
            (2 : ℝ) ^ (m - u.sup (fun j ↦ w j.1)) * (2 : ℝ) ^ u.sup (fun j ↦ w j.1) := by
          conv_lhs => rw [← Nat.add_sub_cancel' hwmax_lt.le, add_comm, pow_add]
        rw [hpow_m, mul_div_cancel_left₀ _ hden]
        exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hwmax_le).trans_eq
          (Finset.prod_pow_eq_pow_sum u (fun j ↦ w j.1) 2).symm
      have hprod_u :
          (∏ j ∈ u, (a₂ j.1 * Real.log (2 ^ m : ℝ))) =
            productWeight γ u * (6 * Real.log (2 ^ m : ℝ)) ^ u.card *
              ∏ j ∈ u, (2 : ℝ) ^ w j.1 := by
        simp only [a₂, Finset.prod_mul_distrib, Finset.prod_const, productWeight_def]
        ring
      have hγu_nn : 0 ≤ productWeight γ u := (productWeight_pos hγ u).le
      have hlog_pow_nn : 0 ≤ (6 * Real.log (2 ^ m : ℝ)) ^ u.card := pow_nonneg (by positivity) _
      calc (2 ^ m : ℝ) * (productWeight γ u *
              (2 * (6 * Real.log (2 ^ m : ℝ)) ^ (u.card + 1) /
                (2 : ℝ) ^ (m - u.sup (fun j ↦ w j.1))))
          = 2 * (6 * Real.log (2 ^ m : ℝ)) *
              (productWeight γ u * (6 * Real.log (2 ^ m : ℝ)) ^ u.card *
                ((2 ^ m : ℝ) / (2 : ℝ) ^ (m - u.sup (fun j ↦ w j.1)))) := by
              rw [pow_succ]; ring
        _ ≤ 2 * (6 * Real.log (2 ^ m : ℝ)) *
              (productWeight γ u * (6 * Real.log (2 ^ m : ℝ)) ^ u.card *
                ∏ j ∈ u, (2 : ℝ) ^ w j.1) := by gcongr
        _ = 2 * (6 * Real.log (2 ^ m : ℝ)) *
              ∏ j ∈ u, (a₂ j.1 * Real.log (2 ^ m : ℝ)) := by rw [hprod_u]
    have hsum_le :
        (∑ u ∈ S_eff, ∏ j ∈ u, (a₂ j.1 * Real.log (2 ^ m : ℝ))) ≤
          ∏ j ∈ Finset.range d, (1 + a₂ j * Real.log (2 ^ m : ℝ)) := by
      have hsub : S_eff ⊆ (Finset.univ : Finset (Fin d)).powerset :=
        (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      have h1 :
          (∑ u ∈ S_eff, ∏ j ∈ u, (a₂ j.1 * Real.log (2 ^ m : ℝ))) ≤
            ∑ u ∈ (Finset.univ : Finset (Fin d)).powerset,
              ∏ j ∈ u, (a₂ j.1 * Real.log (2 ^ m : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦
          Finset.prod_nonneg fun j _ ↦ mul_nonneg (ha₂_nn j.1) hlogN_nn
      have h2 :
          (∑ u ∈ (Finset.univ : Finset (Fin d)).powerset,
              ∏ j ∈ u, (a₂ j.1 * Real.log (2 ^ m : ℝ))) =
            ∏ j ∈ Finset.range d, (1 + a₂ j * Real.log (2 ^ m : ℝ)) := by
        rw [← Finset.prod_one_add, ← Fin.prod_univ_eq_prod_range (fun j ↦ 1 + a₂ j * Real.log _)]
      exact h1.trans_eq h2
    have hlog_le : Real.log (2 ^ m : ℝ) ≤ (2 ^ m : ℝ) ^ (δ / 2) / (δ / 2) := by
      have hp : 0 < δ / 2 := half_pos hδ
      have hsub1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN_pos (δ / 2))
      rw [Real.log_rpow hN_pos] at hsub1
      rw [le_div_iff₀ hp]; linarith
    have hfront : 2 * (6 * Real.log (2 ^ m : ℝ)) ≤ (24 / δ) * (2 ^ m : ℝ) ^ (δ / 2) := by
      calc 2 * (6 * Real.log (2 ^ m : ℝ))
          ≤ 2 * (6 * ((2 ^ m : ℝ) ^ (δ / 2) / (δ / 2))) := by gcongr
        _ = (24 / δ) * (2 ^ m : ℝ) ^ (δ / 2) := by ring
    calc (2 ^ m : ℝ) * truncQualityT (2 ^ m) d m γ w (redCBCDBD d m γ w)
        ≤ (2 ^ m : ℝ) * ∑ u ∈ S_eff, productWeight γ u *
            (2 * (6 * Real.log (2 ^ m : ℝ)) ^ (u.card + 1) /
              (2 : ℝ) ^ (m - u.sup (fun j ↦ w j.1))) := by gcongr
      _ = ∑ u ∈ S_eff, (2 ^ m : ℝ) * (productWeight γ u *
            (2 * (6 * Real.log (2 ^ m : ℝ)) ^ (u.card + 1) /
              (2 : ℝ) ^ (m - u.sup (fun j ↦ w j.1)))) := Finset.mul_sum _ _ _
      _ ≤ ∑ u ∈ S_eff, 2 * (6 * Real.log (2 ^ m : ℝ)) *
            ∏ j ∈ u, (a₂ j.1 * Real.log (2 ^ m : ℝ)) := Finset.sum_le_sum hterm_le
      _ = 2 * (6 * Real.log (2 ^ m : ℝ)) *
            ∑ u ∈ S_eff, ∏ j ∈ u, (a₂ j.1 * Real.log (2 ^ m : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ ((24 / δ) * (2 ^ m : ℝ) ^ (δ / 2)) * (C_hn * (2 ^ m : ℝ) ^ (δ / 2)) := by
            have hprod_bd := hC_hn d (2 ^ m : ℝ) hN_ge1
            have hsum_nn : 0 ≤ ∑ u ∈ S_eff, ∏ j ∈ u, (a₂ j.1 * Real.log (2 ^ m : ℝ)) :=
              Finset.sum_nonneg fun u _ ↦
                Finset.prod_nonneg fun j _ ↦ mul_nonneg (ha₂_nn j.1) hlogN_nn
            exact mul_le_mul hfront (hsum_le.trans hprod_bd) hsum_nn (by positivity)
      _ = C_pre * (2 ^ m : ℝ) ^ δ := by
            rw [show ((24 / δ) * (2 ^ m : ℝ) ^ (δ / 2)) * (C_hn * (2 ^ m : ℝ) ^ (δ / 2)) =
              ((24 / δ) * C_hn) * ((2 ^ m : ℝ) ^ (δ / 2) * (2 ^ m : ℝ) ^ (δ / 2)) by ring,
              ← Real.rpow_add hN_pos, add_halves]
  have hT_rpow :
      (truncQualityT (2 ^ m) d m γ w (redCBCDBD d m γ w)) ^ α ≤
        (1 / (2 ^ m : ℝ) ^ α) * (C_pre ^ α * (2 ^ m : ℝ) ^ (α * δ)) := by
    have hT_nn := truncQualityT_nonneg (2 ^ m) d m hγ w (redCBCDBD d m γ w)
    have hT_div : truncQualityT (2 ^ m) d m γ w (redCBCDBD d m γ w) ≤
        C_pre * (2 ^ m : ℝ) ^ δ / (2 ^ m : ℝ) := (le_div_iff₀ hN_pos).mpr (by linarith)
    calc (truncQualityT (2 ^ m) d m γ w (redCBCDBD d m γ w)) ^ α
        ≤ (C_pre * (2 ^ m : ℝ) ^ δ / (2 ^ m : ℝ)) ^ α :=
          Real.rpow_le_rpow hT_nn hT_div (by positivity)
      _ = (C_pre * (2 ^ m : ℝ) ^ δ) ^ α / (2 ^ m : ℝ) ^ α :=
          Real.div_rpow (by positivity) hN_pos.le _
      _ = (C_pre ^ α * ((2 ^ m : ℝ) ^ δ) ^ α) / (2 ^ m : ℝ) ^ α := by
          rw [Real.mul_rpow hC_pre_pos.le (by positivity)]
      _ = (1 / (2 ^ m : ℝ) ^ α) * (C_pre ^ α * (2 ^ m : ℝ) ^ (α * δ)) := by
          rw [← Real.rpow_mul hN_pos.le, mul_comm δ α]; ring
  calc worstCaseError (2 ^ m) d α (fun j ↦ (γ j) ^ α) (redCBCDBD d m γ w)
      ≤ (1 / (2 ^ m : ℝ) ^ α) * ∏' j, (1 + a₁ j) +
          (1 / (2 ^ m : ℝ) ^ α) * (C_pre ^ α * (2 ^ m : ℝ) ^ (α * δ)) := by
          linarith [htrunc, htrunc_tprod, hT_alpha, hT_rpow]
    _ = (1 / (2 ^ m : ℝ) ^ α) * (∏' j, (1 + a₁ j) + C_pre ^ α * (2 ^ m : ℝ) ^ (α * δ)) := by
          ring

/-- **Corollary 1, Part 2**: when
`∑ γ_j^{1/α} 2^{w_j} < ∞` for a fixed `α > 1`, running Algorithm 1 with weights `γ^{1/α}` yields
dimension-independent worst-case error `O(N^{-α + δ})` for `e_{N, d, α, γ}` for every `δ > 0`. -/
theorem cor_main_result_red_dbd_part2 {γ : ℕ → ℝ} (hγ : ∀ j, 0 < γ j) {w : ℕ → ℕ}
    (hw0 : w 0 = 0) (hw : Monotone w) {α : ℝ} (hα : 1 < α)
    (hsumm : Summable (fun j ↦ (γ j) ^ (1 / α) * (2 : ℝ) ^ w j)) :
    ∃ F₁ : ℝ, 0 < F₁ ∧ ∀ {δ : ℝ}, 0 < δ → ∃ F₂ : ℝ, 0 < F₂ ∧
      ∀ (d m : ℕ), 1 ≤ m →
        worstCaseError (2 ^ m) d α γ (redCBCDBD d m (fun j ↦ (γ j) ^ (1 / α)) w) ≤
          (1 / (2 ^ m : ℝ) ^ α) * (F₁ + F₂ * (2 ^ m : ℝ) ^ (α * δ)) := by
  have hγ' : ∀ j, 0 < (γ j) ^ (1 / α) := fun j ↦ Real.rpow_pos_of_pos (hγ j) (1 / α)
  have hpow_eq : (fun j ↦ ((γ j) ^ (1 / α)) ^ α) = γ := funext fun j ↦ by
    rw [← Real.rpow_mul (hγ j).le, one_div_mul_cancel (by linarith), Real.rpow_one]
  simpa only [hpow_eq] using cor_main_result_red_dbd_part1 hγ' hw0 hw hsumm hα

/-! ### 4. Weight-Summability Threshold in Subsection 5.1 -/

lemma floor_mul_logb_zero_and_monotone {p : ℝ} (hp : 0 ≤ p) :
    Int.toNat ⌊p * Real.logb 2 ((0 : ℕ) + 1 : ℝ)⌋ = 0 ∧
      Monotone (fun j : ℕ ↦ Int.toNat ⌊p * Real.logb 2 (j + 1 : ℝ)⌋) := by
  refine ⟨by simp, fun i j hij ↦ ?_⟩
  refine Int.toNat_le_toNat (Int.floor_mono (mul_le_mul_of_nonneg_left ?_ hp))
  refine Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) ?_
  exact_mod_cast Nat.add_le_add_right hij 1

/-- **Subsection 5.1**: for `γ_j = (j + 1)^(-3)` and
`w_j = ⌊p log_2(j + 1)⌋` (`p ≥ 0`), the summability condition `∑ γ_j 2^{w_j} < ∞` holds if
and only if `p < 2`. -/
theorem summable_inv_cube_mul_two_pow_floor_iff {p : ℝ} (hp : 0 ≤ p) :
    Summable (fun j : ℕ ↦ ((j + 1 : ℝ) ^ (-3 : ℝ)) *
      (2 : ℝ) ^ Int.toNat ⌊p * Real.logb 2 (j + 1 : ℝ)⌋) ↔ p < 2 := by
  let f : ℕ → ℝ := fun j ↦ ((j + 1 : ℝ) ^ (-3 : ℝ)) *
    (2 : ℝ) ^ Int.toNat ⌊p * Real.logb 2 (j + 1 : ℝ)⌋
  let g : ℕ → ℝ := fun j ↦ ((j + 1 : ℝ)) ^ (p - 3)
  have hcomp : ∀ j : ℕ, (1 / 2 : ℝ) * g j ≤ f j ∧ f j ≤ g j := by
    intro j
    have hj_pos : (0 : ℝ) < (j + 1 : ℝ) := by positivity
    have hj1 : (1 : ℝ) ≤ (j + 1 : ℝ) := by exact_mod_cast Nat.succ_pos j
    have hlog_nn : 0 ≤ p * Real.logb 2 (j + 1 : ℝ) :=
      mul_nonneg hp (Real.logb_nonneg (by norm_num) hj1)
    have hfl_nn : 0 ≤ ⌊p * Real.logb 2 (j + 1 : ℝ)⌋ := Int.floor_nonneg.mpr hlog_nn
    have htoNat : (Int.toNat ⌊p * Real.logb 2 (j + 1 : ℝ)⌋ : ℝ) =
        (⌊p * Real.logb 2 (j + 1 : ℝ)⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hfl_nn
    have hpow_eq : (2 : ℝ) ^ (p * Real.logb 2 (j + 1 : ℝ)) = (j + 1 : ℝ) ^ p := by
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hj_pos]
    have hlo : (1 / 2 : ℝ) * (j + 1 : ℝ) ^ p ≤
        (2 : ℝ) ^ Int.toNat ⌊p * Real.logb 2 (j + 1 : ℝ)⌋ := by
      have h1 : p * Real.logb 2 (j + 1 : ℝ) - 1 ≤ (⌊p * Real.logb 2 (j + 1 : ℝ)⌋ : ℝ) :=
        (Int.sub_one_lt_floor _).le
      rw [← Real.rpow_natCast (2 : ℝ), htoNat, ← hpow_eq]
      calc (1 / 2 : ℝ) * (2 : ℝ) ^ (p * Real.logb 2 (j + 1 : ℝ))
          = (2 : ℝ) ^ (p * Real.logb 2 (j + 1 : ℝ) - 1) := by
            rw [Real.rpow_sub (by norm_num), Real.rpow_one]; ring
        _ ≤ (2 : ℝ) ^ (⌊p * Real.logb 2 (j + 1 : ℝ)⌋ : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    have hhi : (2 : ℝ) ^ Int.toNat ⌊p * Real.logb 2 (j + 1 : ℝ)⌋ ≤ (j + 1 : ℝ) ^ p := by
      have h2 : (⌊p * Real.logb 2 (j + 1 : ℝ)⌋ : ℝ) ≤ p * Real.logb 2 (j + 1 : ℝ) :=
        Int.floor_le _
      rw [← Real.rpow_natCast (2 : ℝ), htoNat, ← hpow_eq]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
    have hg_eq : g j = ((j + 1 : ℝ) ^ (-3 : ℝ)) * (j + 1 : ℝ) ^ p := by
      dsimp only [g]
      rw [← Real.rpow_add hj_pos, add_comm]
      ring_nf
    refine ⟨?_, ?_⟩
    · calc (1 / 2 : ℝ) * g j
          = ((j + 1 : ℝ) ^ (-3 : ℝ)) * ((1 / 2 : ℝ) * (j + 1 : ℝ) ^ p) := by rw [hg_eq]; ring
        _ ≤ f j := by dsimp only [f]; gcongr
    · calc f j
          ≤ ((j + 1 : ℝ) ^ (-3 : ℝ)) * (j + 1 : ℝ) ^ p := by dsimp only [f]; gcongr
        _ = g j := hg_eq.symm
  have hg_iff : Summable g ↔ p < 2 := by
    have hshift : Summable g ↔ Summable (fun n : ℕ ↦ ((n : ℝ) ^ (3 - p))⁻¹) := by
      rw [← summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ (3 - p))⁻¹) 1]
      refine summable_congr fun n ↦ ?_
      dsimp only [g]
      rw [← Real.rpow_neg (by positivity)]
      push_cast
      ring_nf
    rw [hshift, Real.summable_nat_rpow_inv]
    constructor <;> intro h <;> linarith
  have hf_nn : ∀ j, 0 ≤ f j := fun j ↦ by dsimp only [f]; positivity
  have hg_nn : ∀ j, 0 ≤ g j := fun j ↦ by dsimp only [g]; positivity
  constructor
  · intro hf
    rw [← hg_iff]
    have hhalf : Summable (fun j ↦ (1 / 2 : ℝ) * g j) :=
      Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (by norm_num) (hg_nn j))
        (fun j ↦ (hcomp j).1) hf
    exact (hhalf.mul_left 2).congr fun j ↦ by ring
  · intro hp2
    exact Summable.of_nonneg_of_le hf_nn (fun j ↦ (hcomp j).2) (hg_iff.mpr hp2)

lemma not_summable_inv_cube_two :
    ¬ Summable (fun j : ℕ ↦ ((j + 1 : ℝ) ^ (-3 : ℝ)) *
      (2 : ℝ) ^ Int.toNat ⌊(2 : ℝ) * Real.logb 2 (j + 1 : ℝ)⌋) := by
  rw [summable_inv_cube_mul_two_pow_floor_iff (by norm_num)]
  norm_num

lemma not_summable_inv_cube_seven_halves :
    ¬ Summable (fun j : ℕ ↦ ((j + 1 : ℝ) ^ (-3 : ℝ)) *
      (2 : ℝ) ^ Int.toNat ⌊(7 / 2 : ℝ) * Real.logb 2 (j + 1 : ℝ)⌋) := by
  rw [summable_inv_cube_mul_two_pow_floor_iff (by norm_num)]
  norm_num

end Papers.arxiv_2211_12237
