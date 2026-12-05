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

public import Papers.arxiv_2211_12237.ReducedConstruction

/-!
# Inductive Target Bound for Reduced CBC-DBD (`arXiv:2211.12237`, Subsect. 3.3)

Formalization of Theorem 2 of Peter Kritzer and Onyekachi Osisiogu,
*"On a reduced digit-by-digit component-by-component construction of lattice point sets"*
(`arXiv:2211.12237`, `v1`, 2022-11-22), using standard Lean axioms.

## Main declarations

- `theorem_H_induction`: Theorem 2, the inductive bound
  `H_{s+1, N, γ, w}(z) ≤ (1 + γ_s log 4) H_{s, N, γ, w}(z) + γ_s (log 4) (2^m - 2^{w_s})`.

## Source correspondence

- `arXiv:2211.12237` `\label{theorem:H-induction}` (Theorem 2): `theorem_H_induction`
  (0-based coordinate `s` corresponds to 1-based `s + 1 ∈ [d*]`).

## Formalization Notes

None in Theorem 2 (the boundary case `m - w_s = 1`, where Algorithm 1's inner loop is empty and
`z_s = 1`, is verified directly alongside `2 ≤ m - w_s`).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2211_12237

/-! ### 1. Inductive Target Bound -/

private lemma sin_sq_pi_mul_odd_div_two {k : ℕ} (hk : Odd k) :
    (Real.sin (Real.pi * (k : ℝ) / 2)) ^ 2 = 1 := by
  rcases hk with ⟨q, rfl⟩
  have harg : Real.pi * ((2 * q + 1 : ℕ) : ℝ) / 2 = Real.pi / 2 + (q : ℤ) * Real.pi := by
    push_cast; ring
  rw [harg, Real.sin_add_int_mul_pi, Real.sin_pi_div_two, mul_one]
  rcases Int.even_or_odd (q : ℤ) with hq | hq <;> simp [hq.neg_one_zpow]

private lemma sum_range_pow_succ_avg {a : ℕ} (f : ℕ → ℝ) :
    (1 / (2 ^ (a + 1) : ℝ)) * ∑ k ∈ Finset.range (2 ^ (a + 1)), f k =
      ((1 / (2 ^ a : ℝ)) * ∑ q ∈ Finset.range (2 ^ a), f (2 * q) +
        (1 / (2 ^ a : ℝ)) * ∑ q ∈ Finset.range (2 ^ a), f (1 + 2 * q)) / 2 := by
  have hsplit : ∑ k ∈ Finset.range (2 ^ (a + 1)), f k =
      (∑ q ∈ Finset.range (2 ^ a), f (2 * q)) +
        ∑ q ∈ Finset.range (2 ^ a), f (1 + 2 * q) := by
    have hpow : 2 ^ (a + 1) = 2 * 2 ^ a := by ring
    rw [hpow, ← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * 2 ^ a)) Even]
    congr 1
    · symm
      refine Finset.sum_bij (fun (q : ℕ) _ ↦ 2 * q) ?_ ?_ ?_ fun _ _ ↦ rfl
      · intro q hq; rw [Finset.mem_range] at hq
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨q, by ring⟩⟩
      · intro _ _ _ _ h; omega
      · intro k hk; rw [Finset.mem_filter, Finset.mem_range] at hk
        rcases hk.2 with ⟨q, rfl⟩
        exact ⟨q, Finset.mem_range.mpr (by omega), by ring⟩
    · symm
      refine Finset.sum_bij (fun (q : ℕ) _ ↦ 1 + 2 * q) ?_ ?_ ?_ fun _ _ ↦ rfl
      · intro q hq; rw [Finset.mem_range] at hq
        rw [Finset.mem_filter, Finset.mem_range, Nat.not_even_iff_odd]
        exact ⟨by omega, ⟨q, by ring⟩⟩
      · intro _ _ _ _ h; omega
      · intro k hk; rw [Finset.mem_filter, Finset.mem_range, Nat.not_even_iff_odd] at hk
        rcases hk.2 with ⟨q, rfl⟩
        exact ⟨q, Finset.mem_range.mpr (by omega), by ring⟩
  rw [hsplit]
  have h2a_ne : (2 ^ a : ℝ) ≠ 0 := by positivity
  have hpow_r : (2 ^ (a + 1) : ℝ) = 2 * (2 ^ a : ℝ) := by ring
  rw [hpow_r]
  field_simp [h2a_ne]

private lemma redCBCDBDPartial_avg_step (m s k : ℕ) (hk1 : 1 ≤ k) {w : ℕ → ℕ}
    (hk2 : k + 1 ≤ m - w s) (γ : ℕ → ℝ) (hw : Monotone w) (hw_lt : w s < m) (z : ℕ → ℤ) :
    (1 / (2 ^ (m - w s - (k + 1)) : ℝ)) *
        ∑ z_bar ∈ Finset.range (2 ^ (m - w s - (k + 1))),
          totalTargetH m γ w (s + 1)
            (Function.update z s (redCBCDBDPartial m γ w s z (k + 1) +
              (z_bar : ℤ) * (2 : ℤ) ^ (k + 1))) ≤
      (1 / (2 ^ (m - w s - k) : ℝ)) *
        ∑ z_bar ∈ Finset.range (2 ^ (m - w s - k)),
          totalTargetH m γ w (s + 1)
            (Function.update z s (redCBCDBDPartial m γ w s z k + (z_bar : ℤ) * (2 : ℤ) ^ k)) := by
  let p := redCBCDBDPartial m γ w s z k
  have hp_odd : Odd p := odd_redCBCDBDPartial m γ w s z k
  have hk_pow_even : Even ((2 : ℤ) ^ k) :=
    ⟨(2 : ℤ) ^ (k - 1), by conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ', two_mul]⟩
  have h0_odd : Odd (p + (0 : ℤ) * (2 : ℤ) ^ k) := by simpa using hp_odd
  have h1_odd : Odd (p + (1 : ℤ) * (2 : ℤ) ^ k) := by
    simpa using hp_odd.add_even hk_pow_even
  let bit : ℤ :=
    if qualityFunc m γ w s (k + 1) z p ≤
        qualityFunc m γ w s (k + 1) z (p + (2 : ℤ) ^ k) then
      0
    else 1
  have hp_succ : redCBCDBDPartial m γ w s z (k + 1) = p + bit * (2 : ℤ) ^ k :=
    redCBCDBDPartial_succ m γ w s z hk1
  have hbit_odd : Odd (p + bit * (2 : ℤ) ^ k) := by
    dsimp only [bit]; split_ifs <;> assumption
  have hq0 : qualityFunc m γ w s (k + 1) z (p + bit * (2 : ℤ) ^ k) ≤
      qualityFunc m γ w s (k + 1) z (p + (0 : ℤ) * (2 : ℤ) ^ k) := by
    dsimp only [bit]; split_ifs with hle
    · simp
    · simp only [zero_mul, add_zero]
      simpa using le_of_not_ge hle
  have hq1 : qualityFunc m γ w s (k + 1) z (p + bit * (2 : ℤ) ^ k) ≤
      qualityFunc m γ w s (k + 1) z (p + (1 : ℤ) * (2 : ℤ) ^ k) := by
    dsimp only [bit]; split_ifs with hle
    · simpa using hle
    · simp
  have havg0 := (qualityFunc_le_iff_avg_totalTargetH_le m s (k + 1) γ (by omega) hk2 hw hw_lt
    z p bit 0 hbit_odd h0_odd).mp hq0
  have havg1 := (qualityFunc_le_iff_avg_totalTargetH_le m s (k + 1) γ (by omega) hk2 hw hw_lt
    z p bit 1 hbit_odd h1_odd).mp hq1
  simp only [Nat.add_sub_cancel] at havg0 havg1
  have havg_eq :
      (1 / (2 ^ (m - w s - k) : ℝ)) *
          ∑ z_bar ∈ Finset.range (2 ^ (m - w s - k)),
            totalTargetH m γ w (s + 1)
              (Function.update z s (p + (z_bar : ℤ) * (2 : ℤ) ^ k)) =
        ((1 / (2 ^ (m - w s - (k + 1)) : ℝ)) *
            ∑ q ∈ Finset.range (2 ^ (m - w s - (k + 1))),
              totalTargetH m γ w (s + 1)
                (Function.update z s (p + (0 : ℤ) * (2 : ℤ) ^ k +
                  (q : ℤ) * (2 : ℤ) ^ (k + 1))) +
          (1 / (2 ^ (m - w s - (k + 1)) : ℝ)) *
            ∑ q ∈ Finset.range (2 ^ (m - w s - (k + 1))),
              totalTargetH m γ w (s + 1)
                (Function.update z s (p + (1 : ℤ) * (2 : ℤ) ^ k +
                  (q : ℤ) * (2 : ℤ) ^ (k + 1)))) / 2 := by
    have hsub_eq : m - w s - k = (m - w s - (k + 1)) + 1 := by omega
    rw [hsub_eq, sum_range_pow_succ_avg]
    have heq0 (q : ℕ) :
        totalTargetH m γ w (s + 1) (Function.update z s (p + ((2 * q : ℕ) : ℤ) * (2 : ℤ) ^ k)) =
          totalTargetH m γ w (s + 1) (Function.update z s
            (p + (0 : ℤ) * (2 : ℤ) ^ k + (q : ℤ) * (2 : ℤ) ^ (k + 1))) :=
      congrArg (totalTargetH m γ w (s + 1))
        (congrArg (Function.update z s) (by push_cast; ring))
    have heq1 (q : ℕ) :
        totalTargetH m γ w (s + 1)
            (Function.update z s (p + ((1 + 2 * q : ℕ) : ℤ) * (2 : ℤ) ^ k)) =
          totalTargetH m γ w (s + 1) (Function.update z s
            (p + (1 : ℤ) * (2 : ℤ) ^ k + (q : ℤ) * (2 : ℤ) ^ (k + 1))) :=
      congrArg (totalTargetH m γ w (s + 1))
        (congrArg (Function.update z s) (by push_cast; ring))
    simp_rw [heq0, heq1]
  rw [hp_succ]
  rw [havg_eq]
  linarith

/-- **Theorem 2**: inductive bound on `H_{s+1, N, γ, w}` along
the generating vector constructed by Algorithm 1 for 0-based coordinate
`s` with `w s < m`. -/
theorem theorem_H_induction (m s : ℕ) {γ : ℕ → ℝ} (hγ : ∀ j, 0 < γ j)
    {w : ℕ → ℕ} (hw0 : w 0 = 0) (hw : Monotone w) (hw_lt : w s < m) :
    totalTargetH m γ w (s + 1) (redCBCDBDCoeff m γ w) ≤
      (1 + γ s * Real.log 4) * totalTargetH m γ w s (redCBCDBDCoeff m γ w) +
        γ s * Real.log 4 * ((2 ^ m : ℝ) - (2 ^ w s : ℝ)) := by
  let z := redCBCDBDCoeff m γ w
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hs_nn : 0 ≤ totalTargetH m γ w s z :=
    totalTargetH_nonneg m (fun j ↦ (hγ j).le) w s z
  have h2ws_le : (2 ^ w s : ℝ) ≤ (2 ^ m : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) hw_lt.le
  rcases eq_or_ne s 0 with rfl | hs_pos
  · have h0 : totalTargetH m γ w 0 z = 0 := totalTargetH_zero m γ w z
    have h1 := totalTargetH_one_eq m γ hw0 z (redCBCDBDCoeff_zero m γ w)
    rw [h0, h1, mul_zero, zero_add, hw0]
    simp only [pow_zero]
    have hdiff : 0 ≤ γ 0 * (m : ℝ) * Real.log 4 :=
      mul_nonneg (mul_nonneg (hγ 0).le (Nat.cast_nonneg m)) hlog4_pos.le
    linarith
  · have hs_succ : ∃ s', s = s' + 1 := Nat.exists_eq_succ_of_ne_zero hs_pos
    rcases eq_or_lt_of_le (by omega : 1 ≤ m - w s) with hmw1 | hmw2
    · have hzs1 : z s = 1 := by
        rcases hs_succ with ⟨s', rfl⟩
        dsimp only [z]
        rw [redCBCDBDCoeff_succ, ite_eq_left_iff.mpr fun h ↦ absurd hw_lt h, ← hmw1,
          redCBCDBDPartial_one]
      have hs_lt_s1 : ∀ j < s + 1, w j < m := fun j hj ↦
        lt_of_le_of_lt (hw (Nat.le_of_lt_succ hj)) hw_lt
      have hs_lt_s : ∀ j < s, w j < m := fun j hj ↦ hs_lt_s1 j (by omega)
      have heq_step : totalTargetH m γ w (s + 1) z = totalTargetH m γ w s z := by
        rw [totalTargetH_eq_sum_lt m γ hw hs_lt_s1, Finset.sum_range_succ,
          ← totalTargetH_eq_sum_lt m γ hw hs_lt_s]
        have htail0 :
            (∑ k ∈ (Finset.range (2 ^ m)).filter (fun k ↦ ¬ (2 ^ (m - w s) ∣ k)),
              ∑ u ∈ ((Finset.univ : Finset (Fin (s + 1))).powerset.erase ∅).filter
                  (fun u ↦ ⟨s, Nat.lt_succ_self s⟩ ∈ u),
                productWeight γ u *
                  ∏ j ∈ u, Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * (k : ℝ) /
                    (2 ^ (m - w j.1) : ℝ))) ^ 2)⁻¹) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun u hu ↦ ?_
          have hndvd := (Finset.mem_filter.mp hk).2
          rw [← hmw1, pow_one] at hndvd
          have hk_odd : Odd k := Nat.not_even_iff_odd.mp fun he ↦ hndvd (even_iff_two_dvd.mp he)
          have hs_mem : ⟨s, Nat.lt_succ_self s⟩ ∈ u := (Finset.mem_filter.mp hu).2
          have hfac0 : Real.log ((Real.sin (Real.pi * (z s : ℝ) * (k : ℝ) /
              (2 ^ (m - w s) : ℝ))) ^ 2)⁻¹ = 0 := by
            rw [hzs1, ← hmw1, pow_one]
            simp only [Int.cast_one, mul_one]
            rw [sin_sq_pi_mul_odd_div_two hk_odd]
            simp
          rw [← Finset.mul_prod_erase u _ hs_mem, hfac0, zero_mul, mul_zero]
        rw [htail0, add_zero]
      dsimp only [z] at heq_step hs_nn ⊢
      have h1_nn : 0 ≤ γ s * Real.log 4 * totalTargetH m γ w s (redCBCDBDCoeff m γ w) :=
        mul_nonneg (mul_nonneg (hγ s).le hlog4_pos.le) hs_nn
      have h2_nn : 0 ≤ γ s * Real.log 4 * ((2 ^ m : ℝ) - (2 ^ w s : ℝ)) :=
        mul_nonneg (mul_nonneg (hγ s).le hlog4_pos.le) (sub_nonneg.mpr h2ws_le)
      rw [heq_step]
      linarith
    · have hzs_eq : z s = redCBCDBDPartial m γ w s z (m - w s) := by
        rcases hs_succ with ⟨s', rfl⟩
        dsimp only [z]
        rw [redCBCDBDCoeff_succ, ite_eq_left_iff.mpr fun h ↦ absurd hw_lt h]
      let avgH (v : ℕ) : ℝ :=
        (1 / (2 ^ (m - w s - v) : ℝ)) *
          ∑ z_bar ∈ Finset.range (2 ^ (m - w s - v)),
            totalTargetH m γ w (s + 1)
              (Function.update z s (redCBCDBDPartial m γ w s z v +
                (z_bar : ℤ) * (2 : ℤ) ^ v))
      have havg_top : totalTargetH m γ w (s + 1) z = avgH (m - w s) := by
        symm
        dsimp only [avgH]
        simp only [Nat.sub_self, pow_zero, div_one, one_mul, Finset.range_one,
          Finset.sum_singleton, Nat.cast_zero, zero_mul, add_zero, ← hzs_eq,
          Function.update_eq_self]
      have havg_chain : ∀ k : ℕ, 1 ≤ k → k ≤ m - w s → avgH k ≤ avgH 1 := by
        intro k hk1 hkle
        induction k, hk1 using Nat.le_induction with
        | base => exact le_rfl
        | succ k hk_ge ih =>
          have hstep := redCBCDBDPartial_avg_step m s k hk_ge hkle γ hw hw_lt z
          exact hstep.trans (ih (by omega))
      have hle_avg1 : totalTargetH m γ w (s + 1) z ≤ avgH 1 :=
        havg_top.trans_le (havg_chain (m - w s) (by omega) le_rfl)
      have havg1_eq :
          avgH 1 =
            (1 / (2 ^ (m - w s - 1) : ℝ)) *
              ∑ z_bar ∈ Finset.range (2 ^ (m - w s - 1)),
                totalTargetH m γ w (s + 1)
                  (Function.update z s ((0 : ℤ) + (1 : ℤ) * (2 : ℤ) ^ (1 - 1) +
                    (z_bar : ℤ) * (2 : ℤ) ^ 1)) := by
        dsimp only [avgH]
        simp [redCBCDBDPartial_one]
      rw [havg1_eq, avg_sum m s 1 γ le_rfl (by omega) hw hw_lt z 0 1
        (by simp : Odd ((0 : ℤ) + (1 : ℤ) * (2 : ℤ) ^ (1 - 1)))] at hle_avg1
      have hmain0 :
          (∑ t ∈ Finset.Icc 1 (m - w s),
            (1 / (2 ^ (t - 1) : ℝ)) *
              ∑ ℓ ∈ Finset.range (2 ^ w s),
                ∑ k ∈ (Finset.Icc (ℓ * 2 ^ t + 1) ((ℓ + 1) * 2 ^ t - 1)).filter Odd,
                  ∑ u ∈ ((Finset.univ : Finset (Fin (s + 1))).powerset.erase ∅).filter
                      (fun u ↦ ⟨s, Nat.lt_succ_self s⟩ ∈ u),
                    productWeight γ u *
                      Real.log ((Real.sin (Real.pi * (k : ℝ) *
                        (((0 : ℤ) + (1 : ℤ) * (2 : ℤ) ^ (1 - 1) : ℤ) : ℝ) /
                        (2 ^ 1 : ℝ))) ^ 2)⁻¹ *
                      ∏ j ∈ u.erase ⟨s, Nat.lt_succ_self s⟩,
                        Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * ((k : ℝ) / (2 ^ t : ℝ)) *
                          ((2 ^ (m - w s) : ℝ) / (2 ^ (m - w j.1) : ℝ)))) ^ 2)⁻¹) = 0 := by
        refine Finset.sum_eq_zero fun t _ ↦ mul_eq_zero_of_right _ ?_
        refine Finset.sum_eq_zero fun ℓ _ ↦ Finset.sum_eq_zero fun k hk ↦ ?_
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        have hk_odd : Odd k := (Finset.mem_filter.mp hk).2
        have harg : ((0 : ℤ) + (1 : ℤ) * (2 : ℤ) ^ (1 - 1) : ℤ) = 1 := by norm_num
        rw [harg, Int.cast_one, mul_one, pow_one, sin_sq_pi_mul_odd_div_two hk_odd]
        simp
      rw [hmain0, zero_add, tailTermS_def] at hle_avg1
      have hs_lt_s : ∀ j < s, w j < m := fun j hj ↦
        lt_of_le_of_lt (hw hj.le) hw_lt
      have hterm1 :
          (∑ r ∈ Finset.range s,
            ∑ k ∈ (Finset.range (2 ^ m)).filter (fun k ↦ ¬ (2 ^ (m - w r) ∣ k)),
              ∑ u ∈ ((Finset.univ : Finset (Fin (r + 1))).powerset.erase ∅).filter
                  (fun u ↦ ⟨r, Nat.lt_succ_self r⟩ ∈ u),
                productWeight γ u *
                  ∏ j ∈ u, Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * (k : ℝ) /
                    (2 ^ (m - w j.1) : ℝ))) ^ 2)⁻¹) =
            totalTargetH m γ w s z :=
        (totalTargetH_eq_sum_lt m γ hw hs_lt_s z).symm
      have hterm2 :
          (∑ ℓ ∈ Finset.range (2 ^ w s),
            ∑ t ∈ Finset.Icc (1 : ℕ) (1 - 1),
              ∑ k ∈ (Finset.Icc (ℓ * 2 ^ t + 1) ((ℓ + 1) * 2 ^ t - 1)).filter Odd,
                ∑ u ∈ ((Finset.univ : Finset (Fin (s + 1))).powerset.erase ∅).filter
                    (fun u ↦ ⟨s, Nat.lt_succ_self s⟩ ∈ u),
                  productWeight γ u *
                    (∏ j ∈ u.erase ⟨s, Nat.lt_succ_self s⟩,
                      Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * ((k : ℝ) / (2 ^ t : ℝ)) *
                        ((2 ^ (m - w s) : ℝ) / (2 ^ (m - w j.1) : ℝ)))) ^ 2)⁻¹) *
                    Real.log ((Real.sin (Real.pi * ((0 : ℤ) : ℝ) * (k : ℝ) /
                      (2 ^ t : ℝ))) ^ 2)⁻¹) = 0 := by
        simp
      let sFin : Fin (s + 1) := ⟨s, Nat.lt_succ_self s⟩
      have hterm3_bound :
          (∑ ℓ ∈ Finset.range (2 ^ w s),
            ∑ t ∈ Finset.Icc 1 (m - w s),
              (((2 : ℝ) ^ (t - 1) - 1) / (2 : ℝ) ^ (t - 1)) * Real.log 4 *
                ∑ k ∈ (Finset.Icc (ℓ * 2 ^ t + 1) ((ℓ + 1) * 2 ^ t - 1)).filter Odd,
                  ∑ u ∈ ((Finset.univ : Finset (Fin (s + 1))).powerset.erase ∅).filter
                      (fun u ↦ sFin ∈ u),
                    productWeight γ u *
                      ∏ j ∈ u.erase sFin,
                        Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * ((k : ℝ) / (2 ^ t : ℝ)) *
                          ((2 ^ (m - w s) : ℝ) / (2 ^ (m - w j.1) : ℝ)))) ^ 2)⁻¹) ≤
            γ s * Real.log 4 * ((2 ^ m : ℝ) - (2 ^ w s : ℝ) + totalTargetH m γ w s z) := by
        let innerFn (u : Finset (Fin (s + 1))) (q : ℝ) : ℝ :=
          productWeight γ u *
            ∏ j ∈ u.erase sFin,
              Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * q *
                ((2 ^ (m - w s) : ℝ) / (2 ^ (m - w j.1) : ℝ)))) ^ 2)⁻¹
        have hdrop :
            (∑ ℓ ∈ Finset.range (2 ^ w s),
              ∑ t ∈ Finset.Icc 1 (m - w s),
                (((2 : ℝ) ^ (t - 1) - 1) / (2 : ℝ) ^ (t - 1)) * Real.log 4 *
                  ∑ k ∈ (Finset.Icc (ℓ * 2 ^ t + 1) ((ℓ + 1) * 2 ^ t - 1)).filter Odd,
                    ∑ u ∈ ((Finset.univ : Finset (Fin (s + 1))).powerset.erase ∅).filter
                        (fun u ↦ sFin ∈ u), innerFn u ((k : ℝ) / (2 ^ t : ℝ))) ≤
              Real.log 4 *
                ∑ ℓ ∈ Finset.range (2 ^ w s),
                  ∑ t ∈ Finset.Icc 1 (m - w s),
                    ∑ k ∈ (Finset.Icc (ℓ * 2 ^ t + 1) ((ℓ + 1) * 2 ^ t - 1)).filter Odd,
                      ∑ u ∈ ((Finset.univ : Finset (Fin (s + 1))).powerset.erase ∅).filter
                          (fun u ↦ sFin ∈ u), innerFn u ((k : ℝ) / (2 ^ t : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun ℓ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun t _ ↦ ?_
          have hcoeff :
              (((2 : ℝ) ^ (t - 1) - 1) / (2 : ℝ) ^ (t - 1)) * Real.log 4 ≤ Real.log 4 := by
            have hfrac : ((2 : ℝ) ^ (t - 1) - 1) / (2 : ℝ) ^ (t - 1) ≤ 1 := by
              have hden : (0 : ℝ) < (2 : ℝ) ^ (t - 1) := by positivity
              rw [div_le_one hden]
              linarith
            nlinarith
          have hsum_nn :
              0 ≤ ∑ k ∈ (Finset.Icc (ℓ * 2 ^ t + 1) ((ℓ + 1) * 2 ^ t - 1)).filter Odd,
                ∑ u ∈ ((Finset.univ : Finset (Fin (s + 1))).powerset.erase ∅).filter
                    (fun u ↦ sFin ∈ u), innerFn u ((k : ℝ) / (2 ^ t : ℝ)) :=
            Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun u _ ↦
              mul_nonneg (productWeight_nonneg (fun j ↦ (hγ j).le) u)
                (Finset.prod_nonneg fun j _ ↦ log_inv_sin_sq_nonneg _)
          exact mul_le_mul_of_nonneg_right hcoeff hsum_nn
        have hcollapse :
            (∑ ℓ ∈ Finset.range (2 ^ w s),
              ∑ t ∈ Finset.Icc 1 (m - w s),
                ∑ k ∈ (Finset.Icc (ℓ * 2 ^ t + 1) ((ℓ + 1) * 2 ^ t - 1)).filter Odd,
                  ∑ u ∈ ((Finset.univ : Finset (Fin (s + 1))).powerset.erase ∅).filter
                      (fun u ↦ sFin ∈ u), innerFn u ((k : ℝ) / (2 ^ t : ℝ))) =
              γ s * ∑ u ∈ ((Finset.univ : Finset (Fin (s + 1))).powerset.erase ∅).filter
                  (fun u ↦ sFin ∈ u),
                ∑ k ∈ (Finset.range (2 ^ m)).filter (fun k ↦ ¬ (2 ^ (m - w s) ∣ k)),
                  productWeight γ (u.erase sFin) *
                    ∏ j ∈ u.erase sFin,
                      Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * (k : ℝ) /
                        (2 ^ (m - w j.1) : ℝ))) ^ 2)⁻¹ := by
          have h2mws_ne : (2 ^ (m - w s) : ℝ) ≠ 0 := by positivity
          calc ∑ ℓ ∈ Finset.range (2 ^ w s),
                  ∑ t ∈ Finset.Icc 1 (m - w s),
                    ∑ k ∈ (Finset.Icc (ℓ * 2 ^ t + 1) ((ℓ + 1) * 2 ^ t - 1)).filter Odd,
                      ∑ u ∈ ((Finset.univ : Finset (Fin (s + 1))).powerset.erase ∅).filter
                          (fun u ↦ sFin ∈ u), innerFn u ((k : ℝ) / (2 ^ t : ℝ))
              = ∑ ℓ ∈ Finset.range (2 ^ w s),
                  ∑ k ∈ Finset.Icc (ℓ * 2 ^ (m - w s) + 1) ((ℓ + 1) * 2 ^ (m - w s) - 1),
                    ∑ u ∈ ((Finset.univ : Finset (Fin (s + 1))).powerset.erase ∅).filter
                        (fun u ↦ sFin ∈ u), innerFn u ((k : ℝ) / (2 ^ (m - w s) : ℝ)) := by
                  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
                  exact (QMC.sum_Icc_dyadic_block_eq_sum_odd
                    (fun q ↦ ∑ u ∈ ((Finset.univ : Finset (Fin (s + 1))).powerset.erase ∅).filter
                      (fun u ↦ sFin ∈ u), innerFn u q) ℓ (m - w s)).symm
            _ = ∑ k ∈ (Finset.range (2 ^ m)).filter (fun k ↦ ¬ (2 ^ (m - w s) ∣ k)),
                  ∑ u ∈ ((Finset.univ : Finset (Fin (s + 1))).powerset.erase ∅).filter
                      (fun u ↦ sFin ∈ u), innerFn u ((k : ℝ) / (2 ^ (m - w s) : ℝ)) :=
                  sum_range_blocks_eq_sum_filter_not_dvd hw_lt.le _
            _ = ∑ u ∈ ((Finset.univ : Finset (Fin (s + 1))).powerset.erase ∅).filter
                    (fun u ↦ sFin ∈ u),
                  ∑ k ∈ (Finset.range (2 ^ m)).filter (fun k ↦ ¬ (2 ^ (m - w s) ∣ k)),
                    innerFn u ((k : ℝ) / (2 ^ (m - w s) : ℝ)) := Finset.sum_comm
            _ = γ s * ∑ u ∈ ((Finset.univ : Finset (Fin (s + 1))).powerset.erase ∅).filter
                    (fun u ↦ sFin ∈ u),
                  ∑ k ∈ (Finset.range (2 ^ m)).filter (fun k ↦ ¬ (2 ^ (m - w s) ∣ k)),
                    productWeight γ (u.erase sFin) *
                      ∏ j ∈ u.erase sFin,
                        Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * (k : ℝ) /
                          (2 ^ (m - w j.1) : ℝ))) ^ 2)⁻¹ := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun u hu ↦ ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k _ ↦ ?_
                  have hs_mem : sFin ∈ u := (Finset.mem_filter.mp hu).2
                  have hpw : productWeight γ u = γ s * productWeight γ (u.erase sFin) := by
                    rw [productWeight_def, productWeight_def, ← Finset.mul_prod_erase u _ hs_mem]
                  dsimp only [innerFn]
                  rw [hpw, mul_assoc]
                  congr 2
                  refine Finset.prod_congr rfl fun j _ ↦ ?_
                  congr 3
                  field_simp [h2mws_ne]
        let S_sub := ((Finset.univ : Finset (Fin (s + 1))).powerset.erase ∅).filter
          (fun u ↦ sFin ∈ u)
        have hs_mem_S : {sFin} ∈ S_sub :=
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨Finset.singleton_ne_empty _,
            Finset.mem_powerset.mpr (Finset.subset_univ _)⟩, Finset.mem_singleton_self _⟩
        have hcard_Ps :
            (((Finset.range (2 ^ m)).filter (fun k ↦ ¬ (2 ^ (m - w s) ∣ k))).card : ℝ) =
              (2 ^ m : ℝ) - (2 ^ w s : ℝ) := by
          have hcard_nat :
              ((Finset.range (2 ^ m)).filter (fun k ↦ ¬ (2 ^ (m - w s) ∣ k))).card =
                2 ^ m - 2 ^ w s := by
            have h1 := (sum_range_blocks_eq_sum_filter_not_dvd hw_lt.le (fun _ ↦ (1 : ℕ))).symm
            simp only [Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc] at h1
            have hsub_len :
                ∀ t : ℕ, (t + 1) * 2 ^ (m - w s) - 1 + 1 - (t * 2 ^ (m - w s) + 1) =
                  2 ^ (m - w s) - 1 := fun t ↦ by
              have hpos : 1 ≤ 2 ^ (m - w s) := Nat.one_le_two_pow
              have hmul : (t + 1) * 2 ^ (m - w s) = t * 2 ^ (m - w s) + 2 ^ (m - w s) := by
                ring
              omega
            have hsum_blk :
                ∑ t ∈ Finset.range (2 ^ w s),
                    ((t + 1) * 2 ^ (m - w s) - 1 + 1 - (t * 2 ^ (m - w s) + 1)) =
                  2 ^ w s * (2 ^ (m - w s) - 1) := by
              rw [Finset.sum_congr rfl fun t _ ↦ hsub_len t, Finset.sum_const,
                Finset.card_range, smul_eq_mul]
            rw [h1, hsum_blk, Nat.mul_sub_left_distrib, mul_one, ← pow_add,
              Nat.add_sub_cancel' hw_lt.le]
          rw [hcard_nat, Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) hw_lt.le)]
          push_cast; rfl
        have hsingleton_term :
            (∑ k ∈ (Finset.range (2 ^ m)).filter (fun k ↦ ¬ (2 ^ (m - w s) ∣ k)),
              productWeight γ (({sFin} : Finset (Fin (s + 1))).erase sFin) *
                ∏ j ∈ ({sFin} : Finset (Fin (s + 1))).erase sFin,
                  Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * (k : ℝ) /
                    (2 ^ (m - w j.1) : ℝ))) ^ 2)⁻¹) =
              (2 ^ m : ℝ) - (2 ^ w s : ℝ) := by
          simp [Finset.erase_singleton, hcard_Ps]
        have hother_terms :
            (∑ u ∈ S_sub.erase {sFin},
              ∑ k ∈ (Finset.range (2 ^ m)).filter (fun k ↦ ¬ (2 ^ (m - w s) ∣ k)),
                productWeight γ (u.erase sFin) *
                  ∏ j ∈ u.erase sFin,
                    Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * (k : ℝ) /
                      (2 ^ (m - w j.1) : ℝ))) ^ 2)⁻¹) ≤
              totalTargetH m γ w s z := by
          have hs_nmem (u' : Finset (Fin s)) : sFin ∉ u'.map Fin.castSuccEmb := by
            simp only [sFin, Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
            intro x _ hx
            exact Nat.ne_of_lt x.2 (congrArg Fin.val hx)
          have hbij :
              (∑ u ∈ S_sub.erase {sFin},
                ∑ k ∈ (Finset.range (2 ^ m)).filter (fun k ↦ ¬ (2 ^ (m - w s) ∣ k)),
                  productWeight γ (u.erase sFin) *
                    ∏ j ∈ u.erase sFin,
                      Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * (k : ℝ) /
                        (2 ^ (m - w j.1) : ℝ))) ^ 2)⁻¹) =
              ∑ u' ∈ (Finset.univ : Finset (Fin s)).powerset.erase ∅,
                productWeight γ u' *
                  ∑ k ∈ (Finset.range (2 ^ m)).filter (fun k ↦ ¬ (2 ^ (m - w s) ∣ k)),
                    ∏ j ∈ u',
                      Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * (k : ℝ) /
                        (2 ^ (m - w j.1) : ℝ))) ^ 2)⁻¹ := by
            refine (Finset.sum_bij (fun (u' : Finset (Fin s)) _ ↦
                insert sFin (u'.map Fin.castSuccEmb)) ?_ ?_ ?_ ?_).symm
            · intro u' hu'
              have hu'_ne : u' ≠ ∅ := Finset.ne_of_mem_erase hu'
              have hne_sing : insert sFin (u'.map Fin.castSuccEmb) ≠ {sFin} := by
                rcases Finset.nonempty_iff_ne_empty.mpr hu'_ne with ⟨a, ha⟩
                intro heq
                have ha_mem : Fin.castSucc a ∈ insert sFin (u'.map Fin.castSuccEmb) :=
                  Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
                rw [heq, Finset.mem_singleton] at ha_mem
                exact Nat.ne_of_lt a.2 (congrArg Fin.val ha_mem)
              exact Finset.mem_erase.mpr ⟨hne_sing, Finset.mem_filter.mpr
                ⟨Finset.mem_erase.mpr ⟨Finset.insert_ne_empty _ _,
                  Finset.mem_powerset.mpr (Finset.subset_univ _)⟩,
                  Finset.mem_insert_self _ _⟩⟩
            · intro u₁ _ u₂ _ heq
              have hs1 := hs_nmem u₁
              have hs2 := hs_nmem u₂
              have hmap : u₁.map Fin.castSuccEmb = u₂.map Fin.castSuccEmb := by
                have h1 := congrArg (fun S : Finset (Fin (s + 1)) ↦ S.erase sFin) heq
                simpa [Finset.erase_insert hs1, Finset.erase_insert hs2] using h1
              exact Finset.map_injective Fin.castSuccEmb hmap
            · intro u hu
              rw [Finset.mem_erase, Finset.mem_filter] at hu
              rcases hu with ⟨hne_sing, _, hs_mem⟩
              let u' : Finset (Fin s) :=
                (u.erase sFin).attach.image fun j ↦ ⟨j.1.1, by
                  have hj_lt : j.1.1 < s + 1 := j.1.2
                  have hne : j.1 ≠ sFin := (Finset.mem_erase.mp j.2).1
                  have hne_val : j.1.1 ≠ s := fun h ↦ hne (Fin.ext h)
                  omega⟩
              have hu'_ne : u' ≠ ∅ := by
                intro h0
                apply hne_sing
                ext j
                rw [Finset.mem_singleton]
                constructor
                · intro hj
                  by_contra hne
                  have hj_lt : j.1 < s + 1 := j.2
                  have hne_val : j.1 ≠ s := fun h ↦ hne (Fin.ext h)
                  have hj_er : j ∈ u.erase sFin := Finset.mem_erase.mpr ⟨hne, hj⟩
                  have hj_u' : (⟨j.1, by omega⟩ : Fin s) ∈ u' :=
                    Finset.mem_image.mpr ⟨⟨j, hj_er⟩, Finset.mem_attach _ _, rfl⟩
                  rw [h0] at hj_u'
                  exact Finset.notMem_empty _ hj_u'
                · rintro rfl; exact hs_mem
              refine ⟨u', Finset.mem_erase.mpr
                ⟨hu'_ne, Finset.mem_powerset.mpr (Finset.subset_univ _)⟩, ?_⟩
              ext ⟨j, hj⟩
              simp only [u', Finset.mem_insert, Finset.mem_map, Finset.mem_image,
                Finset.mem_attach, Fin.castSuccEmb_apply, true_and]
              constructor
              · rintro (hjs | ⟨a, ⟨b, rfl⟩, hab⟩)
                · have : (⟨j, hj⟩ : Fin (s + 1)) = sFin := hjs
                  simpa [this] using hs_mem
                · have hne : b.1 ≠ sFin := (Finset.mem_erase.mp b.2).1
                  have hb_lt : b.1.1 < s + 1 := b.1.2
                  have hne_val : b.1.1 ≠ s := fun h ↦ hne (Fin.ext h)
                  have heq : (⟨b.1.1, by omega⟩ : Fin s).castSucc = ⟨j, hj⟩ := hab
                  have hval : b.1 = ⟨j, hj⟩ := by ext; exact congrArg Fin.val heq
                  exact hval ▸ Finset.mem_of_mem_erase b.2
              · intro hju
                by_cases hjs : j = s
                · left; ext; exact hjs
                · right
                  have hne : (⟨j, hj⟩ : Fin (s + 1)) ≠ sFin := fun h ↦ hjs (congrArg Fin.val h)
                  have hj_er : (⟨j, hj⟩ : Fin (s + 1)) ∈ u.erase sFin :=
                    Finset.mem_erase.mpr ⟨hne, hju⟩
                  exact ⟨⟨j, by omega⟩, ⟨⟨⟨j, hj⟩, hj_er⟩, rfl⟩, by ext; rfl⟩
            · intro u' _
              have her : (insert sFin (u'.map Fin.castSuccEmb)).erase sFin =
                  u'.map Fin.castSuccEmb := Finset.erase_insert (hs_nmem u')
              have hpw : productWeight γ (u'.map Fin.castSuccEmb) = productWeight γ u' := by
                rw [productWeight_def, productWeight_def, Finset.prod_map]; rfl
              rw [her, hpw, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              congr 1; rw [Finset.prod_map]; rfl
          rw [hbij, totalTargetH_def]
          refine Finset.sum_le_sum fun u' hu' ↦ ?_
          have hu'_ne : u'.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hu')
          have hu'_lt : ∀ j ∈ u', w j.1 ≤ m := fun j _ ↦ (hs_lt_s j.1 j.2).le
          rw [targetBlockSumH_eq_sum_filter_not_dvd w (fun j : Fin s ↦ z j.1) hu'_lt]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
            (productWeight_nonneg (fun j ↦ (hγ j).le) u')
          · intro k hk
            rw [Finset.mem_filter] at hk ⊢
            refine ⟨hk.1, fun hdvd ↦ hk.2 ?_⟩
            have hsup_le : u'.sup (fun j ↦ w j.1) ≤ w s :=
              Finset.sup_le fun j _ ↦ hw j.2.le
            exact dvd_trans (Nat.pow_dvd_pow 2 (Nat.sub_le_sub_left hsup_le m)) hdvd
          · intro k _ _
            exact Finset.prod_nonneg fun j _ ↦ log_inv_sin_sq_nonneg _
        have hsum_split :
            (∑ u ∈ S_sub,
              ∑ k ∈ (Finset.range (2 ^ m)).filter (fun k ↦ ¬ (2 ^ (m - w s) ∣ k)),
                productWeight γ (u.erase sFin) *
                  ∏ j ∈ u.erase sFin,
                    Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * (k : ℝ) /
                      (2 ^ (m - w j.1) : ℝ))) ^ 2)⁻¹) ≤
              ((2 ^ m : ℝ) - (2 ^ w s : ℝ)) + totalTargetH m γ w s z := by
          rw [← Finset.add_sum_erase S_sub _ hs_mem_S, hsingleton_term]
          linarith [hother_terms]
        calc ∑ ℓ ∈ Finset.range (2 ^ w s),
                ∑ t ∈ Finset.Icc 1 (m - w s),
                  (((2 : ℝ) ^ (t - 1) - 1) / (2 : ℝ) ^ (t - 1)) * Real.log 4 *
                    ∑ k ∈ (Finset.Icc (ℓ * 2 ^ t + 1) ((ℓ + 1) * 2 ^ t - 1)).filter Odd,
                      ∑ u ∈ S_sub, innerFn u ((k : ℝ) / (2 ^ t : ℝ))
            ≤ Real.log 4 * (γ s * ∑ u ∈ S_sub,
                ∑ k ∈ (Finset.range (2 ^ m)).filter (fun k ↦ ¬ (2 ^ (m - w s) ∣ k)),
                  productWeight γ (u.erase sFin) *
                    ∏ j ∈ u.erase sFin,
                      Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * (k : ℝ) /
                        (2 ^ (m - w j.1) : ℝ))) ^ 2)⁻¹) := by
                rw [← hcollapse]; exact hdrop
          _ ≤ Real.log 4 * (γ s * ((2 ^ m : ℝ) - (2 ^ w s : ℝ) + totalTargetH m γ w s z)) := by
                have hγs_nn : 0 ≤ γ s := (hγ s).le
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hsum_split hγs_nn) hlog4_pos.le
          _ = γ s * Real.log 4 * ((2 ^ m : ℝ) - (2 ^ w s : ℝ) + totalTargetH m γ w s z) := by
                ring
      rw [hterm1, hterm2, add_zero] at hle_avg1
      linarith [hle_avg1, hterm3_bound]

end Papers.arxiv_2211_12237
