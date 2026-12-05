module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dazhao Tang, "A conjecture of Baruah and
   Begum on the smallest parts function of restricted overpartitions", arXiv:2201.01642,
   https://arxiv.org/abs/2201.01642, DOI: https://doi.org/10.1007/s11139-022-00600-5. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_01642.ModularRelations
public import Papers.arxiv_2201_01642.ModularEquationCH

/-!
# Verified Counterexamples for Source Typographical Discrepancies (`arXiv:2201.01642v1`)

This module records compiling counterexamples on the canonical formal power series ring `ℤ⟦X⟧`
for two of the four documented typographical discrepancies in
`main.tex` (`arXiv:2201.01642v1`), paired with the repaired
results `dissect_two_one_sptOmegaSeries` and `tangXi_modular_eq` (the other two discrepancies,
at lines 390 and 432, are proved in `FiveAdicOrders` via
`tangDenom_typo_mul_tangAlphaGenFun_ne_tangNumAlpha` and
`exists_ediv_six_gt_sub_five_sub_two_add_three`; see `README.md#formalization-notes`):

1. At line 129 (`arXiv:2201.01642v1`), Wang's generating function is printed as
   $\sum_{n=0}^\infty \overline{\mathrm{spt}}_\omega(n) q^n = E(q^2)^9 / E(q)^6$ instead of the
   odd-index identity
   $\sum_{n=0}^\infty \overline{\mathrm{spt}}_\omega(2n+1) q^n = E(q^2)^9 / E(q)^6$.
   At $n = 0$, $\overline{\mathrm{spt}}_\omega(0) = 0$ while $[X^0]\, E(X^2)^9 E(X)^{-6} = 1$.
2. At lines 245–246 (`arXiv:2201.01642v1`), `\eqref{Mod-eq-CH}` prints `160000X^6` in the $\xi^4$
   coefficient (instead of `160000X^5`) and `4475X` in the $\xi^3$ coefficient (instead of
   `4475X^2`). Evaluating the printed left-hand side at $[X^8]$ gives $-4475 \ne 0$.
-/

@[expose] public section

namespace Papers.arxiv_2201_01642

open PowerSeries

private lemma constantCoeff_ringInverse_eq_one {u : ℤ⟦X⟧} (hu : IsUnit u)
    (hcc : constantCoeff u = 1) : constantCoeff (Ring.inverse u) = 1 := by
  have h := congrArg constantCoeff (Ring.mul_inverse_cancel _ hu)
  rw [map_mul, hcc, one_mul, map_one] at h
  exact h

/-- Counterexample at $n = 0$ to the printed index $q^n$ (instead of $q^{2n+1}$) in Wang's
generating function at line 129 of `main.tex` (`arXiv:2201.01642v1`):
$\overline{\mathrm{spt}}_\omega(0) = 0 \ne 1 = [X^0]\, E(X^2)^9 E(X)^{-6}$. -/
theorem wang_printed_generating_function_counterexample :
    coeff 0 (sptOmegaSeries ℤ) ≠
      coeff 0 (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 9 *
        Ring.inverse (pentagonalSeries ℤ) ^ 6) := by
  have h1 : coeff 0 (sptOmegaSeries ℤ) = 0 := by
    rw [coeff_sptOmegaSeries]
    rfl
  have hcc1 : constantCoeff (pentagonalSeries ℤ) = 1 := constantCoeff_pentagonalSeries ℤ
  have hcc2 : constantCoeff (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)) = 1 := by
    rw [constantCoeff_expand, hcc1]
  have hcc_inv : constantCoeff (Ring.inverse (pentagonalSeries ℤ)) = 1 :=
    constantCoeff_ringInverse_eq_one (isUnit_pentagonalSeries ℤ) hcc1
  have h2 : coeff 0 (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 9 *
      Ring.inverse (pentagonalSeries ℤ) ^ 6) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply]
    simp only [map_mul, map_pow, hcc2, hcc_inv, one_pow, mul_one]
  rw [h1, h2]
  decide

private lemma coeff_zero_tangXi_int : coeff 0 (tangXi ℤ) = 0 := by
  rw [coeff_zero_eq_constantCoeff_apply]
  exact constantCoeff_tangXi ℤ

private lemma coeff_one_tangXi_int : coeff 1 (tangXi ℤ) = 1 := by
  rw [tangXi_def]
  set g : ℤ⟦X⟧ := expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) *
    expand 10 (NeZero.ne 10) (pentagonalSeries ℤ) ^ 3 *
    Ring.inverse (pentagonalSeries ℤ) ^ 3 *
    Ring.inverse (expand 5 (NeZero.ne 5) (pentagonalSeries ℤ))
  have hg_mul : X * expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) *
      expand 10 (NeZero.ne 10) (pentagonalSeries ℤ) ^ 3 *
      Ring.inverse (pentagonalSeries ℤ) ^ 3 *
      Ring.inverse (expand 5 (NeZero.ne 5) (pentagonalSeries ℤ)) = X * g := by
    dsimp only [g]; ring
  rw [hg_mul, show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]
  have hcc1 : constantCoeff (pentagonalSeries ℤ) = 1 := constantCoeff_pentagonalSeries ℤ
  have hcc5 : constantCoeff (expand 5 (NeZero.ne 5) (pentagonalSeries ℤ)) = 1 := by
    rw [constantCoeff_expand, hcc1]
  have hinv1 := constantCoeff_ringInverse_eq_one (isUnit_pentagonalSeries ℤ) hcc1
  have hinv5 := constantCoeff_ringInverse_eq_one
    (isUnit_expand_pentagonalSeries ℤ (NeZero.ne 5)) hcc5
  dsimp only [g]
  simp only [map_mul, map_pow, constantCoeff_expand, hcc1, hinv1, hinv5, one_pow, mul_one]

private lemma coeff_le_eight_expand_five_tangXi_pow {m k : ℕ} (hm : 2 ≤ m) (hk : k ≤ 8) :
    coeff k (expand 5 (NeZero.ne 5) (tangXi ℤ) ^ m) = 0 := by
  have hpow : expand 5 (NeZero.ne 5) (tangXi ℤ) ^ m =
      expand 5 (NeZero.ne 5) (tangXi ℤ ^ m) := (map_pow _ _ _).symm
  rw [hpow]
  by_cases h5 : 5 ∣ k
  · obtain ⟨q, rfl⟩ := h5
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
    · rw [mul_zero, coeff_zero_eq_constantCoeff_apply, constantCoeff_expand, map_pow,
        constantCoeff_tangXi, zero_pow (by omega)]
    · rw [coeff_expand_mul]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [show 2 + d = 1 + (1 + d) by omega, pow_add, pow_one, coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.mem_antidiagonal] at hx
      rcases (by omega : x.1 = 0 ∨ x.2 = 0) with hx0 | hx0
      · rw [hx0, coeff_zero_tangXi_int, zero_mul]
      · rw [hx0, coeff_zero_eq_constantCoeff_apply, map_pow, constantCoeff_tangXi,
          zero_pow (by omega), mul_zero]
  · exact coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ h5

/-- Counterexample at $[X^8]$ to the printed exponents `160000X^6` and `4475X` in
`\eqref{Mod-eq-CH}` at lines 245–246 of `main.tex`
(`arXiv:2201.01642v1`). -/
theorem modular_eq_ch_printed_counterexample :
    let ξ := tangXi ℤ
    let Y := expand 5 (NeZero.ne 5) ξ
    coeff 8 (ξ ^ 5 -
      (205 * Y + 4300 * Y ^ 2 + 34000 * Y ^ 3 + 120000 * Y ^ 4 + 160000 * Y ^ 6) * ξ ^ 4 -
      (215 * Y + 4475 * Y + 35000 * Y ^ 3 + 122000 * Y ^ 4 + 160000 * Y ^ 5) * ξ ^ 3 -
      (85 * Y + 1750 * Y ^ 2 + 13525 * Y ^ 3 + 46500 * Y ^ 4 + 60000 * Y ^ 5) * ξ ^ 2 -
      (15 * Y + 305 * Y ^ 2 + 2325 * Y ^ 3 + 7875 * Y ^ 4 + 10000 * Y ^ 5) * ξ -
      (Y + 20 * Y ^ 2 + 150 * Y ^ 3 + 500 * Y ^ 4 + 625 * Y ^ 5)) ≠ 0 := by
  dsimp only
  set ξ := tangXi ℤ
  set Y := expand 5 (NeZero.ne 5) ξ
  have htrue := congrArg (coeff 8) (tangXi_modular_eq ℤ)
  change coeff 8 (ξ ^ 5 -
    (205 * Y + 4300 * Y ^ 2 + 34000 * Y ^ 3 + 120000 * Y ^ 4 + 160000 * Y ^ 5) * ξ ^ 4 -
    (215 * Y + 4475 * Y ^ 2 + 35000 * Y ^ 3 + 122000 * Y ^ 4 + 160000 * Y ^ 5) * ξ ^ 3 -
    (85 * Y + 1750 * Y ^ 2 + 13525 * Y ^ 3 + 46500 * Y ^ 4 + 60000 * Y ^ 5) * ξ ^ 2 -
    (15 * Y + 305 * Y ^ 2 + 2325 * Y ^ 3 + 7875 * Y ^ 4 + 10000 * Y ^ 5) * ξ -
    (Y + 20 * Y ^ 2 + 150 * Y ^ 3 + 500 * Y ^ 4 + 625 * Y ^ 5)) = 0 at htrue
  have hdiff_poly :
      (ξ ^ 5 -
        (205 * Y + 4300 * Y ^ 2 + 34000 * Y ^ 3 + 120000 * Y ^ 4 + 160000 * Y ^ 6) * ξ ^ 4 -
        (215 * Y + 4475 * Y + 35000 * Y ^ 3 + 122000 * Y ^ 4 + 160000 * Y ^ 5) * ξ ^ 3 -
        (85 * Y + 1750 * Y ^ 2 + 13525 * Y ^ 3 + 46500 * Y ^ 4 + 60000 * Y ^ 5) * ξ ^ 2 -
        (15 * Y + 305 * Y ^ 2 + 2325 * Y ^ 3 + 7875 * Y ^ 4 + 10000 * Y ^ 5) * ξ -
        (Y + 20 * Y ^ 2 + 150 * Y ^ 3 + 500 * Y ^ 4 + 625 * Y ^ 5)) -
      (ξ ^ 5 -
        (205 * Y + 4300 * Y ^ 2 + 34000 * Y ^ 3 + 120000 * Y ^ 4 + 160000 * Y ^ 5) * ξ ^ 4 -
        (215 * Y + 4475 * Y ^ 2 + 35000 * Y ^ 3 + 122000 * Y ^ 4 + 160000 * Y ^ 5) * ξ ^ 3 -
        (85 * Y + 1750 * Y ^ 2 + 13525 * Y ^ 3 + 46500 * Y ^ 4 + 60000 * Y ^ 5) * ξ ^ 2 -
        (15 * Y + 305 * Y ^ 2 + 2325 * Y ^ 3 + 7875 * Y ^ 4 + 10000 * Y ^ 5) * ξ -
        (Y + 20 * Y ^ 2 + 150 * Y ^ 3 + 500 * Y ^ 4 + 625 * Y ^ 5)) =
      160000 * (Y ^ 5 - Y ^ 6) * ξ ^ 4 + 4475 * (Y ^ 2 - Y) * ξ ^ 3 := by
    ring
  have hY0 : coeff 0 Y = 0 := by
    dsimp only [Y]
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_expand, constantCoeff_tangXi]
  have hxi0 : coeff 0 ξ = 0 := coeff_zero_tangXi_int
  have hxi1 : coeff 1 ξ = 1 := coeff_one_tangXi_int
  have h_coeff8 : coeff 8 (160000 * (Y ^ 5 - Y ^ 6) * ξ ^ 4 + 4475 * (Y ^ 2 - Y) * ξ ^ 3) =
      -4475 := by
    rw [map_add, coeff_mul, coeff_mul]
    have hterm1 : ∑ x ∈ Finset.antidiagonal 8,
        coeff x.1 (160000 * (Y ^ 5 - Y ^ 6)) * coeff x.2 (ξ ^ 4) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.mem_antidiagonal] at hx
      have hc0 : coeff x.1 (160000 * (Y ^ 5 - Y ^ 6)) = 0 := by
        rw [coeff_ofNat_mul, map_sub,
          coeff_le_eight_expand_five_tangXi_pow (by decide) (by omega),
          coeff_le_eight_expand_five_tangXi_pow (by decide) (by omega), sub_self, mul_zero]
      rw [hc0, zero_mul]
    have hterm2 : ∑ x ∈ Finset.antidiagonal 8,
        coeff x.1 (4475 * (Y ^ 2 - Y)) * coeff x.2 (ξ ^ 3) = -4475 := by
      rw [Finset.sum_eq_single (5, 3)]
      · have hY5 : coeff 5 Y = 1 := by
          dsimp only [Y]
          simpa [hxi1] using coeff_expand_mul 5 (NeZero.ne 5) ξ 1
        have hY2_5 : coeff 5 (Y ^ 2) = 0 :=
          coeff_le_eight_expand_five_tangXi_pow (by decide) (by decide)
        have hc_left : coeff 5 (4475 * (Y ^ 2 - Y)) = -4475 := by
          rw [coeff_ofNat_mul, map_sub, hY2_5, hY5]
          ring
        have hc_right : coeff 3 (ξ ^ 3) = 1 := by
          rw [pow_succ, coeff_mul, Finset.sum_eq_single (2, 1)]
          · rw [pow_two, coeff_mul, Finset.sum_eq_single (1, 1)]
            · rw [hxi1]; ring
            · rintro ⟨a1, a2⟩ ha hne
              rw [Finset.mem_antidiagonal] at ha
              have hne' : a1 ≠ 1 ∨ a2 ≠ 1 := by
                by_contra! h; exact hne (Prod.ext h.1 h.2)
              rcases (by omega : a1 = 0 ∨ a2 = 0) with h0 | h0
              · simp [h0, hxi0]
              · simp [h0, hxi0]
            · intro hmem; exact False.elim (hmem (by simp))
          · rintro ⟨a1, a2⟩ ha hne
            rw [Finset.mem_antidiagonal] at ha
            have hne' : a1 ≠ 2 ∨ a2 ≠ 1 := by
              by_contra! h; exact hne (Prod.ext h.1 h.2)
            by_cases ha2 : a2 = 0
            · simp [ha2, hxi0]
            · have ha1 : a1 < 2 := by omega
              have hsq0 : coeff a1 (ξ ^ 2) = 0 := by
                rw [pow_two, coeff_mul]
                refine Finset.sum_eq_zero fun b hb ↦ ?_
                rw [Finset.mem_antidiagonal] at hb
                rcases (by omega : b.1 = 0 ∨ b.2 = 0) with h0 | h0
                · rw [h0, hxi0, zero_mul]
                · rw [h0, hxi0, mul_zero]
              simp [hsq0]
          · intro hmem; exact False.elim (hmem (by simp))
        rw [hc_left, hc_right]; ring
      · intro x hx hne
        rw [Finset.mem_antidiagonal] at hx
        by_cases hx1 : x.1 = 5
        · exfalso; apply hne; ext <;> simp [hx1]; omega
        · have hc0 : coeff x.1 (4475 * (Y ^ 2 - Y)) = 0 := by
            rw [coeff_ofNat_mul, map_sub,
              coeff_le_eight_expand_five_tangXi_pow (by decide) (by omega)]
            have hp1 : coeff x.1 Y = 0 := by
              by_cases hz : x.1 = 0
              · rw [hz]; exact hY0
              · exact coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ (by omega)
            rw [hp1, sub_self, mul_zero]
          rw [hc0, zero_mul]
      · intro hmem; exact False.elim (hmem (by simp))
    rw [hterm1, hterm2, zero_add]
  have hsub := congrArg (coeff 8) hdiff_poly
  rw [map_sub, htrue, sub_zero, h_coeff8] at hsub
  rw [hsub]
  decide

end Papers.arxiv_2201_01642
