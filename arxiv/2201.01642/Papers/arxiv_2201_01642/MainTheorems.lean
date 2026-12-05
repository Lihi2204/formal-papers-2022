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

public import Papers.arxiv_2201_01642.InitialRelations
public import Papers.arxiv_2201_01642.ModularRelations

import Mathlib.Data.Int.ModEq

/-!
# Generating Function Families and Baruah–Begum Congruences for $\overline{\mathrm{spt}}_\omega(n)$

Formalization of Sections 3 and 5 (Theorem 1.2 and Corollary 1.3, confirming Conjecture 1.1) of
Dazhao Tang, *A conjecture of Baruah and Begum on the smallest parts function of restricted
overpartitions* (`arXiv:2201.01642v1`):

1. **Generating function families (Theorem 1.2 / )**: proves by induction on
   $m \ge 1$ using `\eqref{BB-gf-1}`, `\eqref{key-subs-1}`, and `\eqref{key-subs-2}` that
   $$\sum_{n=0}^{\infty} \overline{\mathrm{spt}}_\omega(2 \cdot 5^{2m-1} n + 5^{2m-1})\, X^n =
       \gamma(X) \sum_{i=1}^{5^{2m-1}} x_{2m-1, i}\, \xi(X)^{i-1},$$
   $$\sum_{n=0}^{\infty} \overline{\mathrm{spt}}_\omega(2 \cdot 5^{2m} n + 5^{2m})\, X^n =
       \delta(X) \sum_{i=1}^{5^{2m}} x_{2m, i}\, \xi(X)^{i-1},$$
   together with the bivariate rational generating functions `\eqref{N-alpha}`, `\eqref{N-beta}`,
   and `\eqref{D-HS}` for $(\alpha_{i,j})$ and $(\beta_{i,j})$.
2. **Proof of Baruah and Begum's conjecture (Corollary 1.3 / )**: combines the
   generating function families with the $5$-adic valuation bounds for $x_{m, i}$ (`FiveAdicOrders`)
   and the $5$-dissection of $\delta(X)$ and $\gamma(X)$ to establish both congruence families
   `\eqref{BB-conj-1}` and `\eqref{BB-conj-2}`, resolving Conjecture 1.1.

## Main declarations

- `tang_generating_function_odd`, `tang_generating_function_even`, `tang_main_theorem`.
- `BaruahBegumConjecture`, `sptOmega_mod_five_pow_two_mul_three`,
  `sptOmega_mod_five_pow_two_mul_seven`, `sptOmega_internal_congruence`,
  `baruah_begum_conjecture_holds`.

## Source correspondence

- `main.tex`, Section 1 & Section 3 (lines 176--222, 327--403):
  `tang_generating_function_odd` (`\eqref{gf-fam-odd}`), `tang_generating_function_even`
  (`\eqref{gf-fam-even}`), `tang_main_theorem` (Theorem 1.2 ).
- `main.tex`, Section 1 & Section 5 (lines 164--172, 225--233,
  599--672): `BaruahBegumConjecture` (Conjecture 1.1 ),
  `sptOmega_mod_five_pow_two_mul_three` and `sptOmega_mod_five_pow_two_mul_seven`
  (`\eqref{BB-conj-2}`), `sptOmega_internal_congruence` (`\eqref{BB-conj-1}`),
  `baruah_begum_conjecture_holds` (Corollary 1.3 ).

## Formalization Notes

Line 390 of `main.tex` (`-Cx^5` vs. `-Ex^5`) is documented and proved as a counterexample in
`FiveAdicOrders` (`tangDenom_typo_mul_tangAlphaGenFun_ne_tangNumAlpha`).
-/

@[expose] public section

namespace Papers.arxiv_2201_01642

open PowerSeries

/-! ### Section 3: Proof of Theorem 1.2 -/

private lemma coeff_intCast_mul_series {R : Type*} [CommRing R] (c : ℤ) (f : R⟦X⟧) (n : ℕ) :
    coeff n ((c : R⟦X⟧) * f) = (c : R) * coeff n f := by
  rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]

private lemma coeff_dissect_two_mul_five_pow {R : Type*} [CommRing R] (k n : ℕ) (f : R⟦X⟧) :
    coeff n (dissect (2 * 5 ^ k) (5 ^ k) f) = coeff (2 * 5 ^ k * n + 5 ^ k) f := by
  rw [coeff_dissect]

private lemma dissect_five_two_dissect_two_mul_five_pow {R : Type*} [CommRing R] (k : ℕ)
    (f : R⟦X⟧) :
    dissect 5 2 (dissect (2 * 5 ^ k) (5 ^ k) f) =
      dissect (2 * 5 ^ (k + 1)) (5 ^ (k + 1)) f := by
  ext n
  rw [coeff_dissect, coeff_dissect, coeff_dissect]
  congr 2
  rw [pow_succ]
  ring

private lemma dissect_five_two_intCast_mul {R : Type*} [CommRing R] (c : ℤ) (f : R⟦X⟧) :
    dissect 5 2 ((c : R⟦X⟧) * f) = (c : R⟦X⟧) * dissect 5 2 f := by
  ext n
  simp only [coeff_dissect, coeff_intCast_mul_series]

private lemma dissect_five_two_neg {R : Type*} [CommRing R] (f : R⟦X⟧) :
    dissect 5 2 (-f) = -dissect 5 2 f := by
  ext n
  simp [coeff_dissect]

private lemma dissect_five_two_sum {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (f : ι → R⟦X⟧) :
    dissect 5 2 (∑ i ∈ s, f i) = ∑ i ∈ s, dissect 5 2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext n; simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, dissect_add, ih]

private lemma tang_generating_function_odd_base (R : Type*) [CommRing R] :
    dissect (2 * 5 ^ (2 * 1 - 1)) (5 ^ (2 * 1 - 1)) (sptOmegaSeries R) =
      tangGamma R *
        ∑ i ∈ Finset.Icc 1 (5 ^ (2 * 1 - 1)),
          (tangCoeffVec (2 * 1 - 1) i : R⟦X⟧) * tangXi R ^ (i - 1) := by
  norm_num only
  rw [dissect_ten_five_sptOmegaSeries R]
  congr 1
  have hIcc : Finset.Icc (1 : ℕ) 5 = {1, 2, 3, 4, 5} := by decide
  rw [hIcc, eval_polyBB1]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  have h1 : tangCoeffVec 1 1 = 18 := rfl
  have h2 : tangCoeffVec 1 2 = 720 := rfl
  have h3 : tangCoeffVec 1 3 = 7625 := rfl
  have h4 : tangCoeffVec 1 4 = 32500 := rfl
  have h5 : tangCoeffVec 1 5 = 50000 := rfl
  rw [h1, h2, h3, h4, h5]
  push_cast
  ring

private lemma tang_generating_function_odd_step {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m)
    (hodd : dissect (2 * 5 ^ (2 * m - 1)) (5 ^ (2 * m - 1)) (sptOmegaSeries R) =
      tangGamma R *
        ∑ k ∈ Finset.Icc 1 (5 ^ (2 * m - 1)),
          (tangCoeffVec (2 * m - 1) k : R⟦X⟧) * tangXi R ^ (k - 1)) :
    dissect (2 * 5 ^ (2 * m)) (5 ^ (2 * m)) (sptOmegaSeries R) =
      tangDelta R *
        ∑ i ∈ Finset.Icc 1 (5 ^ (2 * m)),
          (tangCoeffVec (2 * m) i : R⟦X⟧) * tangXi R ^ (i - 1) := by
  have hstep : 2 * m = (2 * m - 1) + 1 := by omega
  rw [hstep, ← dissect_five_two_dissect_two_mul_five_pow (2 * m - 1), hodd]
  rw [Finset.mul_sum, dissect_five_two_sum]
  have hterm : ∀ k ∈ Finset.Icc 1 (5 ^ (2 * m - 1)),
      dissect 5 2 (tangGamma R * ((tangCoeffVec (2 * m - 1) k : R⟦X⟧) * tangXi R ^ (k - 1))) =
        tangDelta R *
          ∑ i ∈ Finset.Icc 1 (5 ^ ((2 * m - 1) + 1)),
            ((tangCoeffVec (2 * m - 1) k * tangAlpha k i : ℤ) : R⟦X⟧) * tangXi R ^ (i - 1) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_sub : k - 1 + 1 = k := by omega
    rw [show tangGamma R * ((tangCoeffVec (2 * m - 1) k : R⟦X⟧) * tangXi R ^ (k - 1)) =
        (tangCoeffVec (2 * m - 1) k : R⟦X⟧) * (tangGamma R * tangXi R ^ (k - 1)) by ring,
      dissect_five_two_intCast_mul, dissect_five_two_tangGamma_mul_tangXi_pow R (k - 1), hk_sub]
    have hsum_eq :
        ∑ j ∈ Finset.range (5 * k), (tangAlpha k (j + 1) : R⟦X⟧) * tangXi R ^ j =
          ∑ i ∈ Finset.Icc 1 (5 ^ ((2 * m - 1) + 1)),
            (tangAlpha k i : R⟦X⟧) * tangXi R ^ (i - 1) := by
      have hk_pow : 5 * k ≤ 5 ^ ((2 * m - 1) + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_left 5 hk.2
      trans ∑ i ∈ Finset.Icc 1 (5 * k), (tangAlpha k i : R⟦X⟧) * tangXi R ^ (i - 1)
      · refine Finset.sum_nbij' (fun j ↦ j + 1) (fun i ↦ i - 1)
          (fun j hj ↦ ?_) (fun i hi ↦ ?_) (fun j _ ↦ by omega) (fun i hi ↦ ?_)
          (fun j _ ↦ by simp)
        · rw [Finset.mem_range] at hj
          rw [Finset.mem_Icc]
          omega
        · rw [Finset.mem_Icc] at hi
          rw [Finset.mem_range]
          omega
        · rw [Finset.mem_Icc] at hi
          omega
      · refine Finset.sum_subset (Finset.Icc_subset_Icc_right hk_pow) fun i hi hnot ↦ ?_
        rw [Finset.mem_Icc] at hi hnot
        rw [tangAlpha_eq_zero_of_gt (by omega), Int.cast_zero, zero_mul]
    rw [hsum_eq, mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_mul, ← hstep, tangCoeffVec_two_mul hm i, Int.cast_sum]

private lemma tang_generating_function_even_step {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m)
    (heven : dissect (2 * 5 ^ (2 * m)) (5 ^ (2 * m)) (sptOmegaSeries R) =
      tangDelta R *
        ∑ k ∈ Finset.Icc 1 (5 ^ (2 * m)),
          (tangCoeffVec (2 * m) k : R⟦X⟧) * tangXi R ^ (k - 1)) :
    dissect (2 * 5 ^ (2 * m + 1)) (5 ^ (2 * m + 1)) (sptOmegaSeries R) =
      tangGamma R *
        ∑ i ∈ Finset.Icc 1 (5 ^ (2 * m + 1)),
          (tangCoeffVec (2 * m + 1) i : R⟦X⟧) * tangXi R ^ (i - 1) := by
  rw [← dissect_five_two_dissect_two_mul_five_pow (2 * m), heven]
  rw [Finset.mul_sum, dissect_five_two_sum]
  have hterm : ∀ k ∈ Finset.Icc 1 (5 ^ (2 * m)),
      dissect 5 2 (tangDelta R * ((tangCoeffVec (2 * m) k : R⟦X⟧) * tangXi R ^ (k - 1))) =
        tangGamma R *
          ∑ i ∈ Finset.Icc 1 (5 ^ (2 * m + 1)),
            ((tangCoeffVec (2 * m) k * tangBeta k i : ℤ) : R⟦X⟧) * tangXi R ^ (i - 1) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_sub : k - 1 + 1 = k := by omega
    rw [show tangDelta R * ((tangCoeffVec (2 * m) k : R⟦X⟧) * tangXi R ^ (k - 1)) =
        (tangCoeffVec (2 * m) k : R⟦X⟧) * (tangDelta R * tangXi R ^ (k - 1)) by ring,
      dissect_five_two_intCast_mul, dissect_five_two_tangDelta_mul_tangXi_pow R (k - 1), hk_sub]
    have hsum_eq :
        ∑ j ∈ Finset.range (5 * k), (tangBeta k (j + 1) : R⟦X⟧) * tangXi R ^ j =
          ∑ i ∈ Finset.Icc 1 (5 ^ (2 * m + 1)),
            (tangBeta k i : R⟦X⟧) * tangXi R ^ (i - 1) := by
      have hk_pow : 5 * k ≤ 5 ^ (2 * m + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_left 5 hk.2
      trans ∑ i ∈ Finset.Icc 1 (5 * k), (tangBeta k i : R⟦X⟧) * tangXi R ^ (i - 1)
      · refine Finset.sum_nbij' (fun j ↦ j + 1) (fun i ↦ i - 1)
          (fun j hj ↦ ?_) (fun i hi ↦ ?_) (fun j _ ↦ by omega) (fun i hi ↦ ?_)
          (fun j _ ↦ by simp)
        · rw [Finset.mem_range] at hj
          rw [Finset.mem_Icc]
          omega
        · rw [Finset.mem_Icc] at hi
          rw [Finset.mem_range]
          omega
        · rw [Finset.mem_Icc] at hi
          omega
      · refine Finset.sum_subset (Finset.Icc_subset_Icc_right hk_pow) fun i hi hnot ↦ ?_
        rw [Finset.mem_Icc] at hi hnot
        rw [tangBeta_eq_zero_of_gt (by omega), Int.cast_zero, zero_mul]
    rw [hsum_eq, mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_mul, tangCoeffVec_two_mul_add_one hm i, Int.cast_sum]

/-- **Generating function family `\eqref{gf-fam-odd}`**: over any commutative ring `R` and for
every $m \ge 1$,
$$\sum_{n=0}^{\infty} \overline{\mathrm{spt}}_\omega(2 \cdot 5^{2m-1} n + 5^{2m-1})\, X^n =
  \gamma(X) \sum_{i=1}^{5^{2m-1}} x_{2m-1, i}\, \xi(X)^{i-1}.$$ -/
theorem tang_generating_function_odd (R : Type*) [CommRing R] {m : ℕ} (hm : 1 ≤ m) :
    dissect (2 * 5 ^ (2 * m - 1)) (5 ^ (2 * m - 1)) (sptOmegaSeries R) =
      tangGamma R *
        ∑ i ∈ Finset.Icc 1 (5 ^ (2 * m - 1)),
          (tangCoeffVec (2 * m - 1) i : R⟦X⟧) * tangXi R ^ (i - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction d with
  | zero => exact tang_generating_function_odd_base R
  | succ d ih =>
    have hd1 : 1 ≤ 1 + d := by omega
    have hev := tang_generating_function_odd_step hd1 ih
    have hidx : 2 * (1 + (d + 1)) - 1 = 2 * (1 + d) + 1 := by omega
    rw [hidx]
    exact tang_generating_function_even_step hd1 hev

/-- **Generating function family `\eqref{gf-fam-even}`**: over any commutative ring `R` and for
every $m \ge 1$,
$$\sum_{n=0}^{\infty} \overline{\mathrm{spt}}_\omega(2 \cdot 5^{2m} n + 5^{2m})\, X^n =
  \delta(X) \sum_{i=1}^{5^{2m}} x_{2m, i}\, \xi(X)^{i-1}.$$ -/
theorem tang_generating_function_even (R : Type*) [CommRing R] {m : ℕ} (hm : 1 ≤ m) :
    dissect (2 * 5 ^ (2 * m)) (5 ^ (2 * m)) (sptOmegaSeries R) =
      tangDelta R *
        ∑ i ∈ Finset.Icc 1 (5 ^ (2 * m)),
          (tangCoeffVec (2 * m) i : R⟦X⟧) * tangXi R ^ (i - 1) :=
  tang_generating_function_odd_step hm (tang_generating_function_odd R hm)

/-- **Theorem 1.2** of Tang (`arXiv:2201.01642v1`): over any commutative
ring `R`, for every $m \ge 1$ the generating functions `\eqref{gf-fam-odd}` and
`\eqref{gf-fam-even}` hold with $\gamma, \delta, \xi$ as in `\eqref{three-defs}` and coefficient
vectors $\mathbf{x}_m$ generated recursively from $\mathbf{x}_1$ by the transition matrices
$A = (\alpha_{i,j})$ and $B = (\beta_{i,j})$ whose bivariate generating functions are given by
`\eqref{N-alpha}`, `\eqref{N-beta}`, and `\eqref{D-HS}`. -/
theorem tang_main_theorem (R : Type*) [CommRing R] :
    (∀ m : ℕ, 1 ≤ m →
      dissect (2 * 5 ^ (2 * m - 1)) (5 ^ (2 * m - 1)) (sptOmegaSeries R) =
        tangGamma R *
          ∑ i ∈ Finset.Icc 1 (5 ^ (2 * m - 1)),
            (tangCoeffVec (2 * m - 1) i : R⟦X⟧) * tangXi R ^ (i - 1)) ∧
    (∀ m : ℕ, 1 ≤ m →
      dissect (2 * 5 ^ (2 * m)) (5 ^ (2 * m)) (sptOmegaSeries R) =
        tangDelta R *
          ∑ i ∈ Finset.Icc 1 (5 ^ (2 * m)),
            (tangCoeffVec (2 * m) i : R⟦X⟧) * tangXi R ^ (i - 1)) ∧
    tangAlphaGenFun =
      tangNumAlpha * Ring.inverse tangDenom ∧
    tangBetaGenFun =
      tangNumBeta * Ring.inverse tangDenom :=
  ⟨fun _ hm ↦ tang_generating_function_odd R hm,
   fun _ hm ↦ tang_generating_function_even R hm,
   tangAlphaGenFun_eq_tangNumAlpha_mul_inverse,
   tangBetaGenFun_eq_tangNumBeta_mul_inverse⟩

/-! ### Section 5: Proof of Conjecture 1.1 / Corollary 1.3 -/

private lemma dissect_five_two_tangGamma_int :
    dissect 5 2 (tangGamma ℤ) = -tangDelta ℤ := by
  have h := dissect_five_two_tangGamma_mul_tangXi_pow_lt_five ℤ (by decide : 0 < 5)
  rw [polyAlphaInit_zero] at h
  simp only [pow_zero, mul_one, Poly1.eval_cons, Poly1.eval_nil, Int.cast_neg, Int.cast_one,
    mul_zero, add_zero] at h
  exact h.trans (mul_neg_one _)

private lemma dissect_five_two_tangDelta_int :
    dissect 5 2 (tangDelta ℤ) = -tangGamma ℤ := by
  have h := dissect_five_two_tangDelta_mul_tangXi_pow_lt_five ℤ (by decide : 0 < 5)
  rw [polyBetaInit_zero] at h
  simp only [pow_zero, mul_one, Poly1.eval_cons, Poly1.eval_nil, Int.cast_neg, Int.cast_one,
    mul_zero, add_zero] at h
  exact h.trans (mul_neg_one _)

private lemma dissect_five_two_twice_tangGamma_int :
    dissect 5 2 (dissect 5 2 (tangGamma ℤ)) = tangGamma ℤ := by
  rw [dissect_five_two_tangGamma_int, dissect_five_two_neg, dissect_five_two_tangDelta_int, neg_neg]

private lemma dissect_five_two_twice_tangDelta_int :
    dissect 5 2 (dissect 5 2 (tangDelta ℤ)) = tangDelta ℤ := by
  rw [dissect_five_two_tangDelta_int, dissect_five_two_neg, dissect_five_two_tangGamma_int, neg_neg]

private lemma coeff_tangDelta_eq_zero_of_mod_five {d : ℕ} (hd : d % 5 = 1 ∨ d % 5 = 3) :
    coeff d (tangDelta ℤ) = 0 := by
  rw [tangDelta_eq_expand_five_mul ℤ, coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.mem_antidiagonal] at hx
  by_cases h5 : 5 ∣ x.1
  · obtain ⟨q, hq⟩ := h5
    have hx2_mod : x.2 % 5 = 1 ∨ x.2 % 5 = 3 := by omega
    set V := expand 10 (NeZero.ne 10) (rogersRamanujan ℤ)
    have huV : IsUnit V := (expand 10 (NeZero.ne 10)).isUnit_map (isUnit_rogersRamanujan ℤ)
    have hV_inv : Ring.inverse V =
        expand 10 (NeZero.ne 10) (Ring.inverse (rogersRamanujan ℤ)) := by
      refine huV.mul_left_cancel ?_
      have h := congrArg (expand 10 (NeZero.ne 10))
        (Ring.mul_inverse_cancel _ (isUnit_rogersRamanujan ℤ))
      rw [map_mul, map_one] at h
      exact (Ring.mul_inverse_cancel _ huV).trans h.symm
    have hc1 : coeff x.2 (Ring.inverse V) = 0 := by
      rw [hV_inv]
      exact coeff_expand_of_not_dvd 10 (NeZero.ne 10) _ (by omega)
    have hc2 : coeff x.2 (X ^ 2 : ℤ⟦X⟧) = 0 := by
      rw [coeff_X_pow, ite_eq_right (by omega)]
    have hc3 : coeff x.2 (X ^ 4 * V) = 0 := by
      rw [coeff_X_pow_mul']
      split_ifs with hle
      · exact coeff_expand_of_not_dvd 10 (NeZero.ne 10) _ (by omega)
      · rfl
    simp [hc1, hc2, hc3]
  · rw [coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ h5, zero_mul]

private lemma tang_mod_init_even {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (sptOmega (2 * 5 ^ (2 * m) * n + 5 ^ (2 * m)) : ℤ) ≡
      tangCoeffVec (2 * m) 1 * coeff n (tangDelta ℤ) [ZMOD 5 ^ (2 * m)] := by
  have hev := congrArg (coeff n) (tang_generating_function_even ℤ hm)
  rw [coeff_dissect_two_mul_five_pow, coeff_sptOmegaSeries] at hev
  have hsplit : Finset.Icc 1 (5 ^ (2 * m)) = insert 1 (Finset.Icc 2 (5 ^ (2 * m))) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    have h1 : 1 ≤ 5 ^ (2 * m) := Nat.one_le_pow (2 * m) 5 (by decide)
    omega
  rw [hsplit, Finset.sum_insert (by simp), Nat.sub_self, pow_zero, mul_one, mul_add,
    map_add, mul_comm (tangDelta ℤ), coeff_intCast_mul_series, Int.cast_id] at hev
  rw [hev, Int.modEq_iff_dvd]
  have hdvd_sum : ((5 : ℤ) ^ (2 * m)) ∣
      coeff n (tangDelta ℤ *
        ∑ i ∈ Finset.Icc 2 (5 ^ (2 * m)),
          (tangCoeffVec (2 * m) i : ℤ⟦X⟧) * tangXi ℤ ^ (i - 1)) := by
    rw [Finset.mul_sum, map_sum]
    refine Finset.dvd_sum fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [show tangDelta ℤ * ((tangCoeffVec (2 * m) i : ℤ⟦X⟧) * tangXi ℤ ^ (i - 1)) =
        (tangCoeffVec (2 * m) i : ℤ⟦X⟧) * (tangDelta ℤ * tangXi ℤ ^ (i - 1)) by ring,
      coeff_intCast_mul_series]
    exact dvd_mul_of_dvd_left (five_pow_dvd_tangCoeffVec_even hm hi.1) _
  rw [sub_add_eq_sub_sub, sub_self, zero_sub]
  exact dvd_neg.mpr hdvd_sum

private lemma tang_mod_init_odd {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (sptOmega (2 * 5 ^ (2 * m - 1) * n + 5 ^ (2 * m - 1)) : ℤ) ≡
      tangCoeffVec (2 * m - 1) 1 * coeff n (tangGamma ℤ) [ZMOD 5 ^ (2 * m - 1)] := by
  have hodd := congrArg (coeff n) (tang_generating_function_odd ℤ hm)
  rw [coeff_dissect_two_mul_five_pow, coeff_sptOmegaSeries] at hodd
  have hsplit : Finset.Icc 1 (5 ^ (2 * m - 1)) = insert 1 (Finset.Icc 2 (5 ^ (2 * m - 1))) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    have h1 : 1 ≤ 5 ^ (2 * m - 1) := Nat.one_le_pow (2 * m - 1) 5 (by decide)
    omega
  rw [hsplit, Finset.sum_insert (by simp), Nat.sub_self, pow_zero, mul_one, mul_add,
    map_add, mul_comm (tangGamma ℤ), coeff_intCast_mul_series, Int.cast_id] at hodd
  rw [hodd, Int.modEq_iff_dvd]
  have hdvd_sum : ((5 : ℤ) ^ (2 * m - 1)) ∣
      coeff n (tangGamma ℤ *
        ∑ i ∈ Finset.Icc 2 (5 ^ (2 * m - 1)),
          (tangCoeffVec (2 * m - 1) i : ℤ⟦X⟧) * tangXi ℤ ^ (i - 1)) := by
    rw [Finset.mul_sum, map_sum]
    refine Finset.dvd_sum fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [show tangGamma ℤ * ((tangCoeffVec (2 * m - 1) i : ℤ⟦X⟧) * tangXi ℤ ^ (i - 1)) =
        (tangCoeffVec (2 * m - 1) i : ℤ⟦X⟧) * (tangGamma ℤ * tangXi ℤ ^ (i - 1)) by ring,
      coeff_intCast_mul_series]
    exact dvd_mul_of_dvd_left (five_pow_dvd_tangCoeffVec_odd hm hi.1) _
  rw [sub_add_eq_sub_sub, sub_self, zero_sub]
  exact dvd_neg.mpr hdvd_sum

/-- **First congruence family in `\eqref{BB-conj-2}`**: for all $\ell \ge 1$ and $n \ge 0$,
$$5^{2\ell} \mid \overline{\mathrm{spt}}_\omega\bigl(5^{2\ell}(10n + 3)\bigr).$$ -/
theorem sptOmega_mod_five_pow_two_mul_three {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) :
    5 ^ (2 * ℓ) ∣ sptOmega (5 ^ (2 * ℓ) * (10 * n + 3)) := by
  have hmod := tang_mod_init_even hℓ (5 * n + 1)
  rw [coeff_tangDelta_eq_zero_of_mod_five (Or.inl (by omega)), mul_zero] at hmod
  have hidx : 2 * 5 ^ (2 * ℓ) * (5 * n + 1) + 5 ^ (2 * ℓ) = 5 ^ (2 * ℓ) * (10 * n + 3) := by
    ring
  rw [hidx, Int.modEq_zero_iff_dvd] at hmod
  exact Int.ofNat_dvd.mp hmod

/-- **Second congruence family in `\eqref{BB-conj-2}`**: for all $\ell \ge 1$ and $n \ge 0$,
$$5^{2\ell} \mid \overline{\mathrm{spt}}_\omega\bigl(5^{2\ell}(10n + 7)\bigr).$$ -/
theorem sptOmega_mod_five_pow_two_mul_seven {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) :
    5 ^ (2 * ℓ) ∣ sptOmega (5 ^ (2 * ℓ) * (10 * n + 7)) := by
  have hmod := tang_mod_init_even hℓ (5 * n + 3)
  rw [coeff_tangDelta_eq_zero_of_mod_five (Or.inr (by omega)), mul_zero] at hmod
  have hidx : 2 * 5 ^ (2 * ℓ) * (5 * n + 3) + 5 ^ (2 * ℓ) = 5 ^ (2 * ℓ) * (10 * n + 7) := by
    ring
  rw [hidx, Int.modEq_zero_iff_dvd] at hmod
  exact Int.ofNat_dvd.mp hmod

private lemma sptOmega_internal_step_even {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (sptOmega (5 ^ (2 * m + 1) * (10 * n + 5)) : ℤ) ≡
      (sptOmega (5 ^ (2 * m - 1) * (10 * n + 5)) : ℤ) [ZMOD 5 ^ (2 * m)] := by
  have h1 := tang_mod_init_even hm (25 * n + 12)
  have h2 := tang_mod_init_even hm n
  have hcoeff : coeff (25 * n + 12) (tangDelta ℤ) = coeff n (tangDelta ℤ) := by
    have hc := congrArg (coeff n) dissect_five_two_twice_tangDelta_int
    rw [coeff_dissect, coeff_dissect] at hc
    simpa [show 5 * (5 * n + 2) + 2 = 25 * n + 12 by ring] using hc
  have hidx1 : 2 * 5 ^ (2 * m) * (25 * n + 12) + 5 ^ (2 * m) =
      5 ^ (2 * m + 1) * (10 * n + 5) := by
    rw [pow_succ]
    ring
  have hidx2 : 2 * 5 ^ (2 * m) * n + 5 ^ (2 * m) =
      5 ^ (2 * m - 1) * (10 * n + 5) := by
    have hpow : 5 ^ (2 * m) = 5 ^ (2 * m - 1) * 5 := by
      conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ]
    rw [hpow]
    ring
  rw [hidx1, hcoeff] at h1
  rw [hidx2] at h2
  exact h1.trans h2.symm

private lemma sptOmega_internal_step_odd {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (sptOmega (5 ^ (2 * m) * (10 * n + 5)) : ℤ) ≡
      (sptOmega (5 ^ (2 * m - 2) * (10 * n + 5)) : ℤ) [ZMOD 5 ^ (2 * m - 1)] := by
  have h1 := tang_mod_init_odd hm (25 * n + 12)
  have h2 := tang_mod_init_odd hm n
  have hcoeff : coeff (25 * n + 12) (tangGamma ℤ) = coeff n (tangGamma ℤ) := by
    have hc := congrArg (coeff n) dissect_five_two_twice_tangGamma_int
    rw [coeff_dissect, coeff_dissect] at hc
    simpa [show 5 * (5 * n + 2) + 2 = 25 * n + 12 by ring] using hc
  have hidx1 : 2 * 5 ^ (2 * m - 1) * (25 * n + 12) + 5 ^ (2 * m - 1) =
      5 ^ (2 * m) * (10 * n + 5) := by
    have hpow : 5 ^ (2 * m) = 5 ^ (2 * m - 1) * 5 := by
      conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ]
    rw [hpow]
    ring
  have hidx2 : 2 * 5 ^ (2 * m - 1) * n + 5 ^ (2 * m - 1) =
      5 ^ (2 * m - 2) * (10 * n + 5) := by
    have hpow : 5 ^ (2 * m - 1) = 5 ^ (2 * m - 2) * 5 := by
      conv_lhs => rw [show 2 * m - 1 = (2 * m - 2) + 1 by omega, pow_succ]
    rw [hpow]
    ring
  rw [hidx1, hcoeff] at h1
  rw [hidx2] at h2
  exact h1.trans h2.symm

/-- **Internal congruence family `\eqref{BB-conj-1}`**: for all $\ell \ge 1$, $k \ge 0$, and
$n \ge 0$,
$$\overline{\mathrm{spt}}_\omega\bigl(5^{2k + \ell - 1}(10n + 5)\bigr) \equiv
  \overline{\mathrm{spt}}_\omega\bigl(5^{\ell - 1}(10n + 5)\bigr) \pmod{5^\ell}.$$ -/
theorem sptOmega_internal_congruence {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (k n : ℕ) :
    (sptOmega (5 ^ (2 * k + ℓ - 1) * (10 * n + 5)) : ℤ) ≡
      (sptOmega (5 ^ (ℓ - 1) * (10 * n + 5)) : ℤ) [ZMOD 5 ^ ℓ] := by
  rcases Nat.even_or_odd ℓ with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 1 ≤ m := by omega
    have h2m : m + m = 2 * m := by ring
    rw [h2m]
    induction k with
    | zero => simp
    | succ k ih =>
      have hidx : 2 * (k + 1) + 2 * m - 1 = 2 * (k + m) + 1 := by omega
      have hidx_prev : 2 * (k + m) - 1 = 2 * k + 2 * m - 1 := by omega
      have hpow : ((5 : ℤ) ^ (2 * m)) ∣ (5 : ℤ) ^ (2 * (k + m)) := pow_dvd_pow 5 (by omega)
      have hstep := Int.ModEq.of_dvd hpow (sptOmega_internal_step_even (by omega : 1 ≤ k + m) n)
      rw [hidx]
      rw [hidx_prev] at hstep
      exact hstep.trans ih
  · induction k with
    | zero => simp
    | succ k ih =>
      have hidx : 2 * (k + 1) + (2 * m + 1) - 1 = 2 * (k + m + 1) := by omega
      have hidx_prev : 2 * (k + m + 1) - 2 = 2 * k + (2 * m + 1) - 1 := by omega
      have hpow : ((5 : ℤ) ^ (2 * m + 1)) ∣ (5 : ℤ) ^ (2 * (k + m + 1) - 1) :=
        pow_dvd_pow 5 (by omega)
      have hstep := Int.ModEq.of_dvd hpow
        (sptOmega_internal_step_odd (by omega : 1 ≤ k + m + 1) n)
      rw [hidx]
      rw [hidx_prev] at hstep
      exact hstep.trans ih

/-- **Conjecture 1.1** of Baruah and Begum (`BB20`): for any $\ell \ge 1$,
$k \ge 0$, and $n \ge 0$,
$$\overline{\mathrm{spt}}_\omega\bigl(5^{2k + \ell - 1}(10n + 5)\bigr) \equiv
  \overline{\mathrm{spt}}_\omega\bigl(5^{\ell - 1}(10n + 5)\bigr) \pmod{5^\ell}$$
and
$$\overline{\mathrm{spt}}_\omega\bigl(5^{2\ell}(10n + 3)\bigr) \equiv
  \overline{\mathrm{spt}}_\omega\bigl(5^{2\ell}(10n + 7)\bigr) \equiv 0 \pmod{5^{2\ell}}.$$ -/
def BaruahBegumConjecture : Prop :=
  ∀ ℓ k n : ℕ, 1 ≤ ℓ →
    ((sptOmega (5 ^ (2 * k + ℓ - 1) * (10 * n + 5)) : ℤ) ≡
      (sptOmega (5 ^ (ℓ - 1) * (10 * n + 5)) : ℤ) [ZMOD 5 ^ ℓ]) ∧
    5 ^ (2 * ℓ) ∣ sptOmega (5 ^ (2 * ℓ) * (10 * n + 3)) ∧
    5 ^ (2 * ℓ) ∣ sptOmega (5 ^ (2 * ℓ) * (10 * n + 7))

/-- **Corollary 1.3** of Tang (`arXiv:2201.01642v1`): Baruah and Begum's
conjecture (`BaruahBegumConjecture`, Conjecture 1.1 ) holds unconditionally. -/
theorem baruah_begum_conjecture_holds : BaruahBegumConjecture :=
  fun _ k n hℓ ↦
    ⟨sptOmega_internal_congruence hℓ k n,
     sptOmega_mod_five_pow_two_mul_three hℓ n,
     sptOmega_mod_five_pow_two_mul_seven hℓ n⟩

end Papers.arxiv_2201_01642
