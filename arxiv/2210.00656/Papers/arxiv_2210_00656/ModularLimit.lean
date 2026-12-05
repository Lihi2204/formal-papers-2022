module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Pittel, "Perfect partitions of a
   random set of integers", arXiv:2210.00656, https://arxiv.org/abs/2210.00656, DOI:
   https://doi.org/10.1017/jpr.2026.10086. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Uniform.IntegerInterval

import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Modular Divisibility Probability of Random Integer Sums (Acan's Uniform Limit)

Self-contained formalization under standard Lean axioms of Huseyin Acan's remark in Boris Pittel's
*Perfect partitions of a random set of integers* (`arXiv:2210.00656`): for any modulus $\nu \ge 1$,
upper endpoint $M \ge 1$, and sample size $n \ge 1$, if $X_1, \dots, X_n$ are independent and
uniformly distributed on $\{1, \dots, M\} \subset \mathbb{Z}$ (modeled canonically via
`Measure.pi (fun _ : Fin n ↦ uniformOn (Set.Icc (1 : ℤ) M))` and bridged to arbitrary i.i.d.
probability spaces via `ProbabilityTheory.iIndepFun`), then for every residue $r \in \mathbb{Z}$,
$$
  \left|\mathbb{P}\!\left(\sum_{j=1}^n X_j \equiv r \pmod{\nu}\right) - \frac{1}{\nu}\right|
    \le \frac{\nu - 1}{\nu M} < \frac{1}{M}.
$$
In particular, $\mathbb{P}(\nu \mid \sum_{j=1}^n X_j) \to \nu^{-1}$ uniformly in $n \ge 1$ as
$M \to \infty$, and $(1 + \nu^2)^{-1} < \nu^{-1}$ for every $\nu \ge 1$.

## Main declarations

- **Single-step uniform residue counting**:
  `card_filter_modEq_Icc_one_eq`, `div_le_card_filter_modEq_Icc_one`,
  `card_filter_modEq_Icc_one_le_add_div`, `card_filter_modEq_Icc_one_le`,
  `abs_card_filter_modEq_Icc_one_div_sub_inv_le_sub_one_div`,
  `abs_card_filter_modEq_Icc_one_div_sub_inv_le`, `uniformOn_Icc_one_modEq_eq`,
  `uniformOn_Icc_one_real_modEq_eq`, `div_div_le_uniformOn_Icc_one_modEq`,
  `uniformOn_Icc_one_modEq_le_add_div`, `abs_uniformOn_Icc_one_real_modEq_sub_inv_le`.
- **Fubini coordinate peeling and non-asymptotic bounds**:
  `measure_pi_uniformOn_Icc_one_modEq_sum_eq_lintegral`,
  `div_div_le_measure_pi_uniformOn_Icc_one_modEq_sum`,
  `measure_pi_uniformOn_Icc_one_modEq_sum_le_add_div`,
  `abs_measureReal_pi_uniformOn_Icc_one_modEq_sum_succ_sub_inv_le_sub_one_div`,
  `abs_measureReal_pi_uniformOn_Icc_one_modEq_sum_succ_sub_inv_le`,
  `abs_measureReal_modEq_sum_sub_inv_le_sub_one_div`,
  `abs_measureReal_modEq_sum_sub_inv_le`, `abs_measureReal_dvd_sum_sub_inv_le`,
  `abs_measureReal_dvd_sum_sub_inv_lt`,
  `measureReal_pi_uniformOn_Icc_one_modEq_sum_eq_inv_of_dvd`,
  `hasLaw_eval_uniformOn_Icc_one`, `iIndepFun_eval_uniformOn_Icc_one`,
  `abs_measureReal_modEq_sum_sub_inv_le_of_iIndepFun`,
  `abs_measureReal_dvd_sum_sub_inv_le_of_iIndepFun`.
- **Uniform and sequential modular limit theorems**:
  `tendsto_measureReal_modEq_sum_uniformOn_uniform`,
  `tendsto_measureReal_dvd_sum_uniformOn_uniform`,
  `tendsto_measureReal_modEq_sum_uniformOn_filter`,
  `tendsto_measureReal_dvd_sum_uniformOn`,
  `tendsto_measureReal_dvd_sum_uniformOn_atTop_M`.
- **Event monotonicity and Pittel's non-asymptotic sharpness bound**:
  `measureReal_subset_dvd_sum_le`, `limsup_measureReal_subset_dvd_sum_le`,
  `inv_one_add_sq_lt_inv`.
- **Concrete non-vacuity and sharpness witnesses**:
  `measureReal_pi_uniformOn_Icc_one_dvd_sum_three_three_one`,
  `measureReal_pi_uniformOn_Icc_one_dvd_sum_three_four_one`,
  `measureReal_pi_uniformOn_Icc_one_dvd_sum_three_three_two`,
  `measureReal_pi_uniformOn_Icc_one_dvd_sum_zero_sharpness`.

## Source correspondence

- `main.tex` (`arXiv:2210.00656`):
  - Section 1, lines 119–121 (remark following Theorem `\ref{second}`, citing Huseyin Acan):
    `abs_measureReal_dvd_sum_sub_inv_le`, `tendsto_measureReal_dvd_sum_uniformOn_uniform`,
    `tendsto_measureReal_dvd_sum_uniformOn`, `inv_one_add_sq_lt_inv`.
  - Section 4, lines 1052–1056 (note following Theorem `\ref{newthm2}`):
    `measureReal_subset_dvd_sum_le`, `limsup_measureReal_subset_dvd_sum_le`,
    `inv_one_add_sq_lt_inv`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2210_00656

/-! ### Arithmetic helper for modular interval deviation -/

private lemma abs_sub_inv_le_of_div_le_le_add_div
    {ν M : ℕ} (hν : 1 ≤ ν) (hM : 1 ≤ M) {p : ℝ}
    (hlo : ((M / ν : ℕ) : ℝ) / (M : ℝ) ≤ p)
    (hhi : p ≤ (((M + ν - 1) / ν : ℕ) : ℝ) / (M : ℝ)) :
    |p - (ν : ℝ)⁻¹| ≤ ((ν : ℝ) - 1) / ((M : ℝ) * ν) := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hν_pos : (0 : ℝ) < ν := by exact_mod_cast hν
  have hM_eq : (M : ℝ) = (ν : ℝ) * ((M / ν : ℕ) : ℝ) + ((M % ν : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod M ν).symm
  have hlow_diff : -(((ν : ℝ) - 1) / ((M : ℝ) * ν)) ≤ p - (ν : ℝ)⁻¹ := by
    have hrem_lt : M % ν ≤ ν - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt M hν)
    have hrem_real : ((M % ν : ℕ) : ℝ) ≤ (ν : ℝ) - 1 := by
      rw [← Nat.cast_one, ← Nat.cast_sub hν]
      exact_mod_cast hrem_lt
    have hcalc : ((M / ν : ℕ) : ℝ) / (M : ℝ) - (ν : ℝ)⁻¹ =
        -((M % ν : ℕ) : ℝ) / ((M : ℝ) * ν) := by
      field_simp [hM_pos.ne', hν_pos.ne']
      rw [hM_eq]
      ring
    have hle1 : -(((ν : ℝ) - 1) / ((M : ℝ) * ν)) ≤ -((M % ν : ℕ) : ℝ) / ((M : ℝ) * ν) := by
      rw [neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right hrem_real (by positivity)
    linarith
  have hhigh_diff : p - (ν : ℝ)⁻¹ ≤ ((ν : ℝ) - 1) / ((M : ℝ) * ν) := by
    by_cases hmod : M % ν = 0
    · have hdiv_eq : (M + ν - 1) / ν = M / ν := by
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
        have hk1 : 1 ≤ k := by
          rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · simp at hk; omega
          · exact hkpos
        rw [hk, Nat.mul_div_right _ hν]
        have hlt : ν * k + ν - 1 = ν * k + (ν - 1) := by omega
        rw [hlt, Nat.mul_add_div hν, Nat.div_eq_of_lt (by omega), add_zero]
      have hM_mul : (M : ℝ) = (ν : ℝ) * ((M / ν : ℕ) : ℝ) := by
        rw [hM_eq, hmod, Nat.cast_zero, add_zero]
      have hq_pos : (0 : ℝ) < ((M / ν : ℕ) : ℝ) := by
        by_contra hq0
        have hq' : ((M / ν : ℕ) : ℝ) = 0 := le_antisymm (not_lt.mp hq0) (Nat.cast_nonneg _)
        rw [hq', mul_zero] at hM_mul
        linarith
      have htop : (((M + ν - 1) / ν : ℕ) : ℝ) / (M : ℝ) = (ν : ℝ)⁻¹ := by
        rw [hdiv_eq, hM_mul, div_mul_cancel_right₀ hq_pos.ne']
      have hnum : (0 : ℝ) ≤ ((ν : ℝ) - 1) / ((M : ℝ) * ν) := by
        have hν1 : (1 : ℝ) ≤ ν := by exact_mod_cast hν
        positivity
      linarith
    · have hmod_pos : 1 ≤ M % ν := Nat.pos_of_ne_zero hmod
      have hdiv_eq : (M + ν - 1) / ν = M / ν + 1 := by
        have hM_nat : M = ν * (M / ν) + M % ν := (Nat.div_add_mod M ν).symm
        have hsplit : M + ν - 1 = ν * (M / ν + 1) + (M % ν - 1) := by
          rw [mul_add, mul_one]
          omega
        have hrem_lt : M % ν - 1 < ν := by
          have := Nat.mod_lt M hν
          omega
        rw [hsplit, Nat.mul_add_div hν, Nat.div_eq_of_lt hrem_lt, add_zero]
      have hrem_real : (1 : ℝ) ≤ ((M % ν : ℕ) : ℝ) := by exact_mod_cast hmod_pos
      have hcalc : (((M + ν - 1) / ν : ℕ) : ℝ) / (M : ℝ) - (ν : ℝ)⁻¹ =
          ((ν : ℝ) - ((M % ν : ℕ) : ℝ)) / ((M : ℝ) * ν) := by
        rw [hdiv_eq, Nat.cast_add, Nat.cast_one]
        field_simp [hM_pos.ne', hν_pos.ne']
        rw [hM_eq]
        ring
      have hle2 : ((ν : ℝ) - ((M % ν : ℕ) : ℝ)) / ((M : ℝ) * ν) ≤
          ((ν : ℝ) - 1) / ((M : ℝ) * ν) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
  exact abs_sub_le_iff.mpr ⟨hhigh_diff, by linarith⟩

private lemma div_sub_one_lt_inv {ν M : ℕ} (hν : 1 ≤ ν) (hM : 1 ≤ M) :
    ((ν : ℝ) - 1) / ((M : ℝ) * ν) < (M : ℝ)⁻¹ := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hν_pos : (0 : ℝ) < ν := by exact_mod_cast hν
  calc
    ((ν : ℝ) - 1) / ((M : ℝ) * ν) < (ν : ℝ) / ((M : ℝ) * ν) :=
      div_lt_div_of_pos_right (by linarith) (by positivity)
    _ = (M : ℝ)⁻¹ := by
      rw [div_mul_cancel_right₀ hν_pos.ne']

private lemma div_sub_one_le_inv {ν M : ℕ} (hν : 1 ≤ ν) (hM : 1 ≤ M) :
    ((ν : ℝ) - 1) / ((M : ℝ) * ν) ≤ (M : ℝ)⁻¹ :=
  (div_sub_one_lt_inv hν hM).le

/-! ### Single-step uniform residue counting on `{1, ..., M}` -/

section SingleStep

/-- Exact cardinality of the residue class `k ≡ r [ZMOD ν]` inside `{1, ..., M}` for `1 ≤ ν`. -/
theorem card_filter_modEq_Icc_one_eq {ν M : ℕ} (hν : 1 ≤ ν) (r : ℤ) :
    ((Finset.Icc (1 : ℤ) M).filter (fun k ↦ k ≡ r [ZMOD ν])).card =
      M / ν + if ((r - 1) % (ν : ℤ)).toNat < M % ν then 1 else 0 := by
  let r₀ : ℕ := ((r - 1) % (ν : ℤ)).toNat
  have hν_pos : (0 : ℤ) < ν := by exact_mod_cast hν
  have hr₀_nonneg : 0 ≤ (r - 1) % (ν : ℤ) := Int.emod_nonneg _ hν_pos.ne'
  have hr₀_lt : (r - 1) % (ν : ℤ) < ν := Int.emod_lt_of_pos _ hν_pos
  have hr₀_cast : (r₀ : ℤ) = (r - 1) % (ν : ℤ) := Int.toNat_of_nonneg hr₀_nonneg
  have hr₀_nat_lt : r₀ < ν := by omega
  let q : ℕ := M / ν + if r₀ < M % ν then 1 else 0
  symm
  change q = _
  rw [← Finset.card_range q]
  refine Finset.card_bij (fun a _ ↦ ((a * ν + r₀ : ℕ) : ℤ) + 1) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_range] at ha
    have hM_eq : ν * (M / ν) + M % ν = M := Nat.div_add_mod M ν
    have ha_lt : a * ν + r₀ < M := by
      by_cases hrem : r₀ < M % ν
      · simp only [q, hrem, ↓reduceIte] at ha
        have hmul : a * ν ≤ (M / ν) * ν := Nat.mul_le_mul_right ν (Nat.lt_succ_iff.mp ha)
        nlinarith
      · simp only [q, hrem, ↓reduceIte] at ha
        have hmul : ν * (a + 1) ≤ ν * (M / ν) := by
          simpa [mul_comm] using Nat.mul_le_mul_right ν ha
        rw [mul_add, mul_one, mul_comm ν a] at hmul
        omega
    have hmod_r₀ : (r₀ : ℤ) ≡ r - 1 [ZMOD ν] := by
      rw [hr₀_cast]
      exact Int.mod_modEq (r - 1) ν
    have hmod : (((a * ν + r₀ : ℕ) : ℤ) + 1) ≡ r [ZMOD ν] := by
      have hmul_mod : ((a : ℤ) * ν + (r₀ : ℤ)) ≡ (r₀ : ℤ) [ZMOD ν] := by
        simp
      have hstep : (((a * ν + r₀ : ℕ) : ℤ) + 1) = ((a : ℤ) * ν + (r₀ : ℤ)) + 1 := by
        push_cast; ring
      rw [hstep]
      simpa using (hmul_mod.trans hmod_r₀).add_right 1
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, hmod⟩
  · intro a₁ _ a₂ _ h
    have h' : a₁ * ν + r₀ = a₂ * ν + r₀ := by omega
    exact Nat.eq_of_mul_eq_mul_right hν (Nat.add_right_cancel h')
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    rcases hk with ⟨⟨hk1, hkM⟩, hkmod⟩
    let j : ℕ := (k - 1).toNat
    have hj_cast : (j : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
    have hj_lt : j < M := by omega
    have hj_mod : j % ν = r₀ := by
      have hmod1 : (j : ℤ) ≡ r - 1 [ZMOD ν] := by
        rw [hj_cast]
        exact hkmod.sub_right 1
      rw [Int.ModEq] at hmod1
      have hrem_eq : ((j % ν : ℕ) : ℤ) = (j : ℤ) % (ν : ℤ) := Int.natCast_mod j ν
      omega
    have hdiv : j / ν * ν + r₀ = j := by
      rw [← hj_mod, mul_comm, Nat.div_add_mod j ν]
    refine ⟨j / ν, Finset.mem_range.mpr ?_, by omega⟩
    have hM_eq : ν * (M / ν) + M % ν = M := Nat.div_add_mod M ν
    by_cases hrem : r₀ < M % ν
    · simp only [q, hrem, ↓reduceIte]
      by_contra hge
      rw [not_lt] at hge
      have hmul : (M / ν + 1) * ν ≤ (j / ν) * ν := Nat.mul_le_mul_right ν hge
      have hmod_lt : M % ν < ν := Nat.mod_lt M hν
      nlinarith
    · simp only [q, hrem, ↓reduceIte]
      by_contra hge
      rw [not_lt] at hge
      have hmul : (M / ν) * ν ≤ (j / ν) * ν := Nat.mul_le_mul_right ν hge
      nlinarith

/-- Lower bound `M / ν` on the number of elements in `{1, ..., M}` congruent to `r` mod `ν`. -/
theorem div_le_card_filter_modEq_Icc_one {ν M : ℕ} (hν : 1 ≤ ν) (r : ℤ) :
    M / ν ≤ ((Finset.Icc (1 : ℤ) M).filter (fun k ↦ k ≡ r [ZMOD ν])).card := by
  rw [card_filter_modEq_Icc_one_eq hν r]
  exact Nat.le_add_right _ _

/-- Sharp upper bound `(M + ν - 1) / ν` on the number of elements in `{1, ..., M}` congruent to
`r` modulo `ν`. -/
theorem card_filter_modEq_Icc_one_le_add_div {ν M : ℕ} (hν : 1 ≤ ν) (r : ℤ) :
    ((Finset.Icc (1 : ℤ) M).filter (fun k ↦ k ≡ r [ZMOD ν])).card ≤ (M + ν - 1) / ν := by
  rw [card_filter_modEq_Icc_one_eq hν r]
  split_ifs with hrem
  · have hmod_pos : 1 ≤ M % ν := lt_of_le_of_lt (Nat.zero_le _) hrem
    have hM_eq : M = ν * (M / ν) + M % ν := (Nat.div_add_mod M ν).symm
    have hsplit : M + ν - 1 = ν * (M / ν + 1) + (M % ν - 1) := by
      rw [mul_add, mul_one]
      omega
    rw [hsplit, Nat.mul_add_div hν]
    exact Nat.le_add_right _ _
  · rw [add_zero]
    exact Nat.div_le_div_right (by omega)

/-- Upper bound `M / ν + 1` on the number of elements in `{1, ..., M}` congruent to `r` mod `ν`. -/
theorem card_filter_modEq_Icc_one_le {ν M : ℕ} (hν : 1 ≤ ν) (r : ℤ) :
    ((Finset.Icc (1 : ℤ) M).filter (fun k ↦ k ≡ r [ZMOD ν])).card ≤ M / ν + 1 := by
  rw [card_filter_modEq_Icc_one_eq hν r]
  split_ifs <;> omega

/-- Sharp single-step residue deviation bound: for `1 ≤ ν` and `1 ≤ M`, the proportion of
`{1, ..., M}` congruent to `r` modulo `ν` differs from `ν⁻¹` by at most `(ν - 1) / (M * ν)`. -/
theorem abs_card_filter_modEq_Icc_one_div_sub_inv_le_sub_one_div
    {ν M : ℕ} (hν : 1 ≤ ν) (hM : 1 ≤ M) (r : ℤ) :
    |(((Finset.Icc (1 : ℤ) M).filter (fun k ↦ k ≡ r [ZMOD ν])).card : ℝ) / (M : ℝ) -
        (ν : ℝ)⁻¹| ≤
      ((ν : ℝ) - 1) / ((M : ℝ) * ν) := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  refine abs_sub_inv_le_of_div_le_le_add_div hν hM ?_ ?_
  · exact div_le_div_of_nonneg_right
      (by exact_mod_cast div_le_card_filter_modEq_Icc_one hν r) hM_pos.le
  · exact div_le_div_of_nonneg_right
      (by exact_mod_cast card_filter_modEq_Icc_one_le_add_div hν r) hM_pos.le

/-- Single-step uniform residue bound: for `1 ≤ ν` and `1 ≤ M`, the proportion of `{1, ..., M}`
congruent to `r` modulo `ν` differs from `ν⁻¹` by at most `M⁻¹`. -/
theorem abs_card_filter_modEq_Icc_one_div_sub_inv_le
    {ν M : ℕ} (hν : 1 ≤ ν) (hM : 1 ≤ M) (r : ℤ) :
    |(((Finset.Icc (1 : ℤ) M).filter (fun k ↦ k ≡ r [ZMOD ν])).card : ℝ) / (M : ℝ) -
        (ν : ℝ)⁻¹| ≤
      (M : ℝ)⁻¹ :=
  (abs_card_filter_modEq_Icc_one_div_sub_inv_le_sub_one_div hν hM r).trans
    (div_sub_one_le_inv hν hM)

/-- The `ℝ≥0∞`-measure (zero when `M = 0`) of `{k | k ≡ r [ZMOD ν]}` under `uniformOn` on
`{1, ..., M}`. -/
theorem uniformOn_Icc_one_modEq_eq (ν M : ℕ) (r : ℤ) :
    uniformOn (Set.Icc (1 : ℤ) M) {k | k ≡ r [ZMOD ν]} =
      (((Finset.Icc (1 : ℤ) M).filter (fun k ↦ k ≡ r [ZMOD ν])).card : ℝ≥0∞) / M := by
  rw [← uniformOn_inter_self (Set.finite_Icc (1 : ℤ) M)]
  have hinter : Set.Icc (1 : ℤ) M ∩ {k | k ≡ r [ZMOD ν]} =
      ((Finset.Icc (1 : ℤ) M).filter (fun k ↦ k ≡ r [ZMOD ν]) : Set ℤ) := by
    ext k
    simp
  have hsub : (Finset.Icc (1 : ℤ) M).filter (fun k ↦ k ≡ r [ZMOD ν]) ⊆ Finset.Icc (1 : ℤ) M :=
    Finset.filter_subset _ _
  have hcard : (Finset.Icc (1 : ℤ) M).card = M := by
    rw [Int.card_Icc]
    omega
  rw [hinter, ← Finset.coe_Icc, uniformOn_apply_finset, Finset.inter_eq_right.mpr hsub, hcard]

/-- The real measure (zero when `M = 0`) of `{k | k ≡ r [ZMOD ν]}` under `uniformOn` on
`{1, ..., M}`. -/
theorem uniformOn_Icc_one_real_modEq_eq (ν M : ℕ) (r : ℤ) :
    (uniformOn (Set.Icc (1 : ℤ) M)).real {k | k ≡ r [ZMOD ν]} =
      (((Finset.Icc (1 : ℤ) M).filter (fun k ↦ k ≡ r [ZMOD ν])).card : ℝ) / M := by
  rw [measureReal_def, uniformOn_Icc_one_modEq_eq, ENNReal.toReal_div]
  simp

/-- Lower bound `(M / ν) / M` in `ℝ≥0∞` for the single-step residue probability. -/
theorem div_div_le_uniformOn_Icc_one_modEq {ν M : ℕ} (hν : 1 ≤ ν) (r : ℤ) :
    ((M / ν : ℕ) : ℝ≥0∞) / M ≤ uniformOn (Set.Icc (1 : ℤ) M) {k | k ≡ r [ZMOD ν]} := by
  rw [uniformOn_Icc_one_modEq_eq]
  exact ENNReal.div_le_div_right (by exact_mod_cast div_le_card_filter_modEq_Icc_one hν r) _

/-- Sharp upper bound `((M + ν - 1) / ν) / M` in `ℝ≥0∞` for the single-step residue probability. -/
theorem uniformOn_Icc_one_modEq_le_add_div {ν M : ℕ} (hν : 1 ≤ ν) (r : ℤ) :
    uniformOn (Set.Icc (1 : ℤ) M) {k | k ≡ r [ZMOD ν]} ≤
      (((M + ν - 1) / ν : ℕ) : ℝ≥0∞) / M := by
  rw [uniformOn_Icc_one_modEq_eq]
  exact ENNReal.div_le_div_right (by exact_mod_cast card_filter_modEq_Icc_one_le_add_div hν r) _

/-- Single-step uniform residue probability bound on `uniformOn (Set.Icc (1 : ℤ) M)`. -/
theorem abs_uniformOn_Icc_one_real_modEq_sub_inv_le
    {ν M : ℕ} (hν : 1 ≤ ν) (hM : 1 ≤ M) (r : ℤ) :
    |(uniformOn (Set.Icc (1 : ℤ) M)).real {k | k ≡ r [ZMOD ν]} - (ν : ℝ)⁻¹| ≤ (M : ℝ)⁻¹ := by
  rw [uniformOn_Icc_one_real_modEq_eq]
  exact abs_card_filter_modEq_Icc_one_div_sub_inv_le hν hM r

end SingleStep

/-! ### Coordinate peeling, Fubini reduction, and non-asymptotic bounds -/

section ProductBounds

/-- Fubini / one-coordinate conditioning identity for the sum of `n + 1` i.i.d. uniform integers on
`{1, ..., M}`: peeling off coordinate `0` via `measurePreserving_piFinSuccAbove` expresses the
congruence probability as a lower integral of single-step shifted residue probabilities. -/
theorem measure_pi_uniformOn_Icc_one_modEq_sum_eq_lintegral
    (ν M n : ℕ) (r : ℤ) :
    (Measure.pi (fun _ : Fin (n + 1) ↦ uniformOn (Set.Icc (1 : ℤ) M)))
        {X : Fin (n + 1) → ℤ | (∑ j, X j) ≡ r [ZMOD ν]} =
      ∫⁻ y : Fin n → ℤ,
        uniformOn (Set.Icc (1 : ℤ) M) {x : ℤ | x ≡ r - ∑ j, y j [ZMOD ν]}
        ∂(Measure.pi (fun _ : Fin n ↦ uniformOn (Set.Icc (1 : ℤ) M))) := by
  let μ₀ : Measure ℤ := uniformOn (Set.Icc (1 : ℤ) M)
  let S : Set (Fin (n + 1) → ℤ) := {X : Fin (n + 1) → ℤ | (∑ j, X j) ≡ r [ZMOD ν]}
  have hS : MeasurableSet S := by
    have hsum : Measurable (fun X : Fin (n + 1) → ℤ ↦ ∑ j, X j) :=
      Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
    exact (MeasurableSet.of_discrete (s := {z : ℤ | z ≡ r [ZMOD ν]})).preimage hsum
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℤ) 0
  have hmp : MeasurePreserving e.symm (μ₀.prod (Measure.pi fun _ : Fin n ↦ μ₀))
      (Measure.pi fun _ : Fin (n + 1) ↦ μ₀) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ₀) 0).symm
  rw [← hmp.measure_preimage hS.nullMeasurableSet, Measure.prod_apply_symm (e.symm.measurable hS)]
  refine lintegral_congr fun y ↦ congrArg μ₀ ?_
  ext x
  simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, e,
    MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ]
  simp only [Int.modEq_iff_dvd]
  have heq : r - (x + ∑ j : Fin n, y j) = (r - ∑ j : Fin n, y j) - x := by ring
  rw [heq]

/-- Lower bound `(M / ν) / M` in `ℝ≥0∞` for the modular sum congruence on `Fin (n + 1)`. -/
theorem div_div_le_measure_pi_uniformOn_Icc_one_modEq_sum
    {ν M : ℕ} (hν : 1 ≤ ν) (hM : 1 ≤ M) (n : ℕ) (r : ℤ) :
    ((M / ν : ℕ) : ℝ≥0∞) / M ≤
      (Measure.pi (fun _ : Fin (n + 1) ↦ uniformOn (Set.Icc (1 : ℤ) M)))
        {X : Fin (n + 1) → ℤ | (∑ j, X j) ≡ r [ZMOD ν]} := by
  have : IsProbabilityMeasure (uniformOn (Set.Icc (1 : ℤ) M)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformOn_Icc_int (by exact_mod_cast hM)
  rw [measure_pi_uniformOn_Icc_one_modEq_sum_eq_lintegral]
  calc
    ((M / ν : ℕ) : ℝ≥0∞) / M
      = ∫⁻ _ : Fin n → ℤ, ((M / ν : ℕ) : ℝ≥0∞) / M
          ∂(Measure.pi (fun _ : Fin n ↦ uniformOn (Set.Icc (1 : ℤ) M))) := by
        rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ y : Fin n → ℤ,
          uniformOn (Set.Icc (1 : ℤ) M) {x : ℤ | x ≡ r - ∑ j, y j [ZMOD ν]}
          ∂(Measure.pi (fun _ : Fin n ↦ uniformOn (Set.Icc (1 : ℤ) M))) :=
        lintegral_mono fun y ↦ div_div_le_uniformOn_Icc_one_modEq hν (r - ∑ j, y j)

/-- Sharp upper bound `((M + ν - 1) / ν) / M` in `ℝ≥0∞` for the modular sum congruence on
`Fin (n + 1)`. -/
theorem measure_pi_uniformOn_Icc_one_modEq_sum_le_add_div
    {ν M : ℕ} (hν : 1 ≤ ν) (hM : 1 ≤ M) (n : ℕ) (r : ℤ) :
    (Measure.pi (fun _ : Fin (n + 1) ↦ uniformOn (Set.Icc (1 : ℤ) M)))
        {X : Fin (n + 1) → ℤ | (∑ j, X j) ≡ r [ZMOD ν]} ≤
      (((M + ν - 1) / ν : ℕ) : ℝ≥0∞) / M := by
  have : IsProbabilityMeasure (uniformOn (Set.Icc (1 : ℤ) M)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformOn_Icc_int (by exact_mod_cast hM)
  rw [measure_pi_uniformOn_Icc_one_modEq_sum_eq_lintegral]
  calc
    ∫⁻ y : Fin n → ℤ,
        uniformOn (Set.Icc (1 : ℤ) M) {x : ℤ | x ≡ r - ∑ j, y j [ZMOD ν]}
        ∂(Measure.pi (fun _ : Fin n ↦ uniformOn (Set.Icc (1 : ℤ) M)))
      ≤ ∫⁻ _ : Fin n → ℤ, (((M + ν - 1) / ν : ℕ) : ℝ≥0∞) / M
          ∂(Measure.pi (fun _ : Fin n ↦ uniformOn (Set.Icc (1 : ℤ) M))) :=
        lintegral_mono fun y ↦ uniformOn_Icc_one_modEq_le_add_div hν (r - ∑ j, y j)
    _ = (((M + ν - 1) / ν : ℕ) : ℝ≥0∞) / M := by
        rw [lintegral_const, measure_univ, mul_one]

/-- Sharp bound on the modular sum probability for `n + 1` independent uniform integers on
`{1, ..., M}`: `|P(∑ X_j ≡ r [ZMOD ν]) - ν⁻¹| ≤ (ν - 1) / (M * ν)`. -/
theorem abs_measureReal_pi_uniformOn_Icc_one_modEq_sum_succ_sub_inv_le_sub_one_div
    {ν M : ℕ} (hν : 1 ≤ ν) (hM : 1 ≤ M) (n : ℕ) (r : ℤ) :
    |(Measure.pi (fun _ : Fin (n + 1) ↦ uniformOn (Set.Icc (1 : ℤ) M))).real
        {X : Fin (n + 1) → ℤ | (∑ j, X j) ≡ r [ZMOD ν]} - (ν : ℝ)⁻¹| ≤
      ((ν : ℝ) - 1) / ((M : ℝ) * ν) := by
  have : IsProbabilityMeasure (uniformOn (Set.Icc (1 : ℤ) M)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformOn_Icc_int (by exact_mod_cast hM)
  have hM_ne : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  have hlo : ((M / ν : ℕ) : ℝ) / (M : ℝ) ≤
      (Measure.pi (fun _ : Fin (n + 1) ↦ uniformOn (Set.Icc (1 : ℤ) M))).real
        {X : Fin (n + 1) → ℤ | (∑ j, X j) ≡ r [ZMOD ν]} := by
    have h := ENNReal.toReal_mono (measure_ne_top _ _)
      (div_div_le_measure_pi_uniformOn_Icc_one_modEq_sum hν hM n r)
    simpa [measureReal_def, ENNReal.toReal_div] using h
  have hhi :
      (Measure.pi (fun _ : Fin (n + 1) ↦ uniformOn (Set.Icc (1 : ℤ) M))).real
        {X : Fin (n + 1) → ℤ | (∑ j, X j) ≡ r [ZMOD ν]} ≤
      (((M + ν - 1) / ν : ℕ) : ℝ) / (M : ℝ) := by
    have htop : ((((M + ν - 1) / ν : ℕ) : ℝ≥0∞) / M) ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hM_ne
    have h := ENNReal.toReal_mono htop
      (measure_pi_uniformOn_Icc_one_modEq_sum_le_add_div hν hM n r)
    simpa [measureReal_def, ENNReal.toReal_div] using h
  exact abs_sub_inv_le_of_div_le_le_add_div hν hM hlo hhi

/-- Acan's Fubini bound for `n + 1` independent uniform integers on `{1, ..., M}`: for any
modulus `ν ≥ 1`, endpoint `M ≥ 1`, and residue `r : ℤ`,
`|P(∑ X_j ≡ r [ZMOD ν]) - ν⁻¹| ≤ M⁻¹`. -/
theorem abs_measureReal_pi_uniformOn_Icc_one_modEq_sum_succ_sub_inv_le
    {ν M : ℕ} (hν : 1 ≤ ν) (hM : 1 ≤ M) (n : ℕ) (r : ℤ) :
    |(Measure.pi (fun _ : Fin (n + 1) ↦ uniformOn (Set.Icc (1 : ℤ) M))).real
        {X : Fin (n + 1) → ℤ | (∑ j, X j) ≡ r [ZMOD ν]} - (ν : ℝ)⁻¹| ≤
      (M : ℝ)⁻¹ :=
  (abs_measureReal_pi_uniformOn_Icc_one_modEq_sum_succ_sub_inv_le_sub_one_div hν hM n r).trans
    (div_sub_one_le_inv hν hM)

/-- General `n ≥ 1` sharp modular congruence bound:
`|P(∑ X_j ≡ r [ZMOD ν]) - ν⁻¹| ≤ (ν - 1) / (M * ν)`. -/
theorem abs_measureReal_modEq_sum_sub_inv_le_sub_one_div
    {ν M n : ℕ} (hν : 1 ≤ ν) (hM : 1 ≤ M) (hn : 1 ≤ n) (r : ℤ) :
    |(Measure.pi (fun _ : Fin n ↦ uniformOn (Set.Icc (1 : ℤ) M))).real
        {X : Fin n → ℤ | (∑ j, X j) ≡ r [ZMOD ν]} - (ν : ℝ)⁻¹| ≤
      ((ν : ℝ) - 1) / ((M : ℝ) * ν) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
  exact abs_measureReal_pi_uniformOn_Icc_one_modEq_sum_succ_sub_inv_le_sub_one_div hν hM m r

/-- General `n ≥ 1` modular congruence bound: for any `ν ≥ 1`, `M ≥ 1`, `n ≥ 1`, and `r : ℤ`,
`|P(∑ X_j ≡ r [ZMOD ν]) - ν⁻¹| ≤ M⁻¹`. -/
theorem abs_measureReal_modEq_sum_sub_inv_le
    {ν M n : ℕ} (hν : 1 ≤ ν) (hM : 1 ≤ M) (hn : 1 ≤ n) (r : ℤ) :
    |(Measure.pi (fun _ : Fin n ↦ uniformOn (Set.Icc (1 : ℤ) M))).real
        {X : Fin n → ℤ | (∑ j, X j) ≡ r [ZMOD ν]} - (ν : ℝ)⁻¹| ≤
      (M : ℝ)⁻¹ :=
  (abs_measureReal_modEq_sum_sub_inv_le_sub_one_div hν hM hn r).trans (div_sub_one_le_inv hν hM)

/-- General `n ≥ 1` modular divisibility bound: for any `ν ≥ 1`, `M ≥ 1`, and `n ≥ 1`,
`|P(ν ∣ ∑ X_j) - ν⁻¹| ≤ M⁻¹`. -/
theorem abs_measureReal_dvd_sum_sub_inv_le
    {ν M n : ℕ} (hν : 1 ≤ ν) (hM : 1 ≤ M) (hn : 1 ≤ n) :
    |(Measure.pi (fun _ : Fin n ↦ uniformOn (Set.Icc (1 : ℤ) M))).real
        {X : Fin n → ℤ | (ν : ℤ) ∣ ∑ j, X j} - (ν : ℝ)⁻¹| ≤
      (M : ℝ)⁻¹ := by
  have hev : {X : Fin n → ℤ | (ν : ℤ) ∣ ∑ j, X j} =
      {X : Fin n → ℤ | (∑ j, X j) ≡ 0 [ZMOD ν]} := by
    ext X
    simp [Int.modEq_zero_iff_dvd]
  rw [hev]
  exact abs_measureReal_modEq_sum_sub_inv_le hν hM hn 0

/-- Strict general `n ≥ 1` modular divisibility bound: for any `ν ≥ 1`, `M ≥ 1`, and `n ≥ 1`,
`|P(ν ∣ ∑ X_j) - ν⁻¹| < M⁻¹`. -/
theorem abs_measureReal_dvd_sum_sub_inv_lt
    {ν M n : ℕ} (hν : 1 ≤ ν) (hM : 1 ≤ M) (hn : 1 ≤ n) :
    |(Measure.pi (fun _ : Fin n ↦ uniformOn (Set.Icc (1 : ℤ) M))).real
        {X : Fin n → ℤ | (ν : ℤ) ∣ ∑ j, X j} - (ν : ℝ)⁻¹| <
      (M : ℝ)⁻¹ := by
  have hev : {X : Fin n → ℤ | (ν : ℤ) ∣ ∑ j, X j} =
      {X : Fin n → ℤ | (∑ j, X j) ≡ 0 [ZMOD ν]} := by
    ext X
    simp [Int.modEq_zero_iff_dvd]
  rw [hev]
  exact (abs_measureReal_modEq_sum_sub_inv_le_sub_one_div hν hM hn 0).trans_lt
    (div_sub_one_lt_inv hν hM)

/-- Exact modular congruence probability `ν⁻¹` whenever `ν ∣ M` and `1 ≤ ν, M, n`. -/
theorem measureReal_pi_uniformOn_Icc_one_modEq_sum_eq_inv_of_dvd
    {ν M n : ℕ} (hν : 1 ≤ ν) (hM : 1 ≤ M) (hn : 1 ≤ n) (hdvd : ν ∣ M) (r : ℤ) :
    (Measure.pi (fun _ : Fin n ↦ uniformOn (Set.Icc (1 : ℤ) M))).real
        {X : Fin n → ℤ | (∑ j, X j) ≡ r [ZMOD ν]} = (ν : ℝ)⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
  have : IsProbabilityMeasure (uniformOn (Set.Icc (1 : ℤ) M)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformOn_Icc_int (by exact_mod_cast hM)
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hM_ne : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  have hdiv_eq : (M + ν - 1) / ν = M / ν := by
    obtain ⟨k, hk⟩ := hdvd
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp at hk; omega
      · exact hkpos
    rw [hk, Nat.mul_div_right _ hν]
    have hlt : ν * k + ν - 1 = ν * k + (ν - 1) := by omega
    rw [hlt, Nat.mul_add_div hν, Nat.div_eq_of_lt (by omega), add_zero]
  have hlo : ((M / ν : ℕ) : ℝ) / (M : ℝ) ≤
      (Measure.pi (fun _ : Fin (m + 1) ↦ uniformOn (Set.Icc (1 : ℤ) M))).real
        {X : Fin (m + 1) → ℤ | (∑ j, X j) ≡ r [ZMOD ν]} := by
    have h := ENNReal.toReal_mono (measure_ne_top _ _)
      (div_div_le_measure_pi_uniformOn_Icc_one_modEq_sum hν hM m r)
    simpa [measureReal_def, ENNReal.toReal_div] using h
  have hhi :
      (Measure.pi (fun _ : Fin (m + 1) ↦ uniformOn (Set.Icc (1 : ℤ) M))).real
        {X : Fin (m + 1) → ℤ | (∑ j, X j) ≡ r [ZMOD ν]} ≤
      ((M / ν : ℕ) : ℝ) / (M : ℝ) := by
    have htop : ((((M + ν - 1) / ν : ℕ) : ℝ≥0∞) / M) ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hM_ne
    have h := ENNReal.toReal_mono htop
      (measure_pi_uniformOn_Icc_one_modEq_sum_le_add_div hν hM m r)
    rw [hdiv_eq] at h
    simpa [measureReal_def, ENNReal.toReal_div] using h
  have heq : (Measure.pi (fun _ : Fin (m + 1) ↦ uniformOn (Set.Icc (1 : ℤ) M))).real
      {X : Fin (m + 1) → ℤ | (∑ j, X j) ≡ r [ZMOD ν]} = ((M / ν : ℕ) : ℝ) / (M : ℝ) :=
    le_antisymm hhi hlo
  rw [heq]
  obtain ⟨k, hk⟩ := hdvd
  have hk_ne : (k : ℝ) ≠ 0 := by
    have hk_pos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp at hk; omega
      · exact hkpos
    exact_mod_cast hk_pos.ne'
  rw [hk, Nat.mul_div_right _ hν, Nat.cast_mul, div_mul_cancel_right₀ hk_ne]

/-- Each coordinate projection on `Measure.pi (fun _ : Fin n ↦ uniformOn (Set.Icc (1 : ℤ) M))`
has law `uniformOn (Set.Icc (1 : ℤ) M)` for `1 ≤ M`. -/
theorem hasLaw_eval_uniformOn_Icc_one {M : ℕ} (hM : 1 ≤ M) {n : ℕ} (j : Fin n) :
    HasLaw (fun X : Fin n → ℤ ↦ X j) (uniformOn (Set.Icc (1 : ℤ) M))
      (Measure.pi (fun _ : Fin n ↦ uniformOn (Set.Icc (1 : ℤ) M))) := by
  have : IsProbabilityMeasure (uniformOn (Set.Icc (1 : ℤ) M)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformOn_Icc_int (by exact_mod_cast hM)
  exact ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩

/-- The coordinate projections on `Measure.pi (fun _ : Fin n ↦ uniformOn (Set.Icc (1 : ℤ) M))`
are mutually independent for `1 ≤ M`. -/
theorem iIndepFun_eval_uniformOn_Icc_one {M : ℕ} (hM : 1 ≤ M) (n : ℕ) :
    iIndepFun (fun (j : Fin n) (X : Fin n → ℤ) ↦ X j)
      (Measure.pi (fun _ : Fin n ↦ uniformOn (Set.Icc (1 : ℤ) M))) := by
  have : IsProbabilityMeasure (uniformOn (Set.Icc (1 : ℤ) M)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformOn_Icc_int (by exact_mod_cast hM)
  exact iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)

/-- Arbitrary-space i.i.d. bridge for modular sum congruence bounds. -/
theorem abs_measureReal_modEq_sum_sub_inv_le_of_iIndepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν M n : ℕ} (hν : 1 ≤ ν) (hM : 1 ≤ M) (hn : 1 ≤ n) (r : ℤ)
    {X : Fin n → Ω → ℤ} (h_indep : iIndepFun X P)
    (h_law : ∀ j, HasLaw (X j) (uniformOn (Set.Icc (1 : ℤ) M)) P) :
    |P.real {ω | (∑ j, X j ω) ≡ r [ZMOD ν]} - (ν : ℝ)⁻¹| ≤ (M : ℝ)⁻¹ := by
  have hmap : P.map (fun ω j ↦ X j ω) =
      Measure.pi (fun _ : Fin n ↦ uniformOn (Set.Icc (1 : ℤ) M)) := by
    rw [h_indep.map_fun_eq_pi_map (fun j ↦ (h_law j).aemeasurable)]
    congr 1
    ext j : 1
    exact (h_law j).map_eq
  let S : Set (Fin n → ℤ) := {x : Fin n → ℤ | (∑ j, x j) ≡ r [ZMOD ν]}
  have hS : MeasurableSet S := by
    have hsum : Measurable (fun x : Fin n → ℤ ↦ ∑ j, x j) :=
      Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
    exact (MeasurableSet.of_discrete (s := {z : ℤ | z ≡ r [ZMOD ν]})).preimage hsum
  have hae : AEMeasurable (fun ω j ↦ X j ω) P :=
    AEMeasurable.of_eval fun j ↦ (h_law j).aemeasurable
  have hreal : P.real {ω | (∑ j, X j ω) ≡ r [ZMOD ν]} =
      (Measure.pi (fun _ : Fin n ↦ uniformOn (Set.Icc (1 : ℤ) M))).real S := by
    have hpre : {ω | (∑ j, X j ω) ≡ r [ZMOD ν]} = (fun ω j ↦ X j ω) ⁻¹' S := rfl
    rw [hpre, ← hmap, measureReal_def, measureReal_def, Measure.map_apply_of_aemeasurable hae hS]
  rw [hreal]
  exact abs_measureReal_modEq_sum_sub_inv_le hν hM hn r

/-- Arbitrary-space i.i.d. bridge for modular sum divisibility bounds. -/
theorem abs_measureReal_dvd_sum_sub_inv_le_of_iIndepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν M n : ℕ} (hν : 1 ≤ ν) (hM : 1 ≤ M) (hn : 1 ≤ n)
    {X : Fin n → Ω → ℤ} (h_indep : iIndepFun X P)
    (h_law : ∀ j, HasLaw (X j) (uniformOn (Set.Icc (1 : ℤ) M)) P) :
    |P.real {ω | (ν : ℤ) ∣ ∑ j, X j ω} - (ν : ℝ)⁻¹| ≤ (M : ℝ)⁻¹ := by
  have hev : {ω | (ν : ℤ) ∣ ∑ j, X j ω} = {ω | (∑ j, X j ω) ≡ 0 [ZMOD ν]} := by
    ext ω
    simp [Int.modEq_zero_iff_dvd]
  rw [hev]
  exact abs_measureReal_modEq_sum_sub_inv_le_of_iIndepFun hν hM hn 0 h_indep h_law

end ProductBounds

/-! ### Uniform and sequential modular limit theorems -/

section Limits

/-- Uniform convergence as `M → ∞` across all sample sizes `n ≥ 1` and all residue classes `r`:
for any `ε > 0`, there is `M₀ ≥ 1` such that `|P(∑ X_j ≡ r [ZMOD ν]) - ν⁻¹| < ε` for all
`M ≥ M₀`, `n ≥ 1`, and `r : ℤ`. -/
theorem tendsto_measureReal_modEq_sum_uniformOn_uniform {ν : ℕ} (hν : 1 ≤ ν) :
    ∀ ε > 0, ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ M ≥ M₀, ∀ n ≥ 1, ∀ r : ℤ,
      |(Measure.pi (fun _ : Fin n ↦ uniformOn (Set.Icc (1 : ℤ) M))).real
          {X : Fin n → ℤ | (∑ j, X j) ≡ r [ZMOD ν]} - (ν : ℝ)⁻¹| < ε := by
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨K + 1, Nat.le_add_left 1 K, fun M hM n hn r ↦ ?_⟩
  have hM1 : 1 ≤ M := le_trans (Nat.le_add_left 1 K) hM
  have hbound := abs_measureReal_modEq_sum_sub_inv_le hν hM1 hn r
  have hK1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  have hinv_le : (M : ℝ)⁻¹ ≤ ((K + 1 : ℕ) : ℝ)⁻¹ :=
    inv_anti₀ hK1_pos (by exact_mod_cast hM)
  have hinv_lt : ((K + 1 : ℕ) : ℝ)⁻¹ < ε := by
    simpa [one_div] using hK
  exact hbound.trans_lt (hinv_le.trans_lt hinv_lt)

/-- Acan's uniform modular divisibility limit: for `ν ≥ 1`,
`P(ν ∣ ∑_{j=1}^n X_j) → ν⁻¹` as `M → ∞`, uniformly over all `n ≥ 1`. -/
theorem tendsto_measureReal_dvd_sum_uniformOn_uniform {ν : ℕ} (hν : 1 ≤ ν) :
    ∀ ε > 0, ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ M ≥ M₀, ∀ n ≥ 1,
      |(Measure.pi (fun _ : Fin n ↦ uniformOn (Set.Icc (1 : ℤ) M))).real
          {X : Fin n → ℤ | (ν : ℤ) ∣ ∑ j, X j} - (ν : ℝ)⁻¹| < ε := by
  intro ε hε
  obtain ⟨M₀, hM₀, hbound⟩ := tendsto_measureReal_modEq_sum_uniformOn_uniform hν ε hε
  refine ⟨M₀, hM₀, fun M hM n hn ↦ ?_⟩
  have hev : {X : Fin n → ℤ | (ν : ℤ) ∣ ∑ j, X j} =
      {X : Fin n → ℤ | (∑ j, X j) ≡ 0 [ZMOD ν]} := by
    ext X
    simp [Int.modEq_zero_iff_dvd]
  rw [hev]
  exact hbound M hM n hn 0

/-- General filter limit for modular sum congruence probabilities whenever `M → ∞` along `l` and
`N ≥ 1` eventually along `l`. -/
theorem tendsto_measureReal_modEq_sum_uniformOn_filter
    {α : Type*} {l : Filter α} {ν : ℕ} (hν : 1 ≤ ν)
    {M N : α → ℕ} (hM : Tendsto M l atTop) (hN : ∀ᶠ a in l, 1 ≤ N a) (r : α → ℤ) :
    Tendsto (fun a ↦
      (Measure.pi (fun _ : Fin (N a) ↦ uniformOn (Set.Icc (1 : ℤ) (M a)))).real
        {X : Fin (N a) → ℤ | (∑ j, X j) ≡ r a [ZMOD ν]})
      l (𝓝 ((ν : ℝ)⁻¹)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M₀, -, hbound⟩ := tendsto_measureReal_modEq_sum_uniformOn_uniform hν ε hε
  filter_upwards [hM.eventually_ge_atTop M₀, hN] with a haM haN
  simpa [Real.dist_eq] using hbound (M a) haM (N a) haN (r a)

/-- Sequential modular limit along any `M : ℕ → ℕ` tending to `∞`:
`P(ν ∣ ∑_{j=1}^n X_j) → ν⁻¹` as `n → ∞`. -/
theorem tendsto_measureReal_dvd_sum_uniformOn
    {ν : ℕ} (hν : 1 ≤ ν) {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) :
    Tendsto (fun n ↦
      (Measure.pi (fun _ : Fin n ↦ uniformOn (Set.Icc (1 : ℤ) (M n)))).real
        {X : Fin n → ℤ | (ν : ℤ) ∣ ∑ j, X j})
      atTop (𝓝 ((ν : ℝ)⁻¹)) := by
  have hev : (fun n ↦
      (Measure.pi (fun _ : Fin n ↦ uniformOn (Set.Icc (1 : ℤ) (M n)))).real
        {X : Fin n → ℤ | (ν : ℤ) ∣ ∑ j, X j}) =
      (fun n ↦
      (Measure.pi (fun _ : Fin n ↦ uniformOn (Set.Icc (1 : ℤ) (M n)))).real
        {X : Fin n → ℤ | (∑ j, X j) ≡ 0 [ZMOD ν]}) := by
    ext n
    congr 2
    ext X
    simp [Int.modEq_zero_iff_dvd]
  rw [hev]
  exact tendsto_measureReal_modEq_sum_uniformOn_filter hν hM
    (eventually_atTop.mpr ⟨1, fun _ hn ↦ hn⟩) (fun _ ↦ 0)

/-- Limit as `M → ∞` with fixed `n ≥ 1`:
`P(ν ∣ ∑_{j=1}^n X_j) → ν⁻¹`. -/
theorem tendsto_measureReal_dvd_sum_uniformOn_atTop_M
    {ν n : ℕ} (hν : 1 ≤ ν) (hn : 1 ≤ n) :
    Tendsto (fun M : ℕ ↦
      (Measure.pi (fun _ : Fin n ↦ uniformOn (Set.Icc (1 : ℤ) M))).real
        {X : Fin n → ℤ | (ν : ℤ) ∣ ∑ j, X j})
      atTop (𝓝 ((ν : ℝ)⁻¹)) := by
  have hev : (fun M : ℕ ↦
      (Measure.pi (fun _ : Fin n ↦ uniformOn (Set.Icc (1 : ℤ) M))).real
        {X : Fin n → ℤ | (ν : ℤ) ∣ ∑ j, X j}) =
      (fun M : ℕ ↦
      (Measure.pi (fun _ : Fin n ↦ uniformOn (Set.Icc (1 : ℤ) M))).real
        {X : Fin n → ℤ | (∑ j, X j) ≡ 0 [ZMOD ν]}) := by
    ext M
    congr 2
    ext X
    simp [Int.modEq_zero_iff_dvd]
  rw [hev]
  exact tendsto_measureReal_modEq_sum_uniformOn_filter hν tendsto_id
    (Eventually.of_forall fun _ ↦ hn) (fun _ ↦ 0)

end Limits

/-! ### Event monotonicity and Pittel's non-asymptotic sharpness comparison -/

section Comparison

/-- Any event `E` implying `(ν : ℤ) ∣ ∑ j, X j` (such as existence of a perfect `ν`-way
partition) has probability at most `ν⁻¹ + M⁻¹` for all `ν ≥ 1`, `M ≥ 1`, `n ≥ 1`. -/
theorem measureReal_subset_dvd_sum_le
    {ν M n : ℕ} (hν : 1 ≤ ν) (hM : 1 ≤ M) (hn : 1 ≤ n)
    {E : Set (Fin n → ℤ)} (hE : E ⊆ {X : Fin n → ℤ | (ν : ℤ) ∣ ∑ j, X j}) :
    (Measure.pi (fun _ : Fin n ↦ uniformOn (Set.Icc (1 : ℤ) M))).real E ≤
      (ν : ℝ)⁻¹ + (M : ℝ)⁻¹ := by
  have : IsProbabilityMeasure (uniformOn (Set.Icc (1 : ℤ) M)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformOn_Icc_int (by exact_mod_cast hM)
  have hmono :
      (Measure.pi (fun _ : Fin n ↦ uniformOn (Set.Icc (1 : ℤ) M))).real E ≤
        (Measure.pi (fun _ : Fin n ↦ uniformOn (Set.Icc (1 : ℤ) M))).real
          {X : Fin n → ℤ | (ν : ℤ) ∣ ∑ j, X j} :=
    measureReal_mono hE
  have hbound := (abs_sub_le_iff.mp (abs_measureReal_dvd_sum_sub_inv_le hν hM hn)).1
  linarith

/-- Asymptotic `limsup` bound for any sequence of events `E n ⊆ {X | (ν : ℤ) ∣ ∑ j, X j}` along
`M n → ∞`: `limsup_{n → ∞} P(E n) ≤ ν⁻¹`. -/
theorem limsup_measureReal_subset_dvd_sum_le
    {ν : ℕ} (hν : 1 ≤ ν) {M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    (E : (n : ℕ) → Set (Fin n → ℤ))
    (hE : ∀ᶠ n in atTop, E n ⊆ {X : Fin n → ℤ | (ν : ℤ) ∣ ∑ j, X j}) :
    Filter.limsup (fun n ↦
      (Measure.pi (fun _ : Fin n ↦ uniformOn (Set.Icc (1 : ℤ) (M n)))).real (E n)) atTop ≤
        (ν : ℝ)⁻¹ := by
  let f : ℕ → ℝ := fun n ↦
    (Measure.pi (fun _ : Fin n ↦ uniformOn (Set.Icc (1 : ℤ) (M n)))).real (E n)
  let g : ℕ → ℝ := fun n ↦
    (Measure.pi (fun _ : Fin n ↦ uniformOn (Set.Icc (1 : ℤ) (M n)))).real
      {X : Fin n → ℤ | (ν : ℤ) ∣ ∑ j, X j}
  have hg_tend : Tendsto g atTop (𝓝 ((ν : ℝ)⁻¹)) := tendsto_measureReal_dvd_sum_uniformOn hν hM
  have hle : ∀ᶠ n in atTop, f n ≤ g n := by
    filter_upwards [hE, hM.eventually_ge_atTop 1] with n hnE hnM
    have : IsProbabilityMeasure (uniformOn (Set.Icc (1 : ℤ) (M n))) :=
      TauCeti.Probability.isProbabilityMeasure_uniformOn_Icc_int (by exact_mod_cast hnM)
    exact measureReal_mono hnE
  have hcob : IsCoboundedUnder (· ≤ ·) atTop f :=
    isCoboundedUnder_le_of_le atTop (x := 0) fun _ ↦ measureReal_nonneg
  calc
    Filter.limsup f atTop ≤ Filter.limsup g atTop :=
      limsup_le_limsup hle hcob hg_tend.isBoundedUnder_le
    _ = (ν : ℝ)⁻¹ := hg_tend.limsup_eq

/-- Pittel's non-asymptotic sharpness bound (lines 119–120): for all `ν ≥ 1`,
`(1 + ν ^ 2)⁻¹ < ν⁻¹`. -/
theorem inv_one_add_sq_lt_inv {ν : ℕ} (hν : 1 ≤ ν) :
    (1 + (ν : ℝ) ^ 2)⁻¹ < (ν : ℝ)⁻¹ := by
  have h1 : (1 : ℝ) ≤ ν := by exact_mod_cast hν
  have hlt : (ν : ℝ) < 1 + (ν : ℝ) ^ 2 := by nlinarith
  exact inv_strictAnti₀ (by positivity) hlt

end Comparison

/-! ### Concrete `[Nontrivial]` and sharpness witnesses -/

section Witnesses

private theorem measureReal_pi_fin_one_uniformOn_Icc_one_dvd_sum (ν M : ℕ) :
    (Measure.pi (fun _ : Fin 1 ↦ uniformOn (Set.Icc (1 : ℤ) M))).real
        {X : Fin 1 → ℤ | (ν : ℤ) ∣ ∑ j, X j} =
      (uniformOn (Set.Icc (1 : ℤ) M)).real {x : ℤ | x ≡ 0 [ZMOD ν]} := by
  let μ₀ : Measure ℤ := uniformOn (Set.Icc (1 : ℤ) M)
  let e := MeasurableEquiv.funUnique (Fin 1) ℤ
  have hmp : MeasurePreserving e.symm μ₀ (Measure.pi fun _ : Fin 1 ↦ μ₀) :=
    (measurePreserving_funUnique μ₀ (Fin 1)).symm
  let S : Set (Fin 1 → ℤ) := {X : Fin 1 → ℤ | (ν : ℤ) ∣ ∑ j, X j}
  have hS : MeasurableSet S := by
    have hsum : Measurable (fun X : Fin 1 → ℤ ↦ ∑ j, X j) :=
      Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
    exact (MeasurableSet.of_discrete (s := {z : ℤ | (ν : ℤ) ∣ z})).preimage hsum
  have hpre : e.symm ⁻¹' S = {x : ℤ | x ≡ 0 [ZMOD ν]} := by
    ext x
    simp [S, e, Int.modEq_zero_iff_dvd]
  rw [← hpre, ← hmp.measureReal_preimage hS.nullMeasurableSet]

/-- Concrete `[Nontrivial]` witness (`ν = 3, M = 3, n = 1`): the divisibility probability is
exactly `1 / 3`, and `(1 + 3 ^ 2)⁻¹ = 1 / 10 < 1 / 3`. -/
theorem measureReal_pi_uniformOn_Icc_one_dvd_sum_three_three_one :
    (Measure.pi (fun _ : Fin 1 ↦ uniformOn (Set.Icc (1 : ℤ) 3))).real
        {X : Fin 1 → ℤ | (3 : ℤ) ∣ ∑ j, X j} = 1 / 3 ∧
      (1 + (3 : ℝ) ^ 2)⁻¹ < (3 : ℝ)⁻¹ := by
  refine ⟨?_, inv_one_add_sq_lt_inv (ν := 3) (by omega)⟩
  change (Measure.pi (fun _ : Fin 1 ↦ uniformOn (Set.Icc (1 : ℤ) (3 : ℕ)))).real
      {X : Fin 1 → ℤ | ((3 : ℕ) : ℤ) ∣ ∑ j, X j} = 1 / 3
  rw [measureReal_pi_fin_one_uniformOn_Icc_one_dvd_sum 3 3,
    uniformOn_Icc_one_real_modEq_eq 3 3 0, card_filter_modEq_Icc_one_eq (ν := 3) (by omega) 0]
  norm_num

/-- Concrete `[Nontrivial]` witness (`ν = 3, M = 4, n = 1`): the divisibility probability is
`1 / 4`, satisfying `|1 / 4 - 1 / 3| = 1 / 12 ≤ 1 / 4`. -/
theorem measureReal_pi_uniformOn_Icc_one_dvd_sum_three_four_one :
    (Measure.pi (fun _ : Fin 1 ↦ uniformOn (Set.Icc (1 : ℤ) 4))).real
        {X : Fin 1 → ℤ | (3 : ℤ) ∣ ∑ j, X j} = 1 / 4 ∧
      |(1 / 4 : ℝ) - (3 : ℝ)⁻¹| ≤ (4 : ℝ)⁻¹ := by
  have hprob :
      (Measure.pi (fun _ : Fin 1 ↦ uniformOn (Set.Icc (1 : ℤ) 4))).real
          {X : Fin 1 → ℤ | (3 : ℤ) ∣ ∑ j, X j} = 1 / 4 := by
    change (Measure.pi (fun _ : Fin 1 ↦ uniformOn (Set.Icc (1 : ℤ) (4 : ℕ)))).real
        {X : Fin 1 → ℤ | ((3 : ℕ) : ℤ) ∣ ∑ j, X j} = 1 / 4
    rw [measureReal_pi_fin_one_uniformOn_Icc_one_dvd_sum 3 4,
      uniformOn_Icc_one_real_modEq_eq 3 4 0, card_filter_modEq_Icc_one_eq (ν := 3) (by omega) 0]
    norm_num
  refine ⟨hprob, ?_⟩
  rw [← hprob]
  exact abs_measureReal_dvd_sum_sub_inv_le (ν := 3) (M := 4) (n := 1) (by omega) (by omega)
    (by omega)

/-- Concrete `[Nontrivial]` multi-coordinate witness (`ν = 3, M = 3, n = 2`): the divisibility
probability of `X 0 + X 1` is exactly `1 / 3`. -/
theorem measureReal_pi_uniformOn_Icc_one_dvd_sum_three_three_two :
    (Measure.pi (fun _ : Fin 2 ↦ uniformOn (Set.Icc (1 : ℤ) 3))).real
        {X : Fin 2 → ℤ | (3 : ℤ) ∣ ∑ j, X j} = 1 / 3 := by
  have hev : {X : Fin 2 → ℤ | (3 : ℤ) ∣ ∑ j, X j} =
      {X : Fin 2 → ℤ | (∑ j, X j) ≡ 0 [ZMOD (3 : ℕ)]} := by
    ext X
    simp [Int.modEq_zero_iff_dvd]
  change (Measure.pi (fun _ : Fin 2 ↦ uniformOn (Set.Icc (1 : ℤ) (3 : ℕ)))).real
      {X : Fin 2 → ℤ | (3 : ℤ) ∣ ∑ j, X j} = 1 / 3
  rw [hev, measureReal_pi_uniformOn_Icc_one_modEq_sum_eq_inv_of_dvd (ν := 3) (M := 3) (n := 2)
    (by omega) (by omega) (by omega) (by omega) 0]
  norm_num

/-- Sharpness witness showing that `1 ≤ n` cannot be dropped from
`abs_measureReal_dvd_sum_sub_inv_le`: for `n = 0`, `ν = 3`, `M = 3`, the empty sum is `0`, giving
probability `1` and deviation `2 / 3 > 1 / 3 = M⁻¹`. -/
theorem measureReal_pi_uniformOn_Icc_one_dvd_sum_zero_sharpness :
    (Measure.pi (fun _ : Fin 0 ↦ uniformOn (Set.Icc (1 : ℤ) 3))).real
        {X : Fin 0 → ℤ | (3 : ℤ) ∣ ∑ j, X j} = 1 ∧
      (3 : ℝ)⁻¹ <
        |(Measure.pi (fun _ : Fin 0 ↦ uniformOn (Set.Icc (1 : ℤ) 3))).real
            {X : Fin 0 → ℤ | (3 : ℤ) ∣ ∑ j, X j} - (3 : ℝ)⁻¹| := by
  have : IsProbabilityMeasure (uniformOn (Set.Icc (1 : ℤ) 3)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformOn_Icc_int (by norm_num)
  have huniv : {X : Fin 0 → ℤ | (3 : ℤ) ∣ ∑ j, X j} = Set.univ := by
    ext X
    simp
  rw [huniv, probReal_univ]
  norm_num

end Witnesses

end Papers.arxiv_2210_00656
