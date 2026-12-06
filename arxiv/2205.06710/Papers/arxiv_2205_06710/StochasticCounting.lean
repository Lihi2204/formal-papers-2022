module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefania Bellavia, Eugenio Fabrizi,
   Benedetta Morini, "Linesearch Newton-CG methods for convex optimization with noise",
   arXiv:2205.06710, https://arxiv.org/abs/2205.06710. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06710.HittingTime

/-!
# Pathwise Counting and Expectation Algebra for Stochastic Linesearch Complexity

Formalizes the deterministic pathwise Lyapunov inequalities, Finset step-classification counting
system, and real-scalar expectation linear algebra used in the expected hitting-time complexity
proofs of Bellavia, Fabrizi, and Morini (`arXiv:2205.06710`, Sections 3.1 and 4.1):
- `lyapunov_count_bound` and `lyapunov_count_bound_strict`: pathwise Lyapunov count inequalities
  for true/successful steps above threshold `t_bar` (both uniform and strict pre-hitting forms);
- `pathwise_count_system`: deterministic Finset step-classification inequalities over `m`
  iterations relative to `t_bar`, using `telescoping_max_stepLevel` and
  `telescoping_min_stepLevel`;
- `expectation_linear_algebra`: pure real-scalar linear combination solving the coupled expected
  step-count system.
-/

public section

namespace Papers.arxiv_2205_06710

section PathwiseBounds

/-- Pathwise Lyapunov count inequality: when `Z 0 = 0` and `Z m ≤ Z_bound`, the count `nSA` of
true successful steps with `T k ≥ t_bar` satisfies
`(1 - γ) * nSA ≤ Z_bound / h t_bar + γ * nSB`. -/
theorem lyapunov_count_bound
    {t_bar γ r_eps Z_bound : ℝ} {h : ℝ → ℝ}
    (hr_nonneg : 0 ≤ r_eps) (hr_le : r_eps ≤ γ * h t_bar)
    (hh_tbar_pos : 0 < h t_bar)
    {Z T : ℕ → ℝ} {I S : ℕ → Prop} [DecidablePred I] [DecidablePred S] {m : ℕ}
    (hZ0 : Z 0 = 0) (hZm : Z m ≤ Z_bound)
    (hT_ge : ∀ k < m, I k → S k → t_bar ≤ T k → h t_bar ≤ h (T k))
    (h_i : ∀ k < m, I k → S k → Z (k + 1) ≥ Z k + h (T k) - r_eps)
    (h_iii : ∀ k < m, (S k → Z (k + 1) ≥ Z k - r_eps) ∧ (¬ S k → Z (k + 1) ≥ Z k)) :
    (1 - γ) * (((Finset.range m).filter (fun k ↦ I k ∧ S k ∧ t_bar ≤ T k)).card : ℝ) ≤
      Z_bound / h t_bar +
        γ * (((Finset.range m).filter (fun k ↦ S k ∧ ¬ (I k ∧ t_bar ≤ T k))).card : ℝ) := by
  have hstep : ∀ k ∈ Finset.range m,
      (if I k ∧ S k ∧ t_bar ≤ T k then h t_bar - r_eps else 0) +
        (if S k ∧ ¬ (I k ∧ t_bar ≤ T k) then -r_eps else 0) ≤
        Z (k + 1) - Z k := by
    intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    by_cases h1 : I k ∧ S k ∧ t_bar ≤ T k
    · simp [h1.1, h1.2.1, h1.2.2]
      linarith [h_i k hkm h1.1 h1.2.1, hT_ge k hkm h1.1 h1.2.1 h1.2.2]
    · by_cases h2 : S k ∧ ¬ (I k ∧ t_bar ≤ T k)
      · simp [h2.1, h2.2]
        linarith [(h_iii k hkm).1 h2.1]
      · have hSk : ¬ S k := fun hSk ↦ h2 ⟨hSk, fun hIt ↦ h1 ⟨hIt.1, hSk, hIt.2⟩⟩
        simp [hSk]
        linarith [(h_iii k hkm).2 hSk]
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib, Finset.sum_range_sub Z m, hZ0, sub_zero] at hsum
  have hsum_ite : ∀ (p : ℕ → Prop) [DecidablePred p] (c : ℝ),
      ∑ k ∈ Finset.range m, (if p k then c else 0) =
        (((Finset.range m).filter p).card : ℝ) * c := by
    intro p _ c
    induction (Finset.range m) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.filter_insert]
      by_cases hp : p a
      · simp [hp, ha, ih]
        ring
      · simp [hp, ih]
  have hsA := hsum_ite (fun k ↦ I k ∧ S k ∧ t_bar ≤ T k) (h t_bar - r_eps)
  have hsB := hsum_ite (fun k ↦ S k ∧ ¬ (I k ∧ t_bar ≤ T k)) (-r_eps)
  rw [hsA, hsB] at hsum
  have hbound : (((Finset.range m).filter (fun k ↦ I k ∧ S k ∧ t_bar ≤ T k)).card : ℝ) *
      (h t_bar - r_eps) +
      (((Finset.range m).filter (fun k ↦ S k ∧ ¬ (I k ∧ t_bar ≤ T k))).card : ℝ) * (-r_eps) ≤
      Z_bound := hsum.trans hZm
  have hdiv := div_le_div_of_nonneg_right hbound hh_tbar_pos.le
  have hr_div : r_eps / h t_bar ≤ γ := (div_le_iff₀ hh_tbar_pos).mpr hr_le
  have hnonneg_r : 0 ≤ r_eps / h t_bar := div_nonneg hr_nonneg hh_tbar_pos.le
  set nSA : ℝ := (((Finset.range m).filter (fun k ↦ I k ∧ S k ∧ t_bar ≤ T k)).card : ℝ)
  set nSB : ℝ := (((Finset.range m).filter (fun k ↦ S k ∧ ¬ (I k ∧ t_bar ≤ T k))).card : ℝ)
  have hnSA_nonneg : 0 ≤ nSA := Nat.cast_nonneg _
  have hnSB_nonneg : 0 ≤ nSB := Nat.cast_nonneg _
  have hdiv' : nSA * (1 - r_eps / h t_bar) - nSB * (r_eps / h t_bar) ≤ Z_bound / h t_bar := by
    have heq : (nSA * (h t_bar - r_eps) + nSB * (-r_eps)) / h t_bar =
        nSA * (1 - r_eps / h t_bar) - nSB * (r_eps / h t_bar) := by
      field_simp [hh_tbar_pos.ne']
      ring
    rwa [heq] at hdiv
  have h1 : (1 - γ) * nSA ≤ nSA * (1 - r_eps / h t_bar) := by nlinarith
  have h2 : nSB * (r_eps / h t_bar) ≤ γ * nSB := by nlinarith
  linarith

/-- Strict pre-hitting version of `lyapunov_count_bound`: when `Z k < Z_eps` for all `k < m` and
`h_i`/`h_iii` hold for `k + 1 < m`, splitting off the final step `k = m - 1` adds at most `1 - γ`
to the normalized progress bound. -/
theorem lyapunov_count_bound_strict
    {t_bar γ r_eps Z_eps : ℝ} {h : ℝ → ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hr_nonneg : 0 ≤ r_eps) (hr_le : r_eps ≤ γ * h t_bar)
    (hh_tbar_pos : 0 < h t_bar) (hZ_eps_nonneg : 0 ≤ Z_eps)
    {Z T : ℕ → ℝ} {I S : ℕ → Prop} [DecidablePred I] [DecidablePred S] {m : ℕ}
    (hZ0 : Z 0 = 0) (hZ_lt : ∀ k < m, Z k < Z_eps)
    (hT_ge : ∀ k < m, I k → S k → t_bar ≤ T k → h t_bar ≤ h (T k))
    (h_i : ∀ k, k + 1 < m → I k → S k → Z (k + 1) ≥ Z k + h (T k) - r_eps)
    (h_iii : ∀ k, k + 1 < m → (S k → Z (k + 1) ≥ Z k - r_eps) ∧ (¬ S k → Z (k + 1) ≥ Z k)) :
    (1 - γ) * (((Finset.range m).filter (fun k ↦ I k ∧ S k ∧ t_bar ≤ T k)).card : ℝ) ≤
      (Z_eps + h t_bar) / h t_bar +
        γ * (((Finset.range m).filter (fun k ↦ S k ∧ ¬ (I k ∧ t_bar ≤ T k))).card : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty, CharP.cast_eq_zero,
      mul_zero, le_add_iff_nonneg_left]
    exact div_nonneg (by linarith) hh_tbar_pos.le
  · have hm_sub : m - 1 < m := Nat.sub_lt hm Nat.one_pos
    have hZm1 : Z (m - 1) ≤ Z_eps := (hZ_lt (m - 1) hm_sub).le
    have hbase := lyapunov_count_bound hr_nonneg hr_le hh_tbar_pos hZ0 hZm1
      (fun k hk ↦ hT_ge k (lt_trans hk hm_sub))
      (fun k hk ↦ h_i k (by omega))
      (fun k hk ↦ h_iii k (by omega))
    have hrange : Finset.range m = insert (m - 1) (Finset.range (m - 1)) := by
      rw [← Finset.range_add_one, Nat.sub_add_cancel hm]
    have hnotmem : m - 1 ∉ Finset.range (m - 1) := Finset.notMem_range_self
    have hcardA : (((Finset.range m).filter (fun k ↦ I k ∧ S k ∧ t_bar ≤ T k)).card : ℝ) ≤
        (((Finset.range (m - 1)).filter (fun k ↦ I k ∧ S k ∧ t_bar ≤ T k)).card : ℝ) + 1 := by
      rw [hrange, Finset.filter_insert]
      split_ifs
      · rw [Finset.card_insert_of_notMem (by simp [hnotmem]), Nat.cast_add, Nat.cast_one]
      · simp
    have hcardB : (((Finset.range (m - 1)).filter (fun k ↦ S k ∧ ¬ (I k ∧ t_bar ≤ T k))).card : ℝ) ≤
        (((Finset.range m).filter (fun k ↦ S k ∧ ¬ (I k ∧ t_bar ≤ T k))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.range_mono (Nat.sub_le m 1)))
    rw [add_div, div_self hh_tbar_pos.ne']
    nlinarith

/-- Pointwise boolean-algebra inequalities for the four step-classification propositions
`p = I k`, `q = S k`, `r = (T k < t_bar)`, `s = (T k = t_bar)`. -/
private lemma bool_count_bound (p q r s : Prop) [Decidable p] [Decidable q] [Decidable r]
    [Decidable s] (himpl : (r ∨ s) → p → q) (hrs : ¬ (r ∧ s)) :
    ((if p ∧ q ∧ ¬ r then (1 : ℤ) else 0) =
      (if p ∧ q ∧ s then (1 : ℤ) else 0) + (if p ∧ q ∧ ¬ r ∧ ¬ s then (1 : ℤ) else 0)) ∧
    ((if r ∨ s then (1 : ℤ) else 0) ≤
      (if p ∧ q ∧ s then (1 : ℤ) else 0) + (if q ∧ r then (1 : ℤ) else 0) -
        (if ¬ q ∧ (r ∨ s) then (1 : ℤ) else 0) + 2 * (if (r ∨ s) ∧ ¬ p then (1 : ℤ) else 0)) ∧
    ((if ¬ r ∧ ¬ s then (1 : ℤ) else 0) + (if q then (1 : ℤ) else 0) ≤
      2 * (if p ∧ q ∧ ¬ r ∧ ¬ s then (1 : ℤ) else 0) +
        2 * (if (¬ r ∧ ¬ s) ∧ ¬ p then (1 : ℤ) else 0) +
        (if r ∨ s then (1 : ℤ) else 0) + (if ¬ q ∧ ¬ r ∧ ¬ s then (1 : ℤ) else 0)) ∧
    ((if q ∧ ¬ (p ∧ ¬ r) then (1 : ℤ) else 0) ≤
      (if q ∧ r then (1 : ℤ) else 0) - (if ¬ q ∧ (r ∨ s) then (1 : ℤ) else 0) +
        (if (r ∨ s) ∧ ¬ p then (1 : ℤ) else 0) + (if (¬ r ∧ ¬ s) ∧ ¬ p then (1 : ℤ) else 0)) := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> by_cases hs : s <;>
    simp_all

/-- Deterministic Finset counting system over `m` iterations, splitting at threshold `t_bar`. -/
theorem pathwise_count_system
    {τ t_bar t_max t_0 : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (ht_bar : 0 < t_bar)
    (ht_bar_le : t_bar ≤ τ * t_max)
    (h0_grid : ∃ m₀ : ℤ, t_0 = τ⁻¹ ^ m₀ * t_bar)
    (hmax_grid : ∃ m_max : ℤ, t_max = τ⁻¹ ^ m_max * t_bar)
    {T : ℕ → ℝ} {I S : ℕ → Prop} [DecidablePred I] [DecidablePred S] {m : ℕ}
    (hT0 : T 0 = t_0)
    (hT_pos : ∀ k < m, 0 < T k)
    (hT_succ : ∀ k < m, T (k + 1) = if S k then min t_max (τ⁻¹ * T k) else τ * T k)
    (h_ii_imp : ∀ k < m, T k ≤ t_bar → I k → S k) :
    (((Finset.range m).filter (fun k ↦ T k ≤ t_bar)).card : ℝ) +
      (((Finset.range m).filter (fun k ↦ t_bar < T k)).card : ℝ) = (m : ℝ) ∧
    (((Finset.range m).filter (fun k ↦ I k ∧ S k ∧ t_bar ≤ T k)).card : ℝ) =
      (((Finset.range m).filter (fun k ↦ I k ∧ S k ∧ T k = t_bar)).card : ℝ) +
        (((Finset.range m).filter (fun k ↦ I k ∧ S k ∧ t_bar < T k)).card : ℝ) ∧
    (((Finset.range m).filter (fun k ↦ T k ≤ t_bar)).card : ℝ) ≤
      (((Finset.range m).filter (fun k ↦ I k ∧ S k ∧ T k = t_bar)).card : ℝ) +
        (max 0 (-floorStepLevel τ t_bar t_0) : ℝ) +
        2 * (((Finset.range m).filter (fun k ↦ T k ≤ t_bar ∧ ¬ I k)).card : ℝ) ∧
    (((Finset.range m).filter (fun k ↦ t_bar < T k)).card : ℝ) ≤
      (max 0 (stepLevel τ t_bar t_0) : ℝ) +
        2 * (((Finset.range m).filter (fun k ↦ I k ∧ S k ∧ t_bar < T k)).card : ℝ) +
        2 * (((Finset.range m).filter (fun k ↦ t_bar < T k ∧ ¬ I k)).card : ℝ) +
        (((Finset.range m).filter (fun k ↦ T k ≤ t_bar)).card : ℝ) ∧
    (((Finset.range m).filter (fun k ↦ S k ∧ ¬ (I k ∧ t_bar ≤ T k))).card : ℝ) ≤
      (max 0 (-floorStepLevel τ t_bar t_0) : ℝ) +
        (((Finset.range m).filter (fun k ↦ T k ≤ t_bar ∧ ¬ I k)).card : ℝ) +
        (((Finset.range m).filter (fun k ↦ t_bar < T k ∧ ¬ I k)).card : ℝ) := by
  classical
  have hT0_grid : ∃ m₀ : ℤ, T 0 = τ⁻¹ ^ m₀ * t_bar := by simpa [hT0] using h0_grid
  have htele_max := telescoping_max_stepLevel hτ0 hτ1 ht_bar ht_bar_le hT_pos hT_succ
  have htele_min :=
    telescoping_min_stepLevel hτ0 hτ1 ht_bar ht_bar_le hT0_grid hmax_grid hT_pos hT_succ
  rw [hT0] at htele_max htele_min
  have h_le_iff : ∀ P : Prop, [Decidable P] → ∀ Q : Prop, [Decidable Q] →
      (P ↔ Q) → (if P then (1 : ℤ) else 0) = (if Q then (1 : ℤ) else 0) := by
    intro P _ Q _ hiff
    by_cases hP : P
    · simp [hP, hiff.mp hP]
    · have hnQ : ¬ Q := fun hQ ↦ hP (hiff.mpr hQ)
      simp [hP, hnQ]
  have hbool : ∀ k < m,
      ((if I k ∧ S k ∧ t_bar ≤ T k then (1 : ℤ) else 0) =
        (if I k ∧ S k ∧ T k = t_bar then (1 : ℤ) else 0) +
          (if I k ∧ S k ∧ t_bar < T k then (1 : ℤ) else 0)) ∧
      ((if T k ≤ t_bar then (1 : ℤ) else 0) ≤
        (if I k ∧ S k ∧ T k = t_bar then (1 : ℤ) else 0) +
          (if S k ∧ T k < t_bar then (1 : ℤ) else 0) -
          (if ¬ S k ∧ T k ≤ t_bar then (1 : ℤ) else 0) +
          2 * (if T k ≤ t_bar ∧ ¬ I k then (1 : ℤ) else 0)) ∧
      ((if t_bar < T k then (1 : ℤ) else 0) + (if S k then (1 : ℤ) else 0) ≤
        2 * (if I k ∧ S k ∧ t_bar < T k then (1 : ℤ) else 0) +
          2 * (if t_bar < T k ∧ ¬ I k then (1 : ℤ) else 0) +
          (if T k ≤ t_bar then (1 : ℤ) else 0) +
          (if ¬ S k ∧ t_bar < T k then (1 : ℤ) else 0)) ∧
      ((if S k ∧ ¬ (I k ∧ t_bar ≤ T k) then (1 : ℤ) else 0) ≤
        (if S k ∧ T k < t_bar then (1 : ℤ) else 0) -
          (if ¬ S k ∧ T k ≤ t_bar then (1 : ℤ) else 0) +
          (if T k ≤ t_bar ∧ ¬ I k then (1 : ℤ) else 0) +
          (if t_bar < T k ∧ ¬ I k then (1 : ℤ) else 0)) := by
    intro k hkm
    have hb := bool_count_bound (I k) (S k) (T k < t_bar) (T k = t_bar)
      (fun hle hIk ↦ h_ii_imp k hkm (le_iff_lt_or_eq.mpr hle) hIk)
      (fun h ↦ ne_of_lt h.1 h.2)
    rw [h_le_iff (T k ≤ t_bar) (T k < t_bar ∨ T k = t_bar) le_iff_lt_or_eq,
      h_le_iff (t_bar < T k) (¬ (T k < t_bar) ∧ ¬ (T k = t_bar))
        ⟨fun h ↦ ⟨not_lt.mpr h.le, ne_of_gt h⟩,
         fun h ↦ lt_of_le_of_ne (not_lt.mp h.1) (Ne.symm h.2)⟩,
      h_le_iff (I k ∧ S k ∧ t_bar ≤ T k) (I k ∧ S k ∧ ¬ (T k < t_bar))
        (by simp [not_lt]),
      h_le_iff (I k ∧ S k ∧ t_bar < T k) (I k ∧ S k ∧ ¬ (T k < t_bar) ∧ ¬ (T k = t_bar))
        ⟨fun h ↦ ⟨h.1, h.2.1, not_lt.mpr h.2.2.le, ne_of_gt h.2.2⟩,
         fun h ↦ ⟨h.1, h.2.1, lt_of_le_of_ne (not_lt.mp h.2.2.1) (Ne.symm h.2.2.2)⟩⟩,
      h_le_iff (¬ S k ∧ T k ≤ t_bar) (¬ S k ∧ (T k < t_bar ∨ T k = t_bar))
        (by simp [le_iff_lt_or_eq]),
      h_le_iff (T k ≤ t_bar ∧ ¬ I k) ((T k < t_bar ∨ T k = t_bar) ∧ ¬ I k)
        (by simp [le_iff_lt_or_eq]),
      h_le_iff (t_bar < T k ∧ ¬ I k) ((¬ (T k < t_bar) ∧ ¬ (T k = t_bar)) ∧ ¬ I k)
        ⟨fun h ↦ ⟨⟨not_lt.mpr h.1.le, ne_of_gt h.1⟩, h.2⟩,
         fun h ↦ ⟨lt_of_le_of_ne (not_lt.mp h.1.1) (Ne.symm h.1.2), h.2⟩⟩,
      h_le_iff (¬ S k ∧ t_bar < T k) (¬ S k ∧ ¬ (T k < t_bar) ∧ ¬ (T k = t_bar))
        ⟨fun h ↦ ⟨h.1, not_lt.mpr h.2.le, ne_of_gt h.2⟩,
         fun h ↦ ⟨h.1, lt_of_le_of_ne (not_lt.mp h.2.1) (Ne.symm h.2.2)⟩⟩,
      h_le_iff (S k ∧ ¬ (I k ∧ t_bar ≤ T k)) (S k ∧ ¬ (I k ∧ ¬ (T k < t_bar)))
        (by simp [not_lt])]
    exact hb
  have hm_split : (((Finset.range m).filter (fun k ↦ T k ≤ t_bar)).card : ℝ) +
      (((Finset.range m).filter (fun k ↦ t_bar < T k)).card : ℝ) = (m : ℝ) := by
    have hsum : ∑ k ∈ Finset.range m,
        ((if T k ≤ t_bar then (1 : ℤ) else 0) + (if t_bar < T k then (1 : ℤ) else 0)) =
        ∑ _ ∈ Finset.range m, (1 : ℤ) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hle : T k ≤ t_bar
      · simp [hle, not_lt.mpr hle]
      · simp [hle, lt_of_not_ge hle]
    rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one] at hsum
    exact_mod_cast hsum
  have hnSA_split : (((Finset.range m).filter (fun k ↦ I k ∧ S k ∧ t_bar ≤ T k)).card : ℝ) =
      (((Finset.range m).filter (fun k ↦ I k ∧ S k ∧ T k = t_bar)).card : ℝ) +
        (((Finset.range m).filter (fun k ↦ I k ∧ S k ∧ t_bar < T k)).card : ℝ) := by
    simp only [← Finset.sum_boole, ← Finset.sum_add_distrib]
    exact_mod_cast Finset.sum_congr rfl fun k hk ↦ (hbool k (Finset.mem_range.mp hk)).1
  have hbelow_int : (((Finset.range m).filter (fun k ↦ T k ≤ t_bar)).card : ℤ) ≤
      (((Finset.range m).filter (fun k ↦ I k ∧ S k ∧ T k = t_bar)).card : ℤ) +
        (((Finset.range m).filter (fun k ↦ S k ∧ T k < t_bar)).card : ℤ) -
        (((Finset.range m).filter (fun k ↦ ¬ S k ∧ T k ≤ t_bar)).card : ℤ) +
        2 * (((Finset.range m).filter (fun k ↦ T k ≤ t_bar ∧ ¬ I k)).card : ℤ) := by
    simp only [← Finset.sum_boole, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk ↦ (hbool k (Finset.mem_range.mp hk)).2.1
  have hbelow_combined : (((Finset.range m).filter (fun k ↦ T k ≤ t_bar)).card : ℤ) ≤
      (((Finset.range m).filter (fun k ↦ I k ∧ S k ∧ T k = t_bar)).card : ℤ) +
        max 0 (-floorStepLevel τ t_bar t_0) +
        2 * (((Finset.range m).filter (fun k ↦ T k ≤ t_bar ∧ ¬ I k)).card : ℤ) := by
    linarith
  have hbelow_bound : (((Finset.range m).filter (fun k ↦ T k ≤ t_bar)).card : ℝ) ≤
      (((Finset.range m).filter (fun k ↦ I k ∧ S k ∧ T k = t_bar)).card : ℝ) +
        (max 0 (-floorStepLevel τ t_bar t_0) : ℝ) +
        2 * (((Finset.range m).filter (fun k ↦ T k ≤ t_bar ∧ ¬ I k)).card : ℝ) := by
    exact_mod_cast hbelow_combined
  have habove_int : (((Finset.range m).filter (fun k ↦ t_bar < T k)).card : ℤ) +
      (((Finset.range m).filter (fun k ↦ S k)).card : ℤ) ≤
      2 * (((Finset.range m).filter (fun k ↦ I k ∧ S k ∧ t_bar < T k)).card : ℤ) +
        2 * (((Finset.range m).filter (fun k ↦ t_bar < T k ∧ ¬ I k)).card : ℤ) +
        (((Finset.range m).filter (fun k ↦ T k ≤ t_bar)).card : ℤ) +
        (((Finset.range m).filter (fun k ↦ ¬ S k ∧ t_bar < T k)).card : ℤ) := by
    simp only [← Finset.sum_boole, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk ↦ (hbool k (Finset.mem_range.mp hk)).2.2.1
  have habove_combined : (((Finset.range m).filter (fun k ↦ t_bar < T k)).card : ℤ) ≤
      max 0 (stepLevel τ t_bar t_0) +
        2 * (((Finset.range m).filter (fun k ↦ I k ∧ S k ∧ t_bar < T k)).card : ℤ) +
        2 * (((Finset.range m).filter (fun k ↦ t_bar < T k ∧ ¬ I k)).card : ℤ) +
        (((Finset.range m).filter (fun k ↦ T k ≤ t_bar)).card : ℤ) := by
    linarith
  have habove_bound : (((Finset.range m).filter (fun k ↦ t_bar < T k)).card : ℝ) ≤
      (max 0 (stepLevel τ t_bar t_0) : ℝ) +
        2 * (((Finset.range m).filter (fun k ↦ I k ∧ S k ∧ t_bar < T k)).card : ℝ) +
        2 * (((Finset.range m).filter (fun k ↦ t_bar < T k ∧ ¬ I k)).card : ℝ) +
        (((Finset.range m).filter (fun k ↦ T k ≤ t_bar)).card : ℝ) := by
    exact_mod_cast habove_combined
  have hnSB_int : (((Finset.range m).filter (fun k ↦ S k ∧ ¬ (I k ∧ t_bar ≤ T k))).card : ℤ) ≤
      (((Finset.range m).filter (fun k ↦ S k ∧ T k < t_bar)).card : ℤ) -
        (((Finset.range m).filter (fun k ↦ ¬ S k ∧ T k ≤ t_bar)).card : ℤ) +
        (((Finset.range m).filter (fun k ↦ T k ≤ t_bar ∧ ¬ I k)).card : ℤ) +
        (((Finset.range m).filter (fun k ↦ t_bar < T k ∧ ¬ I k)).card : ℤ) := by
    simp only [← Finset.sum_boole, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun k hk ↦ (hbool k (Finset.mem_range.mp hk)).2.2.2
  have hnSB_combined : (((Finset.range m).filter (fun k ↦ S k ∧ ¬ (I k ∧ t_bar ≤ T k))).card : ℤ) ≤
      max 0 (-floorStepLevel τ t_bar t_0) +
        (((Finset.range m).filter (fun k ↦ T k ≤ t_bar ∧ ¬ I k)).card : ℤ) +
        (((Finset.range m).filter (fun k ↦ t_bar < T k ∧ ¬ I k)).card : ℤ) := by
    linarith
  have hnSB_bound : (((Finset.range m).filter (fun k ↦ S k ∧ ¬ (I k ∧ t_bar ≤ T k))).card : ℝ) ≤
      (max 0 (-floorStepLevel τ t_bar t_0) : ℝ) +
        (((Finset.range m).filter (fun k ↦ T k ≤ t_bar ∧ ¬ I k)).card : ℝ) +
        (((Finset.range m).filter (fun k ↦ t_bar < T k ∧ ¬ I k)).card : ℝ) := by
    exact_mod_cast hnSB_combined
  exact ⟨hm_split, hnSA_split, hbelow_bound, habove_bound, hnSB_bound⟩

/-- Grid-free deterministic Finset counting system over `m` iterations, splitting progress steps
at `τ * t_bar < T k` and step-size recovery at `T k ≤ t_bar` under `t_bar ≤ t_max` alone. -/
theorem pathwise_count_system_gridfree
    {τ t_bar t_max t_0 : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (ht_bar : 0 < t_bar)
    (ht_bar_le_max : t_bar ≤ t_max)
    {T : ℕ → ℝ} {I S : ℕ → Prop} [DecidablePred I] [DecidablePred S] {m : ℕ}
    (hT0 : T 0 = t_0)
    (hT_pos : ∀ k < m, 0 < T k)
    (hT_succ : ∀ k < m, T (k + 1) = if S k then min t_max (τ⁻¹ * T k) else τ * T k)
    (h_ii_imp : ∀ k < m, T k ≤ t_bar → I k → S k) :
    (((Finset.range m).filter (fun k ↦ T k ≤ t_bar)).card : ℝ) +
      (((Finset.range m).filter (fun k ↦ t_bar < T k)).card : ℝ) = (m : ℝ) ∧
    (((Finset.range m).filter (fun k ↦ I k ∧ S k ∧ τ * t_bar < T k)).card : ℝ) =
      (((Finset.range m).filter (fun k ↦ I k ∧ S k ∧ τ * t_bar < T k ∧ T k ≤ t_bar)).card : ℝ) +
        (((Finset.range m).filter (fun k ↦ I k ∧ S k ∧ t_bar < T k)).card : ℝ) ∧
    (((Finset.range m).filter (fun k ↦ T k ≤ t_bar)).card : ℝ) ≤
      (((Finset.range m).filter (fun k ↦ I k ∧ S k ∧ τ * t_bar < T k ∧ T k ≤ t_bar)).card : ℝ) +
        (max 0 (-stepLevel τ t_bar t_0) : ℝ) +
        2 * (((Finset.range m).filter (fun k ↦ T k ≤ t_bar ∧ ¬ I k)).card : ℝ) ∧
    (((Finset.range m).filter (fun k ↦ t_bar < T k)).card : ℝ) ≤
      (max 0 (stepLevel τ t_bar t_0) : ℝ) +
        2 * (((Finset.range m).filter (fun k ↦ I k ∧ S k ∧ t_bar < T k)).card : ℝ) +
        2 * (((Finset.range m).filter (fun k ↦ t_bar < T k ∧ ¬ I k)).card : ℝ) +
        (((Finset.range m).filter (fun k ↦ T k ≤ t_bar)).card : ℝ) ∧
    (((Finset.range m).filter (fun k ↦ S k ∧ ¬ (I k ∧ τ * t_bar < T k))).card : ℝ) ≤
      (max 0 (-stepLevel τ t_bar t_0) : ℝ) +
        (((Finset.range m).filter (fun k ↦ T k ≤ t_bar ∧ ¬ I k)).card : ℝ) +
        (((Finset.range m).filter (fun k ↦ t_bar < T k ∧ ¬ I k)).card : ℝ) := by
  classical
  have ht_max_pos : 0 < t_max := lt_of_lt_of_le ht_bar ht_bar_le_max
  have htele_max :=
    telescoping_max_stepLevel_of_pos hτ0 hτ1 ht_bar ht_max_pos hT_pos hT_succ
  have htele_min :=
    telescoping_min_stepLevel_gridfree hτ0 hτ1 ht_bar ht_bar_le_max hT_pos hT_succ
  rw [hT0] at htele_max htele_min
  have h_le_iff : ∀ P : Prop, [Decidable P] → ∀ Q : Prop, [Decidable Q] →
      (P ↔ Q) → (if P then (1 : ℤ) else 0) = (if Q then (1 : ℤ) else 0) := by
    intro P _ Q _ hiff
    by_cases hP : P
    · simp [hP, hiff.mp hP]
    · have hnQ : ¬ Q := fun hQ ↦ hP (hiff.mpr hQ)
      simp [hP, hnQ]
  have hbool : ∀ k < m,
      ((if I k ∧ S k ∧ τ * t_bar < T k then (1 : ℤ) else 0) =
        (if I k ∧ S k ∧ τ * t_bar < T k ∧ T k ≤ t_bar then (1 : ℤ) else 0) +
          (if I k ∧ S k ∧ t_bar < T k then (1 : ℤ) else 0)) ∧
      ((if T k ≤ t_bar then (1 : ℤ) else 0) ≤
        (if I k ∧ S k ∧ τ * t_bar < T k ∧ T k ≤ t_bar then (1 : ℤ) else 0) +
          (if S k ∧ T k ≤ τ * t_bar then (1 : ℤ) else 0) -
          (if ¬ S k ∧ T k ≤ t_bar then (1 : ℤ) else 0) +
          2 * (if T k ≤ t_bar ∧ ¬ I k then (1 : ℤ) else 0)) ∧
      ((if t_bar < T k then (1 : ℤ) else 0) + (if S k then (1 : ℤ) else 0) ≤
        2 * (if I k ∧ S k ∧ t_bar < T k then (1 : ℤ) else 0) +
          2 * (if t_bar < T k ∧ ¬ I k then (1 : ℤ) else 0) +
          (if T k ≤ t_bar then (1 : ℤ) else 0) +
          (if ¬ S k ∧ t_bar < T k then (1 : ℤ) else 0)) ∧
      ((if S k ∧ ¬ (I k ∧ τ * t_bar < T k) then (1 : ℤ) else 0) ≤
        (if S k ∧ T k ≤ τ * t_bar then (1 : ℤ) else 0) -
          (if ¬ S k ∧ T k ≤ t_bar then (1 : ℤ) else 0) +
          (if T k ≤ t_bar ∧ ¬ I k then (1 : ℤ) else 0) +
          (if t_bar < T k ∧ ¬ I k then (1 : ℤ) else 0)) := by
    intro k hkm
    have hb := bool_count_bound (I k) (S k) (T k ≤ τ * t_bar) (τ * t_bar < T k ∧ T k ≤ t_bar)
      (fun hle hIk ↦ h_ii_imp k hkm
        (hle.elim (fun h ↦ h.trans (mul_le_of_le_one_left ht_bar.le hτ1.le)) (fun h ↦ h.2)) hIk)
      (fun h ↦ not_lt_of_ge h.1 h.2.1)
    have hτt_le : τ * t_bar ≤ t_bar := mul_le_of_le_one_left ht_bar.le hτ1.le
    rw [h_le_iff (T k ≤ t_bar) (T k ≤ τ * t_bar ∨ (τ * t_bar < T k ∧ T k ≤ t_bar))
        ⟨fun h ↦ by
          rcases le_or_gt (T k) (τ * t_bar) with h1 | h2
          · exact Or.inl h1
          · exact Or.inr ⟨h2, h⟩,
         fun h ↦ h.elim (fun h1 ↦ h1.trans hτt_le) (fun h2 ↦ h2.2)⟩,
      h_le_iff (t_bar < T k) (¬ (T k ≤ τ * t_bar) ∧ ¬ (τ * t_bar < T k ∧ T k ≤ t_bar))
        ⟨fun h ↦ ⟨not_le.mpr (hτt_le.trans_lt h), fun h2 ↦ not_lt_of_ge h2.2 h⟩,
         fun h ↦ lt_of_not_ge fun hle ↦ h.2 ⟨not_le.mp h.1, hle⟩⟩,
      h_le_iff (I k ∧ S k ∧ τ * t_bar < T k) (I k ∧ S k ∧ ¬ (T k ≤ τ * t_bar))
        (by simp [not_le]),
      h_le_iff (I k ∧ S k ∧ t_bar < T k)
        (I k ∧ S k ∧ ¬ (T k ≤ τ * t_bar) ∧ ¬ (τ * t_bar < T k ∧ T k ≤ t_bar))
        ⟨fun h ↦ ⟨h.1, h.2.1, not_le.mpr (hτt_le.trans_lt h.2.2),
            fun h2 ↦ not_lt_of_ge h2.2 h.2.2⟩,
         fun h ↦ ⟨h.1, h.2.1, lt_of_not_ge fun hle ↦ h.2.2.2 ⟨not_le.mp h.2.2.1, hle⟩⟩⟩,
      h_le_iff (¬ S k ∧ T k ≤ t_bar)
        (¬ S k ∧ (T k ≤ τ * t_bar ∨ (τ * t_bar < T k ∧ T k ≤ t_bar)))
        ⟨fun h ↦ ⟨h.1, by
          rcases le_or_gt (T k) (τ * t_bar) with h1 | h2
          · exact Or.inl h1
          · exact Or.inr ⟨h2, h.2⟩⟩,
         fun h ↦ ⟨h.1, h.2.elim (fun h1 ↦ h1.trans hτt_le) (fun h2 ↦ h2.2)⟩⟩,
      h_le_iff (T k ≤ t_bar ∧ ¬ I k)
        ((T k ≤ τ * t_bar ∨ (τ * t_bar < T k ∧ T k ≤ t_bar)) ∧ ¬ I k)
        ⟨fun h ↦ ⟨by
          rcases le_or_gt (T k) (τ * t_bar) with h1 | h2
          · exact Or.inl h1
          · exact Or.inr ⟨h2, h.1⟩, h.2⟩,
         fun h ↦ ⟨h.1.elim (fun h1 ↦ h1.trans hτt_le) (fun h2 ↦ h2.2), h.2⟩⟩,
      h_le_iff (t_bar < T k ∧ ¬ I k)
        ((¬ (T k ≤ τ * t_bar) ∧ ¬ (τ * t_bar < T k ∧ T k ≤ t_bar)) ∧ ¬ I k)
        ⟨fun h ↦ ⟨⟨not_le.mpr (hτt_le.trans_lt h.1), fun h2 ↦ not_lt_of_ge h2.2 h.1⟩, h.2⟩,
         fun h ↦ ⟨lt_of_not_ge fun hle ↦ h.1.2 ⟨not_le.mp h.1.1, hle⟩, h.2⟩⟩,
      h_le_iff (¬ S k ∧ t_bar < T k)
        (¬ S k ∧ ¬ (T k ≤ τ * t_bar) ∧ ¬ (τ * t_bar < T k ∧ T k ≤ t_bar))
        ⟨fun h ↦ ⟨h.1, not_le.mpr (hτt_le.trans_lt h.2), fun h2 ↦ not_lt_of_ge h2.2 h.2⟩,
         fun h ↦ ⟨h.1, lt_of_not_ge fun hle ↦ h.2.2 ⟨not_le.mp h.2.1, hle⟩⟩⟩,
      h_le_iff (S k ∧ ¬ (I k ∧ τ * t_bar < T k)) (S k ∧ ¬ (I k ∧ ¬ (T k ≤ τ * t_bar)))
        (by simp [not_le])]
    exact hb
  have hm_split : (((Finset.range m).filter (fun k ↦ T k ≤ t_bar)).card : ℝ) +
      (((Finset.range m).filter (fun k ↦ t_bar < T k)).card : ℝ) = (m : ℝ) := by
    have hsum : ∑ k ∈ Finset.range m,
        ((if T k ≤ t_bar then (1 : ℤ) else 0) + (if t_bar < T k then (1 : ℤ) else 0)) =
        ∑ _ ∈ Finset.range m, (1 : ℤ) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hle : T k ≤ t_bar
      · simp [hle, not_lt.mpr hle]
      · simp [hle, lt_of_not_ge hle]
    rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one] at hsum
    exact_mod_cast hsum
  have hnSA_split : (((Finset.range m).filter (fun k ↦ I k ∧ S k ∧ τ * t_bar < T k)).card : ℝ) =
      (((Finset.range m).filter (fun k ↦ I k ∧ S k ∧ τ * t_bar < T k ∧ T k ≤ t_bar)).card : ℝ) +
        (((Finset.range m).filter (fun k ↦ I k ∧ S k ∧ t_bar < T k)).card : ℝ) := by
    simp only [← Finset.sum_boole, ← Finset.sum_add_distrib]
    exact_mod_cast Finset.sum_congr rfl fun k hk ↦ (hbool k (Finset.mem_range.mp hk)).1
  have hbelow_int : (((Finset.range m).filter (fun k ↦ T k ≤ t_bar)).card : ℤ) ≤
      (((Finset.range m).filter (fun k ↦ I k ∧ S k ∧ τ * t_bar < T k ∧ T k ≤ t_bar)).card : ℤ) +
        (((Finset.range m).filter (fun k ↦ S k ∧ T k ≤ τ * t_bar)).card : ℤ) -
        (((Finset.range m).filter (fun k ↦ ¬ S k ∧ T k ≤ t_bar)).card : ℤ) +
        2 * (((Finset.range m).filter (fun k ↦ T k ≤ t_bar ∧ ¬ I k)).card : ℤ) := by
    simp only [← Finset.sum_boole, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk ↦ (hbool k (Finset.mem_range.mp hk)).2.1
  have hbelow_bound : (((Finset.range m).filter (fun k ↦ T k ≤ t_bar)).card : ℝ) ≤
      (((Finset.range m).filter (fun k ↦ I k ∧ S k ∧ τ * t_bar < T k ∧ T k ≤ t_bar)).card : ℝ) +
        (max 0 (-stepLevel τ t_bar t_0) : ℝ) +
        2 * (((Finset.range m).filter (fun k ↦ T k ≤ t_bar ∧ ¬ I k)).card : ℝ) := by
    exact_mod_cast show (((Finset.range m).filter (fun k ↦ T k ≤ t_bar)).card : ℤ) ≤
        (((Finset.range m).filter (fun k ↦ I k ∧ S k ∧ τ * t_bar < T k ∧ T k ≤ t_bar)).card : ℤ) +
          max 0 (-stepLevel τ t_bar t_0) +
          2 * (((Finset.range m).filter (fun k ↦ T k ≤ t_bar ∧ ¬ I k)).card : ℤ) by linarith
  have habove_int : (((Finset.range m).filter (fun k ↦ t_bar < T k)).card : ℤ) +
      (((Finset.range m).filter (fun k ↦ S k)).card : ℤ) ≤
      2 * (((Finset.range m).filter (fun k ↦ I k ∧ S k ∧ t_bar < T k)).card : ℤ) +
        2 * (((Finset.range m).filter (fun k ↦ t_bar < T k ∧ ¬ I k)).card : ℤ) +
        (((Finset.range m).filter (fun k ↦ T k ≤ t_bar)).card : ℤ) +
        (((Finset.range m).filter (fun k ↦ ¬ S k ∧ t_bar < T k)).card : ℤ) := by
    simp only [← Finset.sum_boole, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk ↦ (hbool k (Finset.mem_range.mp hk)).2.2.1
  have habove_bound : (((Finset.range m).filter (fun k ↦ t_bar < T k)).card : ℝ) ≤
      (max 0 (stepLevel τ t_bar t_0) : ℝ) +
        2 * (((Finset.range m).filter (fun k ↦ I k ∧ S k ∧ t_bar < T k)).card : ℝ) +
        2 * (((Finset.range m).filter (fun k ↦ t_bar < T k ∧ ¬ I k)).card : ℝ) +
        (((Finset.range m).filter (fun k ↦ T k ≤ t_bar)).card : ℝ) := by
    exact_mod_cast show (((Finset.range m).filter (fun k ↦ t_bar < T k)).card : ℤ) ≤
        max 0 (stepLevel τ t_bar t_0) +
          2 * (((Finset.range m).filter (fun k ↦ I k ∧ S k ∧ t_bar < T k)).card : ℤ) +
          2 * (((Finset.range m).filter (fun k ↦ t_bar < T k ∧ ¬ I k)).card : ℤ) +
          (((Finset.range m).filter (fun k ↦ T k ≤ t_bar)).card : ℤ) by linarith
  have hnSB_int : (((Finset.range m).filter (fun k ↦ S k ∧ ¬ (I k ∧ τ * t_bar < T k))).card : ℤ) ≤
      (((Finset.range m).filter (fun k ↦ S k ∧ T k ≤ τ * t_bar)).card : ℤ) -
        (((Finset.range m).filter (fun k ↦ ¬ S k ∧ T k ≤ t_bar)).card : ℤ) +
        (((Finset.range m).filter (fun k ↦ T k ≤ t_bar ∧ ¬ I k)).card : ℤ) +
        (((Finset.range m).filter (fun k ↦ t_bar < T k ∧ ¬ I k)).card : ℤ) := by
    simp only [← Finset.sum_boole, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun k hk ↦ (hbool k (Finset.mem_range.mp hk)).2.2.2
  have hnSB_bound : (((Finset.range m).filter (fun k ↦ S k ∧ ¬ (I k ∧ τ * t_bar < T k))).card : ℝ) ≤
      (max 0 (-stepLevel τ t_bar t_0) : ℝ) +
        (((Finset.range m).filter (fun k ↦ T k ≤ t_bar ∧ ¬ I k)).card : ℝ) +
        (((Finset.range m).filter (fun k ↦ t_bar < T k ∧ ¬ I k)).card : ℝ) := by
    exact_mod_cast show
        (((Finset.range m).filter (fun k ↦ S k ∧ ¬ (I k ∧ τ * t_bar < T k))).card : ℤ) ≤
          max 0 (-stepLevel τ t_bar t_0) +
            (((Finset.range m).filter (fun k ↦ T k ≤ t_bar ∧ ¬ I k)).card : ℤ) +
            (((Finset.range m).filter (fun k ↦ t_bar < T k ∧ ¬ I k)).card : ℤ) by linarith
  exact ⟨hm_split, hnSA_split, hbelow_bound, habove_bound, hnSB_bound⟩

/-- Pure real-scalar linear combination solving the Berahas–Cao–Scheinberg expectation system. -/
theorem expectation_linear_algebra
    {mE aE bE saE saEqE saGtE sbE u0 d0 B htb δ γ : ℝ}
    (hδ_pos : 0 < δ) (h12δ : 0 < 1 - 2 * δ)
    (hγ_nonneg : 0 ≤ γ) (hγ_lt_one : γ < 1)
    (hdenom_pos : 0 < (1 - 2 * δ) ^ 2 - γ)
    (hB_nonneg : 0 ≤ B) (hhtb_pos : 0 < htb)
    (hu0_nonneg : 0 ≤ u0) (_hd0_nonneg : 0 ≤ d0)
    (hm_nonneg : 0 ≤ mE) (hsaGt_nonneg : 0 ≤ saGtE)
    (hm_eq : mE = aE + bE)
    (hsa_eq : saE = saEqE + saGtE)
    (hb_step : (1 - 2 * δ) * bE ≤ saEqE + d0)
    (ha_step : (1 - 2 * δ) * aE ≤ u0 + 2 * saGtE + bE)
    (hsb_step : sbE ≤ d0 + δ * mE)
    (hsa_lyap : (1 - γ) * saE ≤ B / htb + γ * sbE) :
    mE ≤ (2 * (1 - δ) / ((1 - 2 * δ) ^ 2 - γ)) *
      (2 * B / htb + (1 - γ) * u0 + d0) := by
  have h1δ : 0 < 1 - δ := by linarith
  have hstep_sq : (1 - 2 * δ) ^ 2 * mE ≤ 2 * (1 - δ) * (saE + u0 + d0) := by
    nlinarith
  have hquad_ineq : (1 - 2 * δ) ^ 2 - γ ≤
      (1 - γ) * (1 - 2 * δ) ^ 2 - 2 * δ * (1 - δ) * γ := by
    have hid : ((1 - γ) * (1 - 2 * δ) ^ 2 - 2 * δ * (1 - δ) * γ) -
        ((1 - 2 * δ) ^ 2 - γ) = 2 * γ * δ * (1 - δ) := by ring
    have hpos_term : 0 ≤ 2 * γ * δ * (1 - δ) := by positivity
    linarith
  have hfinal_mul : ((1 - 2 * δ) ^ 2 - γ) * mE ≤
      2 * (1 - δ) * (B / htb + (1 - γ) * u0 + d0) := by
    calc ((1 - 2 * δ) ^ 2 - γ) * mE
        ≤ ((1 - γ) * (1 - 2 * δ) ^ 2 - 2 * δ * (1 - δ) * γ) * mE :=
          mul_le_mul_of_nonneg_right hquad_ineq hm_nonneg
      _ = (1 - γ) * ((1 - 2 * δ) ^ 2 * mE) - 2 * δ * (1 - δ) * γ * mE := by ring
      _ ≤ (1 - γ) * (2 * (1 - δ) * (saE + u0 + d0)) - 2 * δ * (1 - δ) * γ * mE := by
          nlinarith
      _ = 2 * (1 - δ) * ((1 - γ) * saE + (1 - γ) * u0 + (1 - γ) * d0 - δ * γ * mE) := by ring
      _ ≤ 2 * (1 - δ) * ((B / htb + γ * sbE) + (1 - γ) * u0 + (1 - γ) * d0 - δ * γ * mE) := by
          nlinarith
      _ ≤ 2 * (1 - δ) * (B / htb + (1 - γ) * u0 + d0) := by
          nlinarith
  have hB_div_nonneg : 0 ≤ B / htb := div_nonneg hB_nonneg hhtb_pos.le
  have hB_le_2B : B / htb ≤ 2 * B / htb := by
    rw [two_mul, add_div]
    linarith
  have htwice : 2 * (1 - δ) * (B / htb + (1 - γ) * u0 + d0) ≤
      2 * (1 - δ) * (2 * B / htb + (1 - γ) * u0 + d0) := by
    nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hdenom_pos]
  linarith

end PathwiseBounds

end Papers.arxiv_2205_06710
