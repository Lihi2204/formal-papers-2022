module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuto Mitsunobu, Reiji Suda, Vorapong
   Suppakitpaisarn, "Worst-Case Analysis of LPT Scheduling on Small Number of Non-Identical
   Processors", arXiv:2203.02724, https://arxiv.org/abs/2203.02724. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02724.NPlusOne

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structural Properties of Minimal `(m, m + 2)` Instances

This module formalizes Lemmas 5–12 of Section 4 of Mitsunobu–Suda–Suppakitpaisarn
(`arXiv:2203.02724`), establishing the combinatorial structure of the LPT and optimal schedules
on any hypothetical minimal instance with `m ≥ 3` processors and `m + 2` tasks:

* `lemma_sec41`: `s(p) > 1 / (ρ_I - 1) → w'_I(p) > s(p)` and the weak form.
* `exists_lpt_nPlusTwo`: unique processor `p_L` with `T'_I(p_L) = {p_L, τ_L}` and singleton
  assignments on all other processors.
* `lemma_sec42`: `|T*_I(1)| = 2` (and hence a unique second processor `p_O > 1`
  with `|T*_I(p_O)| = 2`).
* `lemma_sec43`: `p_O > p_L`.
* `lemma_pO_lt_tauL`: `p_O < τ_L`.
* `lemma_opt_pO_eq`: `T*_I(p_O) = {m + 1, m + 2}` (0-indexed `{m, m + 1}`).
* `lemma_lem11`: `p_O - 1 ≤ τ_ℓ ≤ τ_L - 2` and `τ_s = τ_L - 1`.
* `lemma_lem12`: `τ_L ≠ m + 1 → w'_I(p_L) ≤ s(p_L)`.
* `lemma_lem122`: `ρ_I < 3 / 2`.
* Pigeonhole lower bounds on `s(p)` and the step-2 linear recurrence helper for Section 4.
-/

public section

namespace Papers.arxiv_2203_02724

section LemmaSec41

variable {m n : ℕ}

/-- **Lemma 5, strict part** (, Section 4 of `arXiv:2203.02724`):
If `I` is minimal (normalized) with `1 < ρ_I` and `s(p) > 1 / (ρ_I - 1)`, then
`w'_I(p) > s(p)`. -/
theorem lemma_sec41_strict {I : Instance m n} {A : Fin n → Fin m}
    (hmin : IsMinimal I) (hnorm : IsNormalized I)
    (hord : IsLPTOrdered I A) (hmax : makespan I A = lptMakespan I)
    (hρ : 1 < approxRatio I) {p : Fin m}
    (hs : 1 / (approxRatio I - 1) < I.speed p) :
    I.speed p < workloadWithoutLast I A p := by
  have h1 := (le_div_iff₀ (I.speed_pos p)).mp (lemma_sec21 hmin hnorm hord hmax p)
  have h2 : 1 < I.speed p * (approxRatio I - 1) :=
    (div_lt_iff₀ (by linarith : 0 < approxRatio I - 1)).mp hs
  linarith

/-- **Lemma 5, weak part** (, Section 4 of `arXiv:2203.02724`):
If `I` is minimal (normalized) with `1 < ρ_I` and `s(p) ≥ 1 / (ρ_I - 1)`, then
`w'_I(p) ≥ s(p)`. -/
theorem lemma_sec41_le {I : Instance m n} {A : Fin n → Fin m}
    (hmin : IsMinimal I) (hnorm : IsNormalized I)
    (hord : IsLPTOrdered I A) (hmax : makespan I A = lptMakespan I)
    (hρ : 1 < approxRatio I) {p : Fin m}
    (hs : 1 / (approxRatio I - 1) ≤ I.speed p) :
    I.speed p ≤ workloadWithoutLast I A p := by
  have h1 := (le_div_iff₀ (I.speed_pos p)).mp (lemma_sec21 hmin hnorm hord hmax p)
  have h2 : 1 ≤ I.speed p * (approxRatio I - 1) :=
    (div_le_iff₀ (by linarith : 0 < approxRatio I - 1)).mp hs
  linarith

/-- Combined statement of **Lemma 5** (, Section 4 of `arXiv:2203.02724`). -/
theorem lemma_sec41 {I : Instance m n} {A : Fin n → Fin m}
    (hmin : IsMinimal I) (hnorm : IsNormalized I)
    (hord : IsLPTOrdered I A) (hmax : makespan I A = lptMakespan I)
    (hρ : 1 < approxRatio I) (p : Fin m) :
    (1 / (approxRatio I - 1) < I.speed p → I.speed p < workloadWithoutLast I A p) ∧
    (1 / (approxRatio I - 1) ≤ I.speed p → I.speed p ≤ workloadWithoutLast I A p) :=
  ⟨fun hs ↦ lemma_sec41_strict hmin hnorm hord hmax hρ hs,
   fun hs ↦ lemma_sec41_le hmin hnorm hord hmax hρ hs⟩

end LemmaSec41

section NPlusTwoHelpers

/-- Step-2 geometric chain helper: if `u (a + 2 * (i + 1)) ≥ ρ * u (a + 2 * i) - 1` for all
`i < k` with `0 ≤ ρ`, then `u (a + 2 * k) ≥ ρ^k * u a - ∑ j ∈ range k, ρ^j`. -/
theorem linear_chain_step2_bound {u : ℕ → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (a k : ℕ)
    (hstep : ∀ i, i < k → ρ * u (a + 2 * i) - 1 ≤ u (a + 2 * (i + 1))) :
    ρ ^ k * u a - ∑ j ∈ Finset.range k, ρ ^ j ≤ u (a + 2 * k) := by
  have h := linear_chain_bound (u := fun i ↦ u (a + 2 * i)) hρ (a := 0) (b := k) (Nat.zero_le k)
    (fun i _ hi ↦ hstep i hi)
  simpa only [Nat.sub_zero, mul_zero, add_zero] using h

/-- In a minimal normalized instance `(m, m + 2)` with `m ≥ 3`, we have `ρ_m < ρ_I`,
`4/3 < ρ_I`, and `1.38 < ρ_I`. -/
theorem rho_bounds_of_minimal_nPlusTwo {m : ℕ} {I : Instance m (m + 2)}
    (hmin : IsMinimal I) (hm3 : 3 ≤ m) :
    rho m < approxRatio I ∧ (4 : ℝ) / 3 < approxRatio I ∧ (69 : ℝ) / 50 < approxRatio I := by
  have hgt_m : rho m < approxRatio I :=
    rho_lt_approxRatio_of_minimal hmin (by omega) le_rfl (by omega) (by simp)
  have hge_3 : rho 3 ≤ rho m := rho_mono (by omega) hm3
  exact ⟨hgt_m, lt_of_lt_of_le rho_three_gt_four_thirds (le_trans hge_3 hgt_m.le),
    lt_of_lt_of_le rho_three_gt (le_trans hge_3 hgt_m.le)⟩

private lemma card_filter_lt_fin {k n : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun p : Fin n ↦ p.val < k)).card = k := by
  have hbij : (Finset.univ.filter (fun p : Fin n ↦ p.val < k)).card = (Finset.range k).card := by
    refine Finset.card_bij (fun p _ ↦ p.val) ?_ ?_ ?_
    · intro p hp; exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    · intro a _ b _ h; exact Fin.ext h
    · intro r hr
      rw [Finset.mem_range] at hr
      exact ⟨⟨r, by omega⟩, by simp [hr], rfl⟩
  rw [hbij, Finset.card_range]

private lemma card_filter_le_fin {k n : ℕ} (hk : k < n) :
    (Finset.univ.filter (fun p : Fin n ↦ p.val ≤ k)).card = k + 1 := by
  have hEq : Finset.univ.filter (fun p : Fin n ↦ p.val ≤ k) =
      Finset.univ.filter (fun p : Fin n ↦ p.val < k + 1) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hEq, card_filter_lt_fin (by omega)]

/-- Helper: if `|T'_I(p)| = 1` and `w'_I(p) ≥ w*_I(p)`, then `p` dominates itself. -/
theorem dominates_self_of_card_one_of_le {m n : ℕ} {I : Instance m n}
    {A A_opt : Fin n → Fin m} {p : Fin m}
    (hcard : (lptWithoutLast A p).card = 1)
    (hle : workload I A_opt p ≤ workloadWithoutLast I A p) :
    Dominates I A A_opt p p := by
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard
  rw [dominates_iff]
  refine ⟨le_rfl, fun _ ↦ i₀, fun _ _ ↦ by rw [hi₀]; simp, fun i hi ↦ ?_⟩
  rw [hi₀, Finset.mem_singleton] at hi
  have hfilt : (taskSet A_opt p).filter (fun _ ↦ i₀ = i) = taskSet A_opt p := by
    ext x; simp [hi]
  rw [hfilt, hi]
  rw [workload_eq_sum, workloadWithoutLast_eq_sum, hi₀, Finset.sum_singleton] at hle
  exact hle

/-- Helper: if `s(p) ≤ s(q)`, `T'_I(p) = {i₁, i₂}` (with `i₁ ≠ i₂`), `T*_I(q) = {j₁, j₂}`
(with `j₁ ≠ j₂`), `I.size j₁ ≤ I.size i₁`, and `I.size j₂ ≤ I.size i₂`, then `p` dominates `q`. -/
theorem dominates_of_pair {m n : ℕ} {I : Instance m n} {A A_opt : Fin n → Fin m}
    {p q : Fin m} {i₁ i₂ j₁ j₂ : Fin n}
    (hsp : I.speed p ≤ I.speed q)
    (hi_ne : i₁ ≠ i₂) (hj_ne : j₁ ≠ j₂)
    (hP : lptWithoutLast A p = {i₁, i₂})
    (hQ : taskSet A_opt q = {j₁, j₂})
    (h1 : I.size j₁ ≤ I.size i₁) (h2 : I.size j₂ ≤ I.size i₂) :
    Dominates I A A_opt p q := by
  classical
  rw [dominates_iff]
  refine ⟨hsp, fun j ↦ if j = j₁ then i₁ else i₂, ?_, ?_⟩
  · intro j _
    dsimp only
    rw [hP]
    split_ifs <;> simp
  · intro i hi
    rw [hP, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with hi1 | hi2
    · rw [hi1]
      have hfilt : (taskSet A_opt q).filter (fun j ↦ (if j = j₁ then i₁ else i₂) = i₁) = {j₁} := by
        rw [hQ]
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx | hx, hif⟩
          · exact hx
          · simp only [hx, Ne.symm hj_ne, ↓reduceIte] at hif
            exact absurd hif hi_ne.symm
        · rintro rfl
          simp
      rw [hfilt, Finset.sum_singleton]
      exact h1
    · rw [hi2]
      have hfilt : (taskSet A_opt q).filter (fun j ↦ (if j = j₁ then i₁ else i₂) = i₂) = {j₂} := by
        rw [hQ]
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx | hx, hif⟩
          · simp only [hx, ↓reduceIte] at hif
            exact absurd hif hi_ne
          · exact hx
        · rintro rfl
          simp [Ne.symm hj_ne]
      rw [hfilt, Finset.sum_singleton]
      exact h2

/-- Helper: if `s(p) ≤ s(q)`, `i ∈ T'_I(p)`, `T*_I(q) = {j}`, and `I.size j ≤ I.size i`, then
`p` dominates `q`. -/
theorem dominates_of_singleton {m n : ℕ} {I : Instance m n} {A A_opt : Fin n → Fin m}
    {p q : Fin m} {i j : Fin n}
    (hsp : I.speed p ≤ I.speed q)
    (hi : i ∈ lptWithoutLast A p)
    (hQ : taskSet A_opt q = {j})
    (hle : I.size j ≤ I.size i) :
    Dominates I A A_opt p q := by
  classical
  rw [dominates_iff]
  refine ⟨hsp, fun _ ↦ i, fun _ _ ↦ hi, fun x _ ↦ ?_⟩
  by_cases hxi : i = x
  · subst hxi
    rw [hQ]
    simp only [Finset.filter_singleton, ↓reduceIte, Finset.sum_singleton]
    exact hle
  · have hemp : (taskSet A_opt q).filter (fun _ ↦ i = x) = ∅ := by
      ext y; simp [hxi]
    rw [hemp, Finset.sum_empty]
    exact I.size_nonneg x

/-- Helper: in a minimal normalized `(m, m + 2)` instance, neither task `m` nor task `m + 1`
(the `(m + 1)`-th and `(m + 2)`-th largest tasks) can be the sole task in `T*_I(p)` (Section 4,
before Lemma `sec42`). -/
theorem not_opt_singleton_ge_m {m : ℕ} {I : Instance m (m + 2)} {A A_opt : Fin (m + 2) → Fin m}
    (hmin : IsMinimal I) (hnorm : IsNormalized I)
    (hord : IsLPTOrdered I A) (hmax : makespan I A = lptMakespan I)
    (hoptA : IsOptimal I A_opt) (hρ : 1 < approxRatio I)
    {p : Fin m} {j : Fin (m + 2)} (hQ : taskSet A_opt p = {j}) :
    j.val < m := by
  obtain ⟨_, _, _, _, hsize, _⟩ := (isNormalized_iff I).mp hnorm
  by_contra hge
  push Not at hge
  obtain ⟨i, hi⟩ := lemma_sec31_lpt hmin hnorm hord hmax hoptA hρ p
  have hi_lt : i.val ≤ m := by
    have h := (mem_lptWithoutLast.mp hi).2
    omega
  have hle : I.size j ≤ I.size i := hsize (Fin.le_iff_val_le_val.mpr (le_trans hi_lt hge))
  exact principle_of_domination hmin hnorm hord hmax hoptA p p
    (dominates_of_singleton le_rfl hi hQ hle)

end NPlusTwoHelpers

section LPTStructure

/-- LPT structure for minimal normalized `(m, m + 2)` instances (`m ≥ 3`, Section 4, paragraph
after Lemma `sec41`): there exist `pL < tauL ≤ m` such that `T'_I(p_L) = {p_L, τ_L}`,
`T'_I(p) = {p}` for `p < τ_L, p ≠ p_L`, and `T'_I(p) = {p + 1}` for `p ≥ τ_L`. -/
theorem exists_lpt_nPlusTwo {m : ℕ} {I : Instance m (m + 2)} {A A_opt : Fin (m + 2) → Fin m}
    (hmin : IsMinimal I) (hnorm : IsNormalized I)
    (hord : IsLPTOrdered I A) (hmax : makespan I A = lptMakespan I)
    (hoptA : IsOptimal I A_opt)
    (htie : ∀ p q : Fin m, p < q → I.speed p = I.speed q → firstTaskKey A p ≤ firstTaskKey A q)
    (hm3 : 3 ≤ m) :
    ∃ (pL tauL : ℕ) (hpL : pL < m) (htauL : tauL ≤ m),
      pL < tauL ∧
      lptWithoutLast A ⟨pL, hpL⟩ = {⟨pL, by omega⟩, ⟨tauL, by omega⟩} ∧
      (∀ p : Fin m, p.val < tauL → p.val ≠ pL →
        lptWithoutLast A p = {⟨p.val, by have := p.isLt; omega⟩}) ∧
      (∀ p : Fin m, tauL ≤ p.val →
        lptWithoutLast A p = {⟨p.val + 1, by have := p.isLt; omega⟩}) := by
  have hm : 0 < m := by omega
  have hρ : 1 < approxRatio I := one_lt_approxRatio_of_minimal hmin (by simp)
  have hne : ∀ p : Fin m, (lptWithoutLast A p).Nonempty := fun p ↦
    lemma_sec31_lpt hmin hnorm hord hmax hoptA hρ p
  have hge1 : ∀ p : Fin m, 1 ≤ (lptWithoutLast A p).card := fun p ↦ Finset.card_pos.mpr (hne p)
  have hsum : ∑ p : Fin m, (lptWithoutLast A p).card = m + 1 := by
    have h := sum_card_lptWithoutLast A (by omega : 0 < m + 2)
    simpa using h
  -- There exists a unique processor `pL` with `|T'_I(pL)| = 2`, and all others have card `1`.
  have hex_two : ∃ p : Fin m, 2 ≤ (lptWithoutLast A p).card := by
    by_contra hall
    push Not at hall
    have hle_m : ∑ p : Fin m, (lptWithoutLast A p).card ≤ m := by
      calc ∑ p : Fin m, (lptWithoutLast A p).card
          ≤ ∑ _p : Fin m, 1 := Finset.sum_le_sum fun p _ ↦ by have := hall p; omega
        _ = m := by simp
    omega
  obtain ⟨pLf, hpLf_ge2⟩ := hex_two
  have hcard_pL : (lptWithoutLast A pLf).card = 2 := by
    have hrest : m - 1 ≤ ∑ q ∈ Finset.univ.erase pLf, (lptWithoutLast A q).card := by
      calc m - 1 = ∑ _q ∈ Finset.univ.erase pLf, 1 := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ pLf)]
        _ ≤ ∑ q ∈ Finset.univ.erase pLf, (lptWithoutLast A q).card :=
            Finset.sum_le_sum fun q _ ↦ hge1 q
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ pLf)] at hsum
    omega
  have hcard_other : ∀ q : Fin m, q ≠ pLf → (lptWithoutLast A q).card = 1 := by
    intro q hqp
    have hq_mem : q ∈ Finset.univ.erase pLf := Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ q⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ pLf),
      ← Finset.add_sum_erase _ _ hq_mem] at hsum
    have hrest : m - 2 ≤ ∑ r ∈ (Finset.univ.erase pLf).erase q, (lptWithoutLast A r).card := by
      calc m - 2 = ∑ _r ∈ (Finset.univ.erase pLf).erase q, 1 := by
            simp only [Finset.sum_const, Finset.card_erase_of_mem hq_mem,
              Finset.card_erase_of_mem (Finset.mem_univ pLf), Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, mul_one]
            omega
        _ ≤ ∑ r ∈ (Finset.univ.erase pLf).erase q, (lptWithoutLast A r).card :=
            Finset.sum_le_sum fun r _ ↦ hge1 r
    have hq1 := hge1 q
    omega
  -- Write `T'_I(pLf) = {first(pLf), tauLf}` with `first(pLf) < tauLf`.
  let first : Fin m → Fin (m + 2) := fun p ↦ (lptWithoutLast A p).min' (hne p)
  have hfirst_strict : StrictMono first := firstTask_strictMono hnorm hord htie hne
  have hfirst_mem : ∀ p : Fin m, first p ∈ lptWithoutLast A p := fun p ↦ Finset.min'_mem _ _
  have hfirst_lt : ∀ p : Fin m, (first p).val ≤ m := fun p ↦ by
    have := (mem_lptWithoutLast.mp (hfirst_mem p)).2; omega
  have hex_second : ∃ x ∈ lptWithoutLast A pLf, first pLf < x := by
    obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hcard_pL
    have hmem : first pLf ∈ ({a, b} : Finset (Fin (m + 2))) := heq ▸ hfirst_mem pLf
    rcases Finset.mem_insert.mp hmem with ha | hb
    · refine ⟨b, heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b), ?_⟩
      have hle := Finset.min'_le _ b (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      exact lt_of_le_of_ne hle (ha.symm ▸ hab)
    · rw [Finset.mem_singleton] at hb
      refine ⟨a, heq ▸ Finset.mem_insert_self a {b}, ?_⟩
      have hle := Finset.min'_le _ a (heq ▸ Finset.mem_insert_self a {b})
      exact lt_of_le_of_ne hle (hb.symm ▸ hab.symm)
  obtain ⟨tauLf, htauLf_mem, hfirst_lt_tauL⟩ := hex_second
  have htauL_le_m : tauLf.val ≤ m := by
    have := (mem_lptWithoutLast.mp htauLf_mem).2; omega
  have hpL_pair : lptWithoutLast A pLf = {first pLf, tauLf} := by
    have hsub : ({first pLf, tauLf} : Finset (Fin (m + 2))) ⊆ lptWithoutLast A pLf := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hfirst_mem pLf
      · rw [Finset.mem_singleton.mp hx]; exact htauLf_mem
    have hcard_pair : ({first pLf, tauLf} : Finset (Fin (m + 2))).card = 2 :=
      Finset.card_pair (ne_of_lt hfirst_lt_tauL)
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard_pL, hcard_pair])).symm
  -- The `m` values `first p` are strictly increasing in `{0, ..., m} \ {tauLf}`!
  have hfirst_ne_tauL : ∀ p : Fin m, first p ≠ tauLf := by
    intro p heq
    by_cases hp : p = pLf
    · subst hp; exact ne_of_lt hfirst_lt_tauL heq
    · have h1 := (mem_lptWithoutLast.mp (hfirst_mem p)).1
      have h2 := (mem_lptWithoutLast.mp htauLf_mem).1
      rw [heq] at h1
      exact hp (h1.symm.trans h2)
  -- Since `first : Fin m → {0..m} \ {tauLf}` is strictly monotone between sets of equal size `m`,
  -- `first p = p` for `p < tauLf.val` and `first p = p + 1` for `tauLf.val ≤ p`!
  have hfirst_formula : ∀ p : Fin m,
      (first p).val = if p.val < tauLf.val then p.val else p.val + 1 := by
    -- Show `first p` has exact rank `p.val` in `{0, ..., m} \ {tauLf}`.
    let target : ℕ → ℕ := fun k ↦ if k < tauLf.val then k else k + 1
    have htarget_strict : ∀ a b, a < b → target a < target b := by
      intro a b hab; dsimp [target]; split_ifs <;> omega
    have hlo : ∀ k : ℕ, (hk : k < m) → target k ≤ (first ⟨k, hk⟩).val := by
      intro k
      induction k with
      | zero =>
        intro hk
        dsimp [target]
        split_ifs with h0
        · exact Nat.zero_le _
        · have hne0 : (first ⟨0, hk⟩).val ≠ tauLf.val :=
            fun h ↦ hfirst_ne_tauL ⟨0, hk⟩ (Fin.ext h)
          omega
      | succ k ih =>
        intro hk
        have hih := ih (by omega)
        have hlt : (first ⟨k, by omega⟩).val < (first ⟨k + 1, hk⟩).val :=
          hfirst_strict (by change k < k + 1; omega)
        have hne_t : (first ⟨k + 1, hk⟩).val ≠ tauLf.val :=
          fun h ↦ hfirst_ne_tauL ⟨k + 1, hk⟩ (Fin.ext h)
        dsimp [target] at hih ⊢
        split_ifs at hih ⊢ <;> omega
    have hhi : ∀ d : ℕ, ∀ k : ℕ, (hk : k < m) → m - 1 - k = d →
        (first ⟨k, hk⟩).val ≤ target k := by
      intro d
      induction d with
      | zero =>
        intro k hk hd
        have hle_m := hfirst_lt ⟨k, hk⟩
        have hne_t : (first ⟨k, hk⟩).val ≠ tauLf.val :=
          fun h ↦ hfirst_ne_tauL ⟨k, hk⟩ (Fin.ext h)
        dsimp [target]
        split_ifs <;> omega
      | succ d ih =>
        intro k hk hd
        have hih := ih (k + 1) (by omega) (by omega)
        have hlt : (first ⟨k, hk⟩).val < (first ⟨k + 1, by omega⟩).val :=
          hfirst_strict (by change k < k + 1; omega)
        have hne_t : (first ⟨k, hk⟩).val ≠ tauLf.val :=
          fun h ↦ hfirst_ne_tauL ⟨k, hk⟩ (Fin.ext h)
        dsimp [target] at hih ⊢
        split_ifs at hih ⊢ <;> omega
    intro p
    exact le_antisymm (hhi (m - 1 - p.val) p.val p.isLt rfl) (hlo p.val p.isLt)
  -- Deduce `pLf.val < tauLf.val` and hence `(first pLf).val = pLf.val`.
  have hpL_lt_tauL : pLf.val < tauLf.val := by
    have h1 := hfirst_formula pLf
    have h2 : (first pLf).val < tauLf.val := hfirst_lt_tauL
    split_ifs at h1 with hlt
    · exact hlt
    · omega
  have hfirst_pL : first pLf = ⟨pLf.val, by have := pLf.isLt; omega⟩ := by
    ext
    simp only [hfirst_formula pLf, hpL_lt_tauL, ↓reduceIte]
  refine ⟨pLf.val, tauLf.val, pLf.isLt, htauL_le_m, hpL_lt_tauL, ?_, ?_, ?_⟩
  · have hpL_eq : (⟨pLf.val, pLf.isLt⟩ : Fin m) = pLf := Fin.eta pLf _
    rw [hpL_eq, hpL_pair, hfirst_pL]
  · intro p hp_lt hp_ne
    have hp_ne' : p ≠ pLf := fun h ↦ hp_ne (congrArg Fin.val h)
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hcard_other p hp_ne')
    have hx_eq : x = first p := by
      have hmem : first p ∈ ({x} : Finset (Fin (m + 2))) := hx ▸ hfirst_mem p
      exact (Finset.mem_singleton.mp hmem).symm
    rw [hx, hx_eq]
    congr 1
    ext
    simp only [hfirst_formula p, hp_lt, ↓reduceIte]
  · intro p hp_ge
    have hp_ne' : p ≠ pLf := fun h ↦ by have := congrArg Fin.val h; omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hcard_other p hp_ne')
    have hx_eq : x = first p := by
      have hmem : first p ∈ ({x} : Finset (Fin (m + 2))) := hx ▸ hfirst_mem p
      exact (Finset.mem_singleton.mp hmem).symm
    rw [hx, hx_eq]
    congr 1
    ext
    simp only [hfirst_formula p, not_lt.mpr hp_ge, ↓reduceIte]

end LPTStructure

section LemmasSec42To122

variable {m : ℕ}

/-- **Lemma 6** (, Section 4 of `arXiv:2203.02724`):
If `I = (m, m + 2, s, t)` is minimal (normalized) and `m ≥ 3`, then `|T*_I(1)| = 2`. -/
theorem lemma_sec42 {I : Instance m (m + 2)} {A A_opt : Fin (m + 2) → Fin m}
    (hmin : IsMinimal I) (hnorm : IsNormalized I)
    (hord : IsLPTOrdered I A) (hmax : makespan I A = lptMakespan I)
    (hoptA : IsOptimal I A_opt)
    (htie : ∀ p q : Fin m, p < q → I.speed p = I.speed q → firstTaskKey A p ≤ firstTaskKey A q)
    (hm3 : 3 ≤ m) :
    (taskSet A_opt ⟨0, by omega⟩).card = 2 := by
  obtain ⟨_, _, _, _, hsize, _⟩ := (isNormalized_iff I).mp hnorm
  obtain ⟨_, hlpt_min⟩ := (isLPTOrdered_iff I A).mp hord
  let p0 : Fin m := ⟨0, by omega⟩
  have hρ : 1 < approxRatio I := one_lt_approxRatio_of_minimal hmin (by simp)
  have hρ_43 : (4 : ℝ) / 3 < approxRatio I := (rho_bounds_of_minimal_nPlusTwo hmin hm3).2.1
  have hge2 : 2 ≤ (taskSet A_opt p0).card :=
    lemma_sec32 hmin hnorm hord hmax hoptA (by omega)
  have hge1 : ∀ p : Fin m, 1 ≤ (taskSet A_opt p).card := fun p ↦
    Finset.card_pos.mpr (lemma_sec31_opt hmin hnorm hord hmax hoptA p)
  have hsum : ∑ p : Fin m, (taskSet A_opt p).card = m + 2 := sum_card_taskSet A_opt
  have hle3 : (taskSet A_opt p0).card ≤ 3 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p0)] at hsum
    have hrest : m - 1 ≤ ∑ q ∈ Finset.univ.erase p0, (taskSet A_opt q).card := by
      calc m - 1 = ∑ _q ∈ Finset.univ.erase p0, 1 := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ p0)]
        _ ≤ ∑ q ∈ Finset.univ.erase p0, (taskSet A_opt q).card :=
            Finset.sum_le_sum fun q _ ↦ hge1 q
    omega
  by_contra hne2
  have hne2' : (taskSet A_opt p0).card ≠ 2 := hne2
  have hcard3 : (taskSet A_opt p0).card = 3 := by omega
  -- Every processor `p ≠ p0` has `|T*_I(p)| = 1`.
  have hcard_rest : ∀ p : Fin m, p ≠ p0 → (taskSet A_opt p).card = 1 := by
    intro p hp
    have hp_mem : p ∈ Finset.univ.erase p0 := Finset.mem_erase.mpr ⟨hp, Finset.mem_univ p⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p0),
      ← Finset.add_sum_erase _ _ hp_mem] at hsum
    have hrest : m - 2 ≤ ∑ q ∈ (Finset.univ.erase p0).erase p, (taskSet A_opt q).card := by
      calc m - 2 = ∑ _q ∈ (Finset.univ.erase p0).erase p, 1 := by
            simp only [Finset.sum_const, Finset.card_erase_of_mem hp_mem,
              Finset.card_erase_of_mem (Finset.mem_univ p0), Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, mul_one]
            omega
        _ ≤ ∑ q ∈ (Finset.univ.erase p0).erase p, (taskSet A_opt q).card :=
            Finset.sum_le_sum fun q _ ↦ hge1 q
    have hp1 := hge1 p
    omega
  -- Both `m` and `m + 1` must belong to `T*_I(0)`.
  have hm_mem : (⟨m, by omega⟩ : Fin (m + 2)) ∈ taskSet A_opt p0 := by
    by_contra hnot
    have hne : A_opt ⟨m, by omega⟩ ≠ p0 := fun h ↦ hnot (mem_taskSet.mpr h)
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (hcard_rest _ hne)
    have hmem : (⟨m, by omega⟩ : Fin (m + 2)) ∈ ({j} : Finset _) :=
      hj ▸ mem_taskSet.mpr rfl
    have hjeq := Finset.mem_singleton.mp hmem
    have hlt := not_opt_singleton_ge_m hmin hnorm hord hmax hoptA hρ hj
    rw [← hjeq] at hlt
    exact lt_irrefl m hlt
  have hm1_mem : (⟨m + 1, by omega⟩ : Fin (m + 2)) ∈ taskSet A_opt p0 := by
    by_contra hnot
    have hne : A_opt ⟨m + 1, by omega⟩ ≠ p0 := fun h ↦ hnot (mem_taskSet.mpr h)
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (hcard_rest _ hne)
    have hmem : (⟨m + 1, by omega⟩ : Fin (m + 2)) ∈ ({j} : Finset _) :=
      hj ▸ mem_taskSet.mpr rfl
    have hjeq := Finset.mem_singleton.mp hmem
    have hlt := not_opt_singleton_ge_m hmin hnorm hord hmax hoptA hρ hj
    rw [← hjeq] at hlt
    dsimp at hlt
    omega
  -- Write `T*_I(0) = {tauO, m, m + 1}` with `tauO < m`.
  have hsub_pair : ({⟨m, by omega⟩, ⟨m + 1, by omega⟩} : Finset (Fin (m + 2))) ⊆
      taskSet A_opt p0 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hm_mem
    · rw [Finset.mem_singleton.mp hx]; exact hm1_mem
  have hdiff_card : (taskSet A_opt p0 \ {⟨m, by omega⟩, ⟨m + 1, by omega⟩}).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_pair, hcard3,
      Finset.card_pair (by intro h; have h' : m = m + 1 := congrArg Fin.val h; omega)]
  obtain ⟨tauO, htauO_eq⟩ := Finset.card_eq_one.mp hdiff_card
  have htauO_mem : tauO ∈ taskSet A_opt p0 \ {⟨m, by omega⟩, ⟨m + 1, by omega⟩} := by
    rw [htauO_eq]; simp
  have htauO_ne_m : tauO ≠ ⟨m, by omega⟩ := by
    intro h; have := (Finset.mem_sdiff.mp htauO_mem).2; rw [h] at this; simp at this
  have htauO_ne_m1 : tauO ≠ ⟨m + 1, by omega⟩ := by
    intro h; have := (Finset.mem_sdiff.mp htauO_mem).2; rw [h] at this; simp at this
  have hopt0_eq : taskSet A_opt p0 = {tauO, ⟨m, by omega⟩, ⟨m + 1, by omega⟩} := by
    have h1 := Finset.sdiff_union_of_subset hsub_pair
    rw [htauO_eq] at h1
    rw [← h1]
    ext x; simp; tauto
  -- `s(0) ≥ w*(0) ≥ 3 > 1 / (ρ_I - 1)`, so by Lemma `sec41`, `w'_I(0) > s(0) ≥ w*(0)`.
  have hw0_ge3 : 3 ≤ workload I A_opt p0 := by
    rw [workload_eq_sum]
    calc (3 : ℝ) = ∑ _x ∈ taskSet A_opt p0, (1 : ℝ) := by simp [hcard3]
      _ ≤ ∑ x ∈ taskSet A_opt p0, I.size x :=
          Finset.sum_le_sum fun x _ ↦ one_le_size_of_normalized hnorm x
  have hs0_ge3 : 3 ≤ I.speed p0 := le_trans hw0_ge3 (workload_le_speed_of_optimal hnorm hoptA p0)
  have hs0_gt : 1 / (approxRatio I - 1) < I.speed p0 := by
    have hlt3 : 1 / (approxRatio I - 1) < 3 := by
      rw [div_lt_iff₀ (by linarith : 0 < approxRatio I - 1)]
      linarith
    linarith
  have hw'0_gt : I.speed p0 < workloadWithoutLast I A p0 :=
    lemma_sec41_strict hmin hnorm hord hmax hρ hs0_gt
  have hw'0_gt_opt : workload I A_opt p0 < workloadWithoutLast I A p0 :=
    lt_of_le_of_lt (workload_le_speed_of_optimal hnorm hoptA p0) hw'0_gt
  -- Inspect LPT structure `pL, tauL`.
  obtain ⟨pL, tauL, hpL, htauL, hpL_lt, hlpt_pL, hlpt_lt, hlpt_ge⟩ :=
    exists_lpt_nPlusTwo hmin hnorm hord hmax hoptA htie hm3
  -- `pL` must equal `0`, otherwise `|T'_I(0)| = 1` gives self-domination at processor `0`.
  have hpL0 : pL = 0 := by
    by_contra hpL_ne
    have hcard0 : (lptWithoutLast A p0).card = 1 := by
      have h0_lt : p0.val < tauL := by dsimp [p0]; omega
      rw [hlpt_lt p0 h0_lt (Ne.symm hpL_ne)]
      simp
    exact principle_of_domination hmin hnorm hord hmax hoptA p0 p0
      (dominates_self_of_card_one_of_le hcard0 hw'0_gt_opt.le)
  subst hpL0
  have hlpt0 : lptWithoutLast A p0 = {⟨0, by omega⟩, ⟨tauL, by omega⟩} := hlpt_pL
  -- `tauL` cannot equal `m`, otherwise `t(0) > t(tauO) + t(m + 1)` gives self-domination at `0`.
  have htauL_lt_m : tauL < m := by
    by_contra hge
    have htauLm : tauL = m := by omega
    subst tauL
    have hw'0_eq : workloadWithoutLast I A p0 =
        I.size ⟨0, by omega⟩ + I.size ⟨m, by omega⟩ := by
      rw [workloadWithoutLast_eq_sum, hlpt0,
        Finset.sum_pair (by intro h; have h' : 0 = m := congrArg Fin.val h; omega)]
    have hw0_eq : workload I A_opt p0 =
        I.size tauO + I.size ⟨m, by omega⟩ + I.size ⟨m + 1, by omega⟩ := by
      rw [workload_eq_sum, hopt0_eq, Finset.sum_insert (by simp [htauO_ne_m, htauO_ne_m1]),
        Finset.sum_pair (by intro h; have h' : m = m + 1 := congrArg Fin.val h; omega)]
      ring
    have ht0_gt : I.size tauO + I.size ⟨m + 1, by omega⟩ ≤ I.size ⟨0, by omega⟩ := by linarith
    -- Self-domination at `p0` via `f(m) = m` and `f(tauO) = f(m + 1) = 0`.
    have hdom : Dominates I A A_opt p0 p0 := by
      classical
      rw [dominates_iff]
      refine ⟨le_rfl, fun j ↦ if j = ⟨m, by omega⟩ then ⟨m, by omega⟩ else ⟨0, by omega⟩,
        fun j _ ↦ by dsimp only; rw [hlpt0]; split_ifs <;> simp, fun i hi ↦ ?_⟩
      rw [hlpt0, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · have hfilt : (taskSet A_opt p0).filter
            (fun j : Fin (m + 2) ↦
              (if j = ⟨m, by omega⟩ then (⟨m, by omega⟩ : Fin (m + 2)) else ⟨0, by omega⟩) =
              ⟨0, by omega⟩) = {tauO, ⟨m + 1, by omega⟩} := by
          rw [hopt0_eq]
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hif⟩
            · exact Or.inl rfl
            · simp only [↓reduceIte] at hif
              have h' : m = 0 := congrArg Fin.val hif; omega
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, by simp [htauO_ne_m]⟩
            · exact ⟨Or.inr (Or.inr rfl), by
                have hne : (⟨m + 1, by omega⟩ : Fin (m + 2)) ≠ ⟨m, by omega⟩ :=
                  fun h ↦ by have h' : m + 1 = m := congrArg Fin.val h; omega
                simp [hne]⟩
        rw [hfilt, Finset.sum_pair htauO_ne_m1]
        exact ht0_gt
      · have hfilt : (taskSet A_opt p0).filter
            (fun j : Fin (m + 2) ↦
              (if j = ⟨m, by omega⟩ then (⟨m, by omega⟩ : Fin (m + 2)) else ⟨0, by omega⟩) =
              ⟨m, by omega⟩) = {⟨m, by omega⟩} := by
          rw [hopt0_eq]
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hif⟩
            · simp only [htauO_ne_m, ↓reduceIte] at hif
              have h' : 0 = m := congrArg Fin.val hif; omega
            · rfl
            · have hne : (⟨m + 1, by omega⟩ : Fin (m + 2)) ≠ ⟨m, by omega⟩ :=
                fun h ↦ by have h' : m + 1 = m := congrArg Fin.val h; omega
              simp only [hne, ↓reduceIte] at hif
              have h' : 0 = m := congrArg Fin.val hif; omega
          · rintro rfl
            exact ⟨Or.inr (Or.inl rfl), by simp⟩
        rw [hfilt, Finset.sum_singleton]
    exact principle_of_domination hmin hnorm hord hmax hoptA p0 p0 hdom
  -- Now `tauL < m`: consider processor `q = ⟨tauL, htauL_lt_m⟩`.
  let q : Fin m := ⟨tauL, htauL_lt_m⟩
  have hq_ne0 : q ≠ p0 := fun h ↦ by have h' : tauL = 0 := congrArg Fin.val h; omega
  have hlpt_q : lptWithoutLast A q = {⟨tauL + 1, by omega⟩} := hlpt_ge q le_rfl
  obtain ⟨jq, hjq⟩ := Finset.card_eq_one.mp (hcard_rest q hq_ne0)
  -- To avoid self-domination at `q`, `jq < tauL + 1`, so `jq ≤ tauL` and `t(tauL) ≤ t(jq) ≤ s(q)`.
  have hjq_le : jq.val ≤ tauL := by
    by_contra hgt
    push Not at hgt
    have hle : I.size jq ≤ I.size ⟨tauL + 1, by omega⟩ :=
      hsize (Fin.le_iff_val_le_val.mpr (by change tauL + 1 ≤ jq.val; omega))
    exact principle_of_domination hmin hnorm hord hmax hoptA q q
      (dominates_of_singleton le_rfl (by rw [hlpt_q]; simp) hjq hle)
  have ht_le_sq : I.size ⟨tauL, by omega⟩ ≤ I.speed q := by
    have hw := workload_le_speed_of_optimal hnorm hoptA q
    rw [workload_eq_sum, hjq, Finset.sum_singleton] at hw
    exact le_trans (hsize (Fin.le_iff_val_le_val.mpr hjq_le)) hw
  -- When LPT assigns task `tauL`, `p0` has workload `t(0)` and `q` is empty.
  have hAtauL : A ⟨tauL, by omega⟩ = p0 :=
    (mem_lptWithoutLast.mp (by rw [hlpt0]; simp)).1
  have hpw0 : prefixWorkload I A (Equiv.refl _) ⟨tauL, by omega⟩ p0 = I.size ⟨0, by omega⟩ := by
    rw [prefixWorkload_refl]
    have hfilt : Finset.univ.filter
        (fun j : Fin (m + 2) ↦ j < ⟨tauL, by omega⟩ ∧ A j = p0) = {⟨0, by omega⟩} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hj_lt, hAj⟩
        have hj_mem : j ∈ lptWithoutLast A p0 := by
          rw [mem_lptWithoutLast]
          have : j.val < tauL := hj_lt
          exact ⟨hAj, by omega⟩
        rw [hlpt0, Finset.mem_insert, Finset.mem_singleton] at hj_mem
        rcases hj_mem with rfl | rfl
        · rfl
        · exact absurd hj_lt (lt_irrefl _)
      · rintro rfl
        exact ⟨hpL_lt, (mem_lptWithoutLast.mp (by rw [hlpt0]; simp)).1⟩
    rw [hfilt, Finset.sum_singleton]
  have hpwq : prefixWorkload I A (Equiv.refl _) ⟨tauL, by omega⟩ q = 0 := by
    rw [prefixWorkload_refl]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    have hj_lt : j.val < tauL := hj.2.1
    have hj_mem : j ∈ lptWithoutLast A q := by
      rw [mem_lptWithoutLast]; exact ⟨hj.2.2, by omega⟩
    rw [hlpt_q, Finset.mem_singleton] at hj_mem
    have hval := congrArg Fin.val hj_mem
    dsimp at hval
    omega
  have hlpt_step := hlpt_min ⟨tauL, by omega⟩ q
  rw [hAtauL, hpw0, hpwq, zero_add] at hlpt_step
  have hdiv_le1 : I.size ⟨tauL, by omega⟩ / I.speed q ≤ 1 :=
    (div_le_one (I.speed_pos q)).mpr ht_le_sq
  have hw'0_le : workloadWithoutLast I A p0 ≤ I.speed p0 := by
    have hw'0_eq : workloadWithoutLast I A p0 =
        I.size ⟨0, by omega⟩ + I.size ⟨tauL, by omega⟩ := by
      rw [workloadWithoutLast_eq_sum, hlpt0,
        Finset.sum_pair (by intro h; have h' : 0 = tauL := congrArg Fin.val h; omega)]
    rw [hw'0_eq]
    exact (div_le_one (I.speed_pos p0)).mp (le_trans hlpt_step hdiv_le1)
  linarith

/-- Consequence of Lemma `sec42`: in a minimal normalized `(m, m + 2)` instance with `m ≥ 3`,
there is a unique processor `pO` (`1 ≤ pO < m`) with `|T*_I(pO)| = 2`, while `|T*_I(0)| = 2` and
`|T*_I(p)| = 1` for all `p ∉ {0, pO}`. -/
theorem exists_opt_nPlusTwo {I : Instance m (m + 2)} {A A_opt : Fin (m + 2) → Fin m}
    (hmin : IsMinimal I) (hnorm : IsNormalized I)
    (hord : IsLPTOrdered I A) (hmax : makespan I A = lptMakespan I)
    (hoptA : IsOptimal I A_opt)
    (htie : ∀ p q : Fin m, p < q → I.speed p = I.speed q → firstTaskKey A p ≤ firstTaskKey A q)
    (hm3 : 3 ≤ m) :
    ∃ (pO : ℕ) (hpO : pO < m),
      1 ≤ pO ∧
      (taskSet A_opt ⟨0, by omega⟩).card = 2 ∧
      (taskSet A_opt ⟨pO, hpO⟩).card = 2 ∧
      (∀ p : Fin m, p.val ≠ 0 → p.val ≠ pO → (taskSet A_opt p).card = 1) := by
  let p0 : Fin m := ⟨0, by omega⟩
  have hcard0 : (taskSet A_opt p0).card = 2 :=
    lemma_sec42 hmin hnorm hord hmax hoptA htie hm3
  have hge1 : ∀ p : Fin m, 1 ≤ (taskSet A_opt p).card := fun p ↦
    Finset.card_pos.mpr (lemma_sec31_opt hmin hnorm hord hmax hoptA p)
  have hsum : ∑ p : Fin m, (taskSet A_opt p).card = m + 2 := sum_card_taskSet A_opt
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p0), hcard0] at hsum
  have hex : ∃ p ∈ Finset.univ.erase p0, 2 ≤ (taskSet A_opt p).card := by
    by_contra hall
    push Not at hall
    have hle : ∑ p ∈ Finset.univ.erase p0, (taskSet A_opt p).card ≤ m - 1 := by
      calc ∑ p ∈ Finset.univ.erase p0, (taskSet A_opt p).card
          ≤ ∑ _p ∈ Finset.univ.erase p0, 1 := Finset.sum_le_sum fun p hp ↦ by
              have := hall p hp; omega
        _ = m - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ p0)]
    omega
  obtain ⟨pOf, hpOf_mem, hpOf_ge2⟩ := hex
  have hpOf_ne0 : pOf ≠ p0 := (Finset.mem_erase.mp hpOf_mem).1
  have hpOf_pos : 1 ≤ pOf.val := by
    have h : pOf.val ≠ 0 := fun h ↦ hpOf_ne0 (Fin.ext h)
    omega
  have hrest_ge : m - 2 ≤ ∑ q ∈ (Finset.univ.erase p0).erase pOf, (taskSet A_opt q).card := by
    calc m - 2 = ∑ _q ∈ (Finset.univ.erase p0).erase pOf, 1 := by
          simp only [Finset.sum_const, Finset.card_erase_of_mem hpOf_mem,
            Finset.card_erase_of_mem (Finset.mem_univ p0), Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one]
          omega
      _ ≤ ∑ q ∈ (Finset.univ.erase p0).erase pOf, (taskSet A_opt q).card :=
          Finset.sum_le_sum fun q _ ↦ hge1 q
  rw [← Finset.add_sum_erase _ _ hpOf_mem] at hsum
  have hcard_pO : (taskSet A_opt pOf).card = 2 := by omega
  refine ⟨pOf.val, pOf.isLt, hpOf_pos, hcard0, hcard_pO, ?_⟩
  intro p hp0 hpO
  have hp_mem : p ∈ (Finset.univ.erase p0).erase pOf := by
    rw [Finset.mem_erase, Finset.mem_erase]
    exact ⟨fun h ↦ hpO (congrArg Fin.val h), fun h ↦ hp0 (congrArg Fin.val h), Finset.mem_univ p⟩
  rw [← Finset.add_sum_erase _ _ hp_mem] at hsum
  have hrest2 : m - 3 ≤
      ∑ q ∈ ((Finset.univ.erase p0).erase pOf).erase p, (taskSet A_opt q).card := by
    calc m - 3 = ∑ _q ∈ ((Finset.univ.erase p0).erase pOf).erase p, 1 := by
          simp only [Finset.sum_const, Finset.card_erase_of_mem hp_mem,
            Finset.card_erase_of_mem hpOf_mem, Finset.card_erase_of_mem (Finset.mem_univ p0),
            Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          omega
      _ ≤ ∑ q ∈ ((Finset.univ.erase p0).erase pOf).erase p, (taskSet A_opt q).card :=
          Finset.sum_le_sum fun q _ ↦ hge1 q
  have hp1 := hge1 p
  omega

/-- **Lemma 7** (, Section 4 of `arXiv:2203.02724`): `p_O > p_L`. -/
theorem lemma_sec43 {I : Instance m (m + 2)} {A A_opt : Fin (m + 2) → Fin m}
    (hmin : IsMinimal I) (hnorm : IsNormalized I)
    (hord : IsLPTOrdered I A) (hmax : makespan I A = lptMakespan I)
    (hoptA : IsOptimal I A_opt) (hm3 : 3 ≤ m)
    {pL tauL pO : ℕ} (hpL : pL < m) (htauL : tauL ≤ m) (hpO : pO < m)
    (hpL_lt : pL < tauL)
    (hlpt_pL : lptWithoutLast A ⟨pL, hpL⟩ = {⟨pL, by omega⟩, ⟨tauL, by omega⟩})
    (hcard0 : (taskSet A_opt ⟨0, by omega⟩).card = 2)
    (hcard_pO : (taskSet A_opt ⟨pO, hpO⟩).card = 2)
    (hcard_rest : ∀ p : Fin m, p.val ≠ 0 → p.val ≠ pO → (taskSet A_opt p).card = 1) :
    pL < pO := by
  obtain ⟨_, _, _, hspeed, hsize, _⟩ := (isNormalized_iff I).mp hnorm
  have hρ : 1 < approxRatio I := one_lt_approxRatio_of_minimal hmin (by simp)
  by_contra hle
  push Not at hle
  -- Both tasks `m` and `m + 1` must be assigned to either processor `0` or processor `pO`.
  have hm_in : A_opt ⟨m, by omega⟩ = ⟨0, by omega⟩ ∨ A_opt ⟨m, by omega⟩ = ⟨pO, hpO⟩ := by
    by_contra hneither
    push Not at hneither
    have h1 := hcard_rest (A_opt ⟨m, by omega⟩) (fun h ↦ hneither.1 (Fin.ext h))
      (fun h ↦ hneither.2 (Fin.ext h))
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
    have hmem : (⟨m, by omega⟩ : Fin (m + 2)) ∈ ({j} : Finset _) := hj ▸ mem_taskSet.mpr rfl
    have hlt := not_opt_singleton_ge_m hmin hnorm hord hmax hoptA hρ hj
    rw [← Finset.mem_singleton.mp hmem] at hlt
    exact lt_irrefl m hlt
  have hm1_in : A_opt ⟨m + 1, by omega⟩ = ⟨0, by omega⟩ ∨ A_opt ⟨m + 1, by omega⟩ = ⟨pO, hpO⟩ := by
    by_contra hneither
    push Not at hneither
    have h1 := hcard_rest (A_opt ⟨m + 1, by omega⟩) (fun h ↦ hneither.1 (Fin.ext h))
      (fun h ↦ hneither.2 (Fin.ext h))
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
    have hmem : (⟨m + 1, by omega⟩ : Fin (m + 2)) ∈ ({j} : Finset _) := hj ▸ mem_taskSet.mpr rfl
    have hlt := not_opt_singleton_ge_m hmin hnorm hord hmax hoptA hρ hj
    rw [← Finset.mem_singleton.mp hmem] at hlt
    dsimp at hlt
    omega
  -- Neither `0` nor `pO` can have `T*_I = {m, m + 1}`, else `pL` dominates it (since `pO ≤ pL`).
  have hnot_both : ∀ q : Fin m, q.val ≤ pL →
      taskSet A_opt q ≠ {⟨m, by omega⟩, ⟨m + 1, by omega⟩} := by
    intro q hq hQ
    have hdom := dominates_of_pair (I := I) (A := A) (A_opt := A_opt) (p := ⟨pL, hpL⟩) (q := q)
      (hspeed (Fin.le_iff_val_le_val.mpr hq))
      (by intro h; have h' : pL = tauL := congrArg Fin.val h; omega)
      (by intro h; have h' : m = m + 1 := congrArg Fin.val h; omega)
      hlpt_pL hQ
      (hsize (Fin.le_iff_val_le_val.mpr (by change pL ≤ m; omega)))
      (hsize (Fin.le_iff_val_le_val.mpr (by change tauL ≤ m + 1; omega)))
    exact principle_of_domination hmin hnorm hord hmax hoptA ⟨pL, hpL⟩ q hdom
  -- Therefore one of `{m, m + 1}` is in `T*_I(0)` and the other is in `T*_I(pO)`.
  -- Hence every processor `q ≤ pL` owns a task in `{0, ..., pL - 1}`: contradiction by pigeonhole.
  have hhas_small : ∀ q : Fin m, q.val ≤ pL → ∃ j ∈ taskSet A_opt q, j.val < pL := by
    intro q hq
    by_cases hq_two : q.val = 0 ∨ q.val = pO
    · have hcardq : (taskSet A_opt q).card = 2 := by
        rcases hq_two with h0 | hp
        · rw [show q = ⟨0, by omega⟩ from Fin.ext h0]; exact hcard0
        · rw [show q = ⟨pO, hpO⟩ from Fin.ext hp]; exact hcard_pO
      -- `T*_I(q)` contains either `m` or `m + 1` (since they cannot both be in the other one).
      have hhas_big : ∃ b ∈ taskSet A_opt q, m ≤ b.val := by
        rcases hq_two with h0 | hp
        · have hq0 : q = ⟨0, by omega⟩ := Fin.ext h0
          rw [hq0]
          rcases hm_in with h1 | h1
          · exact ⟨⟨m, by omega⟩, mem_taskSet.mpr h1, le_rfl⟩
          · rcases hm1_in with h2 | h2
            · exact ⟨⟨m + 1, by omega⟩, mem_taskSet.mpr h2, by change m ≤ m + 1; omega⟩
            · exfalso
              have hsub : ({⟨m, by omega⟩, ⟨m + 1, by omega⟩} : Finset (Fin (m + 2))) ⊆
                  taskSet A_opt ⟨pO, hpO⟩ := by
                intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hx
                · exact mem_taskSet.mpr h1
                · rw [Finset.mem_singleton.mp hx]; exact mem_taskSet.mpr h2
              have heq := Finset.eq_of_subset_of_card_le hsub (by
                rw [hcard_pO, Finset.card_pair
                  (by intro h; have h' : m = m + 1 := congrArg Fin.val h; omega)])
              exact hnot_both ⟨pO, hpO⟩ hle heq.symm
        · have hqp : q = ⟨pO, hpO⟩ := Fin.ext hp
          rw [hqp]
          rcases hm_in with h1 | h1
          · rcases hm1_in with h2 | h2
            · exfalso
              have hsub : ({⟨m, by omega⟩, ⟨m + 1, by omega⟩} : Finset (Fin (m + 2))) ⊆
                  taskSet A_opt ⟨0, by omega⟩ := by
                intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hx
                · exact mem_taskSet.mpr h1
                · rw [Finset.mem_singleton.mp hx]; exact mem_taskSet.mpr h2
              have heq := Finset.eq_of_subset_of_card_le hsub (by
                rw [hcard0, Finset.card_pair
                  (by intro h; have h' : m = m + 1 := congrArg Fin.val h; omega)])
              exact hnot_both ⟨0, by omega⟩ (Nat.zero_le pL) heq.symm
            · exact ⟨⟨m + 1, by omega⟩, mem_taskSet.mpr h2, by change m ≤ m + 1; omega⟩
          · exact ⟨⟨m, by omega⟩, mem_taskSet.mpr h1, le_rfl⟩
      obtain ⟨b, hb_mem, hb_ge⟩ := hhas_big
      have hcard_er : ((taskSet A_opt q).erase b).card = 1 := by
        rw [Finset.card_erase_of_mem hb_mem, hcardq]
      obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hcard_er
      have ha_mem_er : a ∈ (taskSet A_opt q).erase b := by rw [ha_eq]; simp
      have ha_ne_b : a ≠ b := (Finset.mem_erase.mp ha_mem_er).1
      have ha_mem : a ∈ taskSet A_opt q := (Finset.mem_erase.mp ha_mem_er).2
      have hQ : taskSet A_opt q = {a, b} := by
        have h1 := Finset.insert_erase hb_mem
        rw [ha_eq] at h1
        rw [← h1]
        ext x; simp [or_comm]
      refine ⟨a, ha_mem, ?_⟩
      by_contra ha_ge
      push Not at ha_ge
      have hdom := dominates_of_pair (I := I) (A := A) (A_opt := A_opt) (p := ⟨pL, hpL⟩) (q := q)
        (hspeed (Fin.le_iff_val_le_val.mpr hq))
        (by intro h; have h' : pL = tauL := congrArg Fin.val h; omega)
        ha_ne_b hlpt_pL hQ
        (hsize (Fin.le_iff_val_le_val.mpr ha_ge))
        (hsize (Fin.le_iff_val_le_val.mpr (by change tauL ≤ b.val; omega)))
      exact principle_of_domination hmin hnorm hord hmax hoptA ⟨pL, hpL⟩ q hdom
    · push Not at hq_two
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (hcard_rest q hq_two.1 hq_two.2)
      refine ⟨j, by rw [hj]; simp, ?_⟩
      by_contra hj_ge
      push Not at hj_ge
      have hdom := dominates_of_singleton (I := I) (A := A) (A_opt := A_opt)
        (p := ⟨pL, hpL⟩) (q := q) (i := ⟨pL, by omega⟩)
        (hspeed (Fin.le_iff_val_le_val.mpr hq)) (by rw [hlpt_pL]; simp) hj
        (hsize (Fin.le_iff_val_le_val.mpr hj_ge))
      exact principle_of_domination hmin hnorm hord hmax hoptA ⟨pL, hpL⟩ q hdom
  -- Pigeonhole: `pL + 1` processors in `{0..pL}` inject into `pL` tasks in `{0..pL - 1}`.
  let S : Finset (Fin m) := Finset.univ.filter (fun q : Fin m ↦ q.val ≤ pL)
  let T : Finset (Fin (m + 2)) := Finset.univ.filter (fun j : Fin (m + 2) ↦ j.val < pL)
  let pick : Fin m → Fin (m + 2) := fun q ↦
    if h : q.val ≤ pL then (hhas_small q h).choose else ⟨0, by omega⟩
  have hmaps : ∀ q ∈ S, pick q ∈ T := by
    intro q hq
    have hqle : q.val ≤ pL := (Finset.mem_filter.mp hq).2
    simp only [pick, hqle, ↓reduceDIte, T, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hhas_small q hqle).choose_spec.2
  have hinj : Set.InjOn pick S := by
    intro q₁ hq₁ q₂ hq₂ heq
    have h1 : q₁.val ≤ pL := (Finset.mem_filter.mp hq₁).2
    have h2 : q₂.val ≤ pL := (Finset.mem_filter.mp hq₂).2
    have hm1 : pick q₁ ∈ taskSet A_opt q₁ := by
      simp only [pick, h1, ↓reduceDIte]; exact (hhas_small q₁ h1).choose_spec.1
    have hm2 : pick q₂ ∈ taskSet A_opt q₂ := by
      simp only [pick, h2, ↓reduceDIte]; exact (hhas_small q₂ h2).choose_spec.1
    rw [heq] at hm1
    exact (mem_taskSet.mp hm1).symm.trans (mem_taskSet.mp hm2)
  have hcard_le : S.card ≤ T.card := Finset.card_le_card_of_injOn pick hmaps hinj
  have hScard : S.card = pL + 1 := card_filter_le_fin hpL
  have hTcard : T.card = pL := card_filter_lt_fin (by omega)
  omega

/-- Helper: if `|T*_I(p)| = 1` and `p ∈ T'_I(p)` for all `1 ≤ p < b`, then `T*_I(p) = {p - 1}`
for all `1 ≤ p < b`. -/
theorem opt_eq_pred_of_range {I : Instance m (m + 2)} {A A_opt : Fin (m + 2) → Fin m}
    (hmin : IsMinimal I) (hnorm : IsNormalized I)
    (hord : IsLPTOrdered I A) (hmax : makespan I A = lptMakespan I)
    (hoptA : IsOptimal I A_opt) {b : ℕ}
    (hlpt_mem : ∀ p : Fin m, 1 ≤ p.val → p.val < b →
      (⟨p.val, by have := p.isLt; omega⟩ : Fin (m + 2)) ∈ lptWithoutLast A p)
    (hcard1 : ∀ p : Fin m, 1 ≤ p.val → p.val < b → (taskSet A_opt p).card = 1) :
    ∀ p : Fin m, 1 ≤ p.val → p.val < b →
      taskSet A_opt p = {⟨p.val - 1, by have := p.isLt; omega⟩} := by
  obtain ⟨_, _, _, _, hsize, _⟩ := (isNormalized_iff I).mp hnorm
  have hnat : ∀ k : ℕ, (hk : k < m) → 1 ≤ k → k < b →
      taskSet A_opt ⟨k, hk⟩ = {⟨k - 1, by omega⟩} := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk hk1 hkb
      let pf : Fin m := ⟨k, hk⟩
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (hcard1 pf hk1 hkb)
      have hj_lt : j.val < k := by
        by_contra hge
        push Not at hge
        exact principle_of_domination hmin hnorm hord hmax hoptA pf pf
          (dominates_of_singleton le_rfl (hlpt_mem pf hk1 hkb) hj
            (hsize (Fin.le_iff_val_le_val.mpr hge)))
      have hj_val : j.val = k - 1 := by
        by_contra hne
        have hlt : j.val + 1 < k := by omega
        let q : Fin m := ⟨j.val + 1, by omega⟩
        have hq := ih (j.val + 1) hlt (by omega) (by omega) (by omega)
        have hm1 : j ∈ taskSet A_opt q := by
          rw [hq, Finset.mem_singleton]; ext; simp
        have hm2 : j ∈ taskSet A_opt pf := by rw [hj]; simp
        have hval := congrArg Fin.val ((mem_taskSet.mp hm1).symm.trans (mem_taskSet.mp hm2))
        dsimp [q, pf] at hval
        omega
      rw [hj]
      congr 1
      ext; exact hj_val
  intro p hp1 hpb
  exact hnat p.val p.isLt hp1 hpb

/-- **Lemma 8** (unlabeled, after Lemma `sec43`, Section 4 of `arXiv:2203.02724`): `p_O < τ_L`. -/
theorem lemma_pO_lt_tauL {I : Instance m (m + 2)} {A A_opt : Fin (m + 2) → Fin m}
    (hmin : IsMinimal I) (hnorm : IsNormalized I)
    (hord : IsLPTOrdered I A) (hmax : makespan I A = lptMakespan I)
    (hoptA : IsOptimal I A_opt) (hm3 : 3 ≤ m)
    {pL tauL pO : ℕ} (hpL : pL < m) (htauL : tauL ≤ m) (hpO : pO < m)
    (hpL_lt : pL < tauL)
    (hlpt_pL : lptWithoutLast A ⟨pL, hpL⟩ = {⟨pL, by omega⟩, ⟨tauL, by omega⟩})
    (hlpt_lt : ∀ p : Fin m, p.val < tauL → p.val ≠ pL →
      lptWithoutLast A p = {⟨p.val, by have := p.isLt; omega⟩})
    (hcard0 : (taskSet A_opt ⟨0, by omega⟩).card = 2)
    (hcard_rest : ∀ p : Fin m, p.val ≠ 0 → p.val ≠ pO → (taskSet A_opt p).card = 1) :
    pO < tauL := by
  obtain ⟨_, _, _, hspeed, hsize, _⟩ := (isNormalized_iff I).mp hnorm
  by_contra hge
  push Not at hge
  -- For `1 ≤ p < tauL`, `p ≠ pO`, so `T*_I(p) = {p - 1}`!
  have hopt_pred := opt_eq_pred_of_range hmin hnorm hord hmax hoptA (b := tauL)
    (fun p _ hpt ↦ by
      by_cases hp : p.val = pL
      · have heq : p = ⟨pL, hpL⟩ := Fin.ext hp
        rw [heq, hlpt_pL]
        simp
      · rw [hlpt_lt p hpt hp]; simp)
    (fun p hp1 hpt ↦ hcard_rest p (by omega) (by omega))
  -- Write `T*_I(0) = {j_ell, j_s}` with `j_ell < j_s`.
  obtain ⟨a, b, hab, hopt0⟩ := Finset.card_eq_two.mp hcard0
  obtain ⟨j_ell, j_s, hlt_j, hopt0'⟩ :
      ∃ j_ell j_s : Fin (m + 2), j_ell < j_s ∧ taskSet A_opt ⟨0, by omega⟩ = {j_ell, j_s} := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, h, hopt0⟩
    · exact ⟨b, a, h, by rw [hopt0, Finset.pair_comm]⟩
  -- Neither `j_ell` nor `j_s` can be `< tauL - 1`, as tasks `0..tauL - 2` are on `1..tauL - 1`.
  have hnot_small : ∀ x ∈ taskSet A_opt ⟨0, by omega⟩, tauL - 1 ≤ x.val := by
    intro x hx
    by_contra hlt
    push Not at hlt
    let q : Fin m := ⟨x.val + 1, by omega⟩
    have hq := hopt_pred q (by dsimp [q]; omega) (by dsimp [q]; omega)
    have hxq : x ∈ taskSet A_opt q := by rw [hq, Finset.mem_singleton]; ext; simp [q]
    have hval := congrArg Fin.val ((mem_taskSet.mp hxq).symm.trans (mem_taskSet.mp hx))
    dsimp [q] at hval
    omega
  have hj_ell_ge : pL ≤ j_ell.val := by
    have h := hnot_small j_ell (by rw [hopt0']; simp)
    omega
  have hj_s_ge : tauL ≤ j_s.val := by
    have h1 := hnot_small j_ell (by rw [hopt0']; simp)
    have h2 : j_ell.val < j_s.val := hlt_j
    omega
  -- Processor `pL` dominates processor `0` via `j_ell ↦ pL`, `j_s ↦ tauL`.
  have hdom := dominates_of_pair (I := I) (A := A) (A_opt := A_opt)
    (p := ⟨pL, hpL⟩) (q := ⟨0, by omega⟩)
    (hspeed (Fin.le_iff_val_le_val.mpr (Nat.zero_le pL)))
    (by intro h; have h' : pL = tauL := congrArg Fin.val h; omega)
    (ne_of_lt hlt_j) hlpt_pL hopt0'
    (hsize (Fin.le_iff_val_le_val.mpr hj_ell_ge))
    (hsize (Fin.le_iff_val_le_val.mpr hj_s_ge))
  exact principle_of_domination hmin hnorm hord hmax hoptA ⟨pL, hpL⟩ ⟨0, by omega⟩ hdom

/-- **Lemma 9** (unlabeled, before Lemma `lem11`, Section 4 of `arXiv:2203.02724`):
`T*_I(p_O) = {m, m + 1}` (0-indexed; `{m + 1, m + 2}` in 1-indexed notation). -/
theorem lemma_opt_pO_eq {I : Instance m (m + 2)} {A A_opt : Fin (m + 2) → Fin m}
    (hmin : IsMinimal I) (hnorm : IsNormalized I)
    (hord : IsLPTOrdered I A) (hmax : makespan I A = lptMakespan I)
    (hoptA : IsOptimal I A_opt) (hm3 : 3 ≤ m)
    {pL tauL pO : ℕ} (hpL : pL < m) (htauL : tauL ≤ m) (hpO : pO < m)
    (hpL_lt_pO : pL < pO) (hpO_lt_tauL : pO < tauL)
    (hlpt_pL : lptWithoutLast A ⟨pL, hpL⟩ = {⟨pL, by omega⟩, ⟨tauL, by omega⟩})
    (hlpt_lt : ∀ p : Fin m, p.val < tauL → p.val ≠ pL →
      lptWithoutLast A p = {⟨p.val, by have := p.isLt; omega⟩})
    (hcard0 : (taskSet A_opt ⟨0, by omega⟩).card = 2)
    (hcard_pO : (taskSet A_opt ⟨pO, hpO⟩).card = 2)
    (hcard_rest : ∀ p : Fin m, p.val ≠ 0 → p.val ≠ pO → (taskSet A_opt p).card = 1) :
    taskSet A_opt ⟨pO, hpO⟩ = {⟨m, by omega⟩, ⟨m + 1, by omega⟩} := by
  obtain ⟨_, _, _, hspeed, hsize, _⟩ := (isNormalized_iff I).mp hnorm
  have hρ : 1 < approxRatio I := one_lt_approxRatio_of_minimal hmin (by simp)
  -- For `1 ≤ p < pO`, `T*_I(p) = {p - 1}`.
  have hopt_pred := opt_eq_pred_of_range hmin hnorm hord hmax hoptA (b := pO)
    (fun p _ hpt ↦ by
      by_cases hp : p.val = pL
      · have heq : p = ⟨pL, hpL⟩ := Fin.ext hp
        rw [heq, hlpt_pL]; simp
      · rw [hlpt_lt p (by omega) hp]; simp)
    (fun p hp1 hpt ↦ hcard_rest p (by omega) (by omega))
  -- Write `T*_I(0) = {j_ell, j_s}` with `j_ell < j_s`.
  obtain ⟨a, b, hab, hopt0⟩ := Finset.card_eq_two.mp hcard0
  obtain ⟨j_ell, j_s, hlt_j, hopt0'⟩ :
      ∃ j_ell j_s : Fin (m + 2), j_ell < j_s ∧ taskSet A_opt ⟨0, by omega⟩ = {j_ell, j_s} := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, h, hopt0⟩
    · exact ⟨b, a, h, by rw [hopt0, Finset.pair_comm]⟩
  -- `j_ell ≥ pO - 1 ≥ pL`.
  have hj_ell_ge : pO - 1 ≤ j_ell.val := by
    by_contra hlt
    push Not at hlt
    let q : Fin m := ⟨j_ell.val + 1, by omega⟩
    have hq := hopt_pred q (by dsimp [q]; omega) (by dsimp [q]; omega)
    have hxq : j_ell ∈ taskSet A_opt q := by rw [hq, Finset.mem_singleton]; ext; simp [q]
    have hx0 : j_ell ∈ taskSet A_opt ⟨0, by omega⟩ := by rw [hopt0']; simp
    have hval := congrArg Fin.val ((mem_taskSet.mp hxq).symm.trans (mem_taskSet.mp hx0))
    dsimp [q] at hval
    omega
  -- Neither `m` nor `m + 1` can be in `T*_I(0)`, else `j_s ≥ m ≥ tauL` and `pL` dominates `0`.
  have hjs_lt_tauL : j_s.val < tauL := by
    by_contra hge
    push Not at hge
    have hdom := dominates_of_pair (I := I) (A := A) (A_opt := A_opt)
      (p := ⟨pL, hpL⟩) (q := ⟨0, by omega⟩)
      (hspeed (Fin.le_iff_val_le_val.mpr (Nat.zero_le pL)))
      (by intro h; have h' : pL = tauL := congrArg Fin.val h; omega)
      (ne_of_lt hlt_j) hlpt_pL hopt0'
      (hsize (Fin.le_iff_val_le_val.mpr (by change pL ≤ j_ell.val; omega)))
      (hsize (Fin.le_iff_val_le_val.mpr hge))
    exact principle_of_domination hmin hnorm hord hmax hoptA ⟨pL, hpL⟩ ⟨0, by omega⟩ hdom
  have hnot0 : ∀ x : Fin (m + 2), m ≤ x.val → x ∉ taskSet A_opt ⟨0, by omega⟩ := by
    intro x hx hmem
    rw [hopt0', Finset.mem_insert, Finset.mem_singleton] at hmem
    have hlt : j_ell.val < j_s.val := hlt_j
    rcases hmem with rfl | rfl <;> omega
  have hmem_pO : ∀ x : Fin (m + 2), m ≤ x.val → x ∈ taskSet A_opt ⟨pO, hpO⟩ := by
    intro x hx
    by_contra hnot
    have hne0 : A_opt x ≠ ⟨0, by omega⟩ := fun h ↦ hnot0 x hx (mem_taskSet.mpr h)
    have hnepO : A_opt x ≠ ⟨pO, hpO⟩ := fun h ↦ hnot (mem_taskSet.mpr h)
    have h1 := hcard_rest (A_opt x) (fun h ↦ hne0 (Fin.ext h)) (fun h ↦ hnepO (Fin.ext h))
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
    have hxj : x = j := Finset.mem_singleton.mp (hj ▸ mem_taskSet.mpr rfl)
    have hlt := not_opt_singleton_ge_m hmin hnorm hord hmax hoptA hρ hj
    rw [← hxj] at hlt
    omega
  have hsub : ({⟨m, by omega⟩, ⟨m + 1, by omega⟩} : Finset (Fin (m + 2))) ⊆
      taskSet A_opt ⟨pO, hpO⟩ := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hmem_pO _ le_rfl
    · rw [Finset.mem_singleton.mp hx]; exact hmem_pO _ (by change m ≤ m + 1; omega)
  exact (Finset.eq_of_subset_of_card_le hsub (by
    rw [hcard_pO, Finset.card_pair
      (by intro h; have h' : m = m + 1 := congrArg Fin.val h; omega)])).symm

/-- **Lemma 10** (, Section 4 of `arXiv:2203.02724`):
Writing `T*_I(0) = {tauEll, tauS}` with `tauEll < tauS`, we have
`p_O - 1 ≤ τ_ℓ ≤ τ_L - 2` and `τ_s = τ_L - 1`. -/
theorem lemma_lem11 {I : Instance m (m + 2)} {A A_opt : Fin (m + 2) → Fin m}
    (hmin : IsMinimal I) (hnorm : IsNormalized I)
    (hord : IsLPTOrdered I A) (hmax : makespan I A = lptMakespan I)
    (hoptA : IsOptimal I A_opt) (hm3 : 3 ≤ m)
    {pL tauL pO tauEll tauS : ℕ} (hpL : pL < m) (htauL : tauL ≤ m) (hpO : pO < m)
    (htauEll : tauEll < m + 2) (htauS : tauS < m + 2)
    (hpL_lt_pO : pL < pO) (hpO_lt_tauL : pO < tauL) (hlt_tau : tauEll < tauS)
    (hlpt_pL : lptWithoutLast A ⟨pL, hpL⟩ = {⟨pL, by omega⟩, ⟨tauL, by omega⟩})
    (hlpt_lt : ∀ p : Fin m, p.val < tauL → p.val ≠ pL →
      lptWithoutLast A p = {⟨p.val, by have := p.isLt; omega⟩})
    (hopt0 : taskSet A_opt ⟨0, by omega⟩ = {⟨tauEll, htauEll⟩, ⟨tauS, htauS⟩})
    (hcard_rest : ∀ p : Fin m, p.val ≠ 0 → p.val ≠ pO → (taskSet A_opt p).card = 1) :
    pO - 1 ≤ tauEll ∧ tauEll + 2 ≤ tauL ∧ tauS = tauL - 1 := by
  obtain ⟨_, _, _, hspeed, hsize, _⟩ := (isNormalized_iff I).mp hnorm
  -- For `1 ≤ p < pO`, `T*_I(p) = {p - 1}`, hence `tauEll ≥ pO - 1`.
  have hopt_pred := opt_eq_pred_of_range hmin hnorm hord hmax hoptA (b := pO)
    (fun p _ hpt ↦ by
      by_cases hp : p.val = pL
      · have heq : p = ⟨pL, hpL⟩ := Fin.ext hp
        rw [heq, hlpt_pL]; simp
      · rw [hlpt_lt p (by omega) hp]; simp)
    (fun p hp1 hpt ↦ hcard_rest p (by omega) (by omega))
  have htauEll_ge : pO - 1 ≤ tauEll := by
    by_contra hlt
    push Not at hlt
    let q : Fin m := ⟨tauEll + 1, by omega⟩
    have hq := hopt_pred q (by dsimp [q]; omega) (by dsimp [q]; omega)
    have hxq : (⟨tauEll, htauEll⟩ : Fin (m + 2)) ∈ taskSet A_opt q := by
      rw [hq, Finset.mem_singleton]; ext; simp [q]
    have hx0 : (⟨tauEll, htauEll⟩ : Fin (m + 2)) ∈ taskSet A_opt ⟨0, by omega⟩ := by
      rw [hopt0]; simp
    have hval := congrArg Fin.val ((mem_taskSet.mp hxq).symm.trans (mem_taskSet.mp hx0))
    dsimp [q] at hval
    omega
  -- `tauS < tauL`, otherwise `pL` dominates `0`.
  have htauS_lt : tauS < tauL := by
    by_contra hge
    push Not at hge
    have hdom := dominates_of_pair (I := I) (A := A) (A_opt := A_opt)
      (p := ⟨pL, hpL⟩) (q := ⟨0, by omega⟩)
      (hspeed (Fin.le_iff_val_le_val.mpr (Nat.zero_le pL)))
      (by intro h; have h' : pL = tauL := congrArg Fin.val h; omega)
      (by intro h; have h' : tauEll = tauS := congrArg Fin.val h; omega)
      hlpt_pL hopt0
      (hsize (Fin.le_iff_val_le_val.mpr (by change pL ≤ tauEll; omega)))
      (hsize (Fin.le_iff_val_le_val.mpr hge))
    exact principle_of_domination hmin hnorm hord hmax hoptA ⟨pL, hpL⟩ ⟨0, by omega⟩ hdom
  -- Every processor `p ∈ {1..tauL - 1} \ {pO}` avoids domination by `tauL - 1`, so its unique
  -- optimal task has index `< tauL - 1`.
  let pLast : Fin m := ⟨tauL - 1, by omega⟩
  have hpLast_lpt : lptWithoutLast A pLast = {⟨tauL - 1, by omega⟩} :=
    hlpt_lt pLast (by dsimp [pLast]; omega) (by dsimp [pLast]; omega)
  let P_mid : Finset (Fin m) :=
    Finset.univ.filter (fun p : Fin m ↦ 1 ≤ p.val ∧ p.val < tauL ∧ p.val ≠ pO)
  have hmid_small : ∀ p ∈ P_mid, ∃ j, taskSet A_opt p = {j} ∧ j.val < tauL - 1 := by
    intro p hp
    obtain ⟨hp1, hpt, hppO⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (hcard_rest p (by omega) hppO)
    refine ⟨j, hj, ?_⟩
    by_contra hge
    push Not at hge
    have hdom := dominates_of_singleton (I := I) (A := A) (A_opt := A_opt)
      (p := pLast) (q := p) (i := ⟨tauL - 1, by omega⟩)
      (hspeed (Fin.le_iff_val_le_val.mpr (by dsimp [pLast]; omega)))
      (by rw [hpLast_lpt]; simp) hj
      (hsize (Fin.le_iff_val_le_val.mpr hge))
    exact principle_of_domination hmin hnorm hord hmax hoptA pLast p hdom
  -- Count: `P_mid` has `tauL - 2` processors, each owning a distinct task in `{0..tauL - 2}`.
  -- If `tauS < tauL - 1`, both `tauEll` and `tauS` would also lie in `{0..tauL - 2}`, giving
  -- `(tauL - 2) + 2 = tauL` distinct elements in a set of size `tauL - 1` — contradiction!
  have htauS_eq : tauS = tauL - 1 := by
    by_contra hne
    have htauS_lt2 : tauS < tauL - 1 := by omega
    let T_small : Finset (Fin (m + 2)) :=
      Finset.univ.filter (fun j : Fin (m + 2) ↦ j.val < tauL - 1)
    let U : Finset (Fin (m + 2)) :=
      Finset.univ.filter (fun j : Fin (m + 2) ↦ A_opt j ∈ P_mid)
    have hU_sub : U ⊆ T_small := by
      intro j hj
      have hAj : A_opt j ∈ P_mid := (Finset.mem_filter.mp hj).2
      obtain ⟨j', hj', hj'_lt⟩ := hmid_small (A_opt j) hAj
      have heq : j = j' := Finset.mem_singleton.mp (hj' ▸ mem_taskSet.mpr rfl)
      simp only [T_small, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hU_card : U.card = P_mid.card := by
      have hfib := Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ) (t := P_mid)
        (g := A_opt)
      rw [← hfib]
      have h1 : ∀ p ∈ P_mid, (Finset.univ.filter (fun j ↦ A_opt j = p)).card = 1 := by
        intro p hp
        obtain ⟨hp1, _, hppO⟩ := (Finset.mem_filter.mp hp).2
        have heq : Finset.univ.filter (fun j ↦ A_opt j = p) = taskSet A_opt p := by
          ext j; simp [mem_taskSet]
        rw [heq]
        exact hcard_rest p (by omega) hppO
      rw [Finset.sum_congr rfl h1]
      simp
    have hPmid_card : P_mid.card = tauL - 2 := by
      let P_lt : Finset (Fin m) := Finset.univ.filter (fun p : Fin m ↦ p.val < tauL)
      have hPlt_card : P_lt.card = tauL := card_filter_lt_fin htauL
      have hEq : P_mid = (P_lt.erase ⟨0, by omega⟩).erase ⟨pO, hpO⟩ := by
        ext p
        simp only [P_mid, P_lt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          ne_eq, Fin.ext_iff]
        omega
      have h0mem : (⟨0, by omega⟩ : Fin m) ∈ P_lt := by
        simp only [P_lt, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hpOmem : (⟨pO, hpO⟩ : Fin m) ∈ P_lt.erase ⟨0, by omega⟩ := by
        simp only [Finset.mem_erase, P_lt, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
          Fin.ext_iff]
        omega
      rw [hEq, Finset.card_erase_of_mem hpOmem, Finset.card_erase_of_mem h0mem, hPlt_card]
      omega
    have hTsmall_card : T_small.card = tauL - 1 := card_filter_lt_fin (by omega)
    let S0 : Finset (Fin (m + 2)) := {⟨tauEll, htauEll⟩, ⟨tauS, htauS⟩}
    have hS0_sub : S0 ⊆ T_small := by
      intro j hj
      simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hj
      simp only [T_small, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hj with rfl | rfl <;> dsimp <;> omega
    have hdisj : Disjoint U S0 := by
      rw [Finset.disjoint_left]
      intro j hjU hjS
      have hAjP : A_opt j ∈ P_mid := (Finset.mem_filter.mp hjU).2
      have hAj0 : A_opt j = ⟨0, by omega⟩ := mem_taskSet.mp (by rw [hopt0]; exact hjS)
      have h1 := (Finset.mem_filter.mp hAjP).2.1
      rw [hAj0] at h1
      dsimp at h1
      omega
    have hunion_le : (U ∪ S0).card ≤ T_small.card :=
      Finset.card_le_card (Finset.union_subset hU_sub hS0_sub)
    have hS0_card : S0.card = 2 :=
      Finset.card_pair (by intro h; have h' : tauEll = tauS := congrArg Fin.val h; omega)
    rw [Finset.card_union_of_disjoint hdisj, hU_card, hPmid_card] at hunion_le
    rw [hTsmall_card, hS0_card] at hunion_le
    omega
  exact ⟨htauEll_ge, by omega, htauS_eq⟩

/-- **Lemma 11** (, Section 4 of `arXiv:2203.02724`):
If `τ_L ≠ m + 1` (0-indexed `tauL < m`), then `w'_I(p_L) ≤ s(p_L)`. -/
theorem lemma_lem12 {I : Instance m (m + 2)} {A A_opt : Fin (m + 2) → Fin m}
    (hmin : IsMinimal I) (hnorm : IsNormalized I)
    (hord : IsLPTOrdered I A) (hmax : makespan I A = lptMakespan I)
    (hoptA : IsOptimal I A_opt)
    {pL tauL pO : ℕ} (hpL : pL < m) (htauL_lt : tauL < m)
    (hpL_lt_pO : pL < pO) (hpO_lt_tauL : pO < tauL)
    (hlpt_pL : lptWithoutLast A ⟨pL, hpL⟩ = {⟨pL, by omega⟩, ⟨tauL, by omega⟩})
    (hlpt_ge : ∀ p : Fin m, tauL ≤ p.val →
      lptWithoutLast A p = {⟨p.val + 1, by have := p.isLt; omega⟩})
    (hcard_rest : ∀ p : Fin m, p.val ≠ 0 → p.val ≠ pO → (taskSet A_opt p).card = 1) :
    workloadWithoutLast I A ⟨pL, hpL⟩ ≤ I.speed ⟨pL, hpL⟩ := by
  obtain ⟨_, _, _, _, hsize, _⟩ := (isNormalized_iff I).mp hnorm
  obtain ⟨_, hlpt_min⟩ := (isLPTOrdered_iff I A).mp hord
  let q : Fin m := ⟨tauL, htauL_lt⟩
  have hq_ne0 : q.val ≠ 0 := by dsimp [q]; omega
  have hq_nepO : q.val ≠ pO := by dsimp [q]; omega
  obtain ⟨jq, hjq⟩ := Finset.card_eq_one.mp (hcard_rest q hq_ne0 hq_nepO)
  -- To avoid self-domination at `q` (`T'_I(q) = {tauL + 1}`), `jq ≤ tauL`, so `t(tauL) ≤ s(q)`.
  have hjq_le : jq.val ≤ tauL := by
    by_contra hgt
    push Not at hgt
    exact principle_of_domination hmin hnorm hord hmax hoptA q q
      (dominates_of_singleton (i := ⟨tauL + 1, by omega⟩) le_rfl
        (by rw [hlpt_ge q le_rfl]; simp [q]) hjq
        (hsize (Fin.le_iff_val_le_val.mpr (by change tauL + 1 ≤ jq.val; omega))))
  have ht_le_sq : I.size ⟨tauL, by omega⟩ ≤ I.speed q := by
    have hw := workload_le_speed_of_optimal hnorm hoptA q
    rw [workload_eq_sum, hjq, Finset.sum_singleton] at hw
    exact le_trans (hsize (Fin.le_iff_val_le_val.mpr hjq_le)) hw
  -- When LPT assigns task `tauL`, processor `pL` has workload `t(pL)` and processor `q` is empty.
  have hAtauL : A ⟨tauL, by omega⟩ = ⟨pL, hpL⟩ :=
    (mem_lptWithoutLast.mp (by rw [hlpt_pL]; simp)).1
  have hpw_pL : prefixWorkload I A (Equiv.refl _) ⟨tauL, by omega⟩ ⟨pL, hpL⟩ =
      I.size ⟨pL, by omega⟩ := by
    rw [prefixWorkload_refl]
    have hfilt : Finset.univ.filter
        (fun j : Fin (m + 2) ↦ j < ⟨tauL, by omega⟩ ∧ A j = ⟨pL, hpL⟩) =
        {⟨pL, by omega⟩} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hj_lt, hAj⟩
        have hj_mem : j ∈ lptWithoutLast A ⟨pL, hpL⟩ := by
          rw [mem_lptWithoutLast]
          have : j.val < tauL := hj_lt
          exact ⟨hAj, by omega⟩
        rw [hlpt_pL, Finset.mem_insert, Finset.mem_singleton] at hj_mem
        rcases hj_mem with rfl | rfl
        · rfl
        · exact absurd hj_lt (lt_irrefl _)
      · rintro rfl
        exact ⟨by change pL < tauL; omega, (mem_lptWithoutLast.mp (by rw [hlpt_pL]; simp)).1⟩
    rw [hfilt, Finset.sum_singleton]
  have hpw_q : prefixWorkload I A (Equiv.refl _) ⟨tauL, by omega⟩ q = 0 := by
    rw [prefixWorkload_refl]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    have hj_lt : j.val < tauL := hj.2.1
    have hj_mem : j ∈ lptWithoutLast A q := by
      rw [mem_lptWithoutLast]; exact ⟨hj.2.2, by omega⟩
    rw [hlpt_ge q le_rfl, Finset.mem_singleton] at hj_mem
    have hval := congrArg Fin.val hj_mem
    dsimp [q] at hval
    omega
  have hstep := hlpt_min ⟨tauL, by omega⟩ q
  rw [hAtauL, hpw_pL, hpw_q, zero_add] at hstep
  have hdiv1 : I.size ⟨tauL, by omega⟩ / I.speed q ≤ 1 :=
    (div_le_one (I.speed_pos q)).mpr ht_le_sq
  have hw_eq : workloadWithoutLast I A ⟨pL, hpL⟩ =
      I.size ⟨pL, by omega⟩ + I.size ⟨tauL, by omega⟩ := by
    rw [workloadWithoutLast_eq_sum, hlpt_pL,
      Finset.sum_pair (by intro h; have h' : pL = tauL := congrArg Fin.val h; omega)]
  rw [hw_eq]
  exact (div_le_one (I.speed_pos ⟨pL, hpL⟩)).mp (le_trans hstep hdiv1)

/-- **Lemma 12** (, Section 4 of `arXiv:2203.02724`):
If `I = (m, m + 2, s, t)` is minimal (normalized) and `m ≥ 3`, then `ρ_I < 3/2`. -/
theorem lemma_lem122 {I : Instance m (m + 2)} {A A_opt : Fin (m + 2) → Fin m}
    (hmin : IsMinimal I) (hnorm : IsNormalized I)
    (hord : IsLPTOrdered I A) (hmax : makespan I A = lptMakespan I)
    (hoptA : IsOptimal I A_opt)
    {pL tauL pO : ℕ} (hpO : pO < m)
    (hpL_lt_pO : pL < pO) (hpO_lt_tauL : pO < tauL)
    (hlpt_lt : ∀ p : Fin m, p.val < tauL → p.val ≠ pL →
      lptWithoutLast A p = {⟨p.val, by have := p.isLt; omega⟩})
    (hopt_pO : taskSet A_opt ⟨pO, hpO⟩ = {⟨m, by omega⟩, ⟨m + 1, by omega⟩}) :
    approxRatio I < 3 / 2 := by
  have hρ : 1 < approxRatio I := one_lt_approxRatio_of_minimal hmin (by simp)
  by_contra hge
  push Not at hge
  have hinv_le2 : 1 / (approxRatio I - 1) ≤ 2 := by
    rw [div_le_iff₀ (by linarith : 0 < approxRatio I - 1)]
    linarith
  have hw_pO_ge2 : 2 ≤ workload I A_opt ⟨pO, hpO⟩ := by
    rw [workload_eq_sum, hopt_pO,
      Finset.sum_pair (by intro h; have h' : m = m + 1 := congrArg Fin.val h; omega)]
    linarith [one_le_size_of_normalized hnorm ⟨m, by omega⟩,
      one_le_size_of_normalized hnorm ⟨m + 1, by omega⟩]
  have hs_pO_ge : 1 / (approxRatio I - 1) ≤ I.speed ⟨pO, hpO⟩ :=
    le_trans hinv_le2 (le_trans hw_pO_ge2 (workload_le_speed_of_optimal hnorm hoptA ⟨pO, hpO⟩))
  have hw'_ge : workload I A_opt ⟨pO, hpO⟩ ≤ workloadWithoutLast I A ⟨pO, hpO⟩ :=
    le_trans (workload_le_speed_of_optimal hnorm hoptA ⟨pO, hpO⟩)
      (lemma_sec41_le hmin hnorm hord hmax hρ hs_pO_ge)
  have hcard1 : (lptWithoutLast A ⟨pO, hpO⟩).card = 1 := by
    rw [hlpt_lt ⟨pO, hpO⟩ hpO_lt_tauL (by change pO ≠ pL; omega)]
    simp
  exact principle_of_domination hmin hnorm hord hmax hoptA ⟨pO, hpO⟩ ⟨pO, hpO⟩
    (dominates_self_of_card_one_of_le hcard1 hw'_ge)

/-- Pigeonhole speed-task lower bound (Section 4, Theorem `thm2` Case 1):
for `pO < p ≤ tauEll + 1`, there exists `p' ≥ p` whose sole optimal task has index `≤ p - 2`,
and hence `t(p - 2) ≤ s(p)`. -/
theorem speed_ge_size_sub_two {I : Instance m (m + 2)} {A_opt : Fin (m + 2) → Fin m}
    (hnorm : IsNormalized I) (hoptA : IsOptimal I A_opt)
    {pO tauEll tauS : ℕ} (hpO : pO < m) (htauEll : tauEll < m + 2) (htauS : tauS < m + 2)
    (hpO_pos : 1 ≤ pO) (hlt_tau : tauEll < tauS)
    (hopt0 : taskSet A_opt ⟨0, by omega⟩ = {⟨tauEll, htauEll⟩, ⟨tauS, htauS⟩})
    (hopt_pO : taskSet A_opt ⟨pO, hpO⟩ = {⟨m, by omega⟩, ⟨m + 1, by omega⟩})
    (hcard_rest : ∀ p : Fin m, p.val ≠ 0 → p.val ≠ pO → (taskSet A_opt p).card = 1)
    {p : Fin m} (hp_gt : pO < p.val) (hp_le : p.val ≤ tauEll + 1) :
    I.size ⟨p.val - 2, by have := p.isLt; omega⟩ ≤ I.speed p := by
  obtain ⟨_, _, _, hspeed, hsize, _⟩ := (isNormalized_iff I).mp hnorm
  have hex : ∃ j : Fin (m + 2), j.val ≤ p.val - 2 ∧ p.val ≤ (A_opt j).val := by
    by_contra hall
    push Not at hall
    let S : Finset (Fin (m + 2)) := Finset.univ.filter (fun j : Fin (m + 2) ↦ j.val ≤ p.val - 2)
    let P_lt : Finset (Fin m) :=
      Finset.univ.filter (fun q : Fin m ↦ 1 ≤ q.val ∧ q.val < p.val ∧ q.val ≠ pO)
    have hmaps : ∀ j ∈ S, A_opt j ∈ P_lt := by
      intro j hj
      have hjle : j.val ≤ p.val - 2 := (Finset.mem_filter.mp hj).2
      have hltp : (A_opt j).val < p.val := hall j hjle
      have hne0 : (A_opt j).val ≠ 0 := by
        intro h0
        have hmem : j ∈ taskSet A_opt ⟨0, by omega⟩ := mem_taskSet.mpr (Fin.ext h0)
        rw [hopt0, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl <;> dsimp at hjle <;> omega
      have hnepO : (A_opt j).val ≠ pO := by
        intro hp
        have hmem : j ∈ taskSet A_opt ⟨pO, hpO⟩ := mem_taskSet.mpr (Fin.ext hp)
        rw [hopt_pO, Finset.mem_insert, Finset.mem_singleton] at hmem
        have := p.isLt
        rcases hmem with rfl | rfl <;> dsimp at hjle <;> omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hltp, hnepO⟩
    have hinj : Set.InjOn A_opt S := by
      intro j₁ hj₁ j₂ hj₂ heq
      have hmem1 := hmaps j₁ hj₁
      obtain ⟨h1, _, hne⟩ := (Finset.mem_filter.mp hmem1).2
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hcard_rest (A_opt j₁) (by omega) hne)
      have hm1 : j₁ = x := Finset.mem_singleton.mp (hx ▸ mem_taskSet.mpr rfl)
      have hm2 : j₂ = x := Finset.mem_singleton.mp (hx ▸ mem_taskSet.mpr heq.symm)
      exact hm1.trans hm2.symm
    have hcard_le := Finset.card_le_card_of_injOn A_opt hmaps hinj
    have hScard : S.card = p.val - 1 := by
      have h := card_filter_le_fin (k := p.val - 2) (n := m + 2) (by have := p.isLt; omega)
      change S.card = p.val - 2 + 1 at h
      omega
    have hPcard : P_lt.card = p.val - 2 := by
      let P0 : Finset (Fin m) := Finset.univ.filter (fun q : Fin m ↦ q.val < p.val)
      have h1 : P_lt = (P0.erase ⟨0, by omega⟩).erase ⟨pO, hpO⟩ := by
        ext q
        simp only [P_lt, P0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          ne_eq, Fin.ext_iff]
        omega
      have h0mem : (⟨0, by omega⟩ : Fin m) ∈ P0 := by
        simp only [P0, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hpOmem : (⟨pO, hpO⟩ : Fin m) ∈ P0.erase ⟨0, by omega⟩ := by
        simp only [Finset.mem_erase, P0, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
          Fin.ext_iff]
        omega
      rw [h1, Finset.card_erase_of_mem hpOmem, Finset.card_erase_of_mem h0mem,
        card_filter_lt_fin p.isLt.le]
      omega
    omega
  obtain ⟨j, hj_le, hp'_ge⟩ := hex
  have h1 : I.size ⟨p.val - 2, by have := p.isLt; omega⟩ ≤ I.size j :=
    hsize (Fin.le_iff_val_le_val.mpr hj_le)
  have h2 : I.size j ≤ workload I A_opt (A_opt j) :=
    size_le_workload I A_opt (mem_taskSet.mpr rfl)
  have h3 : workload I A_opt (A_opt j) ≤ I.speed (A_opt j) :=
    workload_le_speed_of_optimal hnorm hoptA (A_opt j)
  have h4 : I.speed (A_opt j) ≤ I.speed p :=
    hspeed (Fin.le_iff_val_le_val.mpr hp'_ge)
  linarith

/-- Pigeonhole speed-task lower bound for `tauEll + 2 ≤ p < tauL`:
there exists `p' ≥ p` owning a task `j ≤ p - 1`, hence `t(p - 1) ≤ s(p)`. -/
theorem speed_ge_size_sub_one {I : Instance m (m + 2)} {A_opt : Fin (m + 2) → Fin m}
    (hnorm : IsNormalized I) (hoptA : IsOptimal I A_opt)
    {pO tauEll tauS : ℕ} (hpO : pO < m) (htauEll : tauEll < m + 2) (htauS : tauS < m + 2)
    (hpO_pos : 1 ≤ pO) (hpO_le_tauEll : pO - 1 ≤ tauEll)
    (hopt0 : taskSet A_opt ⟨0, by omega⟩ = {⟨tauEll, htauEll⟩, ⟨tauS, htauS⟩})
    (hopt_pO : taskSet A_opt ⟨pO, hpO⟩ = {⟨m, by omega⟩, ⟨m + 1, by omega⟩})
    (hcard_rest : ∀ p : Fin m, p.val ≠ 0 → p.val ≠ pO → (taskSet A_opt p).card = 1)
    {p : Fin m} (hp_ge : tauEll + 2 ≤ p.val) (hp_le_tauS : p.val ≤ tauS) :
    I.size ⟨p.val - 1, by have := p.isLt; omega⟩ ≤ I.speed p := by
  obtain ⟨_, _, _, hspeed, hsize, _⟩ := (isNormalized_iff I).mp hnorm
  have hex : ∃ j : Fin (m + 2), j.val ≤ p.val - 1 ∧ p.val ≤ (A_opt j).val := by
    by_contra hall
    push Not at hall
    let S : Finset (Fin (m + 2)) :=
      Finset.univ.filter (fun j : Fin (m + 2) ↦ j.val ≤ p.val - 1 ∧ j.val ≠ tauEll)
    let P_lt : Finset (Fin m) :=
      Finset.univ.filter (fun q : Fin m ↦ 1 ≤ q.val ∧ q.val < p.val ∧ q.val ≠ pO)
    have hmaps : ∀ j ∈ S, A_opt j ∈ P_lt := by
      intro j hj
      obtain ⟨hjle, hjne⟩ := (Finset.mem_filter.mp hj).2
      have hltp : (A_opt j).val < p.val := hall j hjle
      have hne0 : (A_opt j).val ≠ 0 := by
        intro h0
        have hmem : j ∈ taskSet A_opt ⟨0, by omega⟩ := mem_taskSet.mpr (Fin.ext h0)
        rw [hopt0, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl <;> dsimp at hjle hjne <;> omega
      have hnepO : (A_opt j).val ≠ pO := by
        intro hp
        have hmem : j ∈ taskSet A_opt ⟨pO, hpO⟩ := mem_taskSet.mpr (Fin.ext hp)
        rw [hopt_pO, Finset.mem_insert, Finset.mem_singleton] at hmem
        have := p.isLt
        rcases hmem with rfl | rfl <;> dsimp at hjle <;> omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hltp, hnepO⟩
    have hinj : Set.InjOn A_opt S := by
      intro j₁ hj₁ j₂ hj₂ heq
      have hmem1 := hmaps j₁ hj₁
      obtain ⟨h1, _, hne⟩ := (Finset.mem_filter.mp hmem1).2
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hcard_rest (A_opt j₁) (by omega) hne)
      have hm1 : j₁ = x := Finset.mem_singleton.mp (hx ▸ mem_taskSet.mpr rfl)
      have hm2 : j₂ = x := Finset.mem_singleton.mp (hx ▸ mem_taskSet.mpr heq.symm)
      exact hm1.trans hm2.symm
    have hcard_le := Finset.card_le_card_of_injOn A_opt hmaps hinj
    have hScard : S.card = p.val - 1 := by
      let S0 : Finset (Fin (m + 2)) := Finset.univ.filter (fun j : Fin (m + 2) ↦ j.val ≤ p.val - 1)
      have h1 : S = S0.erase ⟨tauEll, htauEll⟩ := by
        ext j
        simp only [S, S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
          Fin.ext_iff]
        omega
      have hmem : (⟨tauEll, htauEll⟩ : Fin (m + 2)) ∈ S0 := by
        simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [h1, Finset.card_erase_of_mem hmem,
        card_filter_le_fin (k := p.val - 1) (n := m + 2) (by have := p.isLt; omega)]
      omega
    have hPcard : P_lt.card = p.val - 2 := by
      let P0 : Finset (Fin m) := Finset.univ.filter (fun q : Fin m ↦ q.val < p.val)
      have h1 : P_lt = (P0.erase ⟨0, by omega⟩).erase ⟨pO, hpO⟩ := by
        ext q
        simp only [P_lt, P0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          ne_eq, Fin.ext_iff]
        omega
      have h0mem : (⟨0, by omega⟩ : Fin m) ∈ P0 := by
        simp only [P0, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hpOmem : (⟨pO, hpO⟩ : Fin m) ∈ P0.erase ⟨0, by omega⟩ := by
        simp only [Finset.mem_erase, P0, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
          Fin.ext_iff]
        omega
      rw [h1, Finset.card_erase_of_mem hpOmem, Finset.card_erase_of_mem h0mem,
        card_filter_lt_fin p.isLt.le]
      omega
    omega
  obtain ⟨j, hj_le, hp'_ge⟩ := hex
  have h1 : I.size ⟨p.val - 1, by have := p.isLt; omega⟩ ≤ I.size j :=
    hsize (Fin.le_iff_val_le_val.mpr hj_le)
  have h2 : I.size j ≤ workload I A_opt (A_opt j) :=
    size_le_workload I A_opt (mem_taskSet.mpr rfl)
  have h3 : workload I A_opt (A_opt j) ≤ I.speed (A_opt j) :=
    workload_le_speed_of_optimal hnorm hoptA (A_opt j)
  have h4 : I.speed (A_opt j) ≤ I.speed p :=
    hspeed (Fin.le_iff_val_le_val.mpr hp'_ge)
  linarith

end LemmasSec42To122

end Papers.arxiv_2203_02724
