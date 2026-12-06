module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomohiro Nishiyama, "Lower Bounds for the
   Total Variation Distance Given Means and Variances of Distributions", arXiv:2212.05820 (v2),
   https://arxiv.org/abs/2212.05820. Original paper copyright (c) 2022 Tomohiro Nishiyama,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2212_05820.BoundedAttainment

/-!
# KKT Support Partition Classification

This module proves the support-classification step of Lemma 3 (`minimum_condition`, lines 406–452)
of Tomohiro Nishiyama, *"Lower Bounds for the Total Variation Distance Given Means and Variances
of Distributions"* (`arXiv:2212.05820v2`):

1. `kkt_support_classification_bound`: when `σP > 0`, `σQ > 0`, `mP ≠ mQ`, and
   `KKTSupportConds x p q lam nu s` holds on an active injective support `x : Fin m → ℝ`,
   Lemma 5 (`lagrange_multiplier_polys_ne_zero`) restricts the partition
   `Fin m = N_{p,q} ⊔ N_{p=q} ⊔ N_{q=0} ⊔ N_{p=0}` to Cases (A), (B), (C), or (D), yielding either
   `probTvDist P Q = a² / ((σP + σQ)² + a²)` with `(P, Q) ∈ 𝒫_3^*`, or
   `probTvDist P Q > a² / ((σP + σQ)² + a²)`.
2. `kkt_oneVar_classification_bound`: when `σP > 0`, `σQ = 0`, `mP ≠ mQ` (and symmetrically
   when `σP = 0`, `σQ > 0`), the KKT polynomial conditions force `(P, Q) ∈ 𝒫_2` and
   `probTvDist P Q = a² / ((σP + σQ)² + a²)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_05820

open MeasureTheory Filter Finset Set Real ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### Quadratic Root Counting Helpers -/

private lemma qPoly_ne_of_vertex_ne_zero {c : Fin 3 → ℝ} {x0 v0 t : ℝ}
    (hne_poly : ∃ u, qPoly c u ≠ v0)
    (hv : qPoly c x0 = v0) (hd : qPolyDeriv c x0 = 0) (ht : t ≠ x0) :
    qPoly c t ≠ v0 := by
  have hform : ∀ u, qPoly c u = c 2 * (u - x0) ^ 2 + v0 := by
    intro u
    simp only [qPoly_apply, qPolyDeriv_apply] at hv hd ⊢
    linear_combination hv + (u - x0) * hd
  have hc2 : c 2 ≠ 0 := by
    rcases hne_poly with ⟨u, hu⟩
    rw [hform u] at hu
    intro h0
    rw [h0, zero_mul, zero_add] at hu
    exact hu rfl
  rw [hform t]
  intro heq
  have hmul : c 2 * (t - x0) ^ 2 = 0 := by linarith
  rcases mul_eq_zero.mp hmul with h0 | hsq
  · exact hc2 h0
  · exact ht (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))

private lemma qPoly_not_three_roots {c : Fin 3 → ℝ} {x1 x2 x3 v0 : ℝ}
    (hne_poly : ∃ u, qPoly c u ≠ v0)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (h1 : qPoly c x1 = v0) (h2 : qPoly c x2 = v0) (h3 : qPoly c x3 = v0) : False := by
  have hlin : c 1 + c 2 * (x1 + x2) = 0 := by
    simp only [qPoly_apply] at h1 h2
    have hd : (x2 - x1) * (c 1 + c 2 * (x1 + x2)) = 0 := by linear_combination h2 - h1
    exact (mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr h12.symm)
  have hform : ∀ u, qPoly c u = c 2 * (u - x1) * (u - x2) + v0 := by
    intro u
    simp only [qPoly_apply] at h1 ⊢
    linear_combination h1 + (u - x1) * hlin
  have hc2 : c 2 ≠ 0 := by
    rcases hne_poly with ⟨u, hu⟩
    rw [hform u] at hu
    intro h0
    rw [h0, zero_mul, zero_mul, zero_add] at hu
    exact hu rfl
  have h3' := hform x3
  rw [h3] at h3'
  have hmul : c 2 * (x3 - x1) * (x3 - x2) = 0 := by linarith
  rcases mul_eq_zero.mp hmul with hm | h0
  · rcases mul_eq_zero.mp hm with h0 | h0
    · exact hc2 h0
    · exact h13 (sub_eq_zero.mp h0).symm
  · exact h23 (sub_eq_zero.mp h0).symm

private lemma qPoly_two_roots_deriv_ratio {c : Fin 3 → ℝ} {x1 x2 v0 : ℝ}
    (h12 : x1 ≠ x2) (h1 : qPoly c x1 = v0) (h2 : qPoly c x2 = v0) :
    qPolyDeriv c x1 = c 2 * (x1 - x2) ∧ qPolyDeriv c x2 = c 2 * (x2 - x1) := by
  simp only [qPoly_apply, qPolyDeriv_apply] at h1 h2 ⊢
  have hlin : c 1 + c 2 * (x1 + x2) = 0 := by
    have hd : (x2 - x1) * (c 1 + c 2 * (x1 + x2)) = 0 := by linear_combination h2 - h1
    exact (mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr h12.symm)
  exact ⟨by linear_combination hlin, by linear_combination hlin⟩

/-! ### KKT Support Classification (Lemma 3, Cases (A)–(D) & One-Variance Case) -/

/-- **KKT support partition classification (Lemma 3, lines 406–442)**:
when `σP > 0`, `σQ > 0`, `mP ≠ mQ`, `(P, Q) ∈ momentPairSet mP σP mQ σQ` with
`P = finiteAtomicMeasure p` x and `Q = finiteAtomicMeasure q` x, and
`KKTSupportConds x p q lam nu s` holds on `Fin m`, either:
- `probTvDist P Q = a² / ((σP + σQ)² + a²)` and `(P, Q) ∈ threePointStarSet` (Case A), or
- `probTvDist P Q > a² / ((σP + σQ)² + a²)` (Cases B, C, or D). -/
theorem kkt_support_classification_bound {m : ℕ} {mP σP mQ σQ : ℝ}
    {x p q : Fin m → ℝ} {lam nu : Fin 3 → ℝ} {s : Fin m → ℝ}
    (hσP : 0 < σP) (hσQ : 0 < σQ) (hm_ne : mP ≠ mQ)
    (hmem : (finiteAtomicMeasure p x, finiteAtomicMeasure q x) ∈ momentPairSet mP σP mQ σQ)
    (hkkt : KKTSupportConds x p q lam nu s) :
    (probTvDist (finiteAtomicMeasure p x) (finiteAtomicMeasure q x) =
        (mP - mQ) ^ 2 / ((σP + σQ) ^ 2 + (mP - mQ) ^ 2) ∧
      (finiteAtomicMeasure p x, finiteAtomicMeasure q x) ∈ threePointStarSet) ∨
    (mP - mQ) ^ 2 / ((σP + σQ) ^ 2 + (mP - mQ) ^ 2) <
      probTvDist (finiteAtomicMeasure p x) (finiteAtomicMeasure q x) := by
  classical
  obtain ⟨hphi_ne, hpsi_ne, hsum_ne⟩ := lagrange_multiplier_polys_ne_zero hkkt
  let sumC : Fin 3 → ℝ := ![lam 0 + nu 0, lam 1 + nu 1, lam 2 + nu 2]
  have hsumC_eval (t : ℝ) : qPoly sumC t = qPoly lam t + qPoly nu t := by
    simp only [qPoly_apply]; dsimp [sumC]; ring
  have hsumC_deriv (t : ℝ) : qPolyDeriv sumC t = qPolyDeriv lam t + qPolyDeriv nu t := by
    simp only [qPolyDeriv_apply]; dsimp [sumC]; ring
  have hsumC_ne : ∃ u, qPoly sumC u ≠ 0 := by
    rcases hsum_ne with ⟨u, hu⟩; exact ⟨u, by rw [hsumC_eval]; exact hu⟩
  let Npq : Finset (Fin m) := Finset.univ.filter fun i ↦ p i ≠ q i ∧ 0 < p i ∧ 0 < q i
  let Npeq : Finset (Fin m) := Finset.univ.filter fun i ↦ p i = q i ∧ 0 < p i
  let Nq0 : Finset (Fin m) := Finset.univ.filter fun i ↦ 0 < p i ∧ q i = 0
  let Np0 : Finset (Fin m) := Finset.univ.filter fun i ↦ p i = 0 ∧ 0 < q i
  have hsum_root_pq {i : Fin m} (hi : i ∈ Npq) : qPoly sumC (x i) = 0 := by
    rcases (Finset.mem_filter.mp hi).2 with ⟨hne, hp, hq⟩
    obtain ⟨_, hl, hn, _⟩ := hkkt.hpq_cond i hp hq hne
    rw [hsumC_eval]; linarith
  have hsum_root_peq {i : Fin m} (hi : i ∈ Npeq) :
      qPoly sumC (x i) = 0 ∧ qPolyDeriv sumC (x i) = 0 := by
    rcases (Finset.mem_filter.mp hi).2 with ⟨heq, hp⟩
    obtain ⟨hl, hd⟩ := hkkt.heq_cond i hp heq
    rw [hsumC_eval, hsumC_deriv]; exact ⟨hl, hd⟩
  have hNpeq_le1 : Npeq.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    by_contra hij
    obtain ⟨hv, hd⟩ := hsum_root_peq hi
    exact qPoly_ne_of_vertex_ne_zero hsumC_ne hv hd (hkkt.hx_inj.ne (Ne.symm hij))
      (hsum_root_peq hj).1
  have hNpeq_disj_Npq {i j : Fin m} (hi : i ∈ Npeq) (hj : j ∈ Npq) : False := by
    have hij : j ≠ i := by
      intro heq; rw [heq] at hj
      exact (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hi).2.1
    obtain ⟨hv, hd⟩ := hsum_root_peq hi
    exact qPoly_ne_of_vertex_ne_zero hsumC_ne hv hd (hkkt.hx_inj.ne hij) (hsum_root_pq hj)
  have hNpq_le2 : Npq.card ≤ 2 := by
    by_contra hgt
    obtain ⟨s3, hs3_sub, hs3_card⟩ := Finset.exists_subset_card_eq (Nat.lt_of_not_ge hgt)
    rw [Finset.card_eq_three] at hs3_card
    rcases hs3_card with ⟨i1, i2, i3, h12, h13, h23, rfl⟩
    exact qPoly_not_three_roots hsumC_ne (hkkt.hx_inj.ne h12) (hkkt.hx_inj.ne h13)
      (hkkt.hx_inj.ne h23) (hsum_root_pq (hs3_sub (by simp)))
      (hsum_root_pq (hs3_sub (by simp))) (hsum_root_pq (hs3_sub (by simp)))
  have hNq0_le1 : Nq0.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    by_contra hij
    rcases (Finset.mem_filter.mp hi).2 with ⟨hpi, hqi⟩
    rcases (Finset.mem_filter.mp hj).2 with ⟨hpj, hqj⟩
    obtain ⟨hv, hd, _⟩ := hkkt.hq0_cond i hpi hqi
    obtain ⟨hv2, _, _⟩ := hkkt.hq0_cond j hpj hqj
    exact qPoly_ne_of_vertex_ne_zero hphi_ne hv hd (hkkt.hx_inj.ne (Ne.symm hij)) hv2
  have hNp0_le1 : Np0.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    by_contra hij
    rcases (Finset.mem_filter.mp hi).2 with ⟨hpi, hqi⟩
    rcases (Finset.mem_filter.mp hj).2 with ⟨hpj, hqj⟩
    obtain ⟨hv, hd, _⟩ := hkkt.hp0_cond i hpi hqi
    obtain ⟨hv2, _, _⟩ := hkkt.hp0_cond j hpj hqj
    exact qPoly_ne_of_vertex_ne_zero hpsi_ne hv hd (hkkt.hx_inj.ne (Ne.symm hij)) hv2
  have hNq0_sign {k i : Fin m} (hk : k ∈ Nq0) (hi : i ∈ Npq) : s i = -1 := by
    rcases (Finset.mem_filter.mp hk).2 with ⟨hpk, hqk⟩
    rcases (Finset.mem_filter.mp hi).2 with ⟨hne, hpi, hqi⟩
    have hki : i ≠ k := fun heq ↦ by rw [heq] at hqi; linarith
    obtain ⟨hv, hd, _⟩ := hkkt.hq0_cond k hpk hqk
    obtain ⟨_, hl, _, _⟩ := hkkt.hpq_cond i hpi hqi hne
    rcases hkkt.hsign i with h1 | hm1
    · rw [h1] at hl
      exact False.elim (qPoly_ne_of_vertex_ne_zero hphi_ne hv hd (hkkt.hx_inj.ne hki) hl)
    · exact hm1
  have hNp0_sign {k i : Fin m} (hk : k ∈ Np0) (hi : i ∈ Npq) : s i = 1 := by
    rcases (Finset.mem_filter.mp hk).2 with ⟨hpk, hqk⟩
    rcases (Finset.mem_filter.mp hi).2 with ⟨hne, hpi, hqi⟩
    have hki : i ≠ k := fun heq ↦ by rw [heq] at hpi; linarith
    obtain ⟨hv, hd, _⟩ := hkkt.hp0_cond k hpk hqk
    obtain ⟨_, _, hn, _⟩ := hkkt.hpq_cond i hpi hqi hne
    rcases hkkt.hsign i with h1 | hm1
    · exact h1
    · rw [hm1, neg_neg] at hn
      exact False.elim (qPoly_ne_of_vertex_ne_zero hpsi_ne hv hd (hkkt.hx_inj.ne hki) hn)
  have hNpq_ne1 : Npq.card ≠ 1 := by
    intro hcard1
    rw [Finset.card_eq_one] at hcard1
    rcases hcard1 with ⟨i1, hNpq_eq⟩
    have hi1 : i1 ∈ Npq := by simp [hNpq_eq]
    rcases (Finset.mem_filter.mp hi1).2 with ⟨hpq1_ne, hp1_pos, hq1_pos⟩
    have hnot_both : ¬ (Nq0.Nonempty ∧ Np0.Nonempty) := by
      rintro ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩
      have hs1 := hNq0_sign hk1 hi1
      have hs2 := hNp0_sign hk2 hi1
      linarith
    have hsum_i1 : qPoly sumC (x i1) = 0 := hsum_root_pq hi1
    by_cases hq0_ne : Nq0.Nonempty
    · have hp0_emp : Np0 = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun hp0_ne ↦
        hnot_both ⟨hq0_ne, hp0_ne⟩
      have hex_q : ∃ j2 ≠ i1, 0 < q j2 := by
        by_contra hno; push Not at hno
        have hqz : ∀ j ≠ i1, q j = 0 := fun j hj ↦ le_antisymm (hno j hj) (hkkt.hq_nn j)
        have hq1_one : q i1 = 1 := by
          rw [← hkkt.hq_sum, Finset.sum_eq_single i1]
          · intro j _ hj; exact hqz j hj
          · simp
        have hvQ := (mem_momentPairSet_iff.mp hmem).2.2.2.2.2.2.2.2.2
        rw [variance_finiteAtomicMeasure x hkkt.hq_nn hkkt.hq_sum] at hvQ
        have hs1 : ∑ i, q i * x i = x i1 := by
          rw [Finset.sum_eq_single i1]
          · simp [hq1_one]
          · intro j _ hj; simp [hqz j hj]
          · simp
        have hs2 : ∑ i, q i * x i ^ 2 = x i1 ^ 2 := by
          rw [Finset.sum_eq_single i1]
          · simp [hq1_one]
          · intro j _ hj; simp [hqz j hj]
          · simp
        rw [hs1, hs2, sub_self] at hvQ
        linarith [sq_pos_of_pos hσQ]
      rcases hex_q with ⟨j2, hj2_ne, hqj2_pos⟩
      have hpj2_pos : 0 < p j2 := by
        by_contra hle; have hpz := le_antisymm (not_lt.mp hle) (hkkt.hp_nn j2)
        have : j2 ∈ Np0 := Finset.mem_filter.mpr ⟨Finset.mem_univ j2, hpz, hqj2_pos⟩
        rw [hp0_emp] at this; simp at this
      have hpqj2_eq : p j2 = q j2 := by
        by_contra hne
        have : j2 ∈ Npq := Finset.mem_filter.mpr ⟨Finset.mem_univ j2, hne, hpj2_pos, hqj2_pos⟩
        rw [hNpq_eq, Finset.mem_singleton] at this; exact hj2_ne this
      have hj2_peq : j2 ∈ Npeq := Finset.mem_filter.mpr ⟨Finset.mem_univ j2, hpqj2_eq, hpj2_pos⟩
      exact qPoly_ne_of_vertex_ne_zero hsumC_ne (hsum_root_peq hj2_peq).1
        (hsum_root_peq hj2_peq).2 (hkkt.hx_inj.ne hj2_ne.symm) hsum_i1
    · have hq0_emp : Nq0 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hq0_ne
      have hex_p : ∃ j2 ≠ i1, 0 < p j2 := by
        by_contra hno; push Not at hno
        have hpz : ∀ j ≠ i1, p j = 0 := fun j hj ↦ le_antisymm (hno j hj) (hkkt.hp_nn j)
        have hp1_one : p i1 = 1 := by
          rw [← hkkt.hp_sum, Finset.sum_eq_single i1]
          · intro j _ hj; exact hpz j hj
          · simp
        have hvP := (mem_momentPairSet_iff.mp hmem).2.2.2.2.2.2.2.2.1
        rw [variance_finiteAtomicMeasure x hkkt.hp_nn hkkt.hp_sum] at hvP
        have hs1 : ∑ i, p i * x i = x i1 := by
          rw [Finset.sum_eq_single i1]
          · simp [hp1_one]
          · intro j _ hj; simp [hpz j hj]
          · simp
        have hs2 : ∑ i, p i * x i ^ 2 = x i1 ^ 2 := by
          rw [Finset.sum_eq_single i1]
          · simp [hp1_one]
          · intro j _ hj; simp [hpz j hj]
          · simp
        rw [hs1, hs2, sub_self] at hvP
        linarith [sq_pos_of_pos hσP]
      rcases hex_p with ⟨j2, hj2_ne, hpj2_pos⟩
      have hqj2_pos : 0 < q j2 := by
        by_contra hle; have hqz := le_antisymm (not_lt.mp hle) (hkkt.hq_nn j2)
        have : j2 ∈ Nq0 := Finset.mem_filter.mpr ⟨Finset.mem_univ j2, hpj2_pos, hqz⟩
        rw [hq0_emp] at this; simp at this
      have hpqj2_eq : p j2 = q j2 := by
        by_contra hne
        have : j2 ∈ Npq := Finset.mem_filter.mpr ⟨Finset.mem_univ j2, hne, hpj2_pos, hqj2_pos⟩
        rw [hNpq_eq, Finset.mem_singleton] at this; exact hj2_ne this
      have hj2_peq : j2 ∈ Npeq := Finset.mem_filter.mpr ⟨Finset.mem_univ j2, hpqj2_eq, hpj2_pos⟩
      exact qPoly_ne_of_vertex_ne_zero hsumC_ne (hsum_root_peq hj2_peq).1
        (hsum_root_peq hj2_peq).2 (hkkt.hx_inj.ne hj2_ne.symm) hsum_i1
  interval_cases hNpq_card : Npq.card
  · -- Case (A): `Npq.card = 0`, forcing `Npeq.card = 1`, `Nq0.card = 1`, `Np0.card = 1`
    have hNpq_emp : Npq = ∅ := Finset.card_eq_zero.mp hNpq_card
    have hnot_in_Npq : ∀ i, ¬ (p i ≠ q i ∧ 0 < p i ∧ 0 < q i) := by
      intro i hi
      have : i ∈ Npq := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [hNpq_emp] at this; simp at this
    have hNq0_ne : Nq0.Nonempty := by
      by_contra hno
      have hle : ∀ i, p i ≤ q i := by
        intro i; by_contra hgt; have hgt' := not_le.mp hgt
        rcases eq_or_lt_of_le (hkkt.hq_nn i) with hqz | hq_pos
        · exact hno ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,
            lt_of_le_of_lt (hkkt.hq_nn i) hgt', hqz.symm⟩⟩
        · exact hnot_in_Npq i ⟨hgt'.ne', lt_of_le_of_lt (hkkt.hq_nn i) hgt', hq_pos⟩
      have heq : p = q := funext fun i ↦ by
        by_contra hne
        have hlt := lt_of_le_of_ne (hle i) hne
        have hsum_lt : ∑ j, p j < ∑ j, q j :=
          Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨i, Finset.mem_univ i, hlt⟩
        linarith [hkkt.hp_sum, hkkt.hq_sum]
      exact hkkt.hpq_ne heq
    have hNp0_ne : Np0.Nonempty := by
      by_contra hno
      have hle : ∀ i, q i ≤ p i := by
        intro i; by_contra hgt; have hgt' := not_le.mp hgt
        rcases eq_or_lt_of_le (hkkt.hp_nn i) with hpz | hp_pos
        · exact hno ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpz.symm,
            lt_of_le_of_lt (hkkt.hp_nn i) hgt'⟩⟩
        · exact hnot_in_Npq i ⟨hgt'.ne, hp_pos, lt_of_le_of_lt (hkkt.hp_nn i) hgt'⟩
      have heq : p = q := funext fun i ↦ by
        by_contra hne
        have hlt := lt_of_le_of_ne (hle i) (Ne.symm hne)
        have hsum_lt : ∑ j, q j < ∑ j, p j :=
          Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨i, Finset.mem_univ i, hlt⟩
        linarith [hkkt.hp_sum, hkkt.hq_sum]
      exact hkkt.hpq_ne heq
    have hNq0_eq1 : Nq0.card = 1 := le_antisymm hNq0_le1 (Finset.card_pos.mpr hNq0_ne)
    have hNp0_eq1 : Np0.card = 1 := le_antisymm hNp0_le1 (Finset.card_pos.mpr hNp0_ne)
    rcases Finset.card_eq_one.mp hNq0_eq1 with ⟨i2, hNq0_eq⟩
    rcases Finset.card_eq_one.mp hNp0_eq1 with ⟨i3, hNp0_eq⟩
    have hi2_mem : i2 ∈ Nq0 := by simp [hNq0_eq]
    have hi3_mem : i3 ∈ Np0 := by simp [hNp0_eq]
    rcases (Finset.mem_filter.mp hi2_mem).2 with ⟨hp2_pos, hq2_z⟩
    rcases (Finset.mem_filter.mp hi3_mem).2 with ⟨hp3_z, hq3_pos⟩
    have h23 : i2 ≠ i3 := fun heq ↦ by rw [heq] at hp2_pos; linarith
    have hNpeq_ne : Npeq.Nonempty := by
      by_contra hno
      have hp_only2 : ∀ j ≠ i2, p j = 0 := by
        intro j hj
        rcases eq_or_lt_of_le (hkkt.hp_nn j) with hpz | hp_pos
        · exact hpz.symm
        · rcases eq_or_lt_of_le (hkkt.hq_nn j) with hqz | hq_pos
          · have : j ∈ Nq0 := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp_pos, hqz.symm⟩
            rw [hNq0_eq, Finset.mem_singleton] at this; exact False.elim (hj this)
          · by_cases hpq : p j = q j
            · exact False.elim (hno ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpq, hp_pos⟩⟩)
            · exact False.elim (hnot_in_Npq j ⟨hpq, hp_pos, hq_pos⟩)
      have hp2_one : p i2 = 1 := by
        rw [← hkkt.hp_sum, Finset.sum_eq_single i2]
        · intro j _ hj; exact hp_only2 j hj
        · simp
      have hvP := (mem_momentPairSet_iff.mp hmem).2.2.2.2.2.2.2.2.1
      rw [variance_finiteAtomicMeasure x hkkt.hp_nn hkkt.hp_sum] at hvP
      have hs1 : ∑ i, p i * x i = x i2 := by
        rw [Finset.sum_eq_single i2]
        · simp [hp2_one]
        · intro j _ hj; simp [hp_only2 j hj]
        · simp
      have hs2 : ∑ i, p i * x i ^ 2 = x i2 ^ 2 := by
        rw [Finset.sum_eq_single i2]
        · simp [hp2_one]
        · intro j _ hj; simp [hp_only2 j hj]
        · simp
      rw [hs1, hs2, sub_self] at hvP
      linarith [sq_pos_of_pos hσP]
    have hNpeq_eq1 : Npeq.card = 1 := le_antisymm hNpeq_le1 (Finset.card_pos.mpr hNpeq_ne)
    rcases Finset.card_eq_one.mp hNpeq_eq1 with ⟨i1, hNpeq_eq⟩
    have hi1_mem : i1 ∈ Npeq := by simp [hNpeq_eq]
    rcases (Finset.mem_filter.mp hi1_mem).2 with ⟨hpq1_eq, hp1_pos⟩
    have h12 : i1 ≠ i2 := fun heq ↦ by rw [heq, hq2_z] at hpq1_eq; linarith
    have h13 : i1 ≠ i3 := fun heq ↦ by rw [heq, hp3_z] at hpq1_eq; linarith
    have hother_zero : ∀ j, j ≠ i1 → j ≠ i2 → j ≠ i3 → p j = 0 ∧ q j = 0 := by
      intro j hj1 hj2 hj3
      by_contra hnot
      have hact := hkkt.hactive j
      rcases eq_or_lt_of_le (hkkt.hp_nn j) with hpz | hp_pos
      · have hq_pos : 0 < q j := by linarith
        have : j ∈ Np0 := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpz.symm, hq_pos⟩
        rw [hNp0_eq, Finset.mem_singleton] at this; exact hj3 this
      · rcases eq_or_lt_of_le (hkkt.hq_nn j) with hqz | hq_pos
        · have : j ∈ Nq0 := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp_pos, hqz.symm⟩
          rw [hNq0_eq, Finset.mem_singleton] at this; exact hj2 this
        · by_cases hpq : p j = q j
          · have : j ∈ Npeq := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpq, hp_pos⟩
            rw [hNpeq_eq, Finset.mem_singleton] at this; exact hj1 this
          · exact hnot_in_Npq j ⟨hpq, hp_pos, hq_pos⟩
    have hp_sum12 : p i1 + p i2 = 1 := by
      have hs : ∑ j, p j = p i1 + (p i2 + (p i3 +
          ∑ j ∈ ((Finset.univ.erase i1).erase i2).erase i3, p j)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ i2⟩),
          ← Finset.add_sum_erase _ _
            (Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, Finset.mem_univ i3⟩⟩)]
      have hrest : ∑ j ∈ ((Finset.univ.erase i1).erase i2).erase i3, p j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hj
        exact (hother_zero j hj.2.2.1 hj.2.1 hj.1).1
      linarith [hkkt.hp_sum]
    have hq_sum13 : q i1 + q i3 = 1 := by
      have hs : ∑ j, q j = q i1 + (q i2 + (q i3 +
          ∑ j ∈ ((Finset.univ.erase i1).erase i2).erase i3, q j)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ i2⟩),
          ← Finset.add_sum_erase _ _
            (Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, Finset.mem_univ i3⟩⟩)]
      have hrest : ∑ j ∈ ((Finset.univ.erase i1).erase i2).erase i3, q j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hj
        exact (hother_zero j hj.2.2.1 hj.2.1 hj.1).2
      linarith [hkkt.hq_sum]
    let x3 : Fin 3 → ℝ := ![x i1, x i2, x i3]
    let r : ℝ := p i2
    have hr0 : 0 ≤ r := hkkt.hp_nn i2
    have hr1 : r ≤ 1 := by dsimp [r]; linarith
    have hP_eq : finiteAtomicMeasure p x = finiteAtomicMeasure ![1 - r, r, 0] x3 := by
      rw [finiteAtomicMeasure_def, finiteAtomicMeasure_def, Fin.sum_univ_three]
      have hs : ∑ j, ENNReal.ofReal (p j) • Measure.dirac (x j) =
          ENNReal.ofReal (p i1) • Measure.dirac (x i1) +
          (ENNReal.ofReal (p i2) • Measure.dirac (x i2) +
          (ENNReal.ofReal (p i3) • Measure.dirac (x i3) +
          ∑ j ∈ ((Finset.univ.erase i1).erase i2).erase i3,
            ENNReal.ofReal (p j) • Measure.dirac (x j))) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ i2⟩),
          ← Finset.add_sum_erase _ _
            (Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, Finset.mem_univ i3⟩⟩)]
      have hrest : ∑ j ∈ ((Finset.univ.erase i1).erase i2).erase i3,
          ENNReal.ofReal (p j) • Measure.dirac (x j) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hj
        simp [(hother_zero j hj.2.2.1 hj.2.1 hj.1).1]
      rw [hs, hrest, hp3_z, ENNReal.ofReal_zero, zero_smul, add_zero, add_zero,
        show p i1 = 1 - r by dsimp [r]; linarith]
      simp [x3, r]
    have hQ_eq : finiteAtomicMeasure q x = finiteAtomicMeasure ![1 - r, 0, r] x3 := by
      rw [finiteAtomicMeasure_def, finiteAtomicMeasure_def, Fin.sum_univ_three]
      have hs : ∑ j, ENNReal.ofReal (q j) • Measure.dirac (x j) =
          ENNReal.ofReal (q i1) • Measure.dirac (x i1) +
          (ENNReal.ofReal (q i2) • Measure.dirac (x i2) +
          (ENNReal.ofReal (q i3) • Measure.dirac (x i3) +
          ∑ j ∈ ((Finset.univ.erase i1).erase i2).erase i3,
            ENNReal.ofReal (q j) • Measure.dirac (x j))) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ i2⟩),
          ← Finset.add_sum_erase _ _
            (Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, Finset.mem_univ i3⟩⟩)]
      have hrest : ∑ j ∈ ((Finset.univ.erase i1).erase i2).erase i3,
          ENNReal.ofReal (q j) • Measure.dirac (x j) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hj
        simp [(hother_zero j hj.2.2.1 hj.2.1 hj.1).2]
      rw [hs, hrest, hq2_z, ENNReal.ofReal_zero, zero_smul, zero_add, add_zero,
        show q i1 = 1 - r by dsimp [r]; linarith,
        show q i3 = r by dsimp [r]; linarith]
      simp [x3, r]
    have hstar : (finiteAtomicMeasure p x, finiteAtomicMeasure q x) ∈ threePointStarSet :=
      mem_threePointStarSet_iff.mpr ⟨x3, r, ⟨hr0, hr1⟩, hP_eq, hQ_eq⟩
    rcases mem_threePointStarSet_inter_momentPairSet_tv_cases hσP hσQ hm_ne ⟨hstar, hmem⟩ with
      hopt | hsubopt
    · exact Or.inl ⟨hopt, hstar⟩
    · refine Or.inr ?_
      rw [hsubopt]
      have hd1 : 0 < (σP + σQ) ^ 2 + (mP - mQ) ^ 2 := by positivity
      have hd2 : 0 < (σP - σQ) ^ 2 + (mP - mQ) ^ 2 := by positivity
      have ha2 : 0 < (mP - mQ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hm_ne)
      rw [div_lt_div_iff₀ hd1 hd2]
      have hdiff : ((σP + σQ) ^ 2 + (mP - mQ) ^ 2) - ((σP - σQ) ^ 2 + (mP - mQ) ^ 2) =
          4 * σP * σQ := by ring
      have hpos4 : 0 < 4 * σP * σQ := by positivity
      exact mul_lt_mul_of_pos_left (by linarith) ha2
  · omega
  · -- Case `Npq.card = 2`: `(Nq0.card, Np0.card)` is `(0, 0)` (B), `(1, 0)` (C), or `(0, 1)` (D)
    rcases Finset.card_eq_two.mp hNpq_card with ⟨i1, i2, h12, hNpq_eq⟩
    have hi1_mem : i1 ∈ Npq := by simp [hNpq_eq]
    have hi2_mem : i2 ∈ Npq := by simp [hNpq_eq]
    rcases (Finset.mem_filter.mp hi1_mem).2 with ⟨hpq1_ne, hp1_pos, hq1_pos⟩
    rcases (Finset.mem_filter.mp hi2_mem).2 with ⟨hpq2_ne, hp2_pos, hq2_pos⟩
    have hNpeq_emp : Npeq = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      exact hNpeq_disj_Npq hi hi1_mem
    have hnot_both_q0_p0 : ¬ (Nq0.Nonempty ∧ Np0.Nonempty) := by
      rintro ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩
      have hs1 := hNq0_sign hk1 hi1_mem
      have hs2 := hNp0_sign hk2 hi1_mem
      linarith
    right
    by_cases hq0_ne : Nq0.Nonempty
    · -- Case (C): `Nq0.card = 1`, `Np0.card = 0`
      have hp0_emp : Np0 = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun hp0_ne ↦
        hnot_both_q0_p0 ⟨hq0_ne, hp0_ne⟩
      have hNq0_eq1 : Nq0.card = 1 := le_antisymm hNq0_le1 (Finset.card_pos.mpr hq0_ne)
      rcases Finset.card_eq_one.mp hNq0_eq1 with ⟨i3, hNq0_eq⟩
      have hi3_mem : i3 ∈ Nq0 := by simp [hNq0_eq]
      rcases (Finset.mem_filter.mp hi3_mem).2 with ⟨hp3_pos, hq3_z⟩
      have h13 : i1 ≠ i3 := fun heq ↦ by rw [heq] at hq1_pos; linarith
      have h23 : i2 ≠ i3 := fun heq ↦ by rw [heq] at hq2_pos; linarith
      have hother_zero : ∀ j, j ≠ i1 → j ≠ i2 → j ≠ i3 → p j = 0 ∧ q j = 0 := by
        intro j hj1 hj2 hj3
        by_contra hnot
        have hact := hkkt.hactive j
        rcases eq_or_lt_of_le (hkkt.hp_nn j) with hpz | hp_pos
        · have : j ∈ Np0 := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpz.symm, by linarith⟩
          rw [hp0_emp] at this; simp at this
        · rcases eq_or_lt_of_le (hkkt.hq_nn j) with hqz | hq_pos
          · have : j ∈ Nq0 := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp_pos, hqz.symm⟩
            rw [hNq0_eq, Finset.mem_singleton] at this; exact hj3 this
          · by_cases hpq : p j = q j
            · have : j ∈ Npeq := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpq, hp_pos⟩
              rw [hNpeq_emp] at this; simp at this
            · have : j ∈ Npq := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpq, hp_pos, hq_pos⟩
              rw [hNpq_eq, Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl <;> contradiction
      have hs_i1 : s i1 = -1 := hNq0_sign hi3_mem hi1_mem
      have hs_i2 : s i2 = -1 := hNq0_sign hi3_mem hi2_mem
      obtain ⟨_, hl1, hn1, hd1⟩ := hkkt.hpq_cond i1 hp1_pos hq1_pos hpq1_ne
      obtain ⟨_, hl2, hn2, hd2⟩ := hkkt.hpq_cond i2 hp2_pos hq2_pos hpq2_ne
      obtain ⟨hl3, _, _⟩ := hkkt.hq0_cond i3 hp3_pos hq3_z
      rw [hs_i1] at hl1 hn1
      rw [hs_i2] at hl2 hn2
      have hlam2_ne : lam 2 ≠ 0 := by
        intro h0
        have h1' : qPoly lam (x i1) = -1 := hl1
        have h2' : qPoly lam (x i2) = -1 := hl2
        have h3' : qPoly lam (x i3) = 1 := hl3
        simp only [qPoly_apply] at h1' h2' h3'
        rw [h0] at h1' h2' h3'
        have hlin : lam 1 * (x i3 - x i1) = 2 := by linear_combination h3' - h1'
        have hlin2 : lam 1 * (x i2 - x i1) = 0 := by linear_combination h2' - h1'
        have hlam1 : lam 1 = 0 :=
          (mul_eq_zero.mp hlin2).resolve_right (sub_ne_zero.mpr (hkkt.hx_inj.ne h12.symm))
        rw [hlam1, zero_mul] at hlin
        linarith
      obtain ⟨hdl1, hdl2⟩ := qPoly_two_roots_deriv_ratio (hkkt.hx_inj.ne h12) hl1 hl2
      obtain ⟨hdn1, hdn2⟩ := qPoly_two_roots_deriv_ratio (hkkt.hx_inj.ne h12) hn1 hn2
      rw [hdl1, hdn1] at hd1
      rw [hdl2, hdn2] at hd2
      have hlin1 : p i1 * lam 2 + q i1 * nu 2 = 0 := by
        have hm : (x i1 - x i2) * (p i1 * lam 2 + q i1 * nu 2) = 0 := by linear_combination hd1
        exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr (hkkt.hx_inj.ne h12))
      have hlin2 : p i2 * lam 2 + q i2 * nu 2 = 0 := by
        have hm : (x i2 - x i1) * (p i2 * lam 2 + q i2 * nu 2) = 0 := by linear_combination hd2
        exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr (hkkt.hx_inj.ne h12.symm))
      have hprop : p i1 * q i2 = p i2 * q i1 := by
        have hm : lam 2 * (p i1 * q i2 - p i2 * q i1) = 0 := by
          linear_combination q i2 * hlin1 - q i1 * hlin2
        have hsub0 := (mul_eq_zero.mp hm).resolve_left hlam2_ne
        linarith
      have hp_sum123 : p i1 + p i2 + p i3 = 1 := by
        have hs : ∑ j, p j = p i1 + (p i2 + (p i3 +
            ∑ j ∈ ((Finset.univ.erase i1).erase i2).erase i3, p j)) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ i2⟩),
            ← Finset.add_sum_erase _ _
              (Finset.mem_erase.mpr ⟨h23.symm,
                Finset.mem_erase.mpr ⟨h13.symm, Finset.mem_univ i3⟩⟩)]
        have hrest : ∑ j ∈ ((Finset.univ.erase i1).erase i2).erase i3, p j = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hj
          exact (hother_zero j hj.2.2.1 hj.2.1 hj.1).1
        linarith [hkkt.hp_sum]
      have hq_sum12 : q i1 + q i2 = 1 := by
        have hs : ∑ j, q j = q i1 + (q i2 + (q i3 +
            ∑ j ∈ ((Finset.univ.erase i1).erase i2).erase i3, q j)) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ i2⟩),
            ← Finset.add_sum_erase _ _
              (Finset.mem_erase.mpr ⟨h23.symm,
                Finset.mem_erase.mpr ⟨h13.symm, Finset.mem_univ i3⟩⟩)]
        have hrest : ∑ j ∈ ((Finset.univ.erase i1).erase i2).erase i3, q j = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hj
          exact (hother_zero j hj.2.2.1 hj.2.1 hj.1).2
        linarith [hkkt.hq_sum]
      let p0 : ℝ := p i3
      let q0 : ℝ := q i2
      have hp0_pos : 0 < p0 := hp3_pos
      have hp0_lt1 : p0 < 1 := by dsimp [p0]; linarith
      have hq0_pos : 0 < q0 := hq2_pos
      have hq0_lt1 : q0 < 1 := by dsimp [q0]; linarith
      have hpi1_eq : p i1 = (1 - p0) * (1 - q0) := by
        dsimp [p0, q0]
        calc p i1 = p i1 * (q i1 + q i2) := by rw [hq_sum12, mul_one]
          _ = p i1 * q i1 + p i2 * q i1 := by linarith [hprop]
          _ = (p i1 + p i2) * q i1 := by ring
          _ = (1 - p i3) * (1 - q i2) := by
              rw [show p i1 + p i2 = 1 - p i3 by linarith, show q i1 = 1 - q i2 by linarith]
      have hpi2_eq : p i2 = (1 - p0) * q0 := by
        dsimp [p0, q0]
        calc p i2 = p i2 * (q i1 + q i2) := by rw [hq_sum12, mul_one]
          _ = p i1 * q i2 + p i2 * q i2 := by linarith [hprop]
          _ = (p i1 + p i2) * q i2 := by ring
          _ = (1 - p i3) * q i2 := by rw [show p i1 + p i2 = 1 - p i3 by linarith]
      have hqi1_eq : q i1 = 1 - q0 := by dsimp [q0]; linarith
      let x3 : Fin 3 → ℝ := ![x i1, x i2, x i3]
      have hx3_inj : Function.Injective x3 := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> dsimp [x3] at hab
        · rfl
        · exact absurd (hkkt.hx_inj hab) h12
        · exact absurd (hkkt.hx_inj hab) h13
        · exact absurd (hkkt.hx_inj hab) h12.symm
        · rfl
        · exact absurd (hkkt.hx_inj hab) h23
        · exact absurd (hkkt.hx_inj hab) h13.symm
        · exact absurd (hkkt.hx_inj hab) h23.symm
        · rfl
      have hP_eq : finiteAtomicMeasure p x =
          finiteAtomicMeasure ![(1 - p0) * (1 - q0), (1 - p0) * q0, p0] x3 := by
        rw [finiteAtomicMeasure_def, finiteAtomicMeasure_def, Fin.sum_univ_three]
        have hs : ∑ j, ENNReal.ofReal (p j) • Measure.dirac (x j) =
            ENNReal.ofReal (p i1) • Measure.dirac (x i1) +
            (ENNReal.ofReal (p i2) • Measure.dirac (x i2) +
            (ENNReal.ofReal (p i3) • Measure.dirac (x i3) +
            ∑ j ∈ ((Finset.univ.erase i1).erase i2).erase i3,
              ENNReal.ofReal (p j) • Measure.dirac (x j))) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ i2⟩),
            ← Finset.add_sum_erase _ _
              (Finset.mem_erase.mpr ⟨h23.symm,
                Finset.mem_erase.mpr ⟨h13.symm, Finset.mem_univ i3⟩⟩)]
        have hrest : ∑ j ∈ ((Finset.univ.erase i1).erase i2).erase i3,
            ENNReal.ofReal (p j) • Measure.dirac (x j) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hj
          simp [(hother_zero j hj.2.2.1 hj.2.1 hj.1).1]
        rw [hs, hrest, add_zero, hpi1_eq, hpi2_eq]
        simp [x3, p0, add_assoc]
      have hQ_eq : finiteAtomicMeasure q x = finiteAtomicMeasure ![1 - q0, q0, 0] x3 := by
        rw [finiteAtomicMeasure_def, finiteAtomicMeasure_def, Fin.sum_univ_three]
        have hs : ∑ j, ENNReal.ofReal (q j) • Measure.dirac (x j) =
            ENNReal.ofReal (q i1) • Measure.dirac (x i1) +
            (ENNReal.ofReal (q i2) • Measure.dirac (x i2) +
            (ENNReal.ofReal (q i3) • Measure.dirac (x i3) +
            ∑ j ∈ ((Finset.univ.erase i1).erase i2).erase i3,
              ENNReal.ofReal (q j) • Measure.dirac (x j))) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ i2⟩),
            ← Finset.add_sum_erase _ _
              (Finset.mem_erase.mpr ⟨h23.symm,
                Finset.mem_erase.mpr ⟨h13.symm, Finset.mem_univ i3⟩⟩)]
        have hrest : ∑ j ∈ ((Finset.univ.erase i1).erase i2).erase i3,
            ENNReal.ofReal (q j) • Measure.dirac (x j) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hj
          simp [(hother_zero j hj.2.2.1 hj.2.1 hj.1).2]
        rw [hs, hrest, hq3_z, ENNReal.ofReal_zero, zero_smul, add_zero, add_zero, hqi1_eq]
        simp [x3, q0]
      rw [hP_eq, hQ_eq] at hmem ⊢
      exact (caseC_probTvDist_eq_and_gt hσP hσQ hm_ne hp0_pos hp0_lt1 hq0_pos hq0_lt1
        hx3_inj hmem).2
    · have hq0_emp : Nq0 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hq0_ne
      by_cases hp0_ne : Np0.Nonempty
      · -- Case (D): `Np0.card = 1`, `Nq0.card = 0`
        have hNp0_eq1 : Np0.card = 1 := le_antisymm hNp0_le1 (Finset.card_pos.mpr hp0_ne)
        rcases Finset.card_eq_one.mp hNp0_eq1 with ⟨i3, hNp0_eq⟩
        have hi3_mem : i3 ∈ Np0 := by simp [hNp0_eq]
        rcases (Finset.mem_filter.mp hi3_mem).2 with ⟨hp3_z, hq3_pos⟩
        have h13 : i1 ≠ i3 := fun heq ↦ by rw [heq] at hp1_pos; linarith
        have h23 : i2 ≠ i3 := fun heq ↦ by rw [heq] at hp2_pos; linarith
        have hother_zero : ∀ j, j ≠ i1 → j ≠ i2 → j ≠ i3 → p j = 0 ∧ q j = 0 := by
          intro j hj1 hj2 hj3
          by_contra hnot
          have hact := hkkt.hactive j
          rcases eq_or_lt_of_le (hkkt.hp_nn j) with hpz | hp_pos
          · have : j ∈ Np0 := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpz.symm, by linarith⟩
            rw [hNp0_eq, Finset.mem_singleton] at this; exact hj3 this
          · rcases eq_or_lt_of_le (hkkt.hq_nn j) with hqz | hq_pos
            · have : j ∈ Nq0 := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp_pos, hqz.symm⟩
              rw [hq0_emp] at this; simp at this
            · by_cases hpq : p j = q j
              · have : j ∈ Npeq := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpq, hp_pos⟩
                rw [hNpeq_emp] at this; simp at this
              · have : j ∈ Npq := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpq, hp_pos, hq_pos⟩
                rw [hNpq_eq, Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl <;> contradiction
        have hs_i1 : s i1 = 1 := hNp0_sign hi3_mem hi1_mem
        have hs_i2 : s i2 = 1 := hNp0_sign hi3_mem hi2_mem
        obtain ⟨_, hl1, hn1, hd1⟩ := hkkt.hpq_cond i1 hp1_pos hq1_pos hpq1_ne
        obtain ⟨_, hl2, hn2, hd2⟩ := hkkt.hpq_cond i2 hp2_pos hq2_pos hpq2_ne
        obtain ⟨hn3, _, _⟩ := hkkt.hp0_cond i3 hp3_z hq3_pos
        rw [hs_i1] at hl1 hn1
        rw [hs_i2] at hl2 hn2
        have hnu2_ne : nu 2 ≠ 0 := by
          intro h0
          have h1' : qPoly nu (x i1) = -1 := hn1
          have h2' : qPoly nu (x i2) = -1 := hn2
          have h3' : qPoly nu (x i3) = 1 := hn3
          simp only [qPoly_apply] at h1' h2' h3'
          rw [h0] at h1' h2' h3'
          have hlin : nu 1 * (x i3 - x i1) = 2 := by linear_combination h3' - h1'
          have hlin2 : nu 1 * (x i2 - x i1) = 0 := by linear_combination h2' - h1'
          have hnu1 : nu 1 = 0 :=
            (mul_eq_zero.mp hlin2).resolve_right (sub_ne_zero.mpr (hkkt.hx_inj.ne h12.symm))
          rw [hnu1, zero_mul] at hlin
          linarith
        obtain ⟨hdl1, hdl2⟩ := qPoly_two_roots_deriv_ratio (hkkt.hx_inj.ne h12) hl1 hl2
        obtain ⟨hdn1, hdn2⟩ := qPoly_two_roots_deriv_ratio (hkkt.hx_inj.ne h12) hn1 hn2
        rw [hdl1, hdn1] at hd1
        rw [hdl2, hdn2] at hd2
        have hlin1 : p i1 * lam 2 + q i1 * nu 2 = 0 := by
          have hm : (x i1 - x i2) * (p i1 * lam 2 + q i1 * nu 2) = 0 := by linear_combination hd1
          exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr (hkkt.hx_inj.ne h12))
        have hlin2 : p i2 * lam 2 + q i2 * nu 2 = 0 := by
          have hm : (x i2 - x i1) * (p i2 * lam 2 + q i2 * nu 2) = 0 := by linear_combination hd2
          exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr (hkkt.hx_inj.ne h12.symm))
        have hprop : p i1 * q i2 = p i2 * q i1 := by
          have hm : nu 2 * (p i1 * q i2 - p i2 * q i1) = 0 := by
            linear_combination p i1 * hlin2 - p i2 * hlin1
          have hsub0 := (mul_eq_zero.mp hm).resolve_left hnu2_ne
          linarith
        have hq_sum123 : q i1 + q i2 + q i3 = 1 := by
          have hs : ∑ j, q j = q i1 + (q i2 + (q i3 +
              ∑ j ∈ ((Finset.univ.erase i1).erase i2).erase i3, q j)) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ i2⟩),
              ← Finset.add_sum_erase _ _
                (Finset.mem_erase.mpr ⟨h23.symm,
                Finset.mem_erase.mpr ⟨h13.symm, Finset.mem_univ i3⟩⟩)]
          have hrest : ∑ j ∈ ((Finset.univ.erase i1).erase i2).erase i3, q j = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hj
            exact (hother_zero j hj.2.2.1 hj.2.1 hj.1).2
          linarith [hkkt.hq_sum]
        have hp_sum12 : p i1 + p i2 = 1 := by
          have hs : ∑ j, p j = p i1 + (p i2 + (p i3 +
              ∑ j ∈ ((Finset.univ.erase i1).erase i2).erase i3, p j)) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ i2⟩),
              ← Finset.add_sum_erase _ _
                (Finset.mem_erase.mpr ⟨h23.symm,
                Finset.mem_erase.mpr ⟨h13.symm, Finset.mem_univ i3⟩⟩)]
          have hrest : ∑ j ∈ ((Finset.univ.erase i1).erase i2).erase i3, p j = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hj
            exact (hother_zero j hj.2.2.1 hj.2.1 hj.1).1
          linarith [hkkt.hp_sum]
        let p0 : ℝ := q i3
        let q0 : ℝ := p i2
        have hp0_pos : 0 < p0 := hq3_pos
        have hp0_lt1 : p0 < 1 := by dsimp [p0]; linarith
        have hq0_pos : 0 < q0 := hp2_pos
        have hq0_lt1 : q0 < 1 := by dsimp [q0]; linarith
        have hqi1_eq : q i1 = (1 - p0) * (1 - q0) := by
          dsimp [p0, q0]
          calc q i1 = q i1 * (p i1 + p i2) := by rw [hp_sum12, mul_one]
            _ = q i1 * p i1 + q i2 * p i1 := by linarith [hprop]
            _ = (q i1 + q i2) * p i1 := by ring
            _ = (1 - q i3) * (1 - p i2) := by
                rw [show q i1 + q i2 = 1 - q i3 by linarith, show p i1 = 1 - p i2 by linarith]
        have hqi2_eq : q i2 = (1 - p0) * q0 := by
          dsimp [p0, q0]
          calc q i2 = q i2 * (p i1 + p i2) := by rw [hp_sum12, mul_one]
            _ = q i1 * p i2 + q i2 * p i2 := by linarith [hprop]
            _ = (q i1 + q i2) * p i2 := by ring
            _ = (1 - q i3) * p i2 := by rw [show q i1 + q i2 = 1 - q i3 by linarith]
        have hpi1_eq : p i1 = 1 - q0 := by dsimp [q0]; linarith
        let x3 : Fin 3 → ℝ := ![x i1, x i2, x i3]
        have hx3_inj : Function.Injective x3 := by
          intro a b hab
          fin_cases a <;> fin_cases b <;> dsimp [x3] at hab
          · rfl
          · exact absurd (hkkt.hx_inj hab) h12
          · exact absurd (hkkt.hx_inj hab) h13
          · exact absurd (hkkt.hx_inj hab) h12.symm
          · rfl
          · exact absurd (hkkt.hx_inj hab) h23
          · exact absurd (hkkt.hx_inj hab) h13.symm
          · exact absurd (hkkt.hx_inj hab) h23.symm
          · rfl
        have hP_eq : finiteAtomicMeasure p x = finiteAtomicMeasure ![1 - q0, q0, 0] x3 := by
          rw [finiteAtomicMeasure_def, finiteAtomicMeasure_def, Fin.sum_univ_three]
          have hs : ∑ j, ENNReal.ofReal (p j) • Measure.dirac (x j) =
              ENNReal.ofReal (p i1) • Measure.dirac (x i1) +
              (ENNReal.ofReal (p i2) • Measure.dirac (x i2) +
              (ENNReal.ofReal (p i3) • Measure.dirac (x i3) +
              ∑ j ∈ ((Finset.univ.erase i1).erase i2).erase i3,
                ENNReal.ofReal (p j) • Measure.dirac (x j))) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ i2⟩),
              ← Finset.add_sum_erase _ _
                (Finset.mem_erase.mpr ⟨h23.symm,
                Finset.mem_erase.mpr ⟨h13.symm, Finset.mem_univ i3⟩⟩)]
          have hrest : ∑ j ∈ ((Finset.univ.erase i1).erase i2).erase i3,
              ENNReal.ofReal (p j) • Measure.dirac (x j) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hj
            simp [(hother_zero j hj.2.2.1 hj.2.1 hj.1).1]
          rw [hs, hrest, hp3_z, ENNReal.ofReal_zero, zero_smul, add_zero, add_zero, hpi1_eq]
          simp [x3, q0]
        have hQ_eq : finiteAtomicMeasure q x =
            finiteAtomicMeasure ![(1 - p0) * (1 - q0), (1 - p0) * q0, p0] x3 := by
          rw [finiteAtomicMeasure_def, finiteAtomicMeasure_def, Fin.sum_univ_three]
          have hs : ∑ j, ENNReal.ofReal (q j) • Measure.dirac (x j) =
              ENNReal.ofReal (q i1) • Measure.dirac (x i1) +
              (ENNReal.ofReal (q i2) • Measure.dirac (x i2) +
              (ENNReal.ofReal (q i3) • Measure.dirac (x i3) +
              ∑ j ∈ ((Finset.univ.erase i1).erase i2).erase i3,
                ENNReal.ofReal (q j) • Measure.dirac (x j))) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ i2⟩),
              ← Finset.add_sum_erase _ _
                (Finset.mem_erase.mpr ⟨h23.symm,
                Finset.mem_erase.mpr ⟨h13.symm, Finset.mem_univ i3⟩⟩)]
          have hrest : ∑ j ∈ ((Finset.univ.erase i1).erase i2).erase i3,
              ENNReal.ofReal (q j) • Measure.dirac (x j) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hj
            simp [(hother_zero j hj.2.2.1 hj.2.1 hj.1).2]
          rw [hs, hrest, add_zero, hqi1_eq, hqi2_eq]
          simp [x3, p0, add_assoc]
        rw [hP_eq, hQ_eq] at hmem ⊢
        exact (caseD_probTvDist_eq_and_gt hσP hσQ hm_ne hp0_pos hp0_lt1 hq0_pos hq0_lt1
          hx3_inj hmem).2
      · -- Case (B): `Nq0.card = 0`, `Np0.card = 0`, so `(P, Q) ∈ discretePairSet 2`
        have hp0_emp : Np0 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hp0_ne
        have hother_zero : ∀ j, j ≠ i1 → j ≠ i2 → p j = 0 ∧ q j = 0 := by
          intro j hj1 hj2
          by_contra hnot
          have hact := hkkt.hactive j
          rcases eq_or_lt_of_le (hkkt.hp_nn j) with hpz | hp_pos
          · have : j ∈ Np0 := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpz.symm, by linarith⟩
            rw [hp0_emp] at this; simp at this
          · rcases eq_or_lt_of_le (hkkt.hq_nn j) with hqz | hq_pos
            · have : j ∈ Nq0 := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp_pos, hqz.symm⟩
              rw [hq0_emp] at this; simp at this
            · by_cases hpq : p j = q j
              · have : j ∈ Npeq := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpq, hp_pos⟩
                rw [hNpeq_emp] at this; simp at this
              · have : j ∈ Npq := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpq, hp_pos, hq_pos⟩
                rw [hNpq_eq, Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl <;> contradiction
        let x2 : Fin 2 → ℝ := ![x i1, x i2]
        let p2 : Fin 2 → ℝ := ![p i1, p i2]
        let q2 : Fin 2 → ℝ := ![q i1, q i2]
        have hp2_nn : ∀ a, 0 ≤ p2 a := fun a ↦ by fin_cases a <;> simp [p2, hkkt.hp_nn]
        have hq2_nn : ∀ a, 0 ≤ q2 a := fun a ↦ by fin_cases a <;> simp [q2, hkkt.hq_nn]
        have hp2_sum : ∑ a, p2 a = 1 := by
          simp only [Fin.sum_univ_two, p2, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hs : ∑ j, p j = p i1 + (p i2 + ∑ j ∈ (Finset.univ.erase i1).erase i2, p j) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ i2⟩)]
          have hrest : ∑ j ∈ (Finset.univ.erase i1).erase i2, p j = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            rw [Finset.mem_erase, Finset.mem_erase] at hj
            exact (hother_zero j hj.2.1 hj.1).1
          linarith [hkkt.hp_sum]
        have hq2_sum : ∑ a, q2 a = 1 := by
          simp only [Fin.sum_univ_two, q2, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hs : ∑ j, q j = q i1 + (q i2 + ∑ j ∈ (Finset.univ.erase i1).erase i2, q j) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ i2⟩)]
          have hrest : ∑ j ∈ (Finset.univ.erase i1).erase i2, q j = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            rw [Finset.mem_erase, Finset.mem_erase] at hj
            exact (hother_zero j hj.2.1 hj.1).2
          linarith [hkkt.hq_sum]
        have hP_eq : finiteAtomicMeasure p x = finiteAtomicMeasure p2 x2 := by
          rw [finiteAtomicMeasure_def, finiteAtomicMeasure_def, Fin.sum_univ_two]
          have hs : ∑ j, ENNReal.ofReal (p j) • Measure.dirac (x j) =
              ENNReal.ofReal (p i1) • Measure.dirac (x i1) +
              (ENNReal.ofReal (p i2) • Measure.dirac (x i2) +
              ∑ j ∈ (Finset.univ.erase i1).erase i2,
                ENNReal.ofReal (p j) • Measure.dirac (x j)) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ i2⟩)]
          have hrest : ∑ j ∈ (Finset.univ.erase i1).erase i2,
              ENNReal.ofReal (p j) • Measure.dirac (x j) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            rw [Finset.mem_erase, Finset.mem_erase] at hj
            simp [(hother_zero j hj.2.1 hj.1).1]
          rw [hs, hrest, add_zero]
          simp [x2, p2]
        have hQ_eq : finiteAtomicMeasure q x = finiteAtomicMeasure q2 x2 := by
          rw [finiteAtomicMeasure_def, finiteAtomicMeasure_def, Fin.sum_univ_two]
          have hs : ∑ j, ENNReal.ofReal (q j) • Measure.dirac (x j) =
              ENNReal.ofReal (q i1) • Measure.dirac (x i1) +
              (ENNReal.ofReal (q i2) • Measure.dirac (x i2) +
              ∑ j ∈ (Finset.univ.erase i1).erase i2,
                ENNReal.ofReal (q j) • Measure.dirac (x j)) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ i2⟩)]
          have hrest : ∑ j ∈ (Finset.univ.erase i1).erase i2,
              ENNReal.ofReal (q j) • Measure.dirac (x j) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            rw [Finset.mem_erase, Finset.mem_erase] at hj
            simp [(hother_zero j hj.2.1 hj.1).2]
          rw [hs, hrest, add_zero]
          simp [x2, q2]
        have hmem2 : (finiteAtomicMeasure p x, finiteAtomicMeasure q x) ∈
            discretePairSet 2 ∩ momentPairSet mP σP mQ σQ :=
          ⟨mem_discretePairSet_iff.mpr
            ⟨x2, p2, q2, hp2_nn, hp2_sum, hq2_nn, hq2_sum, hP_eq, hQ_eq⟩, hmem⟩
        exact twoPoint_probTvDist_gt_lowerBound_of_pos hσP hσQ hm_ne hmem2

/-- **One-variance-positive KKT classification (Lemma 3, lines 444–452)**:
when `σP > 0`, `σQ = 0`, `mP ≠ mQ`,
`(finiteAtomicMeasure p x, Measure.dirac mQ) ∈ momentPairSet mP σP mQ 0` with injective
`x : Fin m → ℝ`, `∃ i0, x i0 = mQ`, `0 ≤ p i` for all `i`, and a multiplier polynomial
`qPoly lam` satisfying `qPoly lam (x i) ≤ -1` at `x i = mQ` and `qPoly lam (x i) = 1`,
`qPolyDeriv lam (x i) = 0` at `x i ≠ mQ`, we have
`probTvDist (finiteAtomicMeasure p x) (Measure.dirac mQ) = a² / ((σP + 0)² + a²)`
and `(finiteAtomicMeasure p x, Measure.dirac mQ) ∈ discretePairSet 2`. -/
theorem kkt_oneVar_classification_bound {m : ℕ} {mP σP mQ : ℝ}
    {x p : Fin m → ℝ} {lam : Fin 3 → ℝ}
    (hσP : 0 < σP) (hm_ne : mP ≠ mQ)
    (hx_inj : Function.Injective x)
    (hex_mQ : ∃ i0, x i0 = mQ)
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (hmem : (finiteAtomicMeasure p x, Measure.dirac mQ) ∈ momentPairSet mP σP mQ 0)
    (h_at_mQ : ∀ i, x i = mQ → qPoly lam (x i) ≤ -1)
    (h_off_mQ : ∀ i, x i ≠ mQ → qPoly lam (x i) = 1 ∧ qPolyDeriv lam (x i) = 0) :
    probTvDist (finiteAtomicMeasure p x) (Measure.dirac mQ) =
      (mP - mQ) ^ 2 / ((σP + 0) ^ 2 + (mP - mQ) ^ 2) ∧
    (finiteAtomicMeasure p x, Measure.dirac mQ) ∈ discretePairSet 2 := by
  classical
  have hphi_ne : ∃ u, qPoly lam u ≠ 1 := by
    rcases hex_mQ with ⟨i0, hi0⟩
    exact ⟨x i0, by linarith [h_at_mQ i0 hi0]⟩
  have hm_le2 : m ≤ 2 := by
    by_contra hgt
    have hm3 : 3 ≤ m := Nat.lt_of_not_ge hgt
    let j0 : Fin m := ⟨0, by omega⟩
    let j1 : Fin m := ⟨1, by omega⟩
    let j2 : Fin m := ⟨2, by omega⟩
    have hj01 : j0 ≠ j1 := by simp [j0, j1]
    have hj02 : j0 ≠ j2 := by simp [j0, j2]
    have hj12 : j1 ≠ j2 := by simp [j1, j2]
    have hnot_two_off : ∀ a b : Fin m, a ≠ b → x a ≠ mQ → x b ≠ mQ → False := by
      intro a b hab ha hb
      obtain ⟨hva, hda⟩ := h_off_mQ a ha
      obtain ⟨hvb, _⟩ := h_off_mQ b hb
      exact qPoly_ne_of_vertex_ne_zero hphi_ne hva hda (hx_inj.ne hab.symm) hvb
    by_cases h0 : x j0 = mQ
    · exact hnot_two_off j1 j2 hj12 (fun h ↦ hj01 (hx_inj (h0.trans h.symm)))
        (fun h ↦ hj02 (hx_inj (h0.trans h.symm)))
    · by_cases h1 : x j1 = mQ
      · exact hnot_two_off j0 j2 hj02 h0 (fun h ↦ hj12 (hx_inj (h1.trans h.symm)))
      · exact hnot_two_off j0 j1 hj01 h0 h1
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m ≤ 1 := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)
    have hs1 : ∑ i, p i * x i = mP := by
      have hmP := (mem_momentPairSet_iff.mp hmem).2.2.2.2.1
      rwa [integral_finiteAtomicMeasure_real x hp_nn] at hmP
    have hvP := (mem_momentPairSet_iff.mp hmem).2.2.2.2.2.2.2.2.1
    rw [variance_finiteAtomicMeasure x hp_nn hp_sum, hs1] at hvP
    interval_cases m
    · simp at hp_sum
    · simp only [Fin.sum_univ_one] at hp_sum hs1 hvP
      rw [hp_sum, one_mul] at hs1 hvP
      rw [hs1, sub_self] at hvP
      linarith [sq_pos_of_pos hσP]
  have hm_eq2 : m = 2 := le_antisymm hm_le2 hm_ge2
  subst hm_eq2
  have hmem2 : (finiteAtomicMeasure p x, Measure.dirac mQ) ∈
      discretePairSet 2 ∩ momentPairSet mP σP mQ 0 := by
    refine ⟨?_, hmem⟩
    rcases hex_mQ with ⟨i0, hi0⟩
    rw [mem_discretePairSet_iff]
    fin_cases i0
    · dsimp at hi0
      refine ⟨x, p, ![1, 0], hp_nn, hp_sum,
        fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two], rfl, ?_⟩
      rw [finiteAtomicMeasure_def, Fin.sum_univ_two, hi0]
      simp
    · dsimp at hi0
      refine ⟨x, p, ![0, 1], hp_nn, hp_sum,
        fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two], rfl, ?_⟩
      rw [finiteAtomicMeasure_def, Fin.sum_univ_two, hi0]
      simp
  refine ⟨?_, hmem2.1⟩
  rw [mem_discretePairSet_two_inter_momentPairSet_probTvDist_eq hm_ne hmem2]
  have hv_eq : twoPointMomentDenom mP σP mQ 0 = (σP + 0) ^ 2 + (mP - mQ) ^ 2 := by
    have hv_sq := twoPointMomentDenom_sq mP σP mQ 0
    have hv_pos := twoPointMomentDenom_pos (σP := σP) (σQ := 0) hm_ne
    have hrhs_pos : 0 < (σP + 0) ^ 2 + (mP - mQ) ^ 2 := by positivity
    have hsq : twoPointMomentDenom mP σP mQ 0 ^ 2 = ((σP + 0) ^ 2 + (mP - mQ) ^ 2) ^ 2 := by
      rw [hv_sq]; ring
    nlinarith
  rw [hv_eq]

end Papers.arxiv_2212_05820
