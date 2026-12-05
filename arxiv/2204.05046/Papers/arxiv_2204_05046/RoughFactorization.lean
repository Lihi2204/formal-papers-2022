module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reuben Wheeler, "Root structures of
   polynomials with sparse exponents", arXiv:2204.05046, https://arxiv.org/abs/2204.05046.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2204_05046.FactorizationError
public import Papers.arxiv_2204_05046.RootCellCovering

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Rough Factorisation Theorems

The main rough factorisation theorem of Section 9, the introductory rough factorisation
theorem, and an unconditional non-degenerate witness for `arXiv:2204.05046`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2204_05046

open Finset Polynomial

section RoughFactorizationThm

private lemma complex_splits (p : ℂ[X]) : p.Splits := by
  simpa using IsAlgClosed.splits_domain (f := RingHom.id ℂ) p

private lemma norm_multiset_prod_complex (m : Multiset ℂ) : ‖m.prod‖ = (m.map norm).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a u ih => simp [ih]

private lemma eval_sparsePoly_eq_prod_tiers {L s : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    (hk0 : k 0 = 0) {c : Fin (L + 1) → ℂ} (hcL : c (Fin.last L) = 1)
    {z : Fin (k (Fin.last L)) → ℂ} (hz : IsRootEnumeration (sparsePoly k c) z)
    {l : Fin s → ℕ} {M_in M_sep : ℝ} (hreg : IsTierRegime k z l M_in M_sep) (t : ℂ) :
    (sparsePoly k c).eval t = ∏ j : Fin s, ∏ i ∈ tierRootIdxSet k l j, (t - z i) := by
  have hcL_ne : c (Fin.last L) ≠ 0 := by rw [hcL]; exact one_ne_zero
  have hmon : (sparsePoly k c).Monic := by
    rw [Polynomial.Monic, leadingCoeff_sparsePoly hk hcL_ne, hcL]
  have hroots : (sparsePoly k c).roots = Finset.univ.val.map z := by
    simpa [Algebra.algebraMap_self] using Polynomial.isRootEnumeration_iff.mp hz
  have hev : (sparsePoly k c).eval t = ∏ i : Fin (k (Fin.last L)), (t - z i) := by
    rw [(complex_splits _).eval_eq_prod_roots_of_monic hmon t,
      hroots, Multiset.map_map]; rfl
  rw [hev]
  have huniv : (Finset.univ : Finset (Fin (k (Fin.last L)))) =
      Finset.univ.biUnion fun j : Fin s ↦ tierRootIdxSet k l j := by
    ext i; simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff]
    exact exists_tierRootIdxSet hk0 hreg i
  conv_lhs => rw [huniv]
  exact Finset.prod_biUnion fun j₁ _ j₂ _ hne ↦ disjoint_tierRootIdxSet hk.monotone l hne

private lemma norm_eval_sparsePoly_ge_outside {L s : ℕ} (hL : 1 ≤ L) {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) (hk0 : k 0 = 0) {c : Fin (L + 1) → ℂ} (hcL : c (Fin.last L) = 1)
    {z : Fin (k (Fin.last L)) → ℂ} (hz : IsRootEnumeration (sparsePoly k c) z)
    {l : Fin s → ℕ} {M_in M_sep ε_f : ℝ} (hreg : IsTierRegime k z l M_in M_sep)
    (hsep4 : 4 * M_in ≤ M_sep) (hεf0 : 0 < ε_f) (hεf1 : ε_f < 1)
    {cells : Finset (RootCell s (k (Fin.last L)))}
    (hcell : ∀ B ∈ cells, B.rootIdxs ⊆ tierRootIdxSet k l B.tier ∧
      1 ≤ B.rootIdxs.card ∧ B.rootIdxs.card ≤ L ∧
      B.radius = seqErrParam L ε_f B.rootIdxs.card * tierRefHeight k z l B.tier ∧
      ∀ i ∈ B.rootIdxs, ‖z i - B.center‖ ≤
        (((B.rootIdxs.card : ℝ) - 1) / (B.rootIdxs.card : ℝ)) * B.radius)
    (hpart : ∀ i : Fin (k (Fin.last L)), ∃ B ∈ cells, i ∈ B.rootIdxs)
    {t : ℂ} (ht_out : t ∉ rootCovering cells) {q : Fin (s + 1)}
    (hlt_q : ∀ j : Fin s, j.1 < q.1 → ‖t‖ ≤ tierRefHeight k z l j)
    (hge_q : ∀ j : Fin s, q.1 ≤ j.1 → tierRefHeight k z l j ≤ ‖t‖) :
    (1 / (4 * M_in)) ^ k (Fin.last L) * (min 1 (seqErrParam L ε_f 1 / (L : ℝ))) ^ k (Fin.last L) *
      (∏ j : Fin s, if j.1 < q.1 then tierRefHeight k z l j ^ tierDegree k l j
        else ‖t‖ ^ tierDegree k l j) ≤ ‖(sparsePoly k c).eval t‖ := by
  let K := k (Fin.last L)
  let β := min (1 : ℝ) (seqErrParam L ε_f 1 / (L : ℝ))
  have hMin_pos : 0 < M_in := zero_lt_one.trans_le hreg.one_le_in
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hβ_pos : 0 < β := lt_min zero_lt_one (div_pos (seqErrParam_pos L hεf0 1) hL_pos)
  have hβ_le1 : β ≤ 1 := min_le_left _ _
  have h14_pos : 0 < 1 / (4 * M_in) := by positivity
  let B : Fin s → ℝ := fun j ↦
    if j.1 < q.1 then tierRefHeight k z l j ^ tierDegree k l j else ‖t‖ ^ tierDegree k l j
  have hcard_T : ∀ j : Fin s, (tierRootIdxSet k l j).card = tierDegree k l j := fun j ↦ by
    simpa [tierRoots_def] using card_tierRoots k z l j
  have hfar_hi : ∀ j : Fin s, ‖t‖ ≤ tierRefHeight k z l j / (2 * M_in) →
      (1 / (4 * M_in)) ^ tierDegree k l j * β ^ tierDegree k l j * B j ≤
        ∏ i ∈ tierRootIdxSet k l j, ‖t - z i‖ := fun j hj ↦ by
    have hB_le : B j ≤ tierRefHeight k z l j ^ tierDegree k l j := by
      dsimp [B]; split_ifs
      · exact le_rfl
      · exact pow_le_pow_left₀ (norm_nonneg t) (hj.trans (div_le_self (tierRefHeight_nonneg k z l j)
          (by linarith [hreg.one_le_in]))) _
    have hlow : (tierRefHeight k z l j / (2 * M_in)) ^ tierDegree k l j ≤
        ∏ i ∈ tierRootIdxSet k l j, ‖t - z i‖ := by
      rw [← hcard_T j, ← Finset.prod_const]
      refine Finset.prod_le_prod₀
        (fun _ _ ↦ div_nonneg (tierRefHeight_nonneg k z l j) (by positivity)) fun i hi ↦ ?_
      have hzi : tierRefHeight k z l j / M_in ≤ ‖z i‖ := by
        rw [div_le_iff₀ hMin_pos, mul_comm]; exact (hreg.within_tier j i hi).1
      have htri := norm_sub_norm_le (z i) t; rw [norm_sub_rev] at htri
      have : tierRefHeight k z l j / (2 * M_in) ≤ tierRefHeight k z l j / M_in -
          tierRefHeight k z l j / (2 * M_in) := by ring_nf; exact le_rfl
      linarith
    have hstep : (1 / (4 * M_in)) * β * tierRefHeight k z l j ≤
      tierRefHeight k z l j / (2 * M_in) := by
      have h1 : (1 / (4 * M_in)) * β ≤ 1 / (2 * M_in) :=
        (mul_le_of_le_one_right h14_pos.le hβ_le1).trans
          (one_div_le_one_div_of_le (by positivity) (by linarith))
      exact (mul_le_mul_of_nonneg_right h1 (tierRefHeight_nonneg k z l j)).trans_eq (by ring)
    have hpow := pow_le_pow_left₀ (by have := tierRefHeight_nonneg k z l j; positivity) hstep
      (tierDegree k l j)
    rw [mul_pow, mul_pow] at hpow
    exact (mul_le_mul_of_nonneg_left hB_le (by positivity)).trans (hpow.trans hlow)
  have hfar_lo : ∀ j : Fin s, 2 * tierRefHeight k z l j ≤ ‖t‖ →
      (1 / (4 * M_in)) ^ tierDegree k l j * β ^ tierDegree k l j * B j ≤
        ∏ i ∈ tierRootIdxSet k l j, ‖t - z i‖ := fun j hj ↦ by
    have hB_le : B j ≤ ‖t‖ ^ tierDegree k l j := by
      dsimp [B]; split_ifs
      · exact pow_le_pow_left₀ (tierRefHeight_nonneg k z l j)
          (by linarith [tierRefHeight_nonneg k z l j]) _
      · exact le_rfl
    have hlow : ((1 / 2 : ℝ) * ‖t‖) ^ tierDegree k l j ≤ ∏ i ∈ tierRootIdxSet k l j, ‖t - z i‖ := by
      rw [← hcard_T j, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
      have hzi : ‖z i‖ ≤ tierRefHeight k z l j := (hreg.within_tier j i hi).2
      have htri := norm_sub_norm_le t (z i); linarith
    have hstep : (1 / (4 * M_in)) * β * ‖t‖ ≤ (1 / 2 : ℝ) * ‖t‖ := by
      have h1 : (1 / (4 * M_in)) * β ≤ 1 / 2 :=
        (mul_le_of_le_one_right h14_pos.le hβ_le1).trans
          (one_div_le_one_div_of_le (by norm_num) (by linarith [hreg.one_le_in]))
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg t)
    have hpow := pow_le_pow_left₀ (by positivity) hstep (tierDegree k l j)
    rw [mul_pow, mul_pow] at hpow
    exact (mul_le_mul_of_nonneg_left hB_le (by positivity)).trans (hpow.trans hlow)
  have hprod_goal : (∀ j : Fin s, (1 / (4 * M_in)) ^ tierDegree k l j * β ^ tierDegree k l j * B j ≤
        ∏ i ∈ tierRootIdxSet k l j, ‖t - z i‖) →
      (1 / (4 * M_in)) ^ K * β ^ K * ∏ j : Fin s, B j ≤ ‖(sparsePoly k c).eval t‖ := fun hall ↦ by
    rw [eval_sparsePoly_eq_prod_tiers hk hk0 hcL hz hreg t, norm_prod]
    simp only [norm_prod]
    refine (le_of_eq ?_).trans (Finset.prod_le_prod₀ (fun j _ ↦ by
      have : 0 ≤ B j := by
        dsimp [B]; split_ifs
        · exact pow_nonneg (tierRefHeight_nonneg k z l j) _
        · exact pow_nonneg (norm_nonneg t) _
      positivity) fun j _ ↦ hall j)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.prod_pow_eq_pow_sum, sum_tierDegree_eq_last hk.monotone hk0 hreg.sum_l]
  apply hprod_goal
  by_cases hnear : ∃ r : Fin s,
      tierRefHeight k z l r / (2 * M_in) < ‖t‖ ∧ ‖t‖ < 2 * tierRefHeight k z l r
  · obtain ⟨r, hr_lo, hr_hi⟩ := hnear
    intro j; rcases lt_trichotomy j r with hjr | rfl | hrj
    · apply hfar_hi j
      have hsep_j := (mul_le_mul_of_nonneg_right hsep4 (tierRefHeight_nonneg k z l r)).trans
        (mul_tierRefHeight_le_of_lt hreg hjr)
      rw [le_div_iff₀ (by positivity)]; nlinarith [hreg.one_le_in]
    · -- `j = r`: use `t ∉ rootCovering cells`
      have hB_le : B j ≤ (2 * tierRefHeight k z l j) ^ tierDegree k l j := by
        dsimp [B]; split_ifs
        · exact pow_le_pow_left₀ (tierRefHeight_nonneg k z l j)
            (by linarith [tierRefHeight_nonneg k z l j]) _
        · exact pow_le_pow_left₀ (norm_nonneg t) hr_hi.le _
      have hlow : (β * tierRefHeight k z l j) ^ tierDegree k l j ≤
          ∏ i ∈ tierRootIdxSet k l j, ‖t - z i‖ := by
        rw [← hcard_T j, ← Finset.prod_const]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg hβ_pos.le (tierRefHeight_nonneg k z l j))
          fun i hi ↦ ?_
        obtain ⟨C, hC, hiC⟩ := hpart i
        obtain ⟨hsubC, hc1, hcL, hRC, hradC⟩ := hcell C hC
        have htier_eq : C.tier = j := by
          by_contra hne
          exact Finset.disjoint_left.mp (disjoint_tierRootIdxSet hk.monotone l hne) (hsubC hiC) hi
        have ht_far : C.radius ≤ ‖t - C.center‖ := by
          have : t ∉ C.ball := fun hm ↦ ht_out ((mem_rootCovering_iff cells t).mpr ⟨C, hC, hm⟩)
          rw [RootCell.mem_ball_iff, dist_eq_norm, not_lt] at this; exact this
        have htri : ‖t - C.center‖ - ‖z i - C.center‖ ≤ ‖t - z i‖ := by
          have := norm_sub_norm_le (t - C.center) (z i - C.center)
          rwa [show (t - C.center) - (z i - C.center) = t - z i by ring] at this
        have h1 : (1 / (C.rootIdxs.card : ℝ)) * C.radius ≤ ‖t - z i‖ := by
          have hcp : (0 : ℝ) < (C.rootIdxs.card : ℝ) := Nat.cast_pos.mpr hc1
          have hsub_eq : (1 - ((C.rootIdxs.card : ℝ) - 1) / (C.rootIdxs.card : ℝ)) * C.radius =
              (1 / (C.rootIdxs.card : ℝ)) * C.radius := by field_simp [hcp.ne']; ring
          linarith [hradC i hiC]
        have h2 : seqErrParam L ε_f 1 / (L : ℝ) ≤
            (1 / (C.rootIdxs.card : ℝ)) * seqErrParam L ε_f C.rootIdxs.card := by
          rw [div_eq_mul_inv, mul_comm, one_div]
          exact mul_le_mul (inv_anti₀ (Nat.cast_pos.mpr hc1) (by exact_mod_cast hcL))
            (seqErrParam_monotone hL hεf0 hεf1.le hc1) (seqErrParam_pos L hεf0 1).le (by positivity)
        calc β * tierRefHeight k z l j ≤ (seqErrParam L ε_f 1 / (L : ℝ)) * tierRefHeight k z l j :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (tierRefHeight_nonneg k z l j)
          _ ≤ (1 / (C.rootIdxs.card : ℝ)) * (seqErrParam L ε_f C.rootIdxs.card *
                tierRefHeight k z l j) := by
              rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h2 (tierRefHeight_nonneg k z l j)
          _ = (1 / (C.rootIdxs.card : ℝ)) * C.radius := by rw [hRC, htier_eq]
          _ ≤ ‖t - z i‖ := h1
      have h14_2 : (1 / (4 * M_in)) * β * (2 * tierRefHeight k z l j) ≤
          β * tierRefHeight k z l j := by
        have h1 : (1 / (4 * M_in)) * 2 ≤ 1 := by
          rw [show (1 / (4 * M_in)) * 2 = 1 / (2 * M_in) by ring]
          exact div_le_one_of_le₀ (by linarith [hreg.one_le_in]) (by positivity)
        calc (1 / (4 * M_in)) * β * (2 * tierRefHeight k z l j)
            = ((1 / (4 * M_in)) * 2) * (β * tierRefHeight k z l j) := by ring
          _ ≤ 1 * (β * tierRefHeight k z l j) :=
              mul_le_mul_of_nonneg_right h1 (mul_nonneg hβ_pos.le (tierRefHeight_nonneg k z l j))
          _ = β * tierRefHeight k z l j := one_mul _
      have hpow := pow_le_pow_left₀ (by have := tierRefHeight_nonneg k z l j; positivity) h14_2
        (tierDegree k l j)
      rw [mul_pow, mul_pow] at hpow
      exact (mul_le_mul_of_nonneg_left hB_le (by positivity)).trans (hpow.trans hlow)
    · apply hfar_lo j
      have hsep_j := (mul_le_mul_of_nonneg_right hsep4 (tierRefHeight_nonneg k z l j)).trans
        (mul_tierRefHeight_le_of_lt hreg hrj)
      rw [div_lt_iff₀ (by positivity)] at hr_lo; nlinarith [hreg.one_le_in]
  · push Not at hnear
    intro j
    by_cases hjq : j.1 < q.1
    · apply hfar_hi j
      by_contra hgt; push Not at hgt
      have h2 := hnear j hgt
      have h0 : tierRefHeight k z l j = 0 := by
        linarith [hlt_q j hjq, tierRefHeight_nonneg k z l j]
      rw [h0, zero_div] at hgt; linarith [hlt_q j hjq]
    · apply hfar_lo j
      have hge := hge_q j (not_lt.mp hjq)
      by_cases hgt : tierRefHeight k z l j / (2 * M_in) < ‖t‖
      · exact hnear j hgt
      · push Not at hgt
        have h0 : tierRefHeight k z l j = 0 := by
          rw [le_div_iff₀ (by positivity)] at hgt; nlinarith [hreg.one_le_in,
            tierRefHeight_nonneg k z l j]
        rw [h0, mul_zero]; exact norm_nonneg t

private lemma pow_card_le_multiset_prod {α : Type*} (s : Multiset α) (f : α → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hs : ∀ x ∈ s, r ≤ f x) : r ^ s.card ≤ (s.map f).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
    exact mul_le_mul (hs x (Multiset.mem_cons_self x t))
      (ih fun y hy ↦ hs y (Multiset.mem_cons_of_mem hy)) (pow_nonneg hr _)
      (hr.trans (hs x (Multiset.mem_cons_self x t)))

private lemma prod_filter_split_three {α : Type*} (m : Multiset α) (f : α → ℝ)
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hPQ : ∀ x ∈ m, P x → Q x)
    (hP : ∀ x ∈ m, P x → a ≤ f x) (hQ : ∀ x ∈ m, ¬ P x → Q x → b ≤ f x)
    (hR : ∀ x ∈ m, ¬ Q x → c ≤ f x) :
    a ^ (m.filter P).card * b ^ ((m.filter Q).card - (m.filter P).card) *
      c ^ (m.card - (m.filter Q).card) ≤ (m.map f).prod := by
  classical
  have hsplit1 : m = m.filter Q + m.filter (fun x ↦ ¬ Q x) := (Multiset.filter_add_not Q m).symm
  have hsplit2 : m.filter Q = m.filter P + (m.filter Q).filter (fun x ↦ ¬ P x) := by
    conv_lhs => rw [← Multiset.filter_add_not P (m.filter Q)]
    congr 1; rw [Multiset.filter_filter]
    exact Multiset.filter_congr fun x hx ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hPQ x hx h⟩⟩
  have hcm : ((m.filter Q).filter (fun x ↦ ¬ P x)).card =
    (m.filter Q).card - (m.filter P).card := by
    have := congrArg Multiset.card hsplit2; rw [Multiset.card_add] at this; omega
  have hco : (m.filter (fun x ↦ ¬ Q x)).card = m.card - (m.filter Q).card := by
    have := congrArg Multiset.card hsplit1; rw [Multiset.card_add] at this; omega
  conv_rhs => rw [hsplit1, hsplit2, Multiset.map_add, Multiset.map_add, Multiset.prod_add,
    Multiset.prod_add]
  have h1 := pow_card_le_multiset_prod (m.filter P) f ha fun x hx ↦
    hP x (Multiset.mem_filter.mp hx).1 (Multiset.mem_filter.mp hx).2
  have h2 := pow_card_le_multiset_prod ((m.filter Q).filter (fun x ↦ ¬ P x)) f hb fun x hx ↦
    hQ x (Multiset.mem_filter.mp (Multiset.mem_filter.mp hx).1).1 (Multiset.mem_filter.mp hx).2
      (Multiset.mem_filter.mp (Multiset.mem_filter.mp hx).1).2
  have h3 := pow_card_le_multiset_prod (m.filter (fun x ↦ ¬ Q x)) f hc fun x hx ↦
    hR x (Multiset.mem_filter.mp hx).1 (Multiset.mem_filter.mp hx).2
  rw [hcm] at h2; rw [hco] at h3
  exact mul_le_mul (mul_le_mul h1 h2 (pow_nonneg hb _) ((pow_nonneg ha _).trans h1)) h3
    (pow_nonneg hc _) (mul_nonneg ((pow_nonneg ha _).trans h1) ((pow_nonneg hb _).trans h2))

private lemma fin_prod_split_at {s : ℕ} (r : Fin s) (f : Fin s → ℝ) :
    (∏ j : Fin s, f j) = (∏ j ∈ Finset.univ.filter (· < r), f j) *
      (f r * ∏ j ∈ Finset.univ.filter (r < ·), f j) := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· < r),
    show Finset.univ.filter (fun j : Fin s ↦ ¬ j < r) = Finset.univ.filter (r ≤ ·) by
      ext j; simp [not_lt],
    ← Finset.mul_prod_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩),
    show (Finset.univ.filter (r ≤ ·)).erase r = Finset.univ.filter (r < ·) by
      ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h2 (Ne.symm h1), fun h ↦ ⟨ne_of_gt h, h.le⟩⟩]

private lemma fin_sum_ge_split_at {s : ℕ} (r : Fin s) (f : Fin s → ℕ) :
    f r + ∑ j ∈ Finset.univ.filter (r < ·), f j = ∑ j ∈ Finset.univ.filter (r ≤ ·), f j := by
  rw [show Finset.univ.filter (r < ·) = (Finset.univ.filter (r ≤ ·)).erase r by
      ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ ⟨ne_of_gt h, h.le⟩, fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h2 (Ne.symm h1)⟩,
    Finset.add_sum_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)]

private lemma root_mem_ball_of_cell {s K : ℕ} {B : RootCell s K} {z : Fin K → ℂ}
    (hc1 : 1 ≤ B.rootIdxs.card) (hRpos : 0 < B.radius)
    (hrad : ∀ i ∈ B.rootIdxs,
      ‖z i - B.center‖ ≤ (((B.rootIdxs.card : ℝ) - 1) / (B.rootIdxs.card : ℝ)) * B.radius)
    {i : Fin K} (hi : i ∈ B.rootIdxs) : z i ∈ B.ball := by
  rw [RootCell.mem_ball_iff, dist_eq_norm]
  have hlt1 : (((B.rootIdxs.card : ℝ) - 1) / (B.rootIdxs.card : ℝ)) < 1 :=
    (div_lt_one (Nat.cast_pos.mpr hc1)).mpr (by linarith)
  exact (hrad i hi).trans_lt (by have := mul_lt_mul_of_pos_right hlt1 hRpos; linarith)

private lemma approxFact_psi_upper {L s : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    (hk0 : k 0 = 0) {c : Fin (L + 1) → ℂ} (hcL : c (Fin.last L) = 1)
    {z : Fin (k (Fin.last L)) → ℂ} (hz : IsRootEnumeration (sparsePoly k c) z)
    {l : Fin s → ℕ} {M_in M_sep ε_f : ℝ} (hreg : IsTierRegime k z l M_in M_sep)
    (hh_pos : ∀ r : Fin s, 0 < tierRefHeight k z l r)
    {B : RootCell s (k (Fin.last L))} (hsubB : B.rootIdxs ⊆ tierRootIdxSet k l B.tier)
    (hm1 : 1 ≤ B.rootIdxs.card) (hRpos : 0 < B.radius)
    (hradB : B.radius = seqErrParam L ε_f B.rootIdxs.card * tierRefHeight k z l B.tier)
    (hrad_i : ∀ i ∈ B.rootIdxs,
      ‖z i - B.center‖ ≤ (((B.rootIdxs.card : ℝ) - 1) / (B.rootIdxs.card : ℝ)) * B.radius)
    {t : ℂ} (htu : dist t B.center = 2 * B.radius) (ht_hi : ‖t‖ ≤ 2 * tierRefHeight k z l B.tier) :
    ‖(sparsePoly k c).eval t‖ ≤
      (3 : ℝ) ^ k (Fin.last L) * (seqErrParam L ε_f B.rootIdxs.card) ^ B.rootIdxs.card *
        ((∏ j ∈ Finset.univ.filter (· < B.tier), tierRefHeight k z l j ^ tierDegree k l j) *
          tierRefHeight k z l B.tier ^
            (∑ j ∈ Finset.univ.filter (B.tier ≤ ·), tierDegree k l j)) := by
  let r := B.tier; let m := B.rootIdxs.card; let h_r := tierRefHeight k z l r
  rw [eval_sparsePoly_eq_prod_tiers hk hk0 hcL hz hreg t, norm_prod]
  simp only [norm_prod]
  have hcard_T : ∀ j : Fin s, (tierRootIdxSet k l j).card = tierDegree k l j := fun j ↦ by
    simpa [tierRoots_def] using card_tierRoots k z l j
  have hanti_h : Antitone (tierRefHeight k z l) := fun a b hab ↦
    (eq_or_lt_of_le hab).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
      (le_mul_of_one_le_left (hh_pos b).le hreg.one_le_sep).trans
        (mul_tierRefHeight_le_of_lt hreg hlt)
  have hlt_fac : ∀ j : Fin s, j < r →
      ∏ i ∈ tierRootIdxSet k l j, ‖t - z i‖ ≤
        (3 * tierRefHeight k z l j) ^ tierDegree k l j := fun j hj ↦ by
    rw [← hcard_T j, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦ ?_
    have := (norm_sub_le t (z i)).trans (add_le_add ht_hi (hreg.within_tier j i hi).2)
    linarith [hanti_h hj.le]
  have hgt_fac : ∀ j : Fin s, r < j →
      ∏ i ∈ tierRootIdxSet k l j, ‖t - z i‖ ≤ (3 * h_r) ^ tierDegree k l j := fun j hj ↦ by
    rw [← hcard_T j, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦ ?_
    have := (norm_sub_le t (z i)).trans (add_le_add ht_hi (hreg.within_tier j i hi).2)
    linarith [hanti_h hj.le]
  have hr_fac : ∏ i ∈ tierRootIdxSet k l r, ‖t - z i‖ ≤
      (3 : ℝ) ^ tierDegree k l r * (seqErrParam L ε_f m) ^ m * h_r ^ tierDegree k l r := by
    rw [← Finset.prod_sdiff hsubB]
    have hB_prod : ∏ i ∈ B.rootIdxs, ‖t - z i‖ ≤ (3 * B.radius) ^ m := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦ ?_
      have htri := dist_triangle t B.center (z i)
      rw [dist_eq_norm, dist_eq_norm, dist_comm B.center (z i), dist_eq_norm] at htri
      rw [dist_eq_norm] at htu
      have hr_i := (hrad_i i hi).trans (mul_le_of_le_one_left hRpos.le
        ((div_le_one (Nat.cast_pos.mpr hm1)).mpr (by linarith)))
      linarith
    have hrest_prod : ∏ i ∈ tierRootIdxSet k l r \ B.rootIdxs, ‖t - z i‖ ≤
        (3 * h_r) ^ (tierDegree k l r - m) := by
      rw [show tierDegree k l r - m = (tierRootIdxSet k l r \ B.rootIdxs).card by
        rw [Finset.card_sdiff_of_subset hsubB, hcard_T r], ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦ ?_
      have := (norm_sub_le t (z i)).trans
        (add_le_add ht_hi (hreg.within_tier r i (Finset.mem_sdiff.mp hi).1).2)
      linarith
    have hm_le_D : m ≤ tierDegree k l r := (Finset.card_le_card hsubB).trans_eq (hcard_T r)
    refine (mul_le_mul hrest_prod hB_prod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      (by have := hh_pos r; positivity)).trans_eq ?_
    rw [hradB, mul_pow, mul_pow, mul_pow]
    calc (3 : ℝ) ^ (tierDegree k l r - m) * h_r ^ (tierDegree k l r - m) *
          ((3 : ℝ) ^ m * (seqErrParam L ε_f m ^ m * h_r ^ m))
        = ((3 : ℝ) ^ (tierDegree k l r - m) * (3 : ℝ) ^ m) * (seqErrParam L ε_f m) ^ m *
            (h_r ^ (tierDegree k l r - m) * h_r ^ m) := by ring
      _ = (3 : ℝ) ^ tierDegree k l r * (seqErrParam L ε_f m) ^ m * h_r ^ tierDegree k l r := by
          rw [← pow_add, ← pow_add, Nat.sub_add_cancel hm_le_D]
  rw [fin_prod_split_at r]
  have hP1 : (∏ j ∈ Finset.univ.filter (· < r), ∏ i ∈ tierRootIdxSet k l j, ‖t - z i‖) ≤
      (3 : ℝ) ^ (∑ j ∈ Finset.univ.filter (· < r), tierDegree k l j) *
        ∏ j ∈ Finset.univ.filter (· < r), tierRefHeight k z l j ^ tierDegree k l j :=
    (Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      fun j hj ↦ hlt_fac j (Finset.mem_filter.mp hj).2).trans_eq
      (by simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum])
  have hP2 : (∏ j ∈ Finset.univ.filter (r < ·), ∏ i ∈ tierRootIdxSet k l j, ‖t - z i‖) ≤
      (3 : ℝ) ^ (∑ j ∈ Finset.univ.filter (r < ·), tierDegree k l j) *
        h_r ^ (∑ j ∈ Finset.univ.filter (r < ·), tierDegree k l j) :=
    (Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      fun j hj ↦ hgt_fac j (Finset.mem_filter.mp hj).2).trans_eq
      (by simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum])
  have hsum_ge := fin_sum_ge_split_at r (tierDegree k l)
  have hsum_all : (∑ j ∈ Finset.univ.filter (· < r), tierDegree k l j) +
      (tierDegree k l r + ∑ j ∈ Finset.univ.filter (r < ·), tierDegree k l j) = k (Fin.last L) := by
    rw [hsum_ge, show Finset.univ.filter (r ≤ ·) = Finset.univ.filter (fun j : Fin s ↦ ¬ j < r) by
      ext j; simp [not_lt], Finset.sum_filter_add_sum_filter_not,
      sum_tierDegree_eq_last hk.monotone hk0 hreg.sum_l]
  have hnn1 : 0 ≤ (3 : ℝ) ^ tierDegree k l r * (seqErrParam L ε_f m) ^ m * h_r ^ tierDegree k l r :=
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _).trans hr_fac
  have hnn2 : 0 ≤ (3 : ℝ) ^ (∑ j ∈ Finset.univ.filter (· < r), tierDegree k l j) *
      ∏ j ∈ Finset.univ.filter (· < r), tierRefHeight k z l j ^ tierDegree k l j :=
    (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _).trans hP1
  refine (mul_le_mul hP1 (mul_le_mul hr_fac hP2
    (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hnn1)
    (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)) hnn2).trans_eq ?_
  have h3eq : (3 : ℝ) ^ (∑ j ∈ Finset.univ.filter (· < r), tierDegree k l j) *
      ((3 : ℝ) ^ tierDegree k l r * (3 : ℝ) ^ (∑ j ∈ Finset.univ.filter (r < ·),
        tierDegree k l j)) =
      (3 : ℝ) ^ k (Fin.last L) := by rw [← pow_add, ← pow_add, hsum_all]
  have hheq : h_r ^ tierDegree k l r * h_r ^ (∑ j ∈ Finset.univ.filter (r < ·), tierDegree k l j) =
      h_r ^ (∑ j ∈ Finset.univ.filter (r ≤ ·), tierDegree k l j) := by rw [← pow_add, hsum_ge]
  calc _ = ((3 : ℝ) ^ (∑ j ∈ Finset.univ.filter (· < r), tierDegree k l j) *
        ((3 : ℝ) ^ tierDegree k l r * (3 : ℝ) ^ (∑ j ∈ Finset.univ.filter (r < ·),
          tierDegree k l j))) *
        (seqErrParam L ε_f m) ^ m *
        ((∏ j ∈ Finset.univ.filter (· < r), tierRefHeight k z l j ^ tierDegree k l j) *
          (h_r ^ tierDegree k l r * h_r ^ (∑ j ∈ Finset.univ.filter (r < ·),
            tierDegree k l j))) := by ring
    _ = _ := by rw [h3eq, hheq]

private lemma approxFact_tilde_lower {L s : ℕ} (hL : 1 ≤ L) {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) (hk0 : k 0 = 0) {c : Fin (L + 1) → ℂ} (hc0 : c 0 ≠ 0)
    (hcL : c (Fin.last L) = 1) {z : Fin (k (Fin.last L)) → ℂ}
    (hz : IsRootEnumeration (sparsePoly k c) z) (hanti : Antitone fun i ↦ ‖z i‖)
    {l : Fin s → ℕ} {M_in M_sep ε_c ε_f : ℝ} (hreg : IsTierRegime k z l M_in M_sep)
    (hsep2K : 2 * (2 : ℝ) ^ k (Fin.last L) * M_in ≤ M_sep)
    (hsep_fac : 8 * M_in * factorRootUpperConst (k (Fin.last L)) /
      factorRootLowerConst (k (Fin.last L)) M_in ≤ M_sep)
    (hc_ne : ∀ j : Fin s, c (tierCoeffIdx l j (l j)) ≠ 0)
    (hh_pos : ∀ r : Fin s, 0 < tierRefHeight k z l r)
    (hεc0 : 0 < ε_c) (hεc1 : ε_c ≤ 1) (hεf0 : 0 < ε_f) (hεf1 : ε_f < 1)
    (hδ_coarse : seqErrParam L ε_f (L + 1) ≤ min (ε_c / 3) (1 / (8 * M_in)))
    {cells : Finset (RootCell s (k (Fin.last L)))}
    (hcell_props : ∀ B ∈ cells, B.rootIdxs ⊆ tierRootIdxSet k l B.tier ∧
      1 ≤ B.rootIdxs.card ∧ B.rootIdxs.card ≤ l B.tier ∧ B.rootIdxs.card ≤ L ∧
      B.center = arithMean B.rootIdxs z ∧
      B.radius = seqErrParam L ε_f B.rootIdxs.card * tierRefHeight k z l B.tier ∧
      0 < B.radius ∧ ∀ i ∈ B.rootIdxs,
        ‖z i - B.center‖ ≤ (((B.rootIdxs.card : ℝ) - 1) / (B.rootIdxs.card : ℝ)) * B.radius)
    (hroots_in : ∀ w ∈ (roughFactorization k c l).roots, w ∈ rootCovering cells)
    (hroots_prod : (roughFactorization k c l).roots = ∑ j : Fin s, (roughFactor k c l j).roots)
    {B : RootCell s (k (Fin.last L))} (hlr_lt : l B.tier ≤ L - 1) (hmL : B.rootIdxs.card ≤ L)
    (hradB : B.radius = seqErrParam L ε_f B.rootIdxs.card * tierRefHeight k z l B.tier)
    (hm_lt : rootCountIn (roughFactor k c l B.tier) B.ball < B.rootIdxs.card)
    {t : ℂ} (htu : dist t B.center = 2 * B.radius)
    (ht_norm : tierRefHeight k z l B.tier / (2 * M_in) ≤ ‖t‖ ∧ ‖t‖ ≤ 2 * tierRefHeight k z l B.tier)
    (ht_far_other : ∀ B' ∈ cells, B' ≠ B → B'.tier = B.tier →
      (1 / 8 : ℝ) * seqErrParam L ε_f (B.rootIdxs.card + 1) * tierRefHeight k z l B.tier +
        B'.radius ≤ dist t B'.center)
    (hqT_le : rootCountIn (roughFactor k c l B.tier)
      (Metric.ball t (ε_c * tierRefHeight k z l B.tier)) ≤ l B.tier) :
    (min ((1 / 2 : ℝ) * factorRootLowerConst (k (Fin.last L)) M_in) (1 / (4 * M_in))) ^
        k (Fin.last L) * ε_c ^ k (Fin.last L) * (1 / 8 : ℝ) ^ k (Fin.last L) *
      (seqErrParam L ε_f B.rootIdxs.card) ^ (B.rootIdxs.card - 1) *
      (seqErrParam L ε_f (B.rootIdxs.card + 1)) ^ (L - 1) *
      ((∏ j ∈ Finset.univ.filter (· < B.tier), tierRefHeight k z l j ^ tierDegree k l j) *
        tierRefHeight k z l B.tier ^
          (∑ j ∈ Finset.univ.filter (B.tier ≤ ·), tierDegree k l j)) ≤
      ‖(roughFactorization k c l).eval t‖ := by
  classical
  rw [rootCountIn_eq] at hm_lt hqT_le
  simp only [Metric.mem_ball] at hqT_le
  let K := k (Fin.last L); let r := B.tier; let m := B.rootIdxs.card; let h_r :=
    tierRefHeight k z l r
  let C_hi := factorRootUpperConst K; let c_lo := factorRootLowerConst K M_in
  have hMin_pos : 0 < M_in := zero_lt_one.trans_le hreg.one_le_in
  have hc_lo_pos : 0 < c_lo := factorRootLowerConst_pos K hreg.one_le_in
  have hC_hi_ge1 : 1 ≤ C_hi := one_le_factorRootUpperConst K
  have hC_pos : 0 < C_hi := lt_of_lt_of_le zero_lt_one hC_hi_ge1
  rw [eval_roughFactorization, norm_prod]
  have heval_fac : ∀ j : Fin s, ‖(roughFactor k c l j).eval t‖ =
      ((roughFactor k c l j).roots.map fun w ↦ ‖t - w‖).prod := fun j ↦ by
    rw [(complex_splits _).eval_eq_prod_roots_of_monic
      (monic_roughFactor hk (hreg.sum_l ▸ tierPrefix_le_last l j.succ) (hc_ne j)) t,
      norm_multiset_prod_complex, Multiset.map_map]; rfl
  have hcard_fac : ∀ j : Fin s, (roughFactor k c l j).roots.card = tierDegree k l j := fun j ↦ by
    rw [(complex_splits _).natDegree_eq_card_roots.symm,
      natDegree_roughFactor hk (hreg.sum_l ▸ tierPrefix_le_last l j.succ) (hc_ne j)]
  let c0 := min ((1 / 2 : ℝ) * c_lo) (1 / (4 * M_in))
  have hc0_pos : 0 < c0 := lt_min (by positivity) (by positivity)
  have hlt_t : ∀ j : Fin s, j < r →
      (c0 * tierRefHeight k z l j) ^ tierDegree k l j ≤ ‖(roughFactor k c l j).eval t‖ :=
        fun j hj ↦ by
    rw [heval_fac j, ← hcard_fac j]
    refine pow_card_le_multiset_prod _ _ (by have := hh_pos j; positivity) fun w hw ↦ ?_
    have hlo := (factorRootSize_bounds hk hk0 hc0 hcL hz hanti hreg hsep2K j hw).1
    have hsep_j := (mul_le_mul_of_nonneg_right hsep_fac (hh_pos r).le).trans
      (mul_tierRefHeight_le_of_lt hreg hj)
    have h2h : 2 * h_r ≤ (1 / 2 : ℝ) * c_lo * tierRefHeight k z l j := by
      have hmul := mul_le_mul_of_nonneg_left hsep_j hc_lo_pos.le
      rw [show c_lo * (8 * M_in * C_hi / c_lo * h_r) = 8 * M_in * C_hi * h_r by
        field_simp [hc_lo_pos.ne']] at hmul
      nlinarith [mul_le_mul hreg.one_le_in hC_hi_ge1 zero_le_one hMin_pos.le, hh_pos r]
    have htri := norm_sub_norm_le w t; rw [norm_sub_rev] at htri
    linarith [ht_norm.2, mul_le_mul_of_nonneg_right (min_le_left _ _ : c0 ≤ _) (hh_pos j).le]
  have hgt_t : ∀ j : Fin s, r < j →
      (c0 * h_r) ^ tierDegree k l j ≤ ‖(roughFactor k c l j).eval t‖ := fun j hj ↦ by
    rw [heval_fac j, ← hcard_fac j]
    refine pow_card_le_multiset_prod _ _ (by have := hh_pos r; positivity) fun w hw ↦ ?_
    have hhi : ‖w‖ ≤ C_hi * tierRefHeight k z l j :=
      (factorRootSize_bounds hk hk0 hc0 hcL hz hanti hreg hsep2K j hw).2
    have hsep_j := (mul_le_mul_of_nonneg_right hsep_fac (hh_pos j).le).trans
      (mul_tierRefHeight_le_of_lt hreg hj)
    have hw_small : ‖w‖ ≤ h_r / (4 * M_in) := by
      have hge : 8 * M_in * C_hi ≤ 8 * M_in * C_hi / c_lo :=
        (le_div_iff₀ hc_lo_pos).mpr (mul_le_of_le_one_right (by positivity)
          (factorRootLowerConst_le_one K hreg.one_le_in))
      have h8 : 8 * M_in * (C_hi * tierRefHeight k z l j) ≤ h_r := by
        have := (mul_le_mul_of_nonneg_right hge (hh_pos j).le).trans hsep_j; linarith
      have h4 := mul_le_mul_of_nonneg_left hhi (by positivity : (0 : ℝ) ≤ 4 * M_in)
      have hnn : 0 ≤ M_in * (C_hi * tierRefHeight k z l j) := by have := hh_pos j; positivity
      rw [le_div_iff₀ (by positivity)]; linarith
    have htri := norm_sub_norm_le t w
    linarith [ht_norm.1, mul_le_mul_of_nonneg_right (min_le_right _ _ : c0 ≤ _) (hh_pos r).le,
      show h_r / (2 * M_in) - h_r / (4 * M_in) = (1 / (4 * M_in)) * h_r by ring]
  have hr_t : ε_c ^ K * (1 / 8 : ℝ) ^ K * (seqErrParam L ε_f m) ^ (m - 1) *
      (seqErrParam L ε_f (m + 1)) ^ (L - 1) * h_r ^ tierDegree k l r ≤
      ‖(roughFactor k c l r).eval t‖ := by
    rw [heval_fac r]
    let P : ℂ → Prop := fun w ↦ w ∈ B.ball
    let Q : ℂ → Prop := fun w ↦ dist w t < ε_c * h_r
    have hPQ : ∀ w ∈ (roughFactor k c l r).roots, P w → Q w := fun w _ hPw ↦ by
      dsimp [P, Q] at hPw ⊢; rw [RootCell.mem_ball_iff] at hPw
      have htri := dist_triangle w B.center t; rw [dist_comm B.center t, htu] at htri
      have h1 := (seqErrParam_monotone hL hεf0 hεf1.le (by omega : m ≤ L + 1)).trans
        (hδ_coarse.trans (min_le_left _ _))
      rw [hradB] at htri; nlinarith [hh_pos r]
    have hP_bd : ∀ w ∈ (roughFactor k c l r).roots, P w →
        seqErrParam L ε_f m * h_r ≤ ‖t - w‖ := fun w _ hPw ↦ by
      dsimp [P] at hPw; rw [RootCell.mem_ball_iff, dist_eq_norm] at hPw
      have htri := norm_sub_norm_le (t - B.center) (w - B.center)
      rw [show (t - B.center) - (w - B.center) = t - w by ring] at htri
      rw [dist_eq_norm] at htu; rw [← hradB]; linarith
    have hQ_bd : ∀ w ∈ (roughFactor k c l r).roots, ¬ P w → Q w →
        (1 / 8 : ℝ) * seqErrParam L ε_f (m + 1) * h_r ≤ ‖t - w‖ := fun w hw hnotP _ ↦ by
      have hw_all : w ∈ (roughFactorization k c l).roots := by
        rw [hroots_prod, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
        exact Multiset.mem_add.mpr (Or.inl hw)
      obtain ⟨B', hB', hwB'⟩ := (mem_rootCovering_iff cells w).mp (hroots_in w hw_all)
      have hne : B' ≠ B := fun hEq ↦ by dsimp [P] at hnotP; exact hnotP (hEq ▸ hwB')
      have htier' : B'.tier = r := by
        by_contra hne_t
        obtain ⟨hsub', hc1', _, hL', _, hR', hR'p, hrad'⟩ := hcell_props B' hB'
        obtain ⟨i', hi'⟩ := Finset.card_pos.mp hc1'
        have hR'_le : B'.radius ≤ (1 / (8 * M_in)) * tierRefHeight k z l B'.tier := by
          rw [hR']; exact mul_le_mul_of_nonneg_right
            ((seqErrParam_monotone hL hεf0 hεf1.le (by omega)).trans
              (hδ_coarse.trans (min_le_right _ _))) (hh_pos B'.tier).le
        have hzi' := hreg.within_tier B'.tier i' (hsub' hi')
        have hw_i' : ‖w - z i'‖ ≤ 2 * B'.radius := by
          rw [RootCell.mem_ball_iff, dist_eq_norm] at hwB'
          have := (hrad' i' hi').trans (mul_le_of_le_one_left hR'p.le
            ((div_le_one (Nat.cast_pos.mpr hc1')).mpr (by linarith)))
          have htri := norm_add_le (w - B'.center) (B'.center - z i')
          rw [sub_add_sub_cancel, norm_sub_rev B'.center] at htri; linarith
        obtain ⟨hw_lo, hw_hi⟩ := factorRootSize_bounds hk hk0 hc0 hcL hz hanti hreg hsep2K r hw
        rcases lt_or_gt_of_ne hne_t with hlt_t' | hgt_t'
        · have hsep_t := (mul_le_mul_of_nonneg_right hsep_fac (hh_pos r).le).trans
            (mul_tierRefHeight_le_of_lt hreg hlt_t')
          have h1 : tierRefHeight k z l B'.tier / M_in ≤ ‖z i'‖ := by
            rw [div_le_iff₀ hMin_pos, mul_comm]; exact hzi'.1
          have htri := norm_sub_norm_le (z i') w; rw [norm_sub_rev] at htri
          have hbig : tierRefHeight k z l B'.tier / (2 * M_in) ≤ ‖w‖ := by
            nlinarith [div_pos (hh_pos B'.tier) hMin_pos,
              show 2 * ((1 / (8 * M_in)) * tierRefHeight k z l B'.tier) =
                (1 / 4 : ℝ) * (tierRefHeight k z l B'.tier / M_in) by ring,
              show tierRefHeight k z l B'.tier / (2 * M_in) =
                (1 / 2 : ℝ) * (tierRefHeight k z l B'.tier / M_in) by ring]
          have hge : 8 * M_in * C_hi ≤ 8 * M_in * C_hi / c_lo :=
            (le_div_iff₀ hc_lo_pos).mpr (mul_le_of_le_one_right (by positivity)
              (factorRootLowerConst_le_one K hreg.one_le_in))
          have hC_lt : C_hi * h_r < tierRefHeight k z l B'.tier / (2 * M_in) := by
            have := (mul_le_mul_of_nonneg_right hge (hh_pos r).le).trans hsep_t
            rw [lt_div_iff₀ (by positivity)]
            nlinarith [mul_pos (mul_pos hMin_pos hC_pos) (hh_pos r)]
          linarith
        · have hsep_t := (mul_le_mul_of_nonneg_right hsep_fac (hh_pos B'.tier).le).trans
            (mul_tierRefHeight_le_of_lt hreg hgt_t')
          have htri := norm_sub_norm_le w (z i')
          have hsmall : ‖w‖ ≤ 2 * tierRefHeight k z l B'.tier := by
            have : 1 / (4 * M_in) ≤ 1 :=
              div_le_one_of_le₀ (by linarith [hreg.one_le_in]) (by positivity)
            nlinarith [hh_pos B'.tier, hzi'.2,
              show 2 * ((1 / (8 * M_in)) * tierRefHeight k z l B'.tier) =
                (1 / (4 * M_in)) * tierRefHeight k z l B'.tier by ring]
          have h1 := mul_le_mul_of_nonneg_left hsep_t hc_lo_pos.le
          rw [show c_lo * (8 * M_in * C_hi / c_lo * tierRefHeight k z l B'.tier) =
            8 * M_in * C_hi * tierRefHeight k z l B'.tier by field_simp [hc_lo_pos.ne']] at h1
          nlinarith [mul_le_mul hreg.one_le_in hC_hi_ge1 zero_le_one hMin_pos.le, hh_pos B'.tier]
      have hfar := ht_far_other B' hB' hne htier'
      rw [RootCell.mem_ball_iff] at hwB'
      have htri := dist_triangle t w B'.center
      rw [dist_comm w B'.center] at htri; rw [dist_comm] at hwB'; rw [← dist_eq_norm]; linarith
    have hR_bd : ∀ w ∈ (roughFactor k c l r).roots, ¬ Q w → ε_c * h_r ≤ ‖t - w‖ :=
      fun w _ hnotQ ↦ by rw [← dist_eq_norm, dist_comm]; exact not_lt.mp hnotQ
    have h3 := prod_filter_split_three (roughFactor k c l r).roots (fun w ↦ ‖t - w‖) P Q
      (mul_nonneg (seqErrParam_pos L hεf0 m).le (hh_pos r).le)
      (by have := seqErrParam_pos L hεf0 (m + 1); have := hh_pos r; positivity)
      (mul_nonneg hεc0.le (hh_pos r).le) hPQ hP_bd hQ_bd hR_bd
    set mT := ((roughFactor k c l r).roots.filter P).card
    set qT := ((roughFactor k c l r).roots.filter Q).card
    have hmT_le_qT : mT ≤ qT := Multiset.card_le_card (Multiset.le_iff_count.mpr fun w ↦ by
      by_cases hw : w ∈ (roughFactor k c l r).roots
      · by_cases hPw : P w
        · simp [hPw, hPQ w hw hPw]
        · simp [hPw]
      · simp only [Multiset.count_filter, Multiset.count_eq_zero.mpr hw, ite_self, le_rfl])
    have hqT_le_D : qT ≤ tierDegree k l r := by
      rw [← hcard_fac r]; exact Multiset.card_le_card (Multiset.filter_le Q _)
    have hD_le_K : tierDegree k l r ≤ K := by
      dsimp [K]; rw [tierDegree_def]; exact (Nat.sub_le _ _).trans (cumGapDeg_le_last k _)
    rw [hcard_fac r, mul_pow, mul_pow, mul_pow] at h3
    have hpow_h : h_r ^ mT * h_r ^ (qT - mT) * h_r ^ (tierDegree k l r - qT) =
        h_r ^ tierDegree k l r := by
      rw [← pow_add, ← pow_add, Nat.add_sub_of_le hmT_le_qT, Nat.add_sub_of_le hqT_le_D]
    have h_down : ε_c ^ K * (1 / 8 : ℝ) ^ K * (seqErrParam L ε_f m) ^ (m - 1) *
        (seqErrParam L ε_f (m + 1)) ^ (L - 1) ≤ (seqErrParam L ε_f m) ^ mT *
        ((1 / 8 : ℝ) * seqErrParam L ε_f (m + 1)) ^ (qT - mT) * ε_c ^ (tierDegree k l r - qT) := by
      have hεm_p := seqErrParam_pos L hεf0 m; have hεm_1 := seqErrParam_lt_one hL hεf0 hεf1 m
      have hε1_p := seqErrParam_pos L hεf0 (m + 1); have hε1_1 :=
        seqErrParam_lt_one hL hεf0 hεf1 (m + 1)
      have hc_le : ε_c ^ K ≤ ε_c ^ (tierDegree k l r - qT) :=
        pow_le_pow_of_le_one hεc0.le hεc1 (by omega)
      have h8_le : (1 / 8 : ℝ) ^ K ≤ (1 / 8 : ℝ) ^ (qT - mT) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hm_le : (seqErrParam L ε_f m) ^ (m - 1) ≤ (seqErrParam L ε_f m) ^ mT :=
        pow_le_pow_of_le_one hεm_p.le hεm_1.le (by omega)
      have hm1_le : (seqErrParam L ε_f (m + 1)) ^ (L - 1) ≤
        (seqErrParam L ε_f (m + 1)) ^ (qT - mT) :=
        pow_le_pow_of_le_one hε1_p.le hε1_1.le (by omega)
      have hmul := mul_le_mul (mul_le_mul hc_le h8_le (by positivity) (by positivity))
        (mul_le_mul hm_le hm1_le (by positivity) (by positivity)) (by positivity) (by positivity)
      rw [mul_pow]; linarith [
        show ε_c ^ (tierDegree k l r - qT) * (1 / 8 : ℝ) ^ (qT - mT) *
          ((seqErrParam L ε_f m) ^ mT * (seqErrParam L ε_f (m + 1)) ^ (qT - mT)) =
          (seqErrParam L ε_f m) ^ mT * ((1 / 8 : ℝ) ^ (qT - mT) *
          (seqErrParam L ε_f (m + 1)) ^ (qT - mT)) * ε_c ^ (tierDegree k l r - qT) by ring,
        show ε_c ^ K * (1 / 8 : ℝ) ^ K *
          ((seqErrParam L ε_f m) ^ (m - 1) * (seqErrParam L ε_f (m + 1)) ^ (L - 1)) =
          ε_c ^ K * (1 / 8 : ℝ) ^ K * (seqErrParam L ε_f m) ^ (m - 1) *
          (seqErrParam L ε_f (m + 1)) ^ (L - 1) by ring]
    exact (mul_le_mul_of_nonneg_right h_down (pow_nonneg (hh_pos r).le _)).trans
      ((le_of_eq (by rw [← hpow_h]; ring)).trans h3)
  rw [fin_prod_split_at r]
  set S_lt := ∑ j ∈ Finset.univ.filter (· < r), tierDegree k l j
  set S_gt := ∑ j ∈ Finset.univ.filter (r < ·), tierDegree k l j
  set P_lt := ∏ j ∈ Finset.univ.filter (· < r), tierRefHeight k z l j ^ tierDegree k l j
  set E_r := ε_c ^ K * (1 / 8 : ℝ) ^ K * (seqErrParam L ε_f m) ^ (m - 1) *
    (seqErrParam L ε_f (m + 1)) ^ (L - 1)
  have hP1 : c0 ^ S_lt * P_lt ≤ ∏ j ∈ Finset.univ.filter (· < r), ‖(roughFactor k c l j).eval t‖ :=
    (le_of_eq (by simp only [S_lt, P_lt, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum])).trans
      (Finset.prod_le_prod₀ (fun j _ ↦ by have := hh_pos j; positivity)
        fun j hj ↦ hlt_t j (Finset.mem_filter.mp hj).2)
  have hP2 : c0 ^ S_gt * h_r ^ S_gt ≤
      ∏ j ∈ Finset.univ.filter (r < ·), ‖(roughFactor k c l j).eval t‖ :=
    (le_of_eq (by simp only [S_gt, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum])).trans
      (Finset.prod_le_prod₀ (fun _ _ ↦ by have := hh_pos r; positivity)
        fun j hj ↦ hgt_t j (Finset.mem_filter.mp hj).2)
  have hsum_ge : tierDegree k l r + S_gt = ∑ j ∈ Finset.univ.filter (r ≤ ·), tierDegree k l j :=
    fin_sum_ge_split_at r (tierDegree k l)
  have hsum_other : S_lt + S_gt ≤ K := by
    have := sum_tierDegree_eq_last hk.monotone hk0 hreg.sum_l
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < r),
      show Finset.univ.filter (fun j : Fin s ↦ ¬ j < r) = Finset.univ.filter (r ≤ ·) by
        ext j; simp [not_lt], ← hsum_ge] at this; omega
  have hc0_pow : c0 ^ K ≤ c0 ^ (S_lt + S_gt) := pow_le_pow_of_le_one hc0_pos.le
    ((min_le_right _ _).trans (div_le_one_of_le₀ (by linarith [hreg.one_le_in]) (by positivity)))
    hsum_other
  have hnn_P2 : 0 ≤ c0 ^ S_gt * h_r ^ S_gt := by have := hh_pos r; positivity
  have hnn_Er : 0 ≤ E_r := by
    have := seqErrParam_pos L hεf0 m; have := seqErrParam_pos L hεf0 (m + 1); positivity
  have hnn_P1 : 0 ≤ P_lt := Finset.prod_nonneg fun j _ ↦ pow_nonneg (hh_pos j).le _
  have hhr_nn : 0 ≤ h_r ^ tierDegree k l r := pow_nonneg (hh_pos r).le _
  refine le_trans ?_ (mul_le_mul hP1 (mul_le_mul hr_t hP2 hnn_P2 (norm_nonneg _))
    (mul_nonneg (mul_nonneg hnn_Er hhr_nn) hnn_P2) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
  have hpow_c : c0 ^ S_lt * c0 ^ S_gt = c0 ^ (S_lt + S_gt) := (pow_add c0 S_lt S_gt).symm
  have hpow_h : h_r ^ tierDegree k l r * h_r ^ S_gt =
      h_r ^ (∑ j ∈ Finset.univ.filter (r ≤ ·), tierDegree k l j) := by rw [← pow_add, hsum_ge]
  have hstep := mul_le_mul_of_nonneg_right hc0_pow
    (mul_nonneg hnn_Er (mul_nonneg hnn_P1
      (pow_nonneg (hh_pos r).le (∑ j ∈ Finset.univ.filter (r ≤ ·), tierDegree k l j))))
  calc _ = c0 ^ K * (E_r * (P_lt * h_r ^ (∑ j ∈ Finset.univ.filter (r ≤
    ·), tierDegree k l j))) := by
        dsimp [c0, E_r, P_lt, c_lo, h_r, K, m, r]; ring
    _ ≤ c0 ^ (S_lt + S_gt) * (E_r * (P_lt * h_r ^ (∑ j ∈ Finset.univ.filter (r ≤
      ·), tierDegree k l j))) :=
        hstep
    _ = (c0 ^ S_lt * P_lt) * (E_r * h_r ^ tierDegree k l r * (c0 ^ S_gt * h_r ^ S_gt)) := by
        rw [← hpow_c, ← hpow_h]; ring

private lemma approxFact_cell_root_ge {L s : ℕ} (hL : 1 ≤ L) (hL2 : 2 ≤ L)
    {k : Fin (L + 1) → ℕ} (hk : StrictMono k) (hk0 : k 0 = 0)
    {c : Fin (L + 1) → ℂ} (hc0 : c 0 ≠ 0) (hcL : c (Fin.last L) = 1)
    {z : Fin (k (Fin.last L)) → ℂ} (hz : IsRootEnumeration (sparsePoly k c) z)
    (hanti : Antitone fun i ↦ ‖z i‖) {l : Fin s → ℕ} {M_in M_sep ε_c ε_f : ℝ}
    (hreg : IsTierRegime k z l M_in M_sep)
    (hsep2K : 2 * (2 : ℝ) ^ k (Fin.last L) * M_in ≤ M_sep)
    (hsep_fac : 8 * M_in * factorRootUpperConst (k (Fin.last L)) /
      factorRootLowerConst (k (Fin.last L)) M_in ≤ M_sep)
    (hc_ne : ∀ j : Fin s, c (tierCoeffIdx l j (l j)) ≠ 0)
    (hh_pos : ∀ r : Fin s, 0 < tierRefHeight k z l r)
    (hεc0 : 0 < ε_c) (hεc1 : ε_c ≤ 1) (hεf0 : 0 < ε_f) (hεf1 : ε_f < 1)
    (hδ_coarse : seqErrParam L ε_f (L + 1) ≤ min (ε_c / 3) (1 / (8 * M_in)))
    (hδ_18 : seqErrParam L ε_f (L + 1) ≤ 1 / (8 * (L : ℝ) + 8))
    (hδ_kill : seqErrParam L ε_f (L + 1) ≤
      (min ((1 / 2 : ℝ) * factorRootLowerConst (k (Fin.last L)) M_in) (1 / (4 * M_in))) ^
        k (Fin.last L) * ε_c ^ k (Fin.last L) * (1 / 8 : ℝ) ^ k (Fin.last L) /
        (4 * (3 : ℝ) ^ k (Fin.last L)))
    {cells : Finset (RootCell s (k (Fin.last L)))}
    (hcell_props : ∀ B ∈ cells, B.rootIdxs ⊆ tierRootIdxSet k l B.tier ∧
      1 ≤ B.rootIdxs.card ∧ B.rootIdxs.card ≤ l B.tier ∧ B.rootIdxs.card ≤ L ∧
      B.center = arithMean B.rootIdxs z ∧
      B.radius = seqErrParam L ε_f B.rootIdxs.card * tierRefHeight k z l B.tier ∧
      0 < B.radius ∧ ∀ i ∈ B.rootIdxs,
        ‖z i - B.center‖ ≤ (((B.rootIdxs.card : ℝ) - 1) / (B.rootIdxs.card : ℝ)) * B.radius)
    (hsame_sep : ∀ B₁ ∈ cells, ∀ B₂ ∈ cells, B₁ ≠ B₂ → B₁.tier = B₂.tier →
      B₂.rootIdxs.card ≤ B₁.rootIdxs.card →
      (1 / 4 : ℝ) * seqErrParam L ε_f (B₁.rootIdxs.card + 1) * tierRefHeight k z l B₁.tier +
        B₁.radius + B₂.radius ≤ dist B₁.center B₂.center)
    (hcross_sep : ∀ B₁ ∈ cells, ∀ B₂ ∈ cells, B₁ ≠ B₂ → B₁.tier < B₂.tier →
      (1 / (2 * M_in)) * tierRefHeight k z l B₁.tier + B₁.radius + B₂.radius ≤
        dist B₁.center B₂.center)
    (hout_err : ∀ t : ℂ, t ∉ rootCovering cells →
      ‖(roughFactorError k c l).eval t‖ ≤ ‖(sparsePoly k c).eval t‖)
    (hroots_in : ∀ w ∈ (roughFactorization k c l).roots, w ∈ rootCovering cells)
    (hroots_prod : (roughFactorization k c l).roots = ∑ j : Fin s, (roughFactor k c l j).roots)
    {B : RootCell s (k (Fin.last L))} (hB : B ∈ cells) (hlr_lt : l B.tier ≤ L - 1)
    (hclust_B : ∀ t : ℂ,
      rootCountIn (roughFactor k c l B.tier) (Metric.ball t (ε_c * tierRefHeight k z l B.tier)) ≤
        l B.tier) :
    B.rootIdxs.card ≤ rootCountIn (roughFactorization k c l) B.ball := by
  classical
  rw [rootCountIn_eq]
  let K := k (Fin.last L)
  have hMin_pos : 0 < M_in := zero_lt_one.trans_le hreg.one_le_in
  obtain ⟨hsubB, hm1, hml, hmL, hcenB, hradB, hRpos, hrad_i⟩ := hcell_props B hB
  set r := B.tier; set m := B.rootIdxs.card; set h_r := tierRefHeight k z l r
  have hge_r : ((roughFactor k c l r).roots.filter (· ∈ B.ball)).card ≤
      ((roughFactorization k c l).roots.filter (· ∈ B.ball)).card := by
    rw [hroots_prod, ← Finset.add_sum_erase _ _ (Finset.mem_univ r), Multiset.filter_add,
      Multiset.card_add]; exact Nat.le_add_right _ _
  refine le_trans ?_ hge_r
  by_contra hlt_m; push Not at hlt_m
  let t : ℂ := B.center + (2 * B.radius : ℂ)
  have htu : dist t B.center = 2 * B.radius := by
    rw [dist_eq_norm]; simp only [t, add_sub_cancel_left, Complex.norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hRpos.le]
  have hstep_m : seqErrParam L ε_f m ≤ (1 / 8 : ℝ) * seqErrParam L ε_f (m + 1) := by
    have hdiv := (seqErrParam_div_succ_le hL2 hεf0 hεf1 hmL).trans hδ_18
    have hL2r : (2 : ℝ) ≤ L := by exact_mod_cast hL2
    have h18 : (1 : ℝ) / (8 * (L : ℝ) + 8) ≤ 1 / 8 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact (div_le_iff₀ (seqErrParam_pos L hεf0 (m + 1))).mp (hdiv.trans h18)
  have ht_far_other : ∀ B' ∈ cells, B' ≠ B → B'.tier = r →
      (1 / 8 : ℝ) * seqErrParam L ε_f (m + 1) * h_r + B'.radius ≤ dist t B'.center := by
    intro B' hB' hne htier'
    have hdist_u : (1 / 4 : ℝ) * seqErrParam L ε_f (m + 1) * h_r + B.radius + B'.radius ≤
        dist B.center B'.center := by
      rcases le_total B'.rootIdxs.card m with hle | hle
      · exact hsame_sep B hB B' hB' hne.symm htier'.symm hle
      · have h1 := hsame_sep B' hB' B hB hne htier' hle
        rw [dist_comm, htier'] at h1
        have := seqErrParam_monotone hL hεf0 hεf1.le (Nat.add_le_add_right hle 1)
        nlinarith [hh_pos r]
    have htri := dist_triangle B.center t B'.center
    rw [dist_comm B.center t, htu] at htri
    rw [hradB] at hdist_u htri; nlinarith [hh_pos r]
  have hR_tiny : B.radius ≤ (1 / (8 * M_in)) * h_r := by
    rw [hradB]
    exact mul_le_mul_of_nonneg_right
      ((seqErrParam_monotone hL hεf0 hεf1.le (by omega : m ≤ L + 1)).trans
        (hδ_coarse.trans (min_le_right _ _))) (hh_pos r).le
  have ht_norm : h_r / (2 * M_in) ≤ ‖t‖ ∧ ‖t‖ ≤ 2 * h_r := by
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hm1
    have hzi_lo : h_r / M_in ≤ ‖z i₀‖ := by
      rw [div_le_iff₀ hMin_pos, mul_comm]; exact (hreg.within_tier r i₀ (hsubB hi₀)).1
    have hzi_hi : ‖z i₀‖ ≤ h_r := (hreg.within_tier r i₀ (hsubB hi₀)).2
    have hr_i₀ : ‖z i₀ - B.center‖ ≤ B.radius :=
      (hrad_i i₀ hi₀).trans (mul_le_of_le_one_left hRpos.le
        ((div_le_one (Nat.cast_pos.mpr hm1)).mpr (by linarith)))
    have ht_z : ‖t - z i₀‖ ≤ 3 * B.radius := by
      have := dist_triangle t B.center (z i₀)
      rw [dist_eq_norm, dist_eq_norm, dist_comm B.center (z i₀), dist_eq_norm] at this
      rw [dist_eq_norm] at htu; linarith
    have htri1 := norm_sub_norm_le (z i₀) t; rw [norm_sub_rev] at htri1
    have htri2 := norm_sub_norm_le t (z i₀)
    have h1 : 3 * ((1 / (8 * M_in)) * h_r) ≤ h_r / (2 * M_in) := by
      rw [show 3 * ((1 / (8 * M_in)) * h_r) = (3 / 8 : ℝ) * (h_r / M_in) by ring,
        show h_r / (2 * M_in) = (1 / 2 : ℝ) * (h_r / M_in) by ring]
      nlinarith [div_pos (hh_pos r) hMin_pos]
    have h2 : 3 * ((1 / (8 * M_in)) * h_r) ≤ h_r :=
      h1.trans (div_le_self (hh_pos r).le (by linarith [hreg.one_le_in]))
    have hhalf : h_r / M_in = 2 * (h_r / (2 * M_in)) := by ring
    exact ⟨by linarith, by linarith⟩
  have ht_out : t ∉ rootCovering cells := fun hmem ↦ by
    obtain ⟨B', hB', htB'⟩ := (mem_rootCovering_iff cells t).mp hmem
    rw [RootCell.mem_ball_iff] at htB'
    by_cases hEq : B' = B
    · subst hEq; linarith
    · rcases lt_trichotomy B'.tier r with hlt | heq | hgt
      · have hsep' := hcross_sep B' hB' B hB hEq hlt
        have htri := dist_triangle B'.center t B.center
        rw [dist_comm B'.center t, htu] at htri
        have hR_le : B.radius ≤ (1 / (8 * M_in)) * tierRefHeight k z l B'.tier :=
          hR_tiny.trans (mul_le_mul_of_nonneg_left
            ((le_mul_of_one_le_left (hh_pos r).le hreg.one_le_sep).trans
              (mul_tierRefHeight_le_of_lt hreg hlt)) (by positivity))
        have hdiv_r : 2 * ((1 / (8 * M_in)) * tierRefHeight k z l B'.tier) ≤
            (1 / (2 * M_in)) * tierRefHeight k z l B'.tier := by
          have := div_pos (hh_pos B'.tier) hMin_pos
          nlinarith [show 2 * ((1 / (8 * M_in)) * tierRefHeight k z l B'.tier) =
              (1 / 4 : ℝ) * (tierRefHeight k z l B'.tier / M_in) by ring,
            show (1 / (2 * M_in)) * tierRefHeight k z l B'.tier =
              (1 / 2 : ℝ) * (tierRefHeight k z l B'.tier / M_in) by ring]
        linarith
      · have hfar := ht_far_other B' hB' hEq heq
        have hpos' : 0 < (1 / 8 : ℝ) * seqErrParam L ε_f (m + 1) * h_r :=
          mul_pos (mul_pos (by norm_num) (seqErrParam_pos L hεf0 _)) (hh_pos r)
        linarith
      · have hsep' := hcross_sep B hB B' hB' (Ne.symm hEq) hgt
        have htri := dist_triangle B.center t B'.center
        rw [dist_comm B.center t, htu] at htri
        have h1 : B.radius < (1 / (2 * M_in)) * h_r := by
          have := div_pos (hh_pos r) hMin_pos
          nlinarith [hR_tiny, show (1 / (8 * M_in)) * h_r = (1 / 8 : ℝ) * (h_r / M_in) by ring,
            show (1 / (2 * M_in)) * h_r = (1 / 2 : ℝ) * (h_r / M_in) by ring]
        linarith
  let C_lo_tot := (min ((1 / 2 : ℝ) * factorRootLowerConst K M_in) (1 / (4 * M_in))) ^ K
  let H_r := (∏ j ∈ Finset.univ.filter (· < r), tierRefHeight k z l j ^ tierDegree k l j) *
    h_r ^ (∑ j ∈ Finset.univ.filter (r ≤ ·), tierDegree k l j)
  have hH_pos : 0 < H_r := mul_pos (Finset.prod_pos fun j _ ↦ pow_pos (hh_pos j) _)
    (pow_pos (hh_pos r) _)
  have hpsi_upper := approxFact_psi_upper hk hk0 hcL hz hreg hh_pos hsubB hm1 hRpos hradB hrad_i
    htu ht_norm.2
  have htilde_lower := approxFact_tilde_lower hL hk hk0 hc0 hcL hz hanti hreg hsep2K hsep_fac
    hc_ne hh_pos hεc0 hεc1 hεf0 hεf1 hδ_coarse hcell_props hroots_in hroots_prod hlr_lt hmL
    hradB (by rw [rootCountIn_eq]; exact hlt_m) htu ht_norm ht_far_other (hclust_B t)
  have htilde_up : ‖(roughFactorization k c l).eval t‖ ≤ 2 * ‖(sparsePoly k c).eval t‖ := by
    have herr := hout_err t ht_out; rw [eval_roughFactorError] at herr
    have htri := norm_add_le ((sparsePoly k c).eval t) ((roughFactorError k c l).eval t)
    rw [eval_roughFactorError, add_sub_cancel] at htri; linarith
  have hcomb := htilde_lower.trans
    (htilde_up.trans (mul_le_mul_of_nonneg_left hpsi_upper (by norm_num)))
  have hε_eq : (seqErrParam L ε_f m) ^ m = (seqErrParam L ε_f m) ^ (m - 1) *
      (seqErrParam L ε_f (m + 1)) ^ (L - 1) * seqErrParam L ε_f (m + 1) := by
    have hp1 : (seqErrParam L ε_f m) ^ (m - 1) * seqErrParam L ε_f m =
      (seqErrParam L ε_f m) ^ m := by
      rw [← pow_succ, Nat.sub_add_cancel hm1]
    have hp2 : (seqErrParam L ε_f (m + 1)) ^ (L - 1) * seqErrParam L ε_f (m + 1) =
        seqErrParam L ε_f m := by
      rw [← pow_succ, Nat.sub_add_cancel hL, seqErrParam_succ_pow hL hεf0.le m]
    rw [← hp1, ← hp2]; ring
  rw [hε_eq] at hcomb
  have hfac_pos : 0 < (seqErrParam L ε_f m) ^ (m - 1) * (seqErrParam L ε_f (m +
    1)) ^ (L - 1) * H_r := by
    have := seqErrParam_pos L hεf0 m; have := seqErrParam_pos L hεf0 (m + 1); positivity
  have hcancel : C_lo_tot * ε_c ^ K * (1 / 8 : ℝ) ^ K ≤
    2 * (3 : ℝ) ^ K * seqErrParam L ε_f (m + 1) :=
    le_of_mul_le_mul_right (by linarith) hfac_pos
  have hδ_le := (seqErrParam_monotone hL hεf0 hεf1.le (by omega : m + 1 ≤ L + 1)).trans hδ_kill
  have hClo_pos : 0 < C_lo_tot := by
    have := factorRootLowerConst_pos K hreg.one_le_in
    have : 0 < min ((1 / 2 : ℝ) * factorRootLowerConst K M_in) (1 / (4 * M_in)) :=
      lt_min (by positivity) (by positivity)
    positivity
  have h3K_pos : (0 : ℝ) < (3 : ℝ) ^ K := by positivity
  have h1 := mul_le_mul_of_nonneg_left hδ_le (by positivity : (0 : ℝ) ≤ 2 * (3 : ℝ) ^ K)
  rw [show 2 * (3 : ℝ) ^ K * (C_lo_tot * ε_c ^ K * (1 / 8 : ℝ) ^ K / (4 * (3 : ℝ) ^ K)) =
    (1 / 2 : ℝ) * (C_lo_tot * ε_c ^ K * (1 / 8 : ℝ) ^ K) by field_simp [h3K_pos.ne']; ring] at h1
  have : 0 < C_lo_tot * ε_c ^ K * (1 / 8 : ℝ) ^ K := by positivity
  linarith

/-- Rough factorisation theorem: given `M_in ≥ 1` and any target relative error `η ∈ (0, 1)`,
there exist `M_sep_min ≥ 1`, `ε_c > 0`, and `ε_f ∈ (0, 1)` such that in every `IsTierRegime` with
`M_sep ≥ M_sep_min`:
(1) `roughFactorization k c l` is monic of degree `k_L`, with each factor `roughFactor k c l j`
monic of degree `tierDegree k l j` whose roots are comparable to `tierRefHeight k z l j` and
separated across tiers;
(2) there exists a finite strongly separated cell covering `cells` (connected components = open
balls `B.ball`, each containing `1 ≤ m ≤ l B.tier ≤ L` roots of `sparsePoly k c` and radius
`≤ ε_c * ‖z i‖`);
(3) outside `rootCovering cells`, `‖(roughFactorError k c l).eval t‖ ≤ η ‖(sparsePoly k c).eval t‖`
and every root of `roughFactorization k c l` lies in `rootCovering cells`;
(4) every cell `B ∈ cells` contains the exact same number `m = B.rootIdxs.card` of roots of
`sparsePoly k c` and of `roughFactorization k c l` (counted with multiplicity). -/
theorem approxFact {L : ℕ} (hL : 1 ≤ L) {k : Fin (L + 1) → ℕ} (hk : StrictMono k) (hk0 : k 0 = 0)
    {M_in S_cell η : ℝ} (hMin : 1 ≤ M_in) (hScell : 1 ≤ S_cell) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ M_sep_min ≥ 1, ∃ ε_c > 0, ε_c ≤ η ∧ ∃ ε_f > 0, ε_f < 1 ∧
      ∀ {c : Fin (L + 1) → ℂ}, c 0 ≠ 0 → c (Fin.last L) = 1 →
        ∀ {z : Fin (k (Fin.last L)) → ℂ},
          IsRootEnumeration (sparsePoly k c) z → Antitone (fun i ↦ ‖z i‖) →
          ∀ {s : ℕ} {l : Fin s → ℕ} {M_sep : ℝ},
            IsTierRegime k z l M_in M_sep → M_sep_min ≤ M_sep →
            (roughFactorization k c l).Monic ∧
            (roughFactorization k c l).natDegree = k (Fin.last L) ∧
            (∀ j : Fin s, (roughFactor k c l j).Monic ∧
              (roughFactor k c l j).natDegree = tierDegree k l j ∧
              ∀ w ∈ (roughFactor k c l j).roots,
                factorRootLowerConst (k (Fin.last L)) M_in * tierRefHeight k z l j ≤ ‖w‖ ∧
                ‖w‖ ≤ factorRootUpperConst (k (Fin.last L)) * tierRefHeight k z l j) ∧
            (∀ j₁ j₂ : Fin s, j₁ < j₂ →
              ∀ w₁ ∈ (roughFactor k c l j₁).roots, ∀ w₂ ∈ (roughFactor k c l j₂).roots,
                (M_sep * factorRootLowerConst (k (Fin.last L)) M_in /
                  factorRootUpperConst (k (Fin.last L))) * ‖w₂‖ ≤ ‖w₁‖) ∧
            ∃ cells : Finset (RootCell s (k (Fin.last L))),
              (∀ B ∈ cells, B.rootIdxs ⊆ tierRootIdxSet k l B.tier ∧
                1 ≤ B.rootIdxs.card ∧ B.rootIdxs.card ≤ l B.tier ∧ B.rootIdxs.card ≤ L ∧
                B.center = arithMean B.rootIdxs z ∧
                B.radius = seqErrParam L ε_f B.rootIdxs.card * tierRefHeight k z l B.tier ∧
                0 < B.radius ∧
                (∀ i ∈ B.rootIdxs, B.radius ≤ ε_c * ‖z i‖)) ∧
              (∀ i : Fin (k (Fin.last L)), ∃! B ∈ cells, i ∈ B.rootIdxs) ∧
              (∀ B₁ ∈ cells, ∀ B₂ ∈ cells, B₁ ≠ B₂ → B₁.tier = B₂.tier →
                B₂.rootIdxs.card ≤ B₁.rootIdxs.card →
                (1 / 4 : ℝ) * seqErrParam L ε_f (B₁.rootIdxs.card + 1) *
                  tierRefHeight k z l B₁.tier + B₁.radius + B₂.radius ≤
                  dist B₁.center B₂.center) ∧
              (∀ B₁ ∈ cells, ∀ B₂ ∈ cells, B₁ ≠ B₂ →
                S_cell * max (2 * B₁.radius) (2 * B₂.radius) + B₁.radius + B₂.radius ≤
                  dist B₁.center B₂.center) ∧
              (∀ B₁ ∈ cells, ∀ B₂ ∈ cells, B₁ ≠ B₂ → Disjoint B₁.ball B₂.ball) ∧
              (∀ B ∈ cells, ∀ x ∈ B.ball,
                connectedComponentIn (rootCovering cells) x = B.ball) ∧
              (∀ t : ℂ, t ∉ rootCovering cells →
                ‖(roughFactorError k c l).eval t‖ ≤ η * ‖(sparsePoly k c).eval t‖) ∧
              (∀ w ∈ (roughFactorization k c l).roots, w ∈ rootCovering cells) ∧
              (∀ B ∈ cells,
                rootCountIn (sparsePoly k c) B.ball = B.rootIdxs.card ∧
                rootCountIn (roughFactorization k c l) B.ball = B.rootIdxs.card) := by
  classical
  let K := k (Fin.last L)
  obtain ⟨M_clust, hMc1, ε_orig, hεo_pos, hclust_orig⟩ := tierStrucGivenRegime hL hk hk0 hMin
  obtain ⟨ε_tilde, hεt_pos, hclust_tilde⟩ := roughFactor_ball_card_le hL hk hk0 hMin
  let C_hi := factorRootUpperConst K; let c_lo := factorRootLowerConst K M_in
  have hc_lo_pos : 0 < c_lo := factorRootLowerConst_pos K hMin
  have hC_hi_ge1 : 1 ≤ C_hi := one_le_factorRootUpperConst K
  have hMin_pos : 0 < M_in := zero_lt_one.trans_le hMin
  have hScell_pos : 0 < S_cell := zero_lt_one.trans_le hScell
  let ε_c := min (min (ε_orig / M_in) ε_tilde) η
  have hεc_pos : 0 < ε_c := lt_min (lt_min (div_pos hεo_pos hMin_pos) hεt_pos) hη0
  have hεc_leη : ε_c ≤ η := min_le_right _ _
  have hεc_le1 : ε_c ≤ 1 := hεc_leη.trans hη1.le
  let C_lo_tot := (min ((1 / 2 : ℝ) * c_lo) (1 / (4 * M_in))) ^ K
  have hClo_pos : 0 < C_lo_tot := by
    have : 0 < min ((1 / 2 : ℝ) * c_lo) (1 / (4 * M_in)) := lt_min (by positivity) (by positivity)
    positivity
  let δ_sep_cell := min (1 / (8 * S_cell * M_in)) (ε_c / (4 * S_cell + 4))
  have hδ_sc_pos : 0 < δ_sep_cell := lt_min (by positivity) (by positivity)
  let δ := min (min (min (min (ε_c / (4 * M_in)) (1 / (8 * M_in))) (1 / (8 * (L : ℝ) + 8)))
    (C_lo_tot * ε_c ^ K * (1 / 8 : ℝ) ^ K / (4 * (3 : ℝ) ^ K))) δ_sep_cell
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (lt_min (lt_min (by positivity) (by positivity)) (by positivity))
      (by positivity)) hδ_sc_pos
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt
    ((min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
    (by rw [div_lt_one (by positivity)]; linarith)
  let ε_f := δ ^ (L ^ (L + 1))
  have hεf0 : 0 < ε_f := pow_pos hδ_pos _
  have hεf1 : ε_f < 1 := pow_lt_one₀ hδ_pos.le hδ_lt1 (pow_ne_zero _ (by omega))
  have hε_L1 : seqErrParam L ε_f (L + 1) = δ := by
    dsimp [ε_f]; rw [seqErrParam_of_pow hL hδ_pos.le le_rfl, Nat.sub_self, pow_zero, pow_one]
  let β := min (1 : ℝ) (seqErrParam L ε_f 1 / (L : ℝ))
  have hβ_pos : 0 < β :=
    lt_min zero_lt_one (div_pos (seqErrParam_pos L hεf0 1) (Nat.cast_pos.mpr hL))
  let M_sep_min :=
    max (max (max M_clust (2 * (2 : ℝ) ^ K * M_in)) (max (8 * M_in) (8 * M_in * C_hi / c_lo)))
    (factErrConst L K / (η * (1 / (4 * M_in)) ^ K * β ^ K))
  have hM1 : 1 ≤ M_sep_min :=
    hMc1.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨M_sep_min, hM1, ε_c, hεc_pos, hεc_leη, ε_f, hεf0, hεf1,
    fun {c} hc0 hcL {z} hz hanti {s} {l} {M_sep} hreg hMsep ↦ ?_⟩
  have hcL_ne : c (Fin.last L) ≠ 0 := by rw [hcL]; exact one_ne_zero
  have hsep_clust : M_clust ≤ M_sep :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hMsep
  have hsep2K : 2 * (2 : ℝ) ^ K * M_in ≤ M_sep :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hMsep
  have hsep8 : 8 * M_in ≤ M_sep :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hMsep
  have hsep_fac : 8 * M_in * C_hi / c_lo ≤ M_sep :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hMsep
  have hsep_err : factErrConst L K / (η * (1 / (4 * M_in)) ^ K * β ^ K) ≤ M_sep :=
    (le_max_right _ _).trans hMsep
  have hc_ne : ∀ j : Fin s, c (tierCoeffIdx l j (l j)) ≠ 0 :=
    fun j ↦ (norm_tierPivot_bounds hk hk0 hc0 hcL hz hanti hreg hsep2K j).2.2
  have hh_pos : ∀ r : Fin s, 0 < tierRefHeight k z l r := fun r ↦ by
    rw [tierRefHeight_def]
    have := hreg.l_pos r; have := hreg.sum_l ▸ tierPrefix_le_last l r.succ
    rw [tierPrefix_succ] at this
    exact refHeight_pos hk hk0 hc0 hz (Nat.succ_pos _) (by omega)
  have hclust_tier : ∀ r : Fin s, ∀ i₀ ∈ tierRootIdxSet k l r,
      ((tierRootIdxSet k l r).filter fun i ↦
        dist (z i) (z i₀) < ε_c * tierRefHeight k z l r).card ≤ l r := fun r i₀ hi₀ ↦ by
    have h1 := (hclust_orig hc0 hcL_ne hz hanti hreg hsep_clust).2.2 r i₀ hi₀
    refine (Finset.card_le_card fun i hi ↦ ?_).trans h1
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    have hd := (Finset.mem_filter.mp hi).2
    have hε_le : ε_c * tierRefHeight k z l r ≤ ε_orig * ‖z i₀‖ := by
      have hε1 : ε_c ≤ ε_orig / M_in := ((min_le_left _ _).trans (min_le_left _ _))
      have hzi := (hreg.within_tier r i₀ hi₀).1
      calc ε_c * tierRefHeight k z l r ≤ (ε_orig / M_in) * (M_in * ‖z i₀‖) :=
            mul_le_mul hε1 hzi (hh_pos r).le (div_nonneg hεo_pos.le hMin_pos.le)
        _ = ε_orig * ‖z i₀‖ := by field_simp [hMin_pos.ne']
    exact hd.trans_le hε_le
  have hδ_coarse : seqErrParam L ε_f (L + 1) ≤ min (ε_c / 3) (1 / (8 * M_in)) := by
    rw [hε_L1]
    refine le_min ?_
      ((min_le_left _ _).trans ((min_le_left _ _).trans
        ((min_le_left _ _).trans (min_le_right _ _))))
    refine ((min_le_left _ _).trans ((min_le_left _ _).trans
      ((min_le_left _ _).trans (min_le_left _ _)))).trans ?_
    exact div_le_div_of_nonneg_left hεc_pos.le (by norm_num) (by linarith)
  have hδ_sep : 2 ≤ L → seqErrParam L ε_f (L + 1) ≤ 1 / (4 * (L : ℝ) + 4) := fun _ ↦ by
    rw [hε_L1]
    refine ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))).trans ?_
    exact one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) L])
  obtain ⟨cells, hcell_props, hpart, hsame_sep, hcross_sep, hdisj, hcomp⟩ :=
    rootCellCovering hL hk0 hreg hsep8 hh_pos hεc_pos hεf0 hεf1 hδ_coarse hδ_sep hclust_tier
  have hstrong_sep := cell_strong_separation_of_covering hL hreg hh_pos hεc_pos hεf0 hεf1 hScell
    (by rw [hε_L1]; exact (min_le_right _ _).trans (min_le_left _ _))
    (by rw [hε_L1]; exact (min_le_right _ _).trans (min_le_right _ _))
    hclust_tier hcell_props hpart hsame_sep hcross_sep
  have hout_err : ∀ t : ℂ, t ∉ rootCovering cells →
      ‖(roughFactorError k c l).eval t‖ ≤ η * ‖(sparsePoly k c).eval t‖ := fun t ht_out ↦ by
    obtain ⟨q, hlt_q, hge_q, herr⟩ :=
      norm_eval_roughFactorError_le_master hk hk0 hc0 hcL hz hanti hreg hsep2K t
    have hpsi := norm_eval_sparsePoly_ge_outside hL hk hk0 hcL hz hreg (by linarith) hεf0 hεf1
      (fun B hB ↦ by
        obtain ⟨h1, h2, _, h3, _, h4, _, h5⟩ := hcell_props B hB
        exact ⟨h1, h2, h3, h4, h5⟩)
      (fun i ↦ let ⟨B, hB, _⟩ := hpart i; ⟨B, hB⟩) ht_out hlt_q hge_q
    have hMsep_pos : 0 < M_sep := zero_lt_one.trans_le hreg.one_le_sep
    have hcoef : factErrConst L K / M_sep ≤ η * ((1 / (4 * M_in)) ^ K * β ^ K) := by
      have hden_pos : 0 < η * (1 / (4 * M_in)) ^ K * β ^ K := by positivity
      rw [div_le_iff₀ hden_pos] at hsep_err
      rw [div_le_iff₀ hMsep_pos]; linarith
    let Pq : ℝ := ∏ j : Fin s,
      if j.1 < q.1 then tierRefHeight k z l j ^ tierDegree k l j else ‖t‖ ^ tierDegree k l j
    have hprod_nn : 0 ≤ Pq := Finset.prod_nonneg fun j _ ↦ by
      split_ifs
      · exact pow_nonneg (tierRefHeight_nonneg k z l j) _
      · exact pow_nonneg (norm_nonneg t) _
    calc ‖(roughFactorError k c l).eval t‖
        ≤ (factErrConst L K / M_sep) * Pq := herr
      _ ≤ (η * ((1 / (4 * M_in)) ^ K * β ^ K)) * Pq := mul_le_mul_of_nonneg_right hcoef hprod_nn
      _ = η * ((1 / (4 * M_in)) ^ K * β ^ K * Pq) := by ring
      _ ≤ η * ‖(sparsePoly k c).eval t‖ := mul_le_mul_of_nonneg_left hpsi hη0.le
  have hroots_in : ∀ w ∈ (roughFactorization k c l).roots, w ∈ rootCovering cells := fun w hw ↦ by
    by_contra hnot
    have hev0 : (roughFactorization k c l).eval w = 0 :=
      (Polynomial.mem_roots (monic_roughFactorization hk hreg.sum_l hc_ne).ne_zero).mp hw
    have herr := hout_err w hnot
    rw [eval_roughFactorError, hev0, zero_sub, norm_neg] at herr
    have hpsi0 : (sparsePoly k c).eval w = 0 :=
      norm_eq_zero.mp (by nlinarith [norm_nonneg ((sparsePoly k c).eval w)])
    have hmem_psi : w ∈ (sparsePoly k c).roots :=
      (Polynomial.mem_roots (sparsePoly_ne_zero hk hcL_ne)).mpr hpsi0
    have hroots_psi : (sparsePoly k c).roots = Finset.univ.val.map z := by
      simpa [Algebra.algebraMap_self] using Polynomial.isRootEnumeration_iff.mp hz
    rw [hroots_psi] at hmem_psi
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hmem_psi
    obtain ⟨B, ⟨hB, hiB⟩, _⟩ := hpart i
    obtain ⟨_, hc1, _, _, _, _, hRpos, hrad⟩ := hcell_props B hB
    exact hnot ((mem_rootCovering_iff cells (z i)).mpr
      ⟨B, hB, root_mem_ball_of_cell hc1 hRpos hrad hiB⟩)
  have hpsi_card : ∀ B ∈ cells, ((sparsePoly k c).roots.filter (· ∈ B.ball)).card =
    B.rootIdxs.card := by
    intro B hB
    have hroots_psi : (sparsePoly k c).roots = Finset.univ.val.map z := by
      simpa [Algebra.algebraMap_self] using Polynomial.isRootEnumeration_iff.mp hz
    rw [hroots_psi, Multiset.filter_map, Multiset.card_map]
    change (Finset.univ.filter fun i ↦ z i ∈ B.ball).card = B.rootIdxs.card
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor
    · intro hi_ball
      obtain ⟨B', ⟨hB', hiB'⟩, _⟩ := hpart i
      obtain ⟨_, hc1, _, _, _, _, hRpos, hrad⟩ := hcell_props B' hB'
      have hBeq : B' = B := by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj B' hB' B hB hne)
          (root_mem_ball_of_cell hc1 hRpos hrad hiB') hi_ball
      exact hBeq ▸ hiB'
    · intro hiB
      obtain ⟨_, hc1, _, _, _, _, hRpos, hrad⟩ := hcell_props B hB
      exact root_mem_ball_of_cell hc1 hRpos hrad hiB
  have htilde_card : ∀ B ∈ cells,
      ((roughFactorization k c l).roots.filter (· ∈ B.ball)).card = B.rootIdxs.card := by
    rcases eq_or_lt_of_le hreg.s_pos with hs1 | hs2
    · subst hs1
      have hl0 : l 0 = L := by simpa using hreg.sum_l
      rw [roughFactorization_eq_sparsePoly_of_one hk hk0 hcL hl0]; exact hpsi_card
    · have hL2 : 2 ≤ L := Nat.le_trans hs2 hreg.s_le
      have hlr_lt : ∀ r : Fin s, l r ≤ L - 1 := fun r ↦ by
        obtain ⟨r', hr'⟩ : ∃ r' : Fin s, r' ≠ r := by
          rcases eq_or_ne r ⟨0, hreg.s_pos⟩ with rfl | hne
          · exact ⟨⟨1, hs2⟩, fun h ↦ by simp [Fin.ext_iff] at h⟩
          · exact ⟨⟨0, hreg.s_pos⟩, hne.symm⟩
        have h2 := Finset.add_le_sum (f := l) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ r) (Finset.mem_univ r') hr'.symm
        rw [hreg.sum_l] at h2; have := hreg.l_pos r'; omega
      have hroots_prod : (roughFactorization k c l).roots =
          ∑ j : Fin s, (roughFactor k c l j).roots := by
        rw [roughFactorization_def]
        have hind : ∀ S : Finset (Fin s),
            (∏ j ∈ S, roughFactor k c l j).roots = ∑ j ∈ S, (roughFactor k c l j).roots :=
              fun S ↦ by
          induction S using Finset.induction_on with
          | empty => simp
          | insert a u ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha, Polynomial.roots_mul
              (mul_ne_zero
                (monic_roughFactor hk (hreg.sum_l ▸ tierPrefix_le_last l a.succ) (hc_ne a)).ne_zero
                (Finset.prod_ne_zero_iff.mpr fun j _ ↦
                  (monic_roughFactor hk (hreg.sum_l ▸ tierPrefix_le_last l j.succ)
                    (hc_ne j)).ne_zero)), ih]
        exact hind Finset.univ
      have hge_all : ∀ B ∈ cells,
          B.rootIdxs.card ≤ ((roughFactorization k c l).roots.filter (· ∈ B.ball)).card :=
        fun B hB ↦ by
          rw [← rootCountIn_eq]
          exact approxFact_cell_root_ge hL hL2 hk hk0 hc0 hcL hz hanti hreg hsep2K hsep_fac
            hc_ne hh_pos hεc_pos hεc_le1 hεf0 hεf1 hδ_coarse
            (by
              rw [hε_L1]
              exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
            (by rw [hε_L1]; exact (min_le_left _ _).trans (min_le_right _ _))
            hcell_props hsame_sep hcross_sep (fun t ht ↦ (hout_err t ht).trans
              (mul_le_of_le_one_left (norm_nonneg _) hη1.le))
            hroots_in hroots_prod hB (hlr_lt B.tier)
            (fun t ↦ (rootCountIn_mono _ (Metric.ball_subset_ball (mul_le_mul_of_nonneg_right
              ((min_le_left _ _).trans (min_le_right _ _)) (hh_pos B.tier).le))).trans
              (hclust_tilde hc0 hcL hz hanti hreg hsep2K B.tier t))
      have hsum_eq : ∑ B ∈ cells, ((roughFactorization k c l).roots.filter (· ∈ B.ball)).card =
          ∑ B ∈ cells, B.rootIdxs.card := by
        have hsum_psi : ∑ B ∈ cells, B.rootIdxs.card = K := by
          have hbiU : cells.biUnion RootCell.rootIdxs = Finset.univ := by
            ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
            obtain ⟨B, ⟨hB, hiB⟩, _⟩ := hpart i; exact ⟨B, hB, hiB⟩
          rw [← Finset.card_biUnion fun B₁ hB₁ B₂ hB₂ hne ↦ Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
            hne ((hpart i).unique ⟨hB₁, hi₁⟩ ⟨hB₂, hi₂⟩), hbiU, Finset.card_fin]
        have hsum_tilde : ∑ B ∈ cells, ((roughFactorization k c l).roots.filter (· ∈ B.ball)).card =
            (roughFactorization k c l).roots.card := by
          have hind : ∀ S : Finset (RootCell s K), S ⊆ cells →
              ∑ B ∈ S, ((roughFactorization k c l).roots.filter (· ∈ B.ball)).card =
                ((roughFactorization k c l).roots.filter fun w ↦ ∃ B ∈ S, w ∈ B.ball).card := by
            intro S; induction S using Finset.induction_on with
            | empty => intro _; simp
            | insert a u ha ih =>
              intro hsub
              rw [Finset.sum_insert ha, ih ((Finset.subset_insert a u).trans hsub),
                ← Multiset.card_add]
              congr 1; ext w; simp only [Multiset.count_add, Multiset.count_filter]
              by_cases hwa : w ∈ a.ball <;> by_cases hwu : ∃ B ∈ u, w ∈ B.ball
              · obtain ⟨B, hBu, hwB⟩ := hwu
                exact (Set.disjoint_left.mp (hdisj a (hsub (Finset.mem_insert_self a u)) B
                  (hsub (Finset.mem_insert_of_mem hBu)) (fun hEq ↦ ha (hEq ▸ hBu))) hwa hwB).elim
              · simp only [Finset.mem_insert, exists_eq_or_imp, hwa, hwu, or_false, ↓reduceIte,
                add_zero]
              · simp only [Finset.mem_insert, exists_eq_or_imp, hwa, hwu, false_or, ↓reduceIte,
                zero_add]
              · simp only [Finset.mem_insert, exists_eq_or_imp, hwa, hwu, or_self, ↓reduceIte,
                add_zero]
          rw [hind cells Subset.rfl, Multiset.filter_eq_self.mpr fun w hw ↦
            (mem_rootCovering_iff cells w).mp (hroots_in w hw)]
        rw [hsum_tilde, hsum_psi,
          ← (complex_splits (roughFactorization k c l)).natDegree_eq_card_roots,
          natDegree_roughFactorization hk hk0 hreg.sum_l hc_ne]
      exact fun B hB ↦ (Finset.sum_eq_sum_iff_of_le hge_all).mp hsum_eq.symm B hB |>.symm
  refine ⟨monic_roughFactorization hk hreg.sum_l hc_ne,
    natDegree_roughFactorization hk hk0 hreg.sum_l hc_ne,
    fun j ↦ ⟨monic_roughFactor hk (hreg.sum_l ▸ tierPrefix_le_last l j.succ) (hc_ne j),
      natDegree_roughFactor hk (hreg.sum_l ▸ tierPrefix_le_last l j.succ) (hc_ne j),
      fun w hw ↦ factorRootSize_bounds hk hk0 hc0 hcL hz hanti hreg hsep2K j hw⟩,
    fun j₁ j₂ hj w₁ hw₁ w₂ hw₂ ↦ factorRootSize_sep hk hk0 hc0 hcL hz hanti hreg hsep2K hj hw₁ hw₂,
    cells, fun B hB ↦ ?_, hpart, hsame_sep, hstrong_sep, hdisj, hcomp, hout_err, hroots_in,
    fun B hB ↦ ⟨by rw [rootCountIn_eq]; exact hpsi_card B hB,
      by rw [rootCountIn_eq]; exact htilde_card B hB⟩⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ := hcell_props B hB
  refine ⟨h1, h2, h3, h4, h5, h6, h7, fun i hi ↦ ?_⟩
  rw [h6]
  have hε_le : seqErrParam L ε_f B.rootIdxs.card ≤ ε_c / M_in := by
    have h1' := seqErrParam_monotone hL hεf0 hεf1.le (by omega : B.rootIdxs.card ≤ L + 1)
    rw [hε_L1] at h1'
    have h2' := h1'.trans ((min_le_left _ _).trans ((min_le_left _ _).trans
      ((min_le_left _ _).trans (min_le_left _ _))))
    exact h2'.trans (div_le_div_of_nonneg_left hεc_pos.le hMin_pos (by linarith))
  calc seqErrParam L ε_f B.rootIdxs.card * tierRefHeight k z l B.tier
      ≤ (ε_c / M_in) * (M_in * ‖z i‖) :=
        mul_le_mul hε_le (hreg.within_tier B.tier i (h1 hi)).1 (hh_pos B.tier).le (by positivity)
    _ = ε_c * ‖z i‖ := by field_simp [hMin_pos.ne']

/-- Introductory Rough Factorisation Theorem: for any exponents
`k : Fin (L + 1) → ℕ` (`1 ≤ L`, `StrictMono k`, `k 0 = 0`), any separation threshold `S : ℝ`,
and any target relative error / radius tolerance `η ∈ (0, 1)`, there exist uniform `M_in ≥ 1` and
`ε_c ∈ (0, η]` such that every monic sparse polynomial `sparsePoly k c` (`c 0 ≠ 0`,
`c (Fin.last L) = 1`) admits a tier partition `l : Fin s → ℕ` (`1 ≤ s ≤ L`) whose rough
factorisation `roughFactorization k c l` has comparable factor roots separated by `≥ S` across
tiers, a strongly separated root cell covering (`d(B₁, B₂) ≥ S * max(diam B₁, diam B₂)`) whose
connected components are open balls of radius `≤ ε_c ‖w‖ ≤ η ‖w‖` containing `1 ≤ m ≤ L` roots of
both `sparsePoly k c` and `roughFactorization k c l`, and `‖E(t)‖ ≤ η ‖Ψ(t)‖` outside the covering.
-/
theorem approxFact_intro {L : ℕ} (hL : 1 ≤ L) {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    (hk0 : k 0 = 0) {S η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ M_in ≥ 1, ∃ ε_c > 0, ε_c ≤ η ∧
      ∀ {c : Fin (L + 1) → ℂ}, c 0 ≠ 0 → c (Fin.last L) = 1 →
        ∀ {z : Fin (k (Fin.last L)) → ℂ},
          IsRootEnumeration (sparsePoly k c) z → Antitone (fun i ↦ ‖z i‖) →
          ∃ (s : ℕ) (l : Fin s → ℕ) (ε_f : ℝ),
            1 ≤ s ∧ s ≤ L ∧ ∑ j : Fin s, l j = L ∧ 0 < ε_f ∧ ε_f < 1 ∧
            (roughFactorization k c l).Monic ∧
            (roughFactorization k c l).natDegree = k (Fin.last L) ∧
            (∀ j : Fin s, (roughFactor k c l j).Monic ∧
              (roughFactor k c l j).natDegree = tierDegree k l j ∧
              ∀ w ∈ (roughFactor k c l j).roots,
                factorRootLowerConst (k (Fin.last L)) M_in * tierRefHeight k z l j ≤ ‖w‖ ∧
                ‖w‖ ≤ factorRootUpperConst (k (Fin.last L)) * tierRefHeight k z l j) ∧
            (∀ j₁ j₂ : Fin s, j₁ < j₂ →
              ∀ w₁ ∈ (roughFactor k c l j₁).roots, ∀ w₂ ∈ (roughFactor k c l j₂).roots,
                S * ‖w₂‖ ≤ ‖w₁‖) ∧
            ∃ cells : Finset (RootCell s (k (Fin.last L))),
              (∀ B ∈ cells, B.rootIdxs ⊆ tierRootIdxSet k l B.tier ∧
                1 ≤ B.rootIdxs.card ∧ B.rootIdxs.card ≤ l B.tier ∧ B.rootIdxs.card ≤ L ∧
                B.center = arithMean B.rootIdxs z ∧
                B.radius = seqErrParam L ε_f B.rootIdxs.card * tierRefHeight k z l B.tier ∧
                0 < B.radius ∧
                (∀ i ∈ B.rootIdxs, B.radius ≤ ε_c * ‖z i‖)) ∧
              (∀ i : Fin (k (Fin.last L)), ∃! B ∈ cells, i ∈ B.rootIdxs) ∧
              (∀ B₁ ∈ cells, ∀ B₂ ∈ cells, B₁ ≠ B₂ →
                S * max (2 * B₁.radius) (2 * B₂.radius) + B₁.radius + B₂.radius ≤
                  dist B₁.center B₂.center) ∧
              (∀ B₁ ∈ cells, ∀ B₂ ∈ cells, B₁ ≠ B₂ → Disjoint B₁.ball B₂.ball) ∧
              (∀ B ∈ cells, ∀ x ∈ B.ball,
                connectedComponentIn (rootCovering cells) x = B.ball) ∧
              (∀ t : ℂ, t ∉ rootCovering cells →
                ‖(roughFactorError k c l).eval t‖ ≤ η * ‖(sparsePoly k c).eval t‖) ∧
              (∀ w ∈ (roughFactorization k c l).roots, w ∈ rootCovering cells) ∧
              (∀ B ∈ cells,
                rootCountIn (sparsePoly k c) B.ball = B.rootIdxs.card ∧
                rootCountIn (roughFactorization k c l) B.ball = B.rootIdxs.card) := by
  classical
  let K := k (Fin.last L)
  let S₁ : ℝ := max S 1
  have hS₁ : 1 ≤ S₁ := le_max_right S 1
  have hS_le_S₁ : S ≤ S₁ := le_max_left S 1
  have hMsep_ex : ∀ x : ℝ, ∃ M_sep_min : ℝ, 1 ≤ x →
      ∃ ε_c > 0, ε_c ≤ η ∧ ∃ ε_f > 0, ε_f < 1 ∧
        ∀ {c : Fin (L + 1) → ℂ}, c 0 ≠ 0 → c (Fin.last L) = 1 →
          ∀ {z : Fin K → ℂ}, IsRootEnumeration (sparsePoly k c) z → Antitone (fun i ↦ ‖z i‖) →
            ∀ {s : ℕ} {l : Fin s → ℕ} {M_sep : ℝ},
              IsTierRegime k z l x M_sep → M_sep_min ≤ M_sep →
              (roughFactorization k c l).Monic ∧
              (roughFactorization k c l).natDegree = K ∧
              (∀ j : Fin s, (roughFactor k c l j).Monic ∧
                (roughFactor k c l j).natDegree = tierDegree k l j ∧
                ∀ w ∈ (roughFactor k c l j).roots,
                  factorRootLowerConst K x * tierRefHeight k z l j ≤ ‖w‖ ∧
                  ‖w‖ ≤ factorRootUpperConst K * tierRefHeight k z l j) ∧
              (∀ j₁ j₂ : Fin s, j₁ < j₂ →
                ∀ w₁ ∈ (roughFactor k c l j₁).roots, ∀ w₂ ∈ (roughFactor k c l j₂).roots,
                  (M_sep * factorRootLowerConst K x / factorRootUpperConst K) * ‖w₂‖ ≤ ‖w₁‖) ∧
              ∃ cells : Finset (RootCell s K),
                (∀ B ∈ cells, B.rootIdxs ⊆ tierRootIdxSet k l B.tier ∧
                  1 ≤ B.rootIdxs.card ∧ B.rootIdxs.card ≤ l B.tier ∧ B.rootIdxs.card ≤ L ∧
                  B.center = arithMean B.rootIdxs z ∧
                  B.radius = seqErrParam L ε_f B.rootIdxs.card * tierRefHeight k z l B.tier ∧
                  0 < B.radius ∧ (∀ i ∈ B.rootIdxs, B.radius ≤ ε_c * ‖z i‖)) ∧
                (∀ i : Fin K, ∃! B ∈ cells, i ∈ B.rootIdxs) ∧
                (∀ B₁ ∈ cells, ∀ B₂ ∈ cells, B₁ ≠ B₂ → B₁.tier = B₂.tier →
                  B₂.rootIdxs.card ≤ B₁.rootIdxs.card →
                  (1 / 4 : ℝ) * seqErrParam L ε_f (B₁.rootIdxs.card + 1) *
                    tierRefHeight k z l B₁.tier + B₁.radius + B₂.radius ≤
                    dist B₁.center B₂.center) ∧
                (∀ B₁ ∈ cells, ∀ B₂ ∈ cells, B₁ ≠ B₂ →
                  S₁ * max (2 * B₁.radius) (2 * B₂.radius) + B₁.radius + B₂.radius ≤
                    dist B₁.center B₂.center) ∧
                (∀ B₁ ∈ cells, ∀ B₂ ∈ cells, B₁ ≠ B₂ → Disjoint B₁.ball B₂.ball) ∧
                (∀ B ∈ cells, ∀ x ∈ B.ball,
                  connectedComponentIn (rootCovering cells) x = B.ball) ∧
                (∀ t : ℂ, t ∉ rootCovering cells →
                  ‖(roughFactorError k c l).eval t‖ ≤ η * ‖(sparsePoly k c).eval t‖) ∧
                (∀ w ∈ (roughFactorization k c l).roots, w ∈ rootCovering cells) ∧
                (∀ B ∈ cells,
                  rootCountIn (sparsePoly k c) B.ball = B.rootIdxs.card ∧
                  rootCountIn (roughFactorization k c l) B.ball = B.rootIdxs.card) := fun x ↦ by
    by_cases hx : 1 ≤ x
    · obtain ⟨M, _, rest⟩ := approxFact hL hk hk0 hx hS₁ hη0 hη1
      exact ⟨M, fun _ ↦ rest⟩
    · exact ⟨1, fun h ↦ (hx h).elim⟩
  choose Mfn hMfn using hMsep_ex
  let G : ℝ → ℝ := fun x ↦
    max (max x ((2 : ℝ) ^ K ^ 2))
      (max (Mfn x) (S * factorRootUpperConst K / factorRootLowerConst K x))
  have hG_ge : ∀ x ≥ 1, max x ((2 : ℝ) ^ K ^ 2) ≤ G x := fun _ _ ↦ le_max_left _ _
  let M_in := tierScaleSeq L K G (Fin.last L)
  let bScale : Fin L → ℝ := fun q ↦ tierScaleSeq L K G q.castSucc ^ L * tierScaleSeq L K G 0
  have hb_ge1 : ∀ q : Fin L, 1 ≤ bScale q := fun q ↦
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_tierScaleSeq L K hG_ge q.castSucc))
      (one_le_tierScaleSeq L K hG_ge 0)
  refine ⟨M_in, one_le_tierScaleSeq L K hG_ge (Fin.last L), η, hη0, le_rfl,
    fun {c} hc0 hcL {z} hz hanti ↦ ?_⟩
  have hcL_ne : c (Fin.last L) ≠ 0 := by rw [hcL]; exact one_ne_zero
  obtain ⟨s, l, m, hreg⟩ := exists_isTierRegime_of_growth hL hk hk0 hc0 hcL_ne hz hanti hG_ge
  let M_loc := bScale m
  have hM_loc1 : 1 ≤ M_loc := hb_ge1 m
  have hM_loc_le : M_loc ≤ M_in := tierScaleSeq_in_le_last hL K hG_ge m
  obtain ⟨ε_loc, _, hεloc_leη, ε_f, hεf0, hεf1, hrest⟩ := hMfn M_loc hM_loc1
  have hsep_min : Mfn M_loc ≤ G M_loc := (le_max_left _ _).trans (le_max_right _ _)
  have hsep_S : S * factorRootUpperConst K / factorRootLowerConst K M_loc ≤ G M_loc :=
    (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨hmon, hdeg, hfac, hfac_sep, cells, hc_props, hpart, _, hstrong_sep, hdisj, hcomp,
    hout, hin, hcnt⟩ := hrest hc0 hcL hz hanti hreg hsep_min
  have hclo_le : factorRootLowerConst K M_in ≤ factorRootLowerConst K M_loc := by
    rw [factorRootLowerConst_def, factorRootLowerConst_def]
    have hMloc_p : 0 < M_loc := zero_lt_one.trans_le hM_loc1
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hMloc_p.le hM_loc_le K) (by positivity))
  refine ⟨s, l, ε_f, hreg.s_pos, hreg.s_le, hreg.sum_l, hεf0, hεf1, hmon, hdeg,
    fun j ↦ ⟨(hfac j).1, (hfac j).2.1, fun w hw ↦
      ⟨(mul_le_mul_of_nonneg_right hclo_le (tierRefHeight_nonneg k z l j)).trans
        ((hfac j).2.2 w hw).1,
        ((hfac j).2.2 w hw).2⟩⟩,
    fun j₁ j₂ hj w₁ hw₁ w₂ hw₂ ↦ ?_, cells, fun B hB ↦ ?_, hpart, fun B₁ hB₁ B₂ hB₂ hne ↦ ?_,
    hdisj, hcomp, hout, hin, hcnt⟩
  · have h1 := hfac_sep j₁ j₂ hj w₁ hw₁ w₂ hw₂
    have hS_le : S ≤ G M_loc * factorRootLowerConst K M_loc / factorRootUpperConst K := by
      have hC_pos : 0 < factorRootUpperConst K :=
        lt_of_lt_of_le zero_lt_one (one_le_factorRootUpperConst K)
      have hc_pos : 0 < factorRootLowerConst K M_loc := factorRootLowerConst_pos K hM_loc1
      rw [le_div_iff₀ hC_pos]
      rw [div_le_iff₀ hc_pos] at hsep_S; linarith
    exact (mul_le_mul_of_nonneg_right hS_le (norm_nonneg w₂)).trans h1
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hc_props B hB
    exact ⟨h1, h2, h3, h4, h5, h6, h7, fun i hi ↦
      (h8 i hi).trans (mul_le_mul_of_nonneg_right hεloc_leη (norm_nonneg (z i)))⟩
  · have hmax_nn : 0 ≤ max (2 * B₁.radius) (2 * B₂.radius) :=
      le_max_of_le_left (by linarith [(hc_props B₁ hB₁).2.2.2.2.2.2.1])
    have h1 := hstrong_sep B₁ hB₁ B₂ hB₂ hne
    have h2 := mul_le_mul_of_nonneg_right hS_le_S₁ hmax_nn
    linarith

end RoughFactorizationThm

section NonVacuityWitness

/-- Unconditional non-degenerate witness for `approxFact_intro`: the monic sparse polynomial
`100 - 101 t^2 + t^4 = (t^2 - 100)(t^2 - 1)` (`L = 2`, `k = ![0, 2, 4]`, `c = ![100, -101, 1]`)
satisfies all hypotheses of `approxFact_intro` with separation `S = 2` and tolerance `η = 1 / 2`. -/
theorem approxFact_intro_witness :
    let k : Fin 3 → ℕ := ![0, 2, 4]
    let c : Fin 3 → ℂ := ![100, -101, 1]
    ∃ (M_in ε_c : ℝ) (z : Fin (k (Fin.last 2)) → ℂ) (s : ℕ) (l : Fin s → ℕ) (ε_f : ℝ),
      1 ≤ M_in ∧ 0 < ε_c ∧ ε_c ≤ 1 / 2 ∧ IsRootEnumeration (sparsePoly k c) z ∧
      1 ≤ s ∧ s ≤ 2 ∧ ∑ j : Fin s, l j = 2 ∧ 0 < ε_f ∧ ε_f < 1 ∧
      (roughFactorization k c l).Monic ∧
      (roughFactorization k c l).natDegree = 4 ∧
      ∃ cells : Finset (RootCell s 4),
        (∀ B₁ ∈ cells, ∀ B₂ ∈ cells, B₁ ≠ B₂ →
          (2 : ℝ) * max (2 * B₁.radius) (2 * B₂.radius) + B₁.radius + B₂.radius ≤
            dist B₁.center B₂.center) ∧
        (∀ t : ℂ, t ∉ rootCovering cells →
          ‖(roughFactorError k c l).eval t‖ ≤ (1 / 2 : ℝ) * ‖(sparsePoly k c).eval t‖) ∧
        (∀ B ∈ cells,
          rootCountIn (sparsePoly k c) B.ball = B.rootIdxs.card ∧
          rootCountIn (roughFactorization k c l) B.ball = B.rootIdxs.card) := by
  let k : Fin 3 → ℕ := ![0, 2, 4]
  let c : Fin 3 → ℂ := ![100, -101, 1]
  have hk : StrictMono k := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [k]
  have hk0 : k 0 = 0 := rfl
  have hc0 : c 0 ≠ 0 := by norm_num [c]
  have hcL : c (Fin.last 2) = 1 := rfl
  have hcL_ne : c (Fin.last 2) ≠ 0 := by rw [hcL]; exact one_ne_zero
  obtain ⟨M_in, hMin, ε_c, hεc, hεc_le, hspec⟩ :=
    approxFact_intro (L := 2) (by omega) hk hk0 (S := 2) (η := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨z, hz, hanti⟩ := exists_sorted_isRootEnumeration_sparsePoly hk hcL_ne
  obtain ⟨s, l, ε_f, hs1, hs2, hsum, hεf0, hεf1, hmon, hdeg, _, _, cells, _, _, hstrong, _, _,
    hout, _, hcnt⟩ := hspec hc0 hcL hz hanti
  exact ⟨M_in, ε_c, z, s, l, ε_f, hMin, hεc, hεc_le, hz, hs1, hs2, hsum, hεf0, hεf1, hmon, hdeg,
    cells, hstrong, hout, hcnt⟩

end NonVacuityWitness

end Papers.arxiv_2204_05046
