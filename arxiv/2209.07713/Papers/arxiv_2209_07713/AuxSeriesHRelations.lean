module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shane Chern, Zhitai Li, Dennis Stanton,
   Ting Xue, Ae Ja Yee, "The Ariki--Koike algebras and Rogers--Ramanujan type partitions",
   arXiv:2209.07713, https://arxiv.org/abs/2209.07713, DOI:
   https://doi.org/10.1007/s10801-024-01340-z. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_07713.AuxSeriesH
import PaperLib.Analysis.QCalculus.AnalyticBailey
import PaperLib.Analysis.QCalculus.Summation

/-!
# Functional Relations for Auxiliary Series $H^+_\omega$ and $H^-_\omega$

This module proves the two core functional identities for `auxHPlus` and `auxHMinus` in
Section 4.1 of Chern--Li--Stanton--Xue--Yee (`arXiv:2209.07713`):

- `auxHPlus_add_neg` (`\eqref{eq:H-relation}`):
  $H^+_\omega(q) + H^+_{-\omega}(q) = 2 q^{\omega^2} (-q^2; q^2)_\infty / (q^2; q^2)_\infty$.
- `auxHMinus_neg` (`\eqref{eq:H^*-relation}`):
  $H^-_{-\omega}(q) = H^-_\omega(q)$.

Both relations are proved via confluent Heine transformations, diagonal regrouping, and Fubini
summability over $\mathbb{Z}^2$ and $\mathbb{N}^2$ without formal limits, under standard Lean
axioms.

## Source correspondence

- `main.tex` Section 4.1 (`lines 920–1014`).
-/

public section

namespace Papers.arxiv_2209_07713

open scoped BigOperators

private noncomputable def hTerm {𝕜 : Type*} [Field 𝕜] (ω : ℤ) (q : 𝕜) (p : ℤ × ℤ) : 𝕜 :=
  q ^ (p.1 ^ 2 + p.1 + p.2 ^ 2 + p.2 + ω).toNat /
    TauCeti.qPochhammer (q ^ 2) (q ^ 2) (p.1 + p.2).toNat *
    qBinomInt (q ^ 2) (p.1 + p.2) (p.1 + ω) *
    qBinomInt (q ^ 2) (p.1 + p.2 + 1) p.1

private lemma tsum_eq_tsum_of_inj_support {α β G : Type*} [AddCommMonoid G] [TopologicalSpace G]
    {f : α → G} {g : β → G} (i : α → β) (hi : Function.Injective i)
    (hsurj : ∀ b, g b ≠ 0 → ∃ a, i a = b) (hfg : ∀ a, f a = g (i a)) :
    ∑' a, f a = ∑' b, g b :=
  (tsum_eq_tsum_of_ne_zero_bij (fun a ↦ i a.1) (fun _ _ h ↦ Subtype.ext (hi h))
    (fun b hb ↦ by obtain ⟨a, rfl⟩ := hsurj b hb; exact ⟨⟨a, by simpa [hfg] using hb⟩, rfl⟩)
    (fun a ↦ (hfg a.1).symm)).symm

private lemma one_sub_pow_ne_zero_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (m : ℕ) : 1 - q ^ (m + 1) ≠ 0 := by
  intro h
  have hnorm : ‖q ^ (m + 1)‖ = 1 := by rw [(sub_eq_zero.mp h).symm, norm_one]
  rw [norm_pow] at hnorm
  exact absurd hnorm (ne_of_lt (pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)))

private lemma norm_pow_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ}
    (hk : 0 < k) : ‖q ^ k‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hk.ne'

private lemma qPochhammer_self_ne_zero_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (n : ℕ) : TauCeti.qPochhammer q q n ≠ 0 :=
  QSeries.A2Bailey.qPochhammer_self_ne_zero (one_sub_pow_ne_zero_of_norm_lt_one hq) n

private lemma qPochhammer_norm_ge {𝕜 : Type*} [NormedField 𝕜] {Q : 𝕜} (hQ : ‖Q‖ < 1) (n : ℕ) :
    TauCeti.qPochhammer ‖Q‖ ‖Q‖ n ≤ ‖TauCeti.qPochhammer Q Q n‖ := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, norm_mul]
    have hfac : 1 - ‖Q‖ * ‖Q‖ ^ m ≤ ‖1 - Q * Q ^ m‖ := by
      simpa [norm_one, norm_mul, norm_pow] using norm_sub_norm_le (1 : 𝕜) (Q * Q ^ m)
    have hfac0 : 0 ≤ 1 - ‖Q‖ * ‖Q‖ ^ m := by
      linarith [mul_le_of_le_one_right (norm_nonneg Q) (pow_le_one₀ (norm_nonneg Q) hQ.le (n := m))]
    exact mul_le_mul ih hfac hfac0 (norm_nonneg _)

private lemma qPochhammerInf_norm_pos {𝕜 : Type*} [NormedField 𝕜] {Q : 𝕜} (hQ : ‖Q‖ < 1) :
    0 < TauCeti.qPochhammerInf ‖Q‖ ‖Q‖ :=
  lt_of_le_of_ne
    (ge_of_tendsto (TauCeti.tendsto_qPochhammer (by simpa using hQ) ‖Q‖) <|
      Filter.Eventually.of_forall fun n ↦ (TauCeti.qPochhammer_pos hQ (norm_nonneg Q) hQ.le n).le)
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by simpa using hQ) (by simpa using hQ)).symm

private lemma qPochhammerInf_norm_le_norm_qPochhammer {𝕜 : Type*} [NormedField 𝕜] {Q : 𝕜}
    (hQ : ‖Q‖ < 1) (n : ℕ) :
    TauCeti.qPochhammerInf ‖Q‖ ‖Q‖ ≤ ‖TauCeti.qPochhammer Q Q n‖ := by
  have hanti : Antitone (TauCeti.qPochhammer ‖Q‖ ‖Q‖) :=
    antitone_nat_of_succ_le fun m ↦ by
      rw [TauCeti.qPochhammer_succ]
      have hpos := (TauCeti.qPochhammer_pos hQ (norm_nonneg Q) hQ.le m).le
      exact mul_le_of_le_one_right hpos
        (by linarith [mul_nonneg (norm_nonneg Q) (pow_nonneg (norm_nonneg Q) m)])
  exact (le_of_tendsto (TauCeti.tendsto_qPochhammer (by simpa using hQ) ‖Q‖) <|
    Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ hanti hm⟩).trans (qPochhammer_norm_ge hQ n)

private lemma norm_qBinomInt_le {𝕜 : Type*} [NormedField 𝕜] {Q : 𝕜} (hQ : ‖Q‖ < 1) (N M : ℤ) :
    ‖qBinomInt Q N M‖ ≤
      Real.exp (‖Q‖ / (1 - ‖Q‖)) / TauCeti.qPochhammerInf ‖Q‖ ‖Q‖ ^ 2 := by
  have hc0 : 0 < TauCeti.qPochhammerInf ‖Q‖ ‖Q‖ := qPochhammerInf_norm_pos hQ
  rw [qBinomInt_def]; split_ifs with h
  · rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hQ (by omega), norm_div, norm_mul, sq]
    exact div_le_div₀ (Real.exp_nonneg _) (QCalculus.norm_qPochhammer_le_exp Q hQ N.toNat)
      (mul_pos hc0 hc0) (mul_le_mul (qPochhammerInf_norm_le_norm_qPochhammer hQ _)
        (qPochhammerInf_norm_le_norm_qPochhammer hQ _) hc0.le (norm_nonneg _))
  · rw [norm_zero]; positivity

private lemma hTerm_support_bounds {ω r s : ℤ}
    (hr : 0 ≤ r) (hrω : 0 ≤ r + ω) (hωs : ω ≤ s) :
    0 ≤ r + s ∧ 0 ≤ r ^ 2 + r + s ^ 2 + s + ω ∧
      (ω.natAbs ^ 2 + r.natAbs ^ 2 + s.natAbs ^ 2 : ℕ) ≤
        2 * (r ^ 2 + r + s ^ 2 + s + ω).toNat + 1 := by
  have hs2 : 0 ≤ s ^ 2 + s := by
    rcases le_or_gt 0 s with hs | hs
    · nlinarith
    · have : s ≤ -1 := by omega
      nlinarith
  have hexp : 0 ≤ r ^ 2 + r + s ^ 2 + s + ω := by nlinarith [sq_nonneg r]
  refine ⟨by omega, hexp, ?_⟩
  have hZ : ω ^ 2 + r ^ 2 + s ^ 2 ≤ 2 * (r ^ 2 + r + s ^ 2 + s + ω) + 1 := by
    rcases le_or_gt 0 ω with hω | hω
    · nlinarith [show ω ^ 2 ≤ s ^ 2 by nlinarith]
    · nlinarith [show ω ^ 2 ≤ r ^ 2 by nlinarith, sq_nonneg (s + 1)]
  have hsq : ∀ z : ℤ, ((z.natAbs ^ 2 : ℕ) : ℤ) = z ^ 2 := fun z ↦ by
    push_cast; exact sq_abs z
  have hcast : ((ω.natAbs ^ 2 + r.natAbs ^ 2 + s.natAbs ^ 2 : ℕ) : ℤ) =
      ω ^ 2 + r ^ 2 + s ^ 2 := by
    rw [Nat.cast_add, Nat.cast_add, hsq, hsq, hsq]
  omega

private lemma hTerm_eq_zero_of_not_support {𝕜 : Type*} [Field 𝕜] {ω : ℤ} {q : 𝕜} {p : ℤ × ℤ}
    (h : ¬ (0 ≤ p.1 ∧ 0 ≤ p.1 + ω ∧ ω ≤ p.2)) : hTerm ω q p = 0 := by
  dsimp only [hTerm]
  by_cases hr : p.1 < 0
  · rw [qBinomInt_of_neg_right _ hr, mul_zero]
  · by_cases hrω : p.1 + ω < 0
    · rw [qBinomInt_of_neg_right _ hrω, mul_zero, zero_mul]
    · rw [qBinomInt_of_lt _ (by omega : p.1 + p.2 < p.1 + ω), mul_zero, zero_mul]

private lemma hTerm_zero_right {𝕜 : Type*} [Field 𝕜] (ω : ℤ) (p : ℤ × ℤ) :
    hTerm ω (0 : 𝕜) p = if ω = 0 ∧ p = (0, 0) then 1 else 0 := by
  by_cases h0 : ω = 0 ∧ p = (0, 0)
  · rcases h0 with ⟨rfl, rfl⟩; simp [hTerm]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]
    by_cases hsup : 0 ≤ p.1 ∧ 0 ≤ p.1 + ω ∧ ω ≤ p.2
    · obtain ⟨_, hexp, _⟩ := hTerm_support_bounds hsup.1 hsup.2.1 hsup.2.2
      have hpos : 0 < (p.1 ^ 2 + p.1 + p.2 ^ 2 + p.2 + ω).toNat := by
        by_contra hne
        have hz : p.1 ^ 2 + p.1 + p.2 ^ 2 + p.2 + ω = 0 := by omega
        have hs2 : 0 ≤ p.2 ^ 2 + p.2 := by
          rcases le_or_gt 0 p.2 with hs | hs
          · nlinarith
          · have : p.2 ≤ -1 := by omega
            nlinarith
        have hr0 : p.1 = 0 := by nlinarith [hsup.2.1]
        have hω0 : ω = 0 := by nlinarith [hsup.2.1]
        have hs0 : p.2 = 0 := by nlinarith [hsup.2.2]
        exact h0 ⟨hω0, Prod.ext hr0 hs0⟩
      simp [hTerm, zero_pow hpos.ne']
    · exact hTerm_eq_zero_of_not_support hsup

private lemma summable_mul_pow_sq_nat {c u : ℝ} (hc : 0 ≤ c) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Summable fun n : ℕ ↦ c ^ n * u ^ (n ^ 2) := by
  have htend : Filter.Tendsto (fun n : ℕ ↦ c * u ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hu0 hu1).const_mul c
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective
      (add_left_injective N))
  calc c ^ (n + N) * u ^ ((n + N) ^ 2)
      = (c * u ^ (n + N)) ^ (n + N) := by rw [mul_pow, ← pow_mul, sq]
    _ ≤ (1 / 2 : ℝ) ^ (n + N) :=
        pow_le_pow_left₀ (by positivity) (hN (n + N) (Nat.le_add_left N n)).le (n + N)

private lemma summable_mul_pow_sq_int {c u : ℝ} (hc : 0 ≤ c) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Summable fun n : ℤ ↦ c ^ n.natAbs * u ^ (n.natAbs ^ 2) := by
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨by simpa using summable_mul_pow_sq_nat hc hu0 hu1,
    by simpa using summable_mul_pow_sq_nat hc hu0 hu1⟩

private lemma summable_norm_zpow_mul_hTerm {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {x q : 𝕜} (hx : x ≠ 0) (hq : ‖q‖ < 1) :
    Summable fun p : ℤ × (ℤ × ℤ) ↦ ‖x ^ p.1 * hTerm p.1 q p.2‖ := by
  by_cases hq0 : q = 0
  · subst hq0
    refine summable_of_ne_finset_zero (s := {(0, (0, 0))}) fun ⟨ω, r, s⟩ hne ↦ ?_
    simp only [Finset.mem_singleton] at hne
    rw [hTerm_zero_right, ite_eq_right_iff.mpr fun h ↦ absurd (Prod.ext h.1 h.2) hne,
      mul_zero, norm_zero]
  · set Q : 𝕜 := q ^ 2
    have hQ : ‖Q‖ < 1 := norm_pow_lt_one hq (by decide)
    have hc0 : 0 < TauCeti.qPochhammerInf ‖Q‖ ‖Q‖ := qPochhammerInf_norm_pos hQ
    set B : ℝ := Real.exp (‖Q‖ / (1 - ‖Q‖)) / TauCeti.qPochhammerInf ‖Q‖ ‖Q‖ ^ 2
    set u : ℝ := Real.sqrt ‖q‖
    have hu0 : 0 < u := Real.sqrt_pos.mpr (norm_pos_iff.mpr hq0)
    have hu1 : u < 1 := by simpa [u] using Real.sqrt_lt_sqrt (norm_nonneg q) hq
    set M : ℝ := max ‖x‖ ‖x‖⁻¹
    have hM0 : 0 ≤ M := le_trans (norm_nonneg x) (le_max_left _ _)
    set C : ℝ := (1 / TauCeti.qPochhammerInf ‖Q‖ ‖Q‖ * B * B) / u
    have hprod : Summable fun p : ℤ × (ℤ × ℤ) ↦
        C * ((M ^ p.1.natAbs * u ^ (p.1.natAbs ^ 2)) *
          ((1 ^ p.2.1.natAbs * u ^ (p.2.1.natAbs ^ 2)) *
            (1 ^ p.2.2.natAbs * u ^ (p.2.2.natAbs ^ 2)))) :=
      ((summable_mul_pow_sq_int hM0 hu0.le hu1).mul_of_nonneg
        ((summable_mul_pow_sq_int zero_le_one hu0.le hu1).mul_of_nonneg
          (summable_mul_pow_sq_int zero_le_one hu0.le hu1)
          (fun _ ↦ by positivity) (fun _ ↦ by positivity))
        (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left C
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ⟨ω, r, s⟩ ↦ ?_) hprod
    by_cases hsup : 0 ≤ r ∧ 0 ≤ r + ω ∧ ω ≤ s
    · obtain ⟨_, _, hquad⟩ := hTerm_support_bounds hsup.1 hsup.2.1 hsup.2.2
      have hnorm_x : ‖x ^ ω‖ ≤ M ^ ω.natAbs := by
        rcases le_or_gt 0 ω with hω | hω
        · lift ω to ℕ using hω
          rw [zpow_natCast, norm_pow, Int.natAbs_natCast]
          exact pow_le_pow_left₀ (norm_nonneg x) (le_max_left _ _) ω
        · obtain ⟨k, rfl⟩ : ∃ k : ℕ, ω = -(k : ℤ) := ⟨(-ω).toNat, by omega⟩
          rw [zpow_neg, zpow_natCast, norm_inv, norm_pow, ← inv_pow, Int.natAbs_neg,
            Int.natAbs_natCast]
          exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg x)) (le_max_right _ _) k
      set E := (r ^ 2 + r + s ^ 2 + s + ω).toNat
      have hqE : ‖q‖ ^ E ≤ u ^ (ω.natAbs ^ 2 + r.natAbs ^ 2 + s.natAbs ^ 2) / u := by
        rw [← Real.sq_sqrt (norm_nonneg q), ← pow_mul, le_div_iff₀ hu0, ← pow_succ]
        exact pow_le_pow_of_le_one hu0.le hu1.le hquad
      have hterm_le : ‖hTerm ω q (r, s)‖ ≤
          (1 / TauCeti.qPochhammerInf ‖Q‖ ‖Q‖ * B * B) * ‖q‖ ^ E := by
        dsimp only [hTerm]; rw [norm_mul, norm_mul, norm_div, norm_pow]
        have hd := div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg q) E) hc0
          (qPochhammerInf_norm_le_norm_qPochhammer hQ (r + s).toNat)
        have hmul := mul_le_mul (mul_le_mul hd (norm_qBinomInt_le hQ (r + s) (r + ω))
          (norm_nonneg _) (by positivity)) (norm_qBinomInt_le hQ (r + s + 1) r)
          (norm_nonneg _) (by positivity)
        exact hmul.trans_eq (by ring)
      rw [norm_mul]
      calc ‖x ^ ω‖ * ‖hTerm ω q (r, s)‖
          ≤ M ^ ω.natAbs * ((1 / TauCeti.qPochhammerInf ‖Q‖ ‖Q‖ * B * B) *
              (u ^ (ω.natAbs ^ 2 + r.natAbs ^ 2 + s.natAbs ^ 2) / u)) :=
            mul_le_mul hnorm_x (hterm_le.trans (mul_le_mul_of_nonneg_left hqE (by positivity)))
              (norm_nonneg _) (by positivity)
        _ = C * ((M ^ ω.natAbs * u ^ (ω.natAbs ^ 2)) *
              ((1 ^ r.natAbs * u ^ (r.natAbs ^ 2)) * (1 ^ s.natAbs * u ^ (s.natAbs ^ 2)))) := by
            simp only [one_pow, one_mul, pow_add, C]; ring
    · rw [hTerm_eq_zero_of_not_support (p := (r, s)) hsup, mul_zero, norm_zero]; positivity

private lemma summable_hTerm {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (ω : ℤ) {q : 𝕜} (hq : ‖q‖ < 1) : Summable (hTerm ω q) := by
  have h := (summable_norm_zpow_mul_hTerm (x := (1 : 𝕜)) one_ne_zero hq).of_norm
  have hinj : Function.Injective (Prod.mk ω : ℤ × ℤ → ℤ × ℤ × ℤ) :=
    fun _ _ hp ↦ congrArg Prod.snd hp
  exact (h.comp_injective hinj).congr fun p ↦ by simp

private lemma summable_hMinusTerm {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (ω : ℤ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun p : ℤ × ℤ ↦ (-1 : 𝕜) ^ (p.1 + p.2) * hTerm ω q p := by
  have hinj : Function.Injective (Prod.mk ω : ℤ × ℤ → ℤ × ℤ × ℤ) :=
    fun _ _ hp ↦ congrArg Prod.snd hp
  refine Summable.of_norm_bounded
    ((summable_norm_zpow_mul_hTerm (x := (1 : 𝕜)) one_ne_zero hq).comp_injective hinj) fun p ↦ ?_
  dsimp only [Function.comp_def]
  rw [one_zpow, one_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]

/-! ### 3. Core Functional Relations for `auxHPlus` and `auxHMinus` -/

private lemma two_mul_choose_two_int (n : ℕ) : (2 * n.choose 2 : ℤ) = (n : ℤ) ^ 2 - n := by
  have h : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, mul_comm]
    exact Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))
  rcases n with _ | m
  · simp
  · have hZ : (((m + 1) * m : ℕ) : ℤ) = (2 * (m + 1).choose 2 : ℤ) := by
      exact_mod_cast (by simpa using h.symm : (m + 1) * m = 2 * (m + 1).choose 2)
    push_cast at hZ ⊢; linarith

private lemma sq_pow_choose_two {K : Type*} [Field K] (q : K) (n : ℕ) :
    (q ^ 2) ^ n.choose 2 = q ^ ((n : ℤ) ^ 2 - n) := by
  rw [← pow_mul, ← zpow_natCast, show ((2 * n.choose 2 : ℕ) : ℤ) = (n : ℤ) ^ 2 - n by
    simpa [Nat.cast_mul] using two_mul_choose_two_int n]

private lemma fourth_pow_choose_two {K : Type*} [Field K] (q : K) (n : ℕ) :
    (q ^ 4) ^ n.choose 2 = q ^ (2 * (n : ℤ) ^ 2 - 2 * n) := by
  rw [← pow_mul, ← zpow_natCast, show ((4 * n.choose 2 : ℕ) : ℤ) = 2 * (n : ℤ) ^ 2 - 2 * n by
    have := two_mul_choose_two_int n; push_cast at this ⊢; linarith]

private lemma hTerm_factor_r {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (ω s : ℤ) (r : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    hTerm ω q (r, s) =
      q ^ (s ^ 2 + s + ω) * QSeries.A2Bailey.invQPoch (q ^ 2) (s - ω) /
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
        ((-1 : 𝕜) ^ r * (q ^ 2) ^ r.choose 2 *
          TauCeti.qPochhammer ((q ^ 2) ^ (s + 2)) (q ^ 2) r *
          TauCeti.qPochhammerInf ((q ^ 2) ^ (1 + ω) * (q ^ 2) ^ r) (q ^ 2) /
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) r * (-(q ^ 2)) ^ r) := by
  set Q : 𝕜 := q ^ 2
  have hQ : ‖Q‖ < 1 := norm_pow_lt_one hq (by decide)
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq0
  have hshift : TauCeti.qPochhammerInf (Q ^ (1 + ω) * Q ^ r) Q / TauCeti.qPochhammerInf Q Q =
      QSeries.A2Bailey.invQPoch Q ((r : ℤ) + ω) := by
    rw [← zpow_natCast Q r, ← zpow_add₀ hQ0, show 1 + ω + (r : ℤ) = 1 + ((r : ℤ) + ω) by ring]
    exact qPochhammerInf_shift_div_eq_invQPoch hQ hQ0 ((r : ℤ) + ω)
  have hqpow : (-1 : 𝕜) ^ r * Q ^ r.choose 2 * (-Q) ^ r = q ^ (r ^ 2 + r) := by
    rw [neg_eq_neg_one_mul Q, mul_pow, ← mul_assoc, mul_comm ((-1 : 𝕜) ^ r * Q ^ r.choose 2),
      ← mul_assoc, ← mul_pow, show (-1 : 𝕜) * -1 = 1 by ring, one_pow, one_mul,
      sq_pow_choose_two q r, show Q ^ r = q ^ (2 * (r : ℤ)) by
        rw [show Q = q ^ 2 from rfl, ← pow_mul, ← zpow_natCast, Nat.cast_mul, Nat.cast_ofNat],
      ← zpow_add₀ hq0, ← zpow_natCast]
    congr 1; push_cast; ring
  have hRHS :
      q ^ (s ^ 2 + s + ω) * QSeries.A2Bailey.invQPoch Q (s - ω) / TauCeti.qPochhammerInf Q Q *
          ((-1 : 𝕜) ^ r * Q ^ r.choose 2 * TauCeti.qPochhammer (Q ^ (s + 2)) Q r *
            TauCeti.qPochhammerInf (Q ^ (1 + ω) * Q ^ r) Q / TauCeti.qPochhammer Q Q r *
            (-Q) ^ r) =
        q ^ (s ^ 2 + s + ω) * QSeries.A2Bailey.invQPoch Q (s - ω) *
          (q ^ (r ^ 2 + r) * TauCeti.qPochhammer (Q ^ (s + 2)) Q r *
            QSeries.A2Bailey.invQPoch Q ((r : ℤ) + ω) / TauCeti.qPochhammer Q Q r) := by
    rw [← hshift, ← hqpow]; ring
  rw [hRHS]
  by_cases hsω : s < ω
  · rw [hTerm_eq_zero_of_not_support (p := ((r : ℤ), s)) (by omega),
      QSeries.A2Bailey.invQPoch_of_neg Q (by omega : s - ω < 0), mul_zero, zero_mul]
  · by_cases hrω : (r : ℤ) + ω < 0
    · rw [hTerm_eq_zero_of_not_support (p := ((r : ℤ), s)) (by omega),
        QSeries.A2Bailey.invQPoch_of_neg Q hrω, mul_zero, zero_div, mul_zero]
    · by_cases hs1 : s < -1
      · have hL : hTerm ω q (r, s) = 0 := by
          dsimp only [hTerm]; rw [qBinomInt_of_lt _ (by omega : (r : ℤ) + s + 1 < r), mul_zero]
        have hP : TauCeti.qPochhammer (Q ^ (s + 2)) Q r = 0 := by
          rw [TauCeti.qPochhammer_eq_zero_iff]; refine ⟨(-s - 2).toNat, by omega, ?_⟩
          rw [← zpow_natCast, ← zpow_add₀ hQ0, show s + 2 + ((-s - 2).toNat : ℤ) = 0 by omega,
            zpow_zero]
        rw [hL, hP, mul_zero, zero_mul, zero_div, mul_zero]
      · push Not at hsω hrω hs1
        obtain ⟨S, hS⟩ : ∃ S : ℕ, s + 1 = (S : ℤ) := ⟨(s + 1).toNat, by omega⟩
        obtain ⟨_, hexp, _⟩ := hTerm_support_bounds (Int.natCast_nonneg r) hrω hsω
        have hqtot : q ^ ((r : ℤ) ^ 2 + r + s ^ 2 + s + ω).toNat =
            q ^ (s ^ 2 + s + ω) * q ^ (r ^ 2 + r) := by
          rw [← zpow_natCast, Int.toNat_of_nonneg hexp, ← zpow_natCast q (r ^ 2 + r),
            ← zpow_add₀ hq0]; congr 1; push_cast; ring
        have hbin1 := qBinomInt_eq_qPochhammer_mul_invQPoch
          (one_sub_pow_ne_zero_of_norm_lt_one hQ) (by omega : 0 ≤ (r : ℤ) + s) ((r : ℤ) + ω)
        have hbin2 := qBinomInt_eq_qPochhammer_mul_invQPoch
          (one_sub_pow_ne_zero_of_norm_lt_one hQ) (by omega : 0 ≤ (r : ℤ) + s + 1) (r : ℤ)
        have hSadd : TauCeti.qPochhammer Q Q ((r : ℤ) + s + 1).toNat =
            TauCeti.qPochhammer Q Q S * TauCeti.qPochhammer (Q ^ (s + 2)) Q r := by
          rw [show ((r : ℤ) + s + 1).toNat = S + r by omega, TauCeti.qPochhammer_add,
            show Q * Q ^ S = Q ^ (s + 2) by
              rw [← pow_succ', ← zpow_natCast]; congr 1; omega]
        dsimp only [hTerm]
        change q ^ ((r : ℤ) ^ 2 + r + s ^ 2 + s + ω).toNat /
            TauCeti.qPochhammer Q Q ((r : ℤ) + s).toNat *
            qBinomInt Q ((r : ℤ) + s) ((r : ℤ) + ω) * qBinomInt Q ((r : ℤ) + s + 1) r = _
        rw [hqtot, hbin1, hbin2, hSadd,
          show (r : ℤ) + s - ((r : ℤ) + ω) = s - ω by ring,
          show (r : ℤ) + s + 1 - r = (S : ℤ) by omega,
          QSeries.A2Bailey.invQPoch_natCast Q r, QSeries.A2Bailey.invQPoch_natCast Q S]
        have h1 := qPochhammer_self_ne_zero_of_norm_lt_one hQ ((r : ℤ) + s).toNat
        have h2 := qPochhammer_self_ne_zero_of_norm_lt_one hQ S
        field_simp [h1, h2]

private lemma summable_double_quad_nat {𝕜 : Type*} [NontriviallyNormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ω : ℤ) :
    Summable fun p : ℕ × ℕ ↦
      ‖q ^ ((p.1 : ℤ) ^ 2 + p.1 + (p.2 : ℤ) ^ 2 - p.2 + 2 * (p.1 + p.2) * ω)‖ := by
  have h1d : ∀ a : ℤ, Summable fun n : ℕ ↦ ‖q‖ ^ ((n : ℤ) ^ 2 + a * n) := fun a ↦
    (summable_mul_pow_sq_nat (c := ‖q‖ ^ a) (zpow_nonneg (norm_nonneg q) _)
      (norm_nonneg q) hq).congr fun n ↦ by
      rw [← zpow_natCast ‖q‖ (n ^ 2), ← zpow_natCast (‖q‖ ^ a) n, ← zpow_mul,
        ← zpow_add₀ (norm_ne_zero_iff.mpr hq0)]
      congr 1; push_cast; ring
  exact ((h1d (2 * ω + 1)).mul_of_nonneg (h1d (2 * ω - 1))
    (fun _ ↦ zpow_nonneg (norm_nonneg q) _) (fun _ ↦ zpow_nonneg (norm_nonneg q) _)).congr
    fun ⟨m, k⟩ ↦ by rw [← zpow_add₀ (norm_ne_zero_iff.mpr hq0), norm_zpow]; congr 1; ring

private lemma auxHPlus_eq_diag_sum {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (ω : ℤ) {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    auxHPlus ω q =
      q ^ (ω ^ 2 : ℤ) * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) /
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
        ∑' M : ℕ, q ^ (2 * (M : ℤ) * ω) / TauCeti.qPochhammer (q ^ 2) (q ^ 2) M *
          ∑ m ∈ Finset.range (M + 1),
            (-1 : 𝕜) ^ m *
              q ^ ((m : ℤ) ^ 2 + m + ((M - m : ℕ) : ℤ) ^ 2 - (M - m : ℕ)) *
              (1 - (q ^ 2) ^ (M - m)) * QAnalogue.qBinom (q ^ 4) M m := by
  set Q : 𝕜 := q ^ 2
  have hQ : ‖Q‖ < 1 := norm_pow_lt_one hq (by decide)
  have hQ2 : ‖Q ^ 2‖ < 1 := norm_pow_lt_one hQ (by decide)
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq0
  have hnegQinf : TauCeti.qPochhammerInf (-Q) Q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ (by simpa using hQ)
  have hstep1 : auxHPlus ω q = ∑' s : ℤ, ∑' r : ℕ, hTerm ω q (r, s) := by
    rw [auxHPlus_def]
    change (∑' p : ℤ × ℤ, hTerm ω q p) = _
    have hsum : Summable (Function.uncurry fun s r : ℤ ↦ hTerm ω q (r, s)) :=
      (summable_hTerm ω hq).comp_injective Prod.swap_injective
    rw [(summable_hTerm ω hq).tsum_prod]
    rw [hsum.tsum_comm]
    refine tsum_congr fun s ↦ (tsum_eq_tsum_of_inj_support (fun r : ℕ ↦ (r : ℤ))
      (fun _ _ h ↦ Int.ofNat.inj h) (fun r hr ↦ ?_) (fun _ ↦ rfl)).symm
    by_cases hneg : r < 0
    · exact absurd (hTerm_eq_zero_of_not_support (p := (r, s)) (by omega)) hr
    · exact ⟨r.toNat, by omega⟩
  have hinner : ∀ s : ℤ, (∑' r : ℕ, hTerm ω q (r, s)) =
      q ^ (s ^ 2 + s + ω) * QSeries.A2Bailey.invQPoch Q (s - ω) *
        TauCeti.qPochhammerInf (-Q) Q / TauCeti.qPochhammerInf Q Q *
        ∑' m : ℕ, (-1 : 𝕜) ^ m * Q ^ m.choose 2 *
          TauCeti.qPochhammer (-Q ^ (s + 2 - ω)) Q m /
            TauCeti.qPochhammer (Q ^ 2) (Q ^ 2) m * (Q ^ (1 + ω)) ^ m := fun s ↦ by
    simp_rw [hTerm_factor_r ω s _ hq hq0, tsum_mul_left]
    rw [tsum_confluent_heine_second_div (Q ^ (s + 2)) hQ (zpow_ne_zero _ hQ0) hnegQinf,
      show Q ^ (s + 2) * -Q / Q ^ (1 + ω) = -Q ^ (s + 2 - ω) by
        rw [mul_neg, neg_div, ← zpow_add_one₀ hQ0, ← zpow_sub₀ hQ0]; congr 2; ring]
    rw [show ∀ S : 𝕜, q ^ (s ^ 2 + s + ω) * QSeries.A2Bailey.invQPoch Q (s - ω) /
        TauCeti.qPochhammerInf Q Q * (TauCeti.qPochhammerInf (-Q) Q * S) =
        q ^ (s ^ 2 + s + ω) * QSeries.A2Bailey.invQPoch Q (s - ω) *
          TauCeti.qPochhammerInf (-Q) Q / TauCeti.qPochhammerInf Q Q * S from fun _ ↦ by ring]
    congr 1; exact tsum_congr fun m ↦ by rw [QCalculus.qPochhammer_sq_sq Q Q m]
  set F : ℕ → ℕ → 𝕜 := fun m k ↦
    (-1 : 𝕜) ^ m * q ^ ((m : ℤ) ^ 2 + m + (k : ℤ) ^ 2 - k + 2 * (m + k) * ω) *
      (1 - Q ^ k) * TauCeti.qPochhammer (-Q) Q (m + k) /
      (TauCeti.qPochhammer (Q ^ 2) (Q ^ 2) m * TauCeti.qPochhammer (Q ^ 2) (Q ^ 2) k)
  have hF_sum : Summable fun p : ℕ × ℕ ↦ F p.1 p.2 := by
    have hc2 : 0 < TauCeti.qPochhammerInf ‖Q ^ 2‖ ‖Q ^ 2‖ := qPochhammerInf_norm_pos hQ2
    set B : ℝ := 2 * Real.exp (‖-Q‖ / (1 - ‖Q‖)) / TauCeti.qPochhammerInf ‖Q ^ 2‖ ‖Q ^ 2‖ ^ 2
    refine Summable.of_norm_bounded ((summable_double_quad_nat hq hq0 ω).mul_left B) fun ⟨m, k⟩ ↦ ?_
    dsimp only [F]; rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg,
      norm_one, one_pow, one_mul]
    have h1 : ‖1 - Q ^ k‖ ≤ 2 := (norm_sub_le 1 (Q ^ k)).trans (by
      rw [norm_one, norm_pow]; linarith [pow_le_one₀ (norm_nonneg Q) hQ.le (n := k)])
    have h12 := mul_le_mul h1 (QCalculus.norm_qPochhammer_le_exp (-Q) hQ (m + k))
      (norm_nonneg _) (by positivity)
    have hnum : ‖q ^ ((m : ℤ) ^ 2 + m + (k : ℤ) ^ 2 - k + 2 * (m + k) * ω)‖ *
        ‖1 - Q ^ k‖ * ‖TauCeti.qPochhammer (-Q) Q (m + k)‖ ≤
        2 * Real.exp (‖-Q‖ / (1 - ‖Q‖)) *
          ‖q ^ ((m : ℤ) ^ 2 + m + (k : ℤ) ^ 2 - k + 2 * (m + k) * ω)‖ := by
      have := mul_le_mul_of_nonneg_right h12
        (norm_nonneg (q ^ ((m : ℤ) ^ 2 + m + (k : ℤ) ^ 2 - k + 2 * (m + k) * ω)))
      linarith
    exact (div_le_div₀ (by positivity) hnum (mul_pos hc2 hc2)
      (mul_le_mul (qPochhammerInf_norm_le_norm_qPochhammer hQ2 m)
        (qPochhammerInf_norm_le_norm_qPochhammer hQ2 k) hc2.le (norm_nonneg _))).trans_eq
      (by dsimp only [B]; rw [sq]; ring)
  have hstep2 : auxHPlus ω q =
      q ^ (ω ^ 2 : ℤ) * TauCeti.qPochhammerInf (-Q) Q / TauCeti.qPochhammerInf Q Q *
        ∑' k : ℕ, ∑' m : ℕ, F m k := by
    rw [hstep1]; simp_rw [hinner]; rw [← tsum_mul_left]
    refine (tsum_eq_tsum_of_inj_support (fun k : ℕ ↦ (k : ℤ) + ω - 1)
      (fun a b h ↦ by dsimp only at h; omega)
      (fun s hs ↦ ?_) (fun k ↦ ?_)).symm
    · by_cases hlt : s < ω
      · exact absurd (by rw [QSeries.A2Bailey.invQPoch_of_neg Q (by omega)]; simp) hs
      · exact ⟨(s - ω).toNat + 1, by omega⟩
    · rcases k with _ | k'
      · rw [QSeries.A2Bailey.invQPoch_of_neg Q (by omega : (0 : ℕ) + ω - 1 - ω < 0)]; simp [F]
      · rw [← tsum_mul_left, ← tsum_mul_left]; refine tsum_congr fun m ↦ ?_; dsimp only [F]
        have hsub : ((k' + 1 : ℕ) : ℤ) + ω - 1 - ω = (k' : ℤ) := by push_cast; ring
        have hexp_s : (((k' + 1 : ℕ) : ℤ) + ω - 1) ^ 2 + (((k' + 1 : ℕ) : ℤ) + ω - 1) + ω =
            ω ^ 2 + ((k' + 1 : ℕ) : ℤ) ^ 2 - (k' + 1 : ℕ) + 2 * (k' + 1 : ℕ) * ω := by
          push_cast; ring
        have hexp_m : Q ^ m.choose 2 * (Q ^ (1 + ω)) ^ m =
            q ^ ((m : ℤ) ^ 2 + m + 2 * (m : ℤ) * ω) := by
          rw [sq_pow_choose_two q m, ← zpow_natCast (Q ^ (1 + ω)) m, ← zpow_mul,
            show Q = q ^ (2 : ℤ) by simp [Q], ← zpow_mul, ← zpow_add₀ hq0]; congr 1; ring
        have hinvk : QSeries.A2Bailey.invQPoch Q (k' : ℤ) =
            (1 - Q ^ (k' + 1)) * TauCeti.qPochhammer (-Q) Q (k' + 1) /
              TauCeti.qPochhammer (Q ^ 2) (Q ^ 2) (k' + 1) := by
          rw [QSeries.A2Bailey.invQPoch_natCast, QCalculus.qPochhammer_sq_sq Q Q (k' + 1),
            TauCeti.qPochhammer_succ Q Q k', show Q * Q ^ k' = Q ^ (k' + 1) by rw [pow_succ']]
          have h1 := qPochhammer_self_ne_zero_of_norm_lt_one hQ k'
          have h2 := one_sub_pow_ne_zero_of_norm_lt_one hQ k'
          have h3 := QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hQ hnegQinf (k' + 1)
          field_simp [h1, h2, h3]
        have hpoch_add : TauCeti.qPochhammer (-Q) Q (k' + 1) *
            TauCeti.qPochhammer (-Q ^ (((k' + 1 : ℕ) : ℤ) + ω - 1 + 2 - ω)) Q m =
            TauCeti.qPochhammer (-Q) Q (m + (k' + 1)) := by
          rw [add_comm m (k' + 1), TauCeti.qPochhammer_add (-Q) Q (k' + 1) m,
            show ((k' + 1 : ℕ) : ℤ) + ω - 1 + 2 - ω = ((k' + 2 : ℕ) : ℤ) by push_cast; ring,
            zpow_natCast, neg_mul, ← pow_succ']
        have hq_comb : q ^ (ω ^ 2 + ((k' + 1 : ℕ) : ℤ) ^ 2 - (k' + 1 : ℕ) +
              2 * (k' + 1 : ℕ) * ω) * (Q ^ m.choose 2 * (Q ^ (1 + ω)) ^ m) =
            q ^ (ω ^ 2 : ℤ) * q ^ ((m : ℤ) ^ 2 + m + ((k' + 1 : ℕ) : ℤ) ^ 2 -
              (k' + 1 : ℕ) + 2 * ((m : ℤ) + (k' + 1 : ℕ)) * ω) := by
          rw [hexp_m, ← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; ring
        have h1 : q ^ ((((k' + 1 : ℕ) : ℤ) + ω - 1) ^ 2 + (((k' + 1 : ℕ) : ℤ) + ω - 1) + ω) *
            QSeries.A2Bailey.invQPoch Q (((k' + 1 : ℕ) : ℤ) + ω - 1 - ω) *
            TauCeti.qPochhammerInf (-Q) Q / TauCeti.qPochhammerInf Q Q *
            ((-1 : 𝕜) ^ m * Q ^ m.choose 2 *
              TauCeti.qPochhammer (-Q ^ (((k' + 1 : ℕ) : ℤ) + ω - 1 + 2 - ω)) Q m /
                TauCeti.qPochhammer (Q ^ 2) (Q ^ 2) m * (Q ^ (1 + ω)) ^ m) =
            q ^ (ω ^ 2 + ((k' + 1 : ℕ) : ℤ) ^ 2 - (k' + 1 : ℕ) + 2 * (k' + 1 : ℕ) * ω) *
              (Q ^ m.choose 2 * (Q ^ (1 + ω)) ^ m) *
              ((-1 : 𝕜) ^ m *
                ((1 - Q ^ (k' + 1)) * TauCeti.qPochhammer (-Q) Q (k' + 1) /
                  TauCeti.qPochhammer (Q ^ 2) (Q ^ 2) (k' + 1)) *
                TauCeti.qPochhammer (-Q ^ (((k' + 1 : ℕ) : ℤ) + ω - 1 + 2 - ω)) Q m *
                TauCeti.qPochhammerInf (-Q) Q /
                (TauCeti.qPochhammerInf Q Q * TauCeti.qPochhammer (Q ^ 2) (Q ^ 2) m)) := by
          rw [hsub, hexp_s, hinvk]; ring
        rw [h1, hq_comb, ← hpoch_add]
        ring
  rw [hstep2]; congr 1
  have hF_sum' : Summable (Function.uncurry fun m k : ℕ ↦ F m k) := hF_sum
  rw [hF_sum'.tsum_comm]
  have htri := QCalculus.tsum_range_triangular (F := fun M m ↦ F m (M - m))
    (hF_sum.congr fun p ↦ by simp)
  simp only [Nat.add_sub_cancel_left] at htri
  rw [← htri]; refine tsum_congr fun M ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  dsimp only [F]
  rw [show m + (M - m) = M by omega, show ((m : ℤ) + ((M - m : ℕ) : ℤ)) = (M : ℤ) by omega,
    show Q ^ 2 = q ^ 4 by dsimp [Q]; ring,
    QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one (norm_pow_lt_one hq (by decide)) hmM,
    show q ^ 4 = Q ^ 2 by dsimp [Q]; ring, QCalculus.qPochhammer_sq_sq Q Q M,
    show q ^ ((m : ℤ) ^ 2 + m + ((M - m : ℕ) : ℤ) ^ 2 - (M - m : ℕ) + 2 * (M : ℤ) * ω) =
      q ^ (2 * (M : ℤ) * ω) *
        q ^ ((m : ℤ) ^ 2 + m + ((M - m : ℕ) : ℤ) ^ 2 - (M - m : ℕ)) by
      rw [← zpow_add₀ hq0]; congr 1; ring]
  have hQM := qPochhammer_self_ne_zero_of_norm_lt_one hQ M
  field_simp [hQM]

private lemma qPochhammer_neg_shift_eval {K : Type*} [Field K] {q : K} (hq0 : q ≠ 0) (N : ℕ) :
    TauCeti.qPochhammer (q ^ (2 - 4 * (N : ℤ))) (q ^ 4) N =
      (-1 : K) ^ N * q ^ (-2 * (N : ℤ) ^ 2) * TauCeti.qPochhammer (q ^ 2) (q ^ 4) N := by
  have hqprod : (∏ i ∈ Finset.range N, q ^ (-2 - 4 * (i : ℤ))) = q ^ (-2 * (N : ℤ) ^ 2) := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, ← zpow_add₀ hq0]; congr 1; push_cast; ring
  rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def,
    ← Finset.prod_range_reflect (fun i ↦ 1 - q ^ (2 - 4 * (N : ℤ)) * (q ^ 4) ^ i) N]
  have hprod : (∏ i ∈ Finset.range N, (1 - q ^ (2 - 4 * (N : ℤ)) * (q ^ 4) ^ (N - 1 - i))) =
      ∏ i ∈ Finset.range N, ((-1 : K) * q ^ (-2 - 4 * (i : ℤ)) * (1 - q ^ 2 * (q ^ 4) ^ i)) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hiN : i < N := Finset.mem_range.mp hi
    have hpow : q ^ (2 - 4 * (N : ℤ)) * (q ^ 4) ^ (N - 1 - i) = q ^ (-2 - 4 * (i : ℤ)) := by
      rw [← pow_mul, ← zpow_natCast q (4 * (N - 1 - i)), ← zpow_add₀ hq0]; congr 1; omega
    have hpow2 : q ^ (-2 - 4 * (i : ℤ)) * (q ^ 2 * (q ^ 4) ^ i) = 1 := by
      rw [← pow_mul, ← pow_add, ← zpow_natCast, ← zpow_add₀ hq0,
        show -2 - 4 * (i : ℤ) + ((2 + 4 * i : ℕ) : ℤ) = 0 by push_cast; ring, zpow_zero]
    rw [hpow]; linear_combination -hpow2
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range, hqprod]

private lemma diag_inner_sum_eval {K : Type*} [Field K] {q : K} (hq0 : q ≠ 0) (M : ℕ) :
    (∑ m ∈ Finset.range (M + 1),
        (-1 : K) ^ m *
          q ^ ((m : ℤ) ^ 2 + m + ((M - m : ℕ) : ℤ) ^ 2 - (M - m : ℕ)) *
          (1 - (q ^ 2) ^ (M - m)) * QAnalogue.qBinom (q ^ 4) M m) =
      q ^ ((M : ℤ) ^ 2 - M) * TauCeti.qPochhammer (q ^ (4 - 2 * (M : ℤ))) (q ^ 4) M -
        q ^ ((M : ℤ) ^ 2 + M) * TauCeti.qPochhammer (q ^ (2 - 2 * (M : ℤ))) (q ^ 4) M := by
  rw [QCalculus.qPochhammer_eq_sum_qBinom _ (q ^ 4) M,
    QCalculus.qPochhammer_eq_sum_qBinom _ (q ^ 4) M,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hMm : ((M - m : ℕ) : ℤ) = (M : ℤ) - m := by
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); omega
  have h1 : q ^ ((M : ℤ) ^ 2 - M) * ((q ^ 4) ^ m.choose 2 * (q ^ (4 - 2 * (M : ℤ))) ^ m) =
      q ^ ((m : ℤ) ^ 2 + m + ((M - m : ℕ) : ℤ) ^ 2 - (M - m : ℕ)) := by
    rw [fourth_pow_choose_two q m, ← zpow_natCast (q ^ (4 - 2 * (M : ℤ))) m, ← zpow_mul,
      ← zpow_add₀ hq0, ← zpow_add₀ hq0, hMm]; congr 1; ring
  have h2 : q ^ ((M : ℤ) ^ 2 + M) * ((q ^ 4) ^ m.choose 2 * (q ^ (2 - 2 * (M : ℤ))) ^ m) =
      q ^ ((m : ℤ) ^ 2 + m + ((M - m : ℕ) : ℤ) ^ 2 - (M - m : ℕ)) * (q ^ 2) ^ (M - m) := by
    rw [fourth_pow_choose_two q m, ← zpow_natCast (q ^ (2 - 2 * (M : ℤ))) m, ← zpow_mul,
      ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← pow_mul, ← zpow_natCast q (2 * (M - m)),
      ← zpow_add₀ hq0]; congr 1; push_cast; rw [hMm]; ring
  linear_combination
    -((-1 : K) ^ m * QAnalogue.qBinom (q ^ 4) M m) * h1 +
    ((-1 : K) ^ m * QAnalogue.qBinom (q ^ 4) M m) * h2

private lemma diag_inner_sum_even {K : Type*} [Field K] {q : K} (hq0 : q ≠ 0) {N : ℕ}
    (hN : 1 ≤ N) :
    (∑ m ∈ Finset.range (2 * N + 1),
        (-1 : K) ^ m *
          q ^ ((m : ℤ) ^ 2 + m + ((2 * N - m : ℕ) : ℤ) ^ 2 - (2 * N - m : ℕ)) *
          (1 - (q ^ 2) ^ (2 * N - m)) * QAnalogue.qBinom (q ^ 4) (2 * N) m) =
      -(-1 : K) ^ N * q ^ (2 * (N : ℤ) ^ 2 + 2 * N) *
        TauCeti.qPochhammer (q ^ 2) (q ^ 4) N ^ 2 := by
  rw [diag_inner_sum_eval hq0 (2 * N)]
  have hzero : TauCeti.qPochhammer (q ^ (4 - 2 * ((2 * N : ℕ) : ℤ))) (q ^ 4) (2 * N) = 0 := by
    rw [TauCeti.qPochhammer_eq_zero_iff]; refine ⟨N - 1, by omega, ?_⟩
    rw [← pow_mul, ← zpow_natCast q (4 * (N - 1)), ← zpow_add₀ hq0,
      show 4 - 2 * ((2 * N : ℕ) : ℤ) + ((4 * (N - 1) : ℕ) : ℤ) = 0 by omega, zpow_zero]
  have hsplit : TauCeti.qPochhammer (q ^ (2 - 2 * ((2 * N : ℕ) : ℤ))) (q ^ 4) (2 * N) =
      (-1 : K) ^ N * q ^ (-2 * (N : ℤ) ^ 2) * TauCeti.qPochhammer (q ^ 2) (q ^ 4) N ^ 2 := by
    rw [show 2 - 2 * ((2 * N : ℕ) : ℤ) = 2 - 4 * (N : ℤ) by push_cast; ring,
      show 2 * N = N + N by omega, TauCeti.qPochhammer_add, qPochhammer_neg_shift_eval hq0 N,
      show q ^ (2 - 4 * (N : ℤ)) * (q ^ 4) ^ N = q ^ 2 by
        rw [← pow_mul, ← zpow_natCast q (4 * N), ← zpow_add₀ hq0,
          show 2 - 4 * (N : ℤ) + ((4 * N : ℕ) : ℤ) = 2 by push_cast; ring, zpow_ofNat]]
    ring
  have hqpow : q ^ (((2 * N : ℕ) : ℤ) ^ 2 + (2 * N : ℕ)) * q ^ (-2 * (N : ℤ) ^ 2) =
      q ^ (2 * (N : ℤ) ^ 2 + 2 * N) := by
    rw [← zpow_add₀ hq0]; congr 1; push_cast; ring
  rw [hzero, mul_zero, zero_sub, hsplit]
  linear_combination -((-1 : K) ^ N * TauCeti.qPochhammer (q ^ 2) (q ^ 4) N ^ 2) * hqpow

private lemma diag_inner_sum_odd {K : Type*} [Field K] {q : K} (hq0 : q ≠ 0) (N : ℕ) :
    (∑ m ∈ Finset.range (2 * N + 1 + 1),
        (-1 : K) ^ m *
          q ^ ((m : ℤ) ^ 2 + m + ((2 * N + 1 - m : ℕ) : ℤ) ^ 2 - (2 * N + 1 - m : ℕ)) *
          (1 - (q ^ 2) ^ (2 * N + 1 - m)) * QAnalogue.qBinom (q ^ 4) (2 * N + 1) m) =
      (-1 : K) ^ N * q ^ (2 * (N : ℤ) ^ 2 + 2 * N) *
        TauCeti.qPochhammer (q ^ 2) (q ^ 4) N * TauCeti.qPochhammer (q ^ 2) (q ^ 4) (N + 1) := by
  rw [diag_inner_sum_eval hq0 (2 * N + 1)]
  have hzero :
      TauCeti.qPochhammer (q ^ (2 - 2 * ((2 * N + 1 : ℕ) : ℤ))) (q ^ 4) (2 * N + 1) = 0 := by
    rw [TauCeti.qPochhammer_eq_zero_iff]; refine ⟨N, by omega, ?_⟩
    rw [← pow_mul, ← zpow_natCast q (4 * N), ← zpow_add₀ hq0,
      show 2 - 2 * ((2 * N + 1 : ℕ) : ℤ) + ((4 * N : ℕ) : ℤ) = 0 by push_cast; ring, zpow_zero]
  have hsplit : TauCeti.qPochhammer (q ^ (4 - 2 * ((2 * N + 1 : ℕ) : ℤ))) (q ^ 4) (2 * N + 1) =
      (-1 : K) ^ N * q ^ (-2 * (N : ℤ) ^ 2) * TauCeti.qPochhammer (q ^ 2) (q ^ 4) N *
        TauCeti.qPochhammer (q ^ 2) (q ^ 4) (N + 1) := by
    rw [show 4 - 2 * ((2 * N + 1 : ℕ) : ℤ) = 2 - 4 * (N : ℤ) by push_cast; ring,
      show 2 * N + 1 = N + (N + 1) by omega, TauCeti.qPochhammer_add,
      qPochhammer_neg_shift_eval hq0 N,
      show q ^ (2 - 4 * (N : ℤ)) * (q ^ 4) ^ N = q ^ 2 by
        rw [← pow_mul, ← zpow_natCast q (4 * N), ← zpow_add₀ hq0,
          show 2 - 4 * (N : ℤ) + ((4 * N : ℕ) : ℤ) = 2 by push_cast; ring, zpow_ofNat]]
  have hqpow : q ^ (((2 * N + 1 : ℕ) : ℤ) ^ 2 - (2 * N + 1 : ℕ)) * q ^ (-2 * (N : ℤ) ^ 2) =
      q ^ (2 * (N : ℤ) ^ 2 + 2 * N) := by
    rw [← zpow_add₀ hq0]; congr 1; push_cast; ring
  rw [hzero, mul_zero, sub_zero, hsplit]
  linear_combination ((-1 : K) ^ N * TauCeti.qPochhammer (q ^ 2) (q ^ 4) N *
    TauCeti.qPochhammer (q ^ 2) (q ^ 4) (N + 1)) * hqpow

private lemma auxHPlus_eq_invQPoch_sum {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (ω : ℤ) {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    auxHPlus ω q =
      q ^ (ω ^ 2 : ℤ) * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) /
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
        (1 - TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) * (1 - q ^ (2 * ω)) *
          ∑' N : ℤ, q ^ (4 * N ^ 2 + 2 * N + 4 * N * ω) *
            QSeries.A2Bailey.invQPoch (q ^ 4) N *
            QSeries.A2Bailey.invQPoch (q ^ 4) (N + ω)) := by
  have hQ : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq (by decide)
  have hQ4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one hq (by decide)
  have hQ40 : q ^ 4 ≠ 0 := pow_ne_zero 4 hq0
  have hQ4inf : TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ4 hQ4
  rw [auxHPlus_eq_diag_sum ω hq hq0]; congr 1
  set G : ℕ → 𝕜 := fun N ↦
    (-1 : 𝕜) ^ N * q ^ (2 * (N : ℤ) ^ 2 + 2 * N + 4 * N * ω) *
      TauCeti.qPochhammer (q ^ 2) (q ^ 4) N / TauCeti.qPochhammer (q ^ 4) (q ^ 4) N
  have hG_eq : ∀ N : ℕ, G N =
      (-1 : 𝕜) ^ N * (q ^ 4) ^ N.choose 2 * TauCeti.qPochhammer (q ^ 2) (q ^ 4) N *
        TauCeti.qPochhammerInf (0 * (q ^ 4) ^ N) (q ^ 4) /
        TauCeti.qPochhammer (q ^ 4) (q ^ 4) N * (q ^ (4 + 4 * ω)) ^ N := fun N ↦ by
    dsimp only [G]
    rw [zero_mul, TauCeti.qPochhammerInf_zero_left, mul_one, fourth_pow_choose_two q N,
      ← zpow_natCast (q ^ (4 + 4 * ω)) N, ← zpow_mul]
    have hexp : q ^ (2 * (N : ℤ) ^ 2 - 2 * N) * q ^ ((4 + 4 * ω) * (N : ℤ)) =
        q ^ (2 * (N : ℤ) ^ 2 + 2 * N + 4 * N * ω) := by
      rw [← zpow_add₀ hq0]; congr 1; ring
    rw [← hexp]; ring
  have hG_sum : Summable G :=
    (summable_norm_confluent_heine_lhs (q ^ 2) 0 (q ^ (4 + 4 * ω)) hQ4).of_norm.congr
      fun N ↦ (hG_eq N).symm
  set D : ℕ → 𝕜 := fun M ↦
    q ^ (2 * (M : ℤ) * ω) / TauCeti.qPochhammer (q ^ 2) (q ^ 2) M *
      ∑ m ∈ Finset.range (M + 1),
        (-1 : 𝕜) ^ m *
          q ^ ((m : ℤ) ^ 2 + m + ((M - m : ℕ) : ℤ) ^ 2 - (M - m : ℕ)) *
          (1 - (q ^ 2) ^ (M - m)) * QAnalogue.qBinom (q ^ 4) M m
  have hDeven : ∀ N : ℕ, D (2 * N) = if N = 0 then 0 else -G N := fun N ↦ by
    rcases N with _ | k
    · simp [D]
    · simp only [Nat.succ_ne_zero, ↓reduceIte]; dsimp only [D, G]
      rw [diag_inner_sum_even hq0 (Nat.succ_pos k),
        QCalculus.qPochhammer_two_mul (q ^ 2) (q ^ 2) (k + 1),
        show (q ^ 2) ^ 2 = q ^ 4 by ring, show q ^ 2 * q ^ 2 = q ^ 4 by ring]
      have hne := QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hQ4
        (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ4 hQ) (k + 1)
      have hne4 := qPochhammer_self_ne_zero_of_norm_lt_one hQ4 (k + 1)
      have hexp : q ^ (2 * ((2 * (k + 1) : ℕ) : ℤ) * ω) *
          q ^ (2 * ((k + 1 : ℕ) : ℤ) ^ 2 + 2 * (k + 1 : ℕ)) =
          q ^ (2 * ((k + 1 : ℕ) : ℤ) ^ 2 + 2 * (k + 1 : ℕ) + 4 * (k + 1 : ℕ) * ω) := by
        rw [← zpow_add₀ hq0]; congr 1; push_cast; ring
      rw [← hexp]; field_simp [hne, hne4]
  have hDodd : ∀ N : ℕ, D (2 * N + 1) = q ^ (2 * ω) * G N := fun N ↦ by
    dsimp only [D, G]
    rw [diag_inner_sum_odd hq0 N, QCalculus.qPochhammer_two_mul_add_one (q ^ 2) (q ^ 2) N,
      show (q ^ 2) ^ 2 = q ^ 4 by ring, show q ^ 2 * q ^ 2 = q ^ 4 by ring,
      mul_right_comm (1 - q ^ 2), ← TauCeti.qPochhammer_succ_left (q ^ 2) (q ^ 4) N]
    have hne := QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hQ4
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ4 hQ) (N + 1)
    have hne4 := qPochhammer_self_ne_zero_of_norm_lt_one hQ4 N
    have hexp : q ^ (2 * ((2 * N + 1 : ℕ) : ℤ) * ω) * q ^ (2 * (N : ℤ) ^ 2 + 2 * N) =
        q ^ (2 * ω) * q ^ (2 * (N : ℤ) ^ 2 + 2 * N + 4 * N * ω) := by
      rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; push_cast; ring
    have hmul : q ^ (2 * ((2 * N + 1 : ℕ) : ℤ) * ω) * ((-1 : 𝕜) ^ N *
        q ^ (2 * (N : ℤ) ^ 2 + 2 * N) * TauCeti.qPochhammer (q ^ 2) (q ^ 4) N *
        TauCeti.qPochhammer (q ^ 2) (q ^ 4) (N + 1)) =
        q ^ (2 * ω) * (-1 : 𝕜) ^ N * q ^ (2 * (N : ℤ) ^ 2 + 2 * N + 4 * N * ω) *
        TauCeti.qPochhammer (q ^ 2) (q ^ 4) N * TauCeti.qPochhammer (q ^ 2) (q ^ 4) (N + 1) := by
      linear_combination ((-1 : 𝕜) ^ N * TauCeti.qPochhammer (q ^ 2) (q ^ 4) N *
        TauCeti.qPochhammer (q ^ 2) (q ^ 4) (N + 1)) * hexp
    rw [div_mul_eq_mul_div, hmul]; field_simp [hne, hne4]
  have hDeven_sum : Summable fun N : ℕ ↦ D (2 * N) := by
    rw [← summable_nat_add_iff 1]
    exact (hG_sum.neg.comp_injective (add_left_injective 1)).congr fun N ↦ by simp [hDeven]
  have hDodd_sum : Summable fun N : ℕ ↦ D (2 * N + 1) :=
    (hG_sum.mul_left (q ^ (2 * ω))).congr fun N ↦ (hDodd N).symm
  have hD_eval : (∑' M : ℕ, D M) = 1 - (1 - q ^ (2 * ω)) * ∑' N : ℕ, G N := by
    rw [← tsum_even_add_odd hDeven_sum hDodd_sum]
    have hE : (∑' N : ℕ, D (2 * N)) = 1 - ∑' N : ℕ, G N := by
      rw [← hDeven_sum.sum_add_tsum_nat_add 1, Finset.sum_range_one, hDeven 0,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, zero_add,
        ← hG_sum.sum_add_tsum_nat_add 1, Finset.sum_range_one, show G 0 = 1 by simp [G]]
      simp only [hDeven, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, tsum_neg]
      ring
    have hO : (∑' N : ℕ, D (2 * N + 1)) = q ^ (2 * ω) * ∑' N : ℕ, G N := by
      simp_rw [hDodd]; rw [tsum_mul_left]
    rw [hE, hO]; ring
  have hG_heine : (∑' N : ℕ, G N) =
      TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) *
        ∑' N : ℤ, q ^ (4 * N ^ 2 + 2 * N + 4 * N * ω) *
          QSeries.A2Bailey.invQPoch (q ^ 4) N * QSeries.A2Bailey.invQPoch (q ^ 4) (N + ω) := by
    rw [show (∑' N : ℕ, G N) = _ from tsum_congr hG_eq,
      tsum_confluent_heine_second (q ^ 2) 0 (q ^ (4 + 4 * ω)) hQ4]
    have hnat : (∑' m : ℕ, (-1 : 𝕜) ^ m * (q ^ 4) ^ m.choose 2 *
          (∏ j ∈ Finset.range m, (0 - q ^ 2 * q ^ (4 + 4 * ω) * (q ^ 4) ^ j)) *
          TauCeti.qPochhammerInf (q ^ (4 + 4 * ω) * (q ^ 4) ^ m) (q ^ 4) /
          TauCeti.qPochhammer (q ^ 4) (q ^ 4) m) =
        TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) *
          ∑' m : ℕ, q ^ (4 * (m : ℤ) ^ 2 + 2 * m + 4 * m * ω) *
            QSeries.A2Bailey.invQPoch (q ^ 4) m *
            QSeries.A2Bailey.invQPoch (q ^ 4) ((m : ℤ) + ω) := by
      rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
      have hprod : (∏ j ∈ Finset.range m, (0 - q ^ 2 * q ^ (4 + 4 * ω) * (q ^ 4) ^ j)) =
          (-1 : 𝕜) ^ m * (q ^ 4) ^ m.choose 2 * (q ^ (6 + 4 * ω)) ^ m := by
        have hstep : ∀ j : ℕ, (0 : 𝕜) - q ^ 2 * q ^ (4 + 4 * ω) * (q ^ 4) ^ j =
            (-1 : 𝕜) * q ^ (6 + 4 * ω) * (q ^ 4) ^ j := fun j ↦ by
          rw [zero_sub, show q ^ 2 = q ^ (2 : ℤ) by simp, ← zpow_add₀ hq0,
            show (2 : ℤ) + (4 + 4 * ω) = 6 + 4 * ω by ring]; ring
        simp_rw [hstep]
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
          Finset.card_range, Finset.prod_pow_eq_pow_sum, Finset.sum_range_id,
          ← Nat.choose_two_right]
        ring
      have hshift : TauCeti.qPochhammerInf (q ^ (4 + 4 * ω) * (q ^ 4) ^ m) (q ^ 4) =
          TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) *
            QSeries.A2Bailey.invQPoch (q ^ 4) ((m : ℤ) + ω) := by
        rw [← qPochhammerInf_shift_div_eq_invQPoch hQ4 hQ40 ((m : ℤ) + ω),
          mul_div_cancel₀ _ hQ4inf]
        congr 1
        rw [← zpow_natCast (q ^ 4) m, show (q ^ 4 : 𝕜) = q ^ (4 : ℤ) by simp, ← zpow_mul,
          ← zpow_mul, ← zpow_add₀ hq0]; congr 1; ring
      have hsign : (-1 : 𝕜) ^ m * (-1 : 𝕜) ^ m = 1 := by rw [← mul_pow]; norm_num
      have hexp : (q ^ 4) ^ m.choose 2 * (q ^ 4) ^ m.choose 2 * (q ^ (6 + 4 * ω)) ^ m =
          q ^ (4 * (m : ℤ) ^ 2 + 2 * m + 4 * m * ω) := by
        rw [fourth_pow_choose_two q m, ← zpow_natCast (q ^ (6 + 4 * ω)) m, ← zpow_mul,
          ← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; ring
      rw [hprod, hshift, QSeries.A2Bailey.invQPoch_natCast, div_eq_mul_inv, ← hexp]
      linear_combination
        ((q ^ 4) ^ m.choose 2 * (q ^ 4) ^ m.choose 2 * (q ^ (6 + 4 * ω)) ^ m *
          TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) * (TauCeti.qPochhammer (q ^ 4) (q ^ 4) m)⁻¹ *
          QSeries.A2Bailey.invQPoch (q ^ 4) ((m : ℤ) + ω)) * hsign
    rw [hnat]; congr 1
    refine tsum_eq_tsum_of_inj_support (fun m : ℕ ↦ (m : ℤ)) (fun _ _ h ↦ Int.ofNat.inj h)
      (fun N hN ↦ ?_) (fun _ ↦ rfl)
    by_cases hneg : N < 0
    · exact absurd (by rw [QSeries.A2Bailey.invQPoch_of_neg _ hneg]; simp) hN
    · exact ⟨N.toNat, by omega⟩
  change (∑' M : ℕ, D M) = _
  rw [hD_eval, hG_heine]; ring

/-- Core functional relation `\eqref{eq:H-relation}`:
$H^+_\omega(q) + H^+_{-\omega}(q) = 2 q^{\omega^2} (-q^2; q^2)_\infty / (q^2; q^2)_\infty$ for
all $\omega \in \mathbb{Z}$ and $\lVert q \rVert < 1$. -/
theorem auxHPlus_add_neg {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] (ω : ℤ)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    auxHPlus ω q + auxHPlus (-ω) q =
      2 * q ^ (ω ^ 2).toNat * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) /
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    have h0 : ∀ z : ℤ, auxHPlus z (0 : 𝕜) = if z = 0 then 1 else 0 := fun z ↦ by
      rw [auxHPlus_def]
      change (∑' p : ℤ × ℤ, hTerm z (0 : 𝕜) p) = _
      simp_rw [hTerm_zero_right]
      by_cases hz : z = 0
      · subst hz; simp [tsum_eq_single ((0 : ℤ), (0 : ℤ))]
      · simp [hz]
    simp only [h0, neg_eq_zero]
    by_cases hω : ω = 0
    · subst hω; simp [TauCeti.qPochhammerInf_zero_right]; ring
    · have hpos : (ω ^ 2).toNat ≠ 0 := by have := sq_pos_of_ne_zero hω; omega
      simp [hω, zero_pow hpos]
  · rw [auxHPlus_eq_invQPoch_sum ω hq hq0, auxHPlus_eq_invQPoch_sum (-ω) hq hq0, neg_sq]
    have hshift : (1 - q ^ (2 * -ω)) *
        (∑' N : ℤ, q ^ (4 * N ^ 2 + 2 * N + 4 * N * -ω) *
          QSeries.A2Bailey.invQPoch (q ^ 4) N * QSeries.A2Bailey.invQPoch (q ^ 4) (N + -ω)) =
        -(1 - q ^ (2 * ω)) *
          ∑' N : ℤ, q ^ (4 * N ^ 2 + 2 * N + 4 * N * ω) *
            QSeries.A2Bailey.invQPoch (q ^ 4) N * QSeries.A2Bailey.invQPoch (q ^ 4) (N + ω) := by
      rw [← (Equiv.addRight ω).tsum_eq, ← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun N ↦ ?_
      change (1 - q ^ (2 * -ω)) * (q ^ (4 * (N + ω) ^ 2 + 2 * (N + ω) + 4 * (N + ω) * -ω) *
        QSeries.A2Bailey.invQPoch (q ^ 4) (N + ω) *
        QSeries.A2Bailey.invQPoch (q ^ 4) (N + ω + -ω)) = _
      rw [add_neg_cancel_right,
        show q ^ (4 * (N + ω) ^ 2 + 2 * (N + ω) + 4 * (N + ω) * -ω) =
          q ^ (2 * ω) * q ^ (4 * N ^ 2 + 2 * N + 4 * N * ω) by
          rw [← zpow_add₀ hq0]; congr 1; ring]
      have hfac : (1 - q ^ (2 * -ω)) * q ^ (2 * ω) = -(1 - q ^ (2 * ω)) := by
        rw [sub_mul, one_mul, ← zpow_add₀ hq0, show 2 * -ω + 2 * ω = 0 by ring, zpow_zero]; ring
      linear_combination
        (q ^ (4 * N ^ 2 + 2 * N + 4 * N * ω) * QSeries.A2Bailey.invQPoch (q ^ 4) N *
          QSeries.A2Bailey.invQPoch (q ^ 4) (N + ω)) * hfac
    have hmul : TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) * (1 - q ^ (2 * -ω)) *
        (∑' N : ℤ, q ^ (4 * N ^ 2 + 2 * N + 4 * N * -ω) *
          QSeries.A2Bailey.invQPoch (q ^ 4) N * QSeries.A2Bailey.invQPoch (q ^ 4) (N + -ω)) =
        -(TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) * (1 - q ^ (2 * ω)) *
          ∑' N : ℤ, q ^ (4 * N ^ 2 + 2 * N + 4 * N * ω) *
            QSeries.A2Bailey.invQPoch (q ^ 4) N * QSeries.A2Bailey.invQPoch (q ^ 4) (N + ω)) := by
      rw [mul_assoc, hshift]; ring
    rw [hmul, ← zpow_natCast q (ω ^ 2).toNat, Int.toNat_of_nonneg (sq_nonneg ω)]; ring

private lemma hMinusTerm_factor_s {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (ω r : ℤ) (n : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (-1 : 𝕜) ^ (r + ((n : ℤ) - 1)) * hTerm (-ω) q (r, (n : ℤ) - 1) =
      -(-1 : 𝕜) ^ r * q ^ (r ^ 2 + r - ω) * QSeries.A2Bailey.invQPoch (q ^ 2) (r - ω) /
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
        ((-1 : 𝕜) ^ n * (q ^ 2) ^ n.choose 2 *
          TauCeti.qPochhammer ((q ^ 2) ^ (r + 1)) (q ^ 2) n *
          TauCeti.qPochhammerInf ((q ^ 2) ^ ω * (q ^ 2) ^ n) (q ^ 2) /
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) n * (1 : 𝕜) ^ n) := by
  set Q : 𝕜 := q ^ 2
  have hQ : ‖Q‖ < 1 := norm_pow_lt_one hq (by decide)
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq0
  have hshift : TauCeti.qPochhammerInf (Q ^ ω * Q ^ n) Q / TauCeti.qPochhammerInf Q Q =
      QSeries.A2Bailey.invQPoch Q ((n : ℤ) + ω - 1) := by
    rw [← zpow_natCast Q n, ← zpow_add₀ hQ0, show ω + (n : ℤ) = 1 + ((n : ℤ) + ω - 1) by ring]
    exact qPochhammerInf_shift_div_eq_invQPoch hQ hQ0 ((n : ℤ) + ω - 1)
  have hRHS :
      -(-1 : 𝕜) ^ r * q ^ (r ^ 2 + r - ω) * QSeries.A2Bailey.invQPoch Q (r - ω) /
          TauCeti.qPochhammerInf Q Q *
          ((-1 : 𝕜) ^ n * Q ^ n.choose 2 * TauCeti.qPochhammer (Q ^ (r + 1)) Q n *
            TauCeti.qPochhammerInf (Q ^ ω * Q ^ n) Q / TauCeti.qPochhammer Q Q n * (1 : 𝕜) ^ n) =
        -(-1 : 𝕜) ^ r * (-1 : 𝕜) ^ n * q ^ (r ^ 2 + r - ω) *
          QSeries.A2Bailey.invQPoch Q (r - ω) *
          (Q ^ n.choose 2 * TauCeti.qPochhammer (Q ^ (r + 1)) Q n *
            QSeries.A2Bailey.invQPoch Q ((n : ℤ) + ω - 1) / TauCeti.qPochhammer Q Q n) := by
    rw [one_pow, mul_one, ← hshift]; ring
  rw [hRHS]
  by_cases hrω : r - ω < 0
  · rw [hTerm_eq_zero_of_not_support (p := (r, (n : ℤ) - 1)) (by omega), mul_zero,
      QSeries.A2Bailey.invQPoch_of_neg Q hrω, mul_zero, zero_mul]
  · by_cases hnω : (n : ℤ) + ω - 1 < 0
    · rw [hTerm_eq_zero_of_not_support (p := (r, (n : ℤ) - 1)) (by omega), mul_zero,
        QSeries.A2Bailey.invQPoch_of_neg Q hnω, mul_zero, zero_div, mul_zero]
    · by_cases hr0 : r < 0
      · rw [hTerm_eq_zero_of_not_support (p := (r, (n : ℤ) - 1)) (by omega), mul_zero]
        have hP : TauCeti.qPochhammer (Q ^ (r + 1)) Q n = 0 := by
          rw [TauCeti.qPochhammer_eq_zero_iff]; refine ⟨(-r - 1).toNat, by omega, ?_⟩
          rw [← zpow_natCast, ← zpow_add₀ hQ0,
            show r + 1 + ((-r - 1).toNat : ℤ) = 0 by omega, zpow_zero]
        rw [hP, mul_zero, zero_mul, zero_div, mul_zero]
      · push Not at hrω hnω hr0
        lift r to ℕ using hr0
        obtain ⟨_, hexp, _⟩ := hTerm_support_bounds (Int.natCast_nonneg r)
          (by omega : 0 ≤ (r : ℤ) + -ω) (by omega : -ω ≤ (n : ℤ) - 1)
        have hsign : (-1 : 𝕜) ^ ((r : ℤ) + ((n : ℤ) - 1)) =
            -(-1 : 𝕜) ^ (r : ℤ) * (-1 : 𝕜) ^ n := by
          rw [show (r : ℤ) + ((n : ℤ) - 1) = (r : ℤ) + (n : ℤ) + (-1 : ℤ) by ring,
            zpow_add₀ (by norm_num : (-1 : 𝕜) ≠ 0), zpow_add₀ (by norm_num : (-1 : 𝕜) ≠ 0),
            zpow_neg_one, inv_neg, inv_one, zpow_natCast, zpow_natCast]
          ring
        have hqtot : q ^ ((r : ℤ) ^ 2 + r + ((n : ℤ) - 1) ^ 2 + ((n : ℤ) - 1) + -ω).toNat =
            q ^ ((r : ℤ) ^ 2 + r - ω) * Q ^ n.choose 2 := by
          rw [← zpow_natCast, Int.toNat_of_nonneg hexp, sq_pow_choose_two q n, ← zpow_add₀ hq0]
          congr 1; ring
        have hbin1 := qBinomInt_eq_qPochhammer_mul_invQPoch
          (one_sub_pow_ne_zero_of_norm_lt_one hQ) (by omega : 0 ≤ (r : ℤ) + ((n : ℤ) - 1))
          ((r : ℤ) + -ω)
        have hbin2 := qBinomInt_eq_qPochhammer_mul_invQPoch
          (one_sub_pow_ne_zero_of_norm_lt_one hQ) (by omega : 0 ≤ (r : ℤ) + ((n : ℤ) - 1) + 1)
          (r : ℤ)
        have hRadd : TauCeti.qPochhammer Q Q ((r : ℤ) + ((n : ℤ) - 1) + 1).toNat =
            TauCeti.qPochhammer Q Q r * TauCeti.qPochhammer (Q ^ ((r : ℤ) + 1)) Q n := by
          rw [show ((r : ℤ) + ((n : ℤ) - 1) + 1).toNat = r + n by omega, TauCeti.qPochhammer_add,
            show Q * Q ^ r = Q ^ ((r : ℤ) + 1) by rw [← pow_succ', ← zpow_natCast]; congr 1]
        dsimp only [hTerm]
        change (-1 : 𝕜) ^ ((r : ℤ) + ((n : ℤ) - 1)) *
            (q ^ ((r : ℤ) ^ 2 + r + ((n : ℤ) - 1) ^ 2 + ((n : ℤ) - 1) + -ω).toNat /
              TauCeti.qPochhammer Q Q ((r : ℤ) + ((n : ℤ) - 1)).toNat *
              qBinomInt Q ((r : ℤ) + ((n : ℤ) - 1)) ((r : ℤ) + -ω) *
              qBinomInt Q ((r : ℤ) + ((n : ℤ) - 1) + 1) r) = _
        rw [hsign, hqtot, hbin1, hbin2, hRadd,
          show (r : ℤ) + ((n : ℤ) - 1) - ((r : ℤ) + -ω) = (n : ℤ) + ω - 1 by ring,
          show (r : ℤ) + ((n : ℤ) - 1) + 1 - r = (n : ℤ) by ring,
          show (r : ℤ) + -ω = (r : ℤ) - ω by ring,
          QSeries.A2Bailey.invQPoch_natCast Q r, QSeries.A2Bailey.invQPoch_natCast Q n]
        have h1 := qPochhammer_self_ne_zero_of_norm_lt_one hQ ((r : ℤ) + ((n : ℤ) - 1)).toNat
        have h2 := qPochhammer_self_ne_zero_of_norm_lt_one hQ r
        field_simp [h1, h2]

private lemma auxHMinus_eq_symm_double {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (ω : ℤ) {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    auxHMinus ω q =
      -(-1 : 𝕜) ^ ω * q ^ (ω ^ 2 : ℤ) *
        ∑' s : ℕ, ∑' r : ℕ,
          (-1 : 𝕜) ^ (r + s) *
            q ^ ((r : ℤ) ^ 2 + r + (s : ℤ) ^ 2 - s + 2 * r * ω + 2 * s * ω) *
            (1 - (q ^ 2) ^ s) * TauCeti.qPochhammer (q ^ 2) (q ^ 2) (r + s) /
            (TauCeti.qPochhammer (q ^ 2) (q ^ 2) r ^ 2 *
              TauCeti.qPochhammer (q ^ 2) (q ^ 2) s ^ 2) := by
  set Q : 𝕜 := q ^ 2
  have hQ : ‖Q‖ < 1 := norm_pow_lt_one hq (by decide)
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq0
  have hQinf : TauCeti.qPochhammerInf Q Q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ hQ
  have hstep1 : auxHMinus ω q =
      ∑' s : ℤ, ∑' r : ℕ, (-1 : 𝕜) ^ ((r : ℤ) + s) * hTerm ω q (r, s) := by
    rw [auxHMinus_def, show (fun p : ℤ × ℤ ↦ (-1 : 𝕜) ^ (p.1 + p.2) *
          q ^ (p.1 ^ 2 + p.1 + p.2 ^ 2 + p.2 + ω).toNat /
            TauCeti.qPochhammer Q Q (p.1 + p.2).toNat *
            qBinomInt Q (p.1 + p.2) (p.1 + ω) * qBinomInt Q (p.1 + p.2 + 1) p.1) =
        (fun p : ℤ × ℤ ↦ (-1 : 𝕜) ^ (p.1 + p.2) * hTerm ω q p) from
      funext fun p ↦ by dsimp only [hTerm]; ring, (summable_hMinusTerm ω hq).tsum_prod]
    have hsum :
        Summable (Function.uncurry fun s r : ℤ ↦ (-1 : 𝕜) ^ (r + s) * hTerm ω q (r, s)) :=
      ((summable_hMinusTerm ω hq).comp_injective Prod.swap_injective).congr fun ⟨s, r⟩ ↦ by
        simp [Function.uncurry, add_comm]
    rw [hsum.tsum_comm]
    refine tsum_congr fun s ↦ (tsum_eq_tsum_of_inj_support (fun r : ℕ ↦ (r : ℤ))
      (fun _ _ h ↦ Int.ofNat.inj h) (fun r hr ↦ ?_) (fun _ ↦ rfl)).symm
    by_cases hneg : r < 0
    · exact absurd (by rw [hTerm_eq_zero_of_not_support (p := (r, s)) (by omega), mul_zero]) hr
    · exact ⟨r.toNat, by omega⟩
  have hinner : ∀ s : ℤ, (∑' r : ℕ, (-1 : 𝕜) ^ ((r : ℤ) + s) * hTerm ω q (r, s)) =
      (-1 : 𝕜) ^ s * q ^ (s ^ 2 + s + ω) * QSeries.A2Bailey.invQPoch Q (s - ω) *
        ∑' r : ℕ, (-1 : 𝕜) ^ r * Q ^ r.choose 2 *
          TauCeti.qPochhammer (Q ^ (s + 2 - ω)) Q r /
            TauCeti.qPochhammer Q Q r ^ 2 * (Q ^ (1 + ω)) ^ r := fun s ↦ by
    have hfac : ∀ r : ℕ, (-1 : 𝕜) ^ ((r : ℤ) + s) * hTerm ω q (r, s) =
        (-1 : 𝕜) ^ s * q ^ (s ^ 2 + s + ω) * QSeries.A2Bailey.invQPoch Q (s - ω) /
            TauCeti.qPochhammerInf Q Q *
          ((-1 : 𝕜) ^ r * Q ^ r.choose 2 * TauCeti.qPochhammer (Q ^ (s + 2)) Q r *
            TauCeti.qPochhammerInf (Q ^ (1 + ω) * Q ^ r) Q / TauCeti.qPochhammer Q Q r *
            Q ^ r) := fun r ↦ by
      rw [hTerm_factor_r ω s r hq hq0, zpow_add₀ (by norm_num : (-1 : 𝕜) ≠ 0), zpow_natCast,
        neg_eq_neg_one_mul Q, mul_pow]
      have hsign : (-1 : 𝕜) ^ r * (-1 : 𝕜) ^ r = 1 := by rw [← mul_pow]; norm_num
      linear_combination
        ((-1 : 𝕜) ^ s * q ^ (s ^ 2 + s + ω) * QSeries.A2Bailey.invQPoch Q (s - ω) /
          TauCeti.qPochhammerInf Q Q * ((-1 : 𝕜) ^ r * Q ^ r.choose 2 *
          TauCeti.qPochhammer (Q ^ (s + 2)) Q r * TauCeti.qPochhammerInf (Q ^ (1 + ω) * Q ^ r) Q /
          TauCeti.qPochhammer Q Q r * Q ^ r)) * hsign
    simp_rw [hfac, tsum_mul_left]
    rw [tsum_confluent_heine_second_div (Q ^ (s + 2)) hQ (zpow_ne_zero _ hQ0) hQinf,
      show Q ^ (s + 2) * Q / Q ^ (1 + ω) = Q ^ (s + 2 - ω) by
        rw [← zpow_add_one₀ hQ0, ← zpow_sub₀ hQ0]; congr 1; ring,
      ← mul_assoc, div_mul_cancel₀ _ hQinf]
    congr 1; exact tsum_congr fun r ↦ by rw [sq]
  rw [hstep1]; simp_rw [hinner]; rw [← tsum_mul_left]
  refine (tsum_eq_tsum_of_inj_support (fun s : ℕ ↦ (s : ℤ) + ω - 1)
    (fun a b h ↦ by dsimp only at h; omega) (fun s hs ↦ ?_) (fun s ↦ ?_)).symm
  · by_cases hlt : s < ω
    · exact absurd (by rw [QSeries.A2Bailey.invQPoch_of_neg Q (by omega)]; simp) hs
    · exact ⟨(s - ω).toNat + 1, by omega⟩
  · rcases s with _ | s'
    · rw [QSeries.A2Bailey.invQPoch_of_neg Q (by omega : (0 : ℕ) + ω - 1 - ω < 0)]; simp
    · rw [← tsum_mul_left, ← tsum_mul_left]; refine tsum_congr fun r ↦ ?_
      have hsub : ((s' + 1 : ℕ) : ℤ) + ω - 1 - ω = (s' : ℤ) := by push_cast; ring
      have hsign : (-1 : 𝕜) ^ (((s' + 1 : ℕ) : ℤ) + ω - 1) =
          -(-1 : 𝕜) ^ ω * (-1 : 𝕜) ^ (s' + 1 : ℕ) := by
        rw [show ((s' + 1 : ℕ) : ℤ) + ω - 1 = ω + ((s' + 1 : ℕ) : ℤ) + (-1 : ℤ) by ring,
          zpow_add₀ (by norm_num : (-1 : 𝕜) ≠ 0), zpow_add₀ (by norm_num : (-1 : 𝕜) ≠ 0),
          zpow_neg_one, inv_neg, inv_one, zpow_natCast]; ring
      have hexp_s : (((s' + 1 : ℕ) : ℤ) + ω - 1) ^ 2 + (((s' + 1 : ℕ) : ℤ) + ω - 1) + ω =
          ω ^ 2 + ((s' + 1 : ℕ) : ℤ) ^ 2 - (s' + 1 : ℕ) + 2 * (s' + 1 : ℕ) * ω := by
        push_cast; ring
      have hexp_r : Q ^ r.choose 2 * (Q ^ (1 + ω)) ^ r =
          q ^ ((r : ℤ) ^ 2 + r + 2 * (r : ℤ) * ω) := by
        rw [sq_pow_choose_two q r, ← zpow_natCast (Q ^ (1 + ω)) r, ← zpow_mul,
          show Q = q ^ (2 : ℤ) by simp [Q], ← zpow_mul, ← zpow_add₀ hq0]; congr 1; ring
      have hinv_s : QSeries.A2Bailey.invQPoch Q (s' : ℤ) =
          (1 - Q ^ (s' + 1)) / TauCeti.qPochhammer Q Q (s' + 1) := by
        rw [QSeries.A2Bailey.invQPoch_natCast, TauCeti.qPochhammer_succ Q Q s',
          show Q * Q ^ s' = Q ^ (s' + 1) by rw [pow_succ']]
        have h1 := qPochhammer_self_ne_zero_of_norm_lt_one hQ s'
        have h2 := one_sub_pow_ne_zero_of_norm_lt_one hQ s'
        field_simp [h1, h2]
      have hpoch_add : TauCeti.qPochhammer (Q ^ (((s' + 1 : ℕ) : ℤ) + ω - 1 + 2 - ω)) Q r =
          TauCeti.qPochhammer Q Q (r + (s' + 1)) / TauCeti.qPochhammer Q Q (s' + 1) := by
        have hne := qPochhammer_self_ne_zero_of_norm_lt_one hQ (s' + 1)
        rw [add_comm r (s' + 1), TauCeti.qPochhammer_add, mul_div_cancel_left₀ _ hne,
          show ((s' + 1 : ℕ) : ℤ) + ω - 1 + 2 - ω = ((s' + 2 : ℕ) : ℤ) by push_cast; ring,
          zpow_natCast, ← pow_succ']
      have hq_comb : q ^ (ω ^ 2 + ((s' + 1 : ℕ) : ℤ) ^ 2 - (s' + 1 : ℕ) +
            2 * (s' + 1 : ℕ) * ω) * (Q ^ r.choose 2 * (Q ^ (1 + ω)) ^ r) =
          q ^ (ω ^ 2 : ℤ) * q ^ ((r : ℤ) ^ 2 + r + ((s' + 1 : ℕ) : ℤ) ^ 2 - (s' + 1 : ℕ) +
            2 * r * ω + 2 * (s' + 1 : ℕ) * ω) := by
        rw [hexp_r, ← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; ring
      rw [hsub, hsign, hexp_s, hinv_s, hpoch_add, pow_add (-1 : 𝕜) r (s' + 1)]
      linear_combination
        ((-1 : 𝕜) ^ ω * (-1 : 𝕜) ^ r * (-1 : 𝕜) ^ (s' + 1) * (1 - Q ^ (s' + 1)) *
          TauCeti.qPochhammer Q Q (r + (s' + 1)) /
          (TauCeti.qPochhammer Q Q r ^ 2 * TauCeti.qPochhammer Q Q (s' + 1) ^ 2)) * hq_comb

private lemma auxHMinus_neg_inner {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (ω r : ℤ) {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (∑' n : ℕ, (-1 : 𝕜) ^ (r + ((n : ℤ) - 1)) * hTerm (-ω) q (r, (n : ℤ) - 1)) =
      -(-1 : 𝕜) ^ r * q ^ (r ^ 2 + r - ω) * QSeries.A2Bailey.invQPoch (q ^ 2) (r - ω) *
        ∑' s : ℕ, (-1 : 𝕜) ^ s * (q ^ 2) ^ s.choose 2 * (1 - (q ^ 2) ^ s) *
          TauCeti.qPochhammer ((q ^ 2) ^ (r + 1 - ω)) (q ^ 2) s /
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) s ^ 2 * ((q ^ 2) ^ ω) ^ s := by
  set Q : 𝕜 := q ^ 2
  have hQ : ‖Q‖ < 1 := norm_pow_lt_one hq (by decide)
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq0
  simp_rw [hMinusTerm_factor_s ω r _ hq hq0, tsum_mul_left]
  rw [tsum_confluent_heine_second (Q ^ (r + 1)) (Q ^ ω) 1 hQ,
    div_mul_eq_mul_div, mul_div_assoc, ← tsum_div_const]
  congr 1; refine tsum_congr fun s ↦ ?_
  rcases s with _ | s'
  · simp [TauCeti.qPochhammerInf_one_left]
  · have hprod : (∏ j ∈ Finset.range (s' + 1), (Q ^ ω - Q ^ (r + 1) * 1 * Q ^ j)) =
        (Q ^ ω) ^ (s' + 1) * TauCeti.qPochhammer (Q ^ (r + 1 - ω)) Q (s' + 1) := by
      simp_rw [mul_one]
      rw [prod_sub_eq_pow_mul_qPochhammer (zpow_ne_zero ω hQ0), ← zpow_sub₀ hQ0]
    have hinf : TauCeti.qPochhammerInf (1 * Q ^ (s' + 1)) Q / TauCeti.qPochhammerInf Q Q =
        (1 - Q ^ (s' + 1)) / TauCeti.qPochhammer Q Q (s' + 1) := by
      have hpow : Q ^ (1 + (s' : ℤ)) = Q ^ (s' + 1) := by
        rw [← zpow_natCast]; congr 1; push_cast; ring
      have hsh := qPochhammerInf_shift_div_eq_invQPoch hQ hQ0 s'
      rw [hpow, QSeries.A2Bailey.invQPoch_natCast] at hsh
      rw [one_mul, hsh, TauCeti.qPochhammer_succ Q Q s',
        show Q * Q ^ s' = Q ^ (s' + 1) by rw [pow_succ']]
      have h1 := qPochhammer_self_ne_zero_of_norm_lt_one hQ s'
      have h2 := one_sub_pow_ne_zero_of_norm_lt_one hQ s'
      field_simp [h1, h2]
    calc (-1 : 𝕜) ^ (s' + 1) * Q ^ (s' + 1).choose 2 *
            (∏ j ∈ Finset.range (s' + 1), (Q ^ ω - Q ^ (r + 1) * 1 * Q ^ j)) *
            TauCeti.qPochhammerInf (1 * Q ^ (s' + 1)) Q /
            TauCeti.qPochhammer Q Q (s' + 1) /
            TauCeti.qPochhammerInf Q Q
        = (-1 : 𝕜) ^ (s' + 1) * Q ^ (s' + 1).choose 2 *
            (∏ j ∈ Finset.range (s' + 1), (Q ^ ω - Q ^ (r + 1) * 1 * Q ^ j)) *
            (TauCeti.qPochhammerInf (1 * Q ^ (s' + 1)) Q / TauCeti.qPochhammerInf Q Q) /
            TauCeti.qPochhammer Q Q (s' + 1) := by ring
      _ = _ := by rw [hprod, hinf]; ring

private lemma auxHMinus_neg_term_eq {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (ω : ℤ) {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (r s : ℕ) :
    -(-1 : 𝕜) ^ ((r : ℤ) + ω) * q ^ (((r : ℤ) + ω) ^ 2 + ((r : ℤ) + ω) - ω) *
        QSeries.A2Bailey.invQPoch (q ^ 2) ((r : ℤ) + ω - ω) *
        ((-1 : 𝕜) ^ s * (q ^ 2) ^ s.choose 2 * (1 - (q ^ 2) ^ s) *
          TauCeti.qPochhammer ((q ^ 2) ^ ((r : ℤ) + ω + 1 - ω)) (q ^ 2) s /
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) s ^ 2 * ((q ^ 2) ^ ω) ^ s) =
      -(-1 : 𝕜) ^ ω * q ^ (ω ^ 2 : ℤ) *
        ((-1 : 𝕜) ^ (r + s) *
          q ^ ((r : ℤ) ^ 2 + r + (s : ℤ) ^ 2 - s + 2 * r * ω + 2 * s * ω) *
          (1 - (q ^ 2) ^ s) * TauCeti.qPochhammer (q ^ 2) (q ^ 2) (r + s) /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) r ^ 2 *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) s ^ 2)) := by
  set Q : 𝕜 := q ^ 2
  have hQ : ‖Q‖ < 1 := norm_pow_lt_one hq (by decide)
  have hsub : (r : ℤ) + ω - ω = (r : ℤ) := by ring
  have hsign : (-1 : 𝕜) ^ ((r : ℤ) + ω) = (-1 : 𝕜) ^ ω * (-1 : 𝕜) ^ r := by
    rw [zpow_add₀ (by norm_num : (-1 : 𝕜) ≠ 0), zpow_natCast, mul_comm]
  have hexp_r : ((r : ℤ) + ω) ^ 2 + ((r : ℤ) + ω) - ω =
      ω ^ 2 + (r : ℤ) ^ 2 + r + 2 * r * ω := by ring
  have hexp_s : Q ^ s.choose 2 * (Q ^ ω) ^ s = q ^ ((s : ℤ) ^ 2 - s + 2 * s * ω) := by
    rw [sq_pow_choose_two q s, ← zpow_natCast (Q ^ ω) s, ← zpow_mul,
      show Q = q ^ (2 : ℤ) by simp [Q], ← zpow_mul, ← zpow_add₀ hq0]; congr 1; ring
  have hpoch_add : TauCeti.qPochhammer (Q ^ ((r : ℤ) + ω + 1 - ω)) Q s =
      TauCeti.qPochhammer Q Q (r + s) / TauCeti.qPochhammer Q Q r := by
    have hne := qPochhammer_self_ne_zero_of_norm_lt_one hQ r
    rw [TauCeti.qPochhammer_add, mul_div_cancel_left₀ _ hne,
      show (r : ℤ) + ω + 1 - ω = ((r + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, ← pow_succ']
  have hq_comb : q ^ (ω ^ 2 + (r : ℤ) ^ 2 + r + 2 * r * ω) * (Q ^ s.choose 2 * (Q ^ ω) ^ s) =
      q ^ (ω ^ 2 : ℤ) * q ^ ((r : ℤ) ^ 2 + r + (s : ℤ) ^ 2 - s + 2 * r * ω + 2 * s * ω) := by
    rw [hexp_s, ← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; ring
  have h1 :
      -(-1 : 𝕜) ^ ((r : ℤ) + ω) * q ^ (((r : ℤ) + ω) ^ 2 + ((r : ℤ) + ω) - ω) *
          QSeries.A2Bailey.invQPoch Q ((r : ℤ) + ω - ω) *
          ((-1 : 𝕜) ^ s * Q ^ s.choose 2 * (1 - Q ^ s) *
            TauCeti.qPochhammer (Q ^ ((r : ℤ) + ω + 1 - ω)) Q s /
            TauCeti.qPochhammer Q Q s ^ 2 * (Q ^ ω) ^ s) =
        -(-1 : 𝕜) ^ ω *
          (q ^ (ω ^ 2 + (r : ℤ) ^ 2 + r + 2 * r * ω) * (Q ^ s.choose 2 * (Q ^ ω) ^ s)) *
          ((-1 : 𝕜) ^ r * (-1 : 𝕜) ^ s * (1 - Q ^ s) *
            (TauCeti.qPochhammer Q Q (r + s) / TauCeti.qPochhammer Q Q r) /
            (TauCeti.qPochhammer Q Q r * TauCeti.qPochhammer Q Q s ^ 2)) := by
    rw [hsub, hsign, hexp_r, QSeries.A2Bailey.invQPoch_natCast, hpoch_add]; ring
  rw [h1, hq_comb, pow_add (-1 : 𝕜) r s]
  ring

private lemma auxHMinus_neg_step1 {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (ω : ℤ) {q : 𝕜} (hq : ‖q‖ < 1) :
    auxHMinus (-ω) q =
      ∑' r : ℤ, ∑' n : ℕ, (-1 : 𝕜) ^ (r + ((n : ℤ) - 1)) * hTerm (-ω) q (r, (n : ℤ) - 1) := by
  rw [auxHMinus_def, show (fun p : ℤ × ℤ ↦ (-1 : 𝕜) ^ (p.1 + p.2) *
        q ^ (p.1 ^ 2 + p.1 + p.2 ^ 2 + p.2 + -ω).toNat /
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (p.1 + p.2).toNat *
          qBinomInt (q ^ 2) (p.1 + p.2) (p.1 + -ω) * qBinomInt (q ^ 2) (p.1 + p.2 + 1) p.1) =
      (fun p : ℤ × ℤ ↦ (-1 : 𝕜) ^ (p.1 + p.2) * hTerm (-ω) q p) from
    funext fun p ↦ by dsimp only [hTerm]; ring, (summable_hMinusTerm (-ω) hq).tsum_prod]
  refine tsum_congr fun r ↦ (tsum_eq_tsum_of_inj_support (fun n : ℕ ↦ (n : ℤ) - 1)
    (fun a b h ↦ by dsimp only at h; omega) (fun s hs ↦ ?_) (fun _ ↦ rfl)).symm
  by_cases hlt : s < -1
  · exfalso; apply hs; dsimp only [hTerm]
    rw [qBinomInt_of_lt _ (by omega : r + s + 1 < r), mul_zero, mul_zero]
  · exact ⟨(s + 1).toNat, by omega⟩

private noncomputable def auxHMinusSymmT {𝕜 : Type*} [Field 𝕜] (ω : ℤ) (q : 𝕜) (r s : ℕ) : 𝕜 :=
  (-1 : 𝕜) ^ (r + s) *
    q ^ ((r : ℤ) ^ 2 + r + (s : ℤ) ^ 2 - s + 2 * r * ω + 2 * s * ω) *
    (1 - (q ^ 2) ^ s) * TauCeti.qPochhammer (q ^ 2) (q ^ 2) (r + s) /
    (TauCeti.qPochhammer (q ^ 2) (q ^ 2) r ^ 2 * TauCeti.qPochhammer (q ^ 2) (q ^ 2) s ^ 2)

private lemma summable_auxHMinus_symmT {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] (ω : ℤ) {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Summable (Function.uncurry (auxHMinusSymmT ω q)) := by
  set Q : 𝕜 := q ^ 2
  have hQ : ‖Q‖ < 1 := norm_pow_lt_one hq (by decide)
  have hc : 0 < TauCeti.qPochhammerInf ‖Q‖ ‖Q‖ := qPochhammerInf_norm_pos hQ
  set B : ℝ := 2 * Real.exp (‖Q‖ / (1 - ‖Q‖)) / TauCeti.qPochhammerInf ‖Q‖ ‖Q‖ ^ 4
  refine Summable.of_norm_bounded ((summable_double_quad_nat hq hq0 ω).mul_left B) fun ⟨r, s⟩ ↦ ?_
  dsimp only [Function.uncurry, auxHMinusSymmT]
  rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, norm_pow, norm_pow,
    show (r : ℤ) ^ 2 + r + (s : ℤ) ^ 2 - s + 2 * r * ω + 2 * s * ω =
      (r : ℤ) ^ 2 + r + (s : ℤ) ^ 2 - s + 2 * ((r : ℤ) + s) * ω by ring]
  have h1 : ‖1 - Q ^ s‖ ≤ 2 := (norm_sub_le 1 (Q ^ s)).trans (by
    rw [norm_one, norm_pow]; linarith [pow_le_one₀ (norm_nonneg Q) hQ.le (n := s)])
  have h12 := mul_le_mul h1 (QCalculus.norm_qPochhammer_le_exp Q hQ (r + s))
    (norm_nonneg _) (by positivity)
  have hnum : ‖q ^ ((r : ℤ) ^ 2 + r + (s : ℤ) ^ 2 - s + 2 * ((r : ℤ) + s) * ω)‖ *
      ‖1 - Q ^ s‖ * ‖TauCeti.qPochhammer Q Q (r + s)‖ ≤
      2 * Real.exp (‖Q‖ / (1 - ‖Q‖)) *
        ‖q ^ ((r : ℤ) ^ 2 + r + (s : ℤ) ^ 2 - s + 2 * ((r : ℤ) + s) * ω)‖ := by
    have := mul_le_mul_of_nonneg_right h12
      (norm_nonneg (q ^ ((r : ℤ) ^ 2 + r + (s : ℤ) ^ 2 - s + 2 * ((r : ℤ) + s) * ω)))
    linarith
  have hpow4 : TauCeti.qPochhammerInf ‖Q‖ ‖Q‖ ^ 4 ≤
      ‖TauCeti.qPochhammer Q Q r‖ ^ 2 * ‖TauCeti.qPochhammer Q Q s‖ ^ 2 := by
    rw [show TauCeti.qPochhammerInf ‖Q‖ ‖Q‖ ^ 4 =
      TauCeti.qPochhammerInf ‖Q‖ ‖Q‖ ^ 2 * TauCeti.qPochhammerInf ‖Q‖ ‖Q‖ ^ 2 by ring]
    exact mul_le_mul (pow_le_pow_left₀ hc.le (qPochhammerInf_norm_le_norm_qPochhammer hQ r) 2)
      (pow_le_pow_left₀ hc.le (qPochhammerInf_norm_le_norm_qPochhammer hQ s) 2)
      (by positivity) (by positivity)
  exact (div_le_div₀ (by positivity) hnum (pow_pos hc 4) hpow4).trans_eq (by dsimp only [B]; ring)

private lemma auxHMinus_neg_eq_symm_double {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] (ω : ℤ) {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    auxHMinus (-ω) q =
      -(-1 : 𝕜) ^ ω * q ^ (ω ^ 2 : ℤ) *
        ∑' s : ℕ, ∑' r : ℕ, auxHMinusSymmT ω q r s := by
  have hT_sum : Summable (Function.uncurry (auxHMinusSymmT ω q)) :=
    summable_auxHMinus_symmT ω hq hq0
  have hcomm : (∑' s : ℕ, ∑' r : ℕ, auxHMinusSymmT ω q r s) =
      ∑' r : ℕ, ∑' s : ℕ, auxHMinusSymmT ω q r s := hT_sum.tsum_comm
  rw [auxHMinus_neg_step1 ω hq]
  simp_rw [auxHMinus_neg_inner ω _ hq hq0]
  rw [hcomm, ← tsum_mul_left]
  have hr : ∀ r : ℕ,
      -(-1 : 𝕜) ^ ω * q ^ (ω ^ 2 : ℤ) * (∑' s : ℕ, auxHMinusSymmT ω q r s) =
        -(-1 : 𝕜) ^ ((r : ℤ) + ω) * q ^ (((r : ℤ) + ω) ^ 2 + ((r : ℤ) + ω) - ω) *
          QSeries.A2Bailey.invQPoch (q ^ 2) ((r : ℤ) + ω - ω) *
          ∑' s : ℕ, (-1 : 𝕜) ^ s * (q ^ 2) ^ s.choose 2 * (1 - (q ^ 2) ^ s) *
            TauCeti.qPochhammer ((q ^ 2) ^ ((r : ℤ) + ω + 1 - ω)) (q ^ 2) s /
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) s ^ 2 * ((q ^ 2) ^ ω) ^ s := fun r ↦ by
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun s ↦ ?_
    dsimp only [auxHMinusSymmT]
    exact (auxHMinus_neg_term_eq ω hq hq0 r s).symm
  simp_rw [hr]
  exact (tsum_eq_tsum_of_inj_support (fun r : ℕ ↦ (r : ℤ) + ω)
    (fun a b h ↦ by dsimp only at h; omega)
    (fun r hne ↦ by
      by_cases hlt : r < ω
      · exact absurd (by rw [QSeries.A2Bailey.invQPoch_of_neg (q ^ 2) (by omega)]; simp) hne
      · exact ⟨(r - ω).toNat, by omega⟩)
    (fun _ ↦ rfl)).symm

/-- Core symmetry relation `\eqref{eq:H^*-relation}`: $H^-_{-\omega}(q) = H^-_\omega(q)$ for
all $\omega \in \mathbb{Z}$ and $\lVert q \rVert < 1$. -/
theorem auxHMinus_neg {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] (ω : ℤ)
    {q : 𝕜} (hq : ‖q‖ < 1) : auxHMinus (-ω) q = auxHMinus ω q := by
  by_cases hq0 : q = 0
  · subst hq0
    have h0 : ∀ z : ℤ, auxHMinus z (0 : 𝕜) = if z = 0 then 1 else 0 := fun z ↦ by
      rw [auxHMinus_def]
      rw [show (fun p : ℤ × ℤ ↦ (-1 : 𝕜) ^ (p.1 + p.2) *
            (0 : 𝕜) ^ (p.1 ^ 2 + p.1 + p.2 ^ 2 + p.2 + z).toNat /
              TauCeti.qPochhammer ((0 : 𝕜) ^ 2) ((0 : 𝕜) ^ 2) (p.1 + p.2).toNat *
              qBinomInt ((0 : 𝕜) ^ 2) (p.1 + p.2) (p.1 + z) *
              qBinomInt ((0 : 𝕜) ^ 2) (p.1 + p.2 + 1) p.1) =
          (fun p : ℤ × ℤ ↦ (-1 : 𝕜) ^ (p.1 + p.2) * hTerm z (0 : 𝕜) p) from
        funext fun p ↦ by dsimp only [hTerm]; ring]
      simp_rw [hTerm_zero_right]
      by_cases hz : z = 0
      · subst hz; simp
      · simp [hz]
    simp only [h0, neg_eq_zero]
  · rw [auxHMinus_neg_eq_symm_double ω hq hq0, auxHMinus_eq_symm_double ω hq hq0]
    rfl


end Papers.arxiv_2209_07713
