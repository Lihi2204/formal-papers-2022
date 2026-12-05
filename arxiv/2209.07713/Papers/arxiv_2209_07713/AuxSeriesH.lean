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

public import Papers.arxiv_2209_07713.Defs
public import Papers.arxiv_2209_07713.HypergeometricLemmas
public import Papers.arxiv_2209_07713.RestrictedBipartitions

/-!
# Auxiliary Double Series $H^+_\omega$ and $H^-_\omega$ and Laurent Splits for $\Lambda^{1,2}$

This module defines the auxiliary double $q$-series $H^+_\omega(q)$ and $H^-_\omega(q)$ from
Section 4.1 of Chern--Li--Stanton--Xue--Yee (`arXiv:2209.07713`), proves their absolute
summability, reindexes $[x^\omega] G_1(x)$ into $(r, s)$-sums (`\eqref{eq:G1-omega-rs}`),
decomposes $G_1(x) \pm G_1(x^{-1})$ in terms of $H^\pm_\omega(q)$, and provides basic support
and series-extraction helpers for the functional relations in `AuxSeriesHRelations`.

## Main declarations

- `auxHPlus`, `auxHPlus_def`, `auxHMinus`, `auxHMinus_def`: auxiliary double $q$-series
  $H^+_\omega(q)$ and $H^-_\omega(q)$.
- `summable_zpow_mul_auxHPlus`, `summable_zpow_mul_auxHMinus`: absolute summability of the
  Laurent series in $\omega$.
- `residueGenFun_one_two_eq_rs`, `residueGenFun_one_two_add_neg`, `residueGenFun_one_two_sub_neg`,
  `residueGenFun_one_two_zero_eq_auxHPlus`, `auxHPlus_zero_eq_tsum_nat`: $(r, s)$-reindexing of
  `residueGenFun 1 2 ω q`, parity decompositions, and the $\omega = 0$ reduction.
- `bivariateGenFun_one_two_add_inv`, `bivariateGenFun_one_two_sub_inv`: Laurent decompositions of
  $G_1(x) \pm G_1(x^{-1})$.

## Source correspondence

- `main.tex` Section 4 (`\eqref{eq:G1-omega-rs}`, lines 914–915;
  Corollary 4.1 setup, lines 783–792; Section 4.1, lines 911–985).
-/

public section

namespace Papers.arxiv_2209_07713

open scoped BigOperators

/-! ### 1. Auxiliary Series $H^+_\omega$ and $H^-_\omega$ and Joint Summability -/

/-- The auxiliary double $q$-series $H^+_\omega(q)$ used to evaluate $G_1(x) + G_1(x^{-1})$. -/
noncomputable def auxHPlus {𝕜 : Type*} [Field 𝕜] [TopologicalSpace 𝕜] (ω : ℤ) (q : 𝕜) : 𝕜 :=
  ∑' p : ℤ × ℤ,
    q ^ (p.1 ^ 2 + p.1 + p.2 ^ 2 + p.2 + ω).toNat /
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) (p.1 + p.2).toNat *
      qBinomInt (q ^ 2) (p.1 + p.2) (p.1 + ω) *
      qBinomInt (q ^ 2) (p.1 + p.2 + 1) p.1

/-- Definitional expansion of `auxHPlus`. -/
theorem auxHPlus_def {𝕜 : Type*} [Field 𝕜] [TopologicalSpace 𝕜] (ω : ℤ) (q : 𝕜) :
    auxHPlus ω q =
      ∑' p : ℤ × ℤ,
        q ^ (p.1 ^ 2 + p.1 + p.2 ^ 2 + p.2 + ω).toNat /
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (p.1 + p.2).toNat *
          qBinomInt (q ^ 2) (p.1 + p.2) (p.1 + ω) *
          qBinomInt (q ^ 2) (p.1 + p.2 + 1) p.1 := by
  rfl

/-- The alternating auxiliary double $q$-series $H^-_\omega(q)$ used to evaluate
$G_1(x) - G_1(x^{-1})$. -/
noncomputable def auxHMinus {𝕜 : Type*} [Field 𝕜] [TopologicalSpace 𝕜] (ω : ℤ) (q : 𝕜) : 𝕜 :=
  ∑' p : ℤ × ℤ,
    (-1 : 𝕜) ^ (p.1 + p.2) * q ^ (p.1 ^ 2 + p.1 + p.2 ^ 2 + p.2 + ω).toNat /
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) (p.1 + p.2).toNat *
      qBinomInt (q ^ 2) (p.1 + p.2) (p.1 + ω) *
      qBinomInt (q ^ 2) (p.1 + p.2 + 1) p.1

/-- Definitional expansion of `auxHMinus`. -/
theorem auxHMinus_def {𝕜 : Type*} [Field 𝕜] [TopologicalSpace 𝕜] (ω : ℤ) (q : 𝕜) :
    auxHMinus ω q =
      ∑' p : ℤ × ℤ,
        (-1 : 𝕜) ^ (p.1 + p.2) * q ^ (p.1 ^ 2 + p.1 + p.2 ^ 2 + p.2 + ω).toNat /
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (p.1 + p.2).toNat *
          qBinomInt (q ^ 2) (p.1 + p.2) (p.1 + ω) *
          qBinomInt (q ^ 2) (p.1 + p.2 + 1) p.1 := by
  rfl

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
  simp

/-- Absolute convergence of $\sum_{\omega \in \mathbb{Z}} x^\omega H^+_\omega(q)$ for $x \ne 0$
and $\lVert q \rVert < 1$. -/
theorem summable_zpow_mul_auxHPlus {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {x q : 𝕜} (hx : x ≠ 0) (hq : ‖q‖ < 1) :
    Summable fun ω : ℤ ↦ x ^ ω * auxHPlus ω q :=
  ((summable_norm_zpow_mul_hTerm hx hq).of_norm.prod).congr fun ω ↦ by
    rw [auxHPlus_def, ← tsum_mul_left]; rfl

/-- Absolute convergence of $\sum_{\omega \in \mathbb{Z}} x^\omega H^-_\omega(q)$ for $x \ne 0$
and $\lVert q \rVert < 1$. -/
theorem summable_zpow_mul_auxHMinus {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {x q : 𝕜} (hx : x ≠ 0) (hq : ‖q‖ < 1) :
    Summable fun ω : ℤ ↦ x ^ ω * auxHMinus ω q := by
  have hnorm : Summable fun p : ℤ × (ℤ × ℤ) ↦
      ‖x ^ p.1 * ((-1 : 𝕜) ^ (p.2.1 + p.2.2) * hTerm p.1 q p.2)‖ :=
    (summable_norm_zpow_mul_hTerm hx hq).congr fun p ↦ by
      simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
  exact (hnorm.of_norm.prod).congr fun ω ↦ by
    rw [auxHMinus_def, ← tsum_mul_left]
    exact tsum_congr fun p ↦ by dsimp only [hTerm]; ring

/-! ### 2. Reindexing $[x^\omega] G_1(x)$ into $(r, s)$-Sums and Splitting
$G_1(x) \pm G_1(x^{-1})$ -/

private noncomputable def evenHPart {𝕜 : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    (ω : ℤ) (q : 𝕜) : 𝕜 :=
  ∑' p : ℤ × ℤ, if p.1 % 2 = p.2 % 2 then hTerm ω q p else 0

private noncomputable def oddHPart {𝕜 : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    (ω : ℤ) (q : 𝕜) : 𝕜 :=
  ∑' p : ℤ × ℤ, if p.1 % 2 ≠ p.2 % 2 then hTerm ω q p else 0

private lemma summable_evenHPart {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (ω : ℤ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun p : ℤ × ℤ ↦ if p.1 % 2 = p.2 % 2 then hTerm ω q p else 0 := by
  have hinj : Function.Injective (Prod.mk ω : ℤ × ℤ → ℤ × ℤ × ℤ) :=
    fun _ _ hp ↦ congrArg Prod.snd hp
  refine Summable.of_norm_bounded
    ((summable_norm_zpow_mul_hTerm (x := (1 : 𝕜)) one_ne_zero hq).comp_injective hinj) fun p ↦ ?_
  simp only [Function.comp_apply, one_zpow, one_mul]
  split_ifs <;> simp

private lemma summable_oddHPart {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (ω : ℤ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun p : ℤ × ℤ ↦ if p.1 % 2 ≠ p.2 % 2 then hTerm ω q p else 0 := by
  have hinj : Function.Injective (Prod.mk ω : ℤ × ℤ → ℤ × ℤ × ℤ) :=
    fun _ _ hp ↦ congrArg Prod.snd hp
  refine Summable.of_norm_bounded
    ((summable_norm_zpow_mul_hTerm (x := (1 : 𝕜)) one_ne_zero hq).comp_injective hinj) fun p ↦ ?_
  simp only [Function.comp_apply, one_zpow, one_mul]
  split_ifs <;> simp

private lemma auxHPlus_eq_even_add_odd {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (ω : ℤ) {q : 𝕜} (hq : ‖q‖ < 1) :
    auxHPlus ω q = evenHPart ω q + oddHPart ω q := by
  rw [evenHPart, oddHPart, ← (summable_evenHPart ω hq).tsum_add (summable_oddHPart ω hq),
    auxHPlus_def]
  exact tsum_congr fun p ↦ by dsimp only [hTerm]; split_ifs <;> simp_all

private lemma auxHMinus_eq_even_sub_odd {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (ω : ℤ) {q : 𝕜} (hq : ‖q‖ < 1) :
    auxHMinus ω q = evenHPart ω q - oddHPart ω q := by
  rw [evenHPart, oddHPart, ← (summable_evenHPart ω hq).tsum_sub (summable_oddHPart ω hq),
    auxHMinus_def]
  refine tsum_congr fun p ↦ ?_
  dsimp only [hTerm]
  by_cases hmod : p.1 % 2 = p.2 % 2
  · have hev : Even (p.1 + p.2) := ⟨(p.1 + p.2) / 2, by omega⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hmod h, ite_eq_right_iff.mpr fun h ↦ absurd hmod h,
      sub_zero, hev.neg_one_zpow, one_mul]
  · have hodd : Odd (p.1 + p.2) := ⟨(p.1 + p.2 - 1) / 2, by omega⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmod, ite_eq_left_iff.mpr fun h ↦ absurd hmod h,
      zero_sub, hodd.neg_one_zpow]
    ring

/-- Reindexed $(r, s)$-double-sum representation of `residueGenFun 1 2 ω q`
(`\eqref{eq:G1-omega-rs}`). -/
theorem residueGenFun_one_two_eq_rs {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (ω : ℤ) {q : 𝕜} (hq : ‖q‖ < 1) :
    residueGenFun 1 2 ω q =
      (∑' p : ℤ × ℤ, if p.1 % 2 = p.2 % 2 then
          q ^ (p.1 ^ 2 + p.1 + p.2 ^ 2 + p.2 - ω).toNat /
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (p.1 + p.2).toNat *
            qBinomInt (q ^ 2) (p.1 + p.2) (p.1 - ω) *
            qBinomInt (q ^ 2) (p.1 + p.2 + 1) p.1 else 0) +
        ∑' p : ℤ × ℤ, if p.1 % 2 ≠ p.2 % 2 then
          q ^ (p.1 ^ 2 + p.1 + p.2 ^ 2 + p.2 + ω).toNat /
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (p.1 + p.2).toNat *
            qBinomInt (q ^ 2) (p.1 + p.2) (p.1 + ω) *
            qBinomInt (q ^ 2) (p.1 + p.2 + 1) p.1 else 0 := by
  rw [residueGenFun_one_two_eq_g1omega ω hq]
  congr 1
  · let e₁ : ℤ × ℤ → ℤ × ℤ := fun nk ↦ (nk.1 + nk.2, nk.1 - nk.2)
    have hinj₁ : Function.Injective e₁ := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
      simp only [e₁, Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
    have hcomp₁ : Summable fun nk : ℤ × ℤ ↦ hTerm (-ω) q (e₁ nk) :=
      ((summable_evenHPart (-ω) hq).comp_injective hinj₁).congr fun nk ↦ by
        simp [e₁, show (nk.1 + nk.2) % 2 = (nk.1 - nk.2) % 2 by omega]
    have hsum₁ : (∑' nk : ℤ × ℤ, hTerm (-ω) q (e₁ nk)) = evenHPart (-ω) q :=
      tsum_eq_tsum_of_inj_support e₁ hinj₁
        (fun ⟨r, s⟩ hr ↦ by
          simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at hr
          exact ⟨((r + s) / 2, (r - s) / 2), by simp only [e₁, Prod.mk.injEq]; omega⟩)
        (fun ⟨n, k⟩ ↦ by simp [e₁, show (n + k) % 2 = (n - k) % 2 by omega])
    have hZ₁ : (∑' n : ℕ, ∑' k : ℤ, hTerm (-ω) q (e₁ (n, k))) =
        ∑' nk : ℤ × ℤ, hTerm (-ω) q (e₁ nk) := by
      rw [hcomp₁.tsum_prod]
      refine tsum_eq_tsum_of_inj_support (fun n : ℕ ↦ (n : ℤ)) (fun _ _ h ↦ Int.ofNat.inj h)
        (fun n hn ↦ ?_) (fun _ ↦ rfl)
      by_cases hneg : n < 0
      · exfalso; apply hn; convert tsum_zero with k
        dsimp only [hTerm, e₁]
        rw [qBinomInt_of_neg_left _ (by omega : n + k + (n - k) < 0), mul_zero, zero_mul]
      · exact ⟨n.toNat, by omega⟩
    rw [show (∑' p : ℤ × ℤ, if p.1 % 2 = p.2 % 2 then
          q ^ (p.1 ^ 2 + p.1 + p.2 ^ 2 + p.2 - ω).toNat /
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (p.1 + p.2).toNat *
            qBinomInt (q ^ 2) (p.1 + p.2) (p.1 - ω) *
            qBinomInt (q ^ 2) (p.1 + p.2 + 1) p.1 else 0) = evenHPart (-ω) q from
      tsum_congr fun p ↦ by simp only [hTerm, ← sub_eq_add_neg], ← hsum₁, ← hZ₁]
    refine tsum_congr fun n ↦ tsum_congr fun k ↦ ?_
    dsimp only [hTerm, e₁]
    rw [show (n : ℤ) + k + ((n : ℤ) - k) = 2 * (n : ℤ) by ring,
      show (2 * (n : ℤ)).toNat = 2 * n by omega,
      show ((n : ℤ) + k) ^ 2 + ((n : ℤ) + k) + ((n : ℤ) - k) ^ 2 + ((n : ℤ) - k) + -ω =
        2 * ((n : ℤ) ^ 2 + n + k ^ 2) - ω by ring,
      show (n : ℤ) + k + -ω = (n : ℤ) + k - ω by ring]
  · let e₂ : ℤ × ℤ → ℤ × ℤ := fun nk ↦ (nk.1 - nk.2 + 1, nk.1 + nk.2)
    have hinj₂ : Function.Injective e₂ := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
      simp only [e₂, Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
    have hcomp₂ : Summable fun nk : ℤ × ℤ ↦ hTerm ω q (e₂ nk) :=
      ((summable_oddHPart ω hq).comp_injective hinj₂).congr fun nk ↦ by
        simp [e₂, show (nk.1 - nk.2 + 1) % 2 ≠ (nk.1 + nk.2) % 2 by omega]
    have hsum₂ : (∑' nk : ℤ × ℤ, hTerm ω q (e₂ nk)) = oddHPart ω q :=
      tsum_eq_tsum_of_inj_support e₂ hinj₂
        (fun ⟨r, s⟩ hr ↦ by
          simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at hr
          exact ⟨((r + s - 1) / 2, (s - r + 1) / 2), by simp only [e₂, Prod.mk.injEq]; omega⟩)
        (fun ⟨n, k⟩ ↦ by simp [e₂, show (n - k + 1) % 2 ≠ (n + k) % 2 by omega])
    have hZ₂ : (∑' n : ℕ, ∑' k : ℤ, hTerm ω q (e₂ (n, k))) =
        ∑' nk : ℤ × ℤ, hTerm ω q (e₂ nk) := by
      rw [hcomp₂.tsum_prod]
      refine tsum_eq_tsum_of_inj_support (fun n : ℕ ↦ (n : ℤ)) (fun _ _ h ↦ Int.ofNat.inj h)
        (fun n hn ↦ ?_) (fun _ ↦ rfl)
      by_cases hneg : n < 0
      · exfalso; apply hn; convert tsum_zero with k
        dsimp only [hTerm, e₂]
        rw [qBinomInt_of_neg_left _ (by omega : n - k + 1 + (n + k) < 0), mul_zero, zero_mul]
      · exact ⟨n.toNat, by omega⟩
    rw [show (∑' p : ℤ × ℤ, if p.1 % 2 ≠ p.2 % 2 then
          q ^ (p.1 ^ 2 + p.1 + p.2 ^ 2 + p.2 + ω).toNat /
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (p.1 + p.2).toNat *
            qBinomInt (q ^ 2) (p.1 + p.2) (p.1 + ω) *
            qBinomInt (q ^ 2) (p.1 + p.2 + 1) p.1 else 0) = oddHPart ω q from rfl,
      ← hsum₂, ← hZ₂]
    refine tsum_congr fun n ↦ tsum_congr fun k ↦ ?_
    dsimp only [hTerm, e₂]
    rw [show (n : ℤ) - k + 1 + ((n : ℤ) + k) = 2 * (n : ℤ) + 1 by ring,
      show (2 * (n : ℤ) + 1).toNat = 2 * n + 1 by omega,
      show ((n : ℤ) - k + 1) ^ 2 + ((n : ℤ) - k + 1) + ((n : ℤ) + k) ^ 2 + ((n : ℤ) + k) + ω =
        2 * (((n : ℤ) + 1) ^ 2 + k ^ 2 - k) + ω by ring,
      show 2 * (n : ℤ) + 1 + 1 = 2 * (n : ℤ) + 2 by ring,
      ← qBinomInt_sub (q ^ 2) (by omega : 0 ≤ 2 * (n : ℤ) + 1) ((n : ℤ) - k + 1 + ω),
      show 2 * (n : ℤ) + 1 - ((n : ℤ) - k + 1 + ω) = (n : ℤ) + k - ω by ring,
      ← qBinomInt_sub (q ^ 2) (by omega : 0 ≤ 2 * (n : ℤ) + 2) ((n : ℤ) - k + 1),
      show 2 * (n : ℤ) + 2 - ((n : ℤ) - k + 1) = (n : ℤ) + 1 + k by ring]

/-- Sum of $[x^\omega] G_1(x)$ and $[x^{-\omega}] G_1(x)$ in terms of `auxHPlus`. -/
theorem residueGenFun_one_two_add_neg {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] (ω : ℤ) {q : 𝕜} (hq : ‖q‖ < 1) :
    residueGenFun 1 2 ω q + residueGenFun 1 2 (-ω) q = auxHPlus ω q + auxHPlus (-ω) q := by
  rw [residueGenFun_one_two_eq_rs ω hq, residueGenFun_one_two_eq_rs (-ω) hq]
  have h1 : (∑' p : ℤ × ℤ, if p.1 % 2 = p.2 % 2 then
        q ^ (p.1 ^ 2 + p.1 + p.2 ^ 2 + p.2 - ω).toNat /
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (p.1 + p.2).toNat *
          qBinomInt (q ^ 2) (p.1 + p.2) (p.1 - ω) *
          qBinomInt (q ^ 2) (p.1 + p.2 + 1) p.1 else 0) = evenHPart (-ω) q :=
    tsum_congr fun p ↦ by simp only [hTerm, ← sub_eq_add_neg]
  have h2 : (∑' p : ℤ × ℤ, if p.1 % 2 = p.2 % 2 then
        q ^ (p.1 ^ 2 + p.1 + p.2 ^ 2 + p.2 - -ω).toNat /
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (p.1 + p.2).toNat *
          qBinomInt (q ^ 2) (p.1 + p.2) (p.1 - -ω) *
          qBinomInt (q ^ 2) (p.1 + p.2 + 1) p.1 else 0) = evenHPart ω q :=
    tsum_congr fun p ↦ by simp only [hTerm, sub_neg_eq_add]
  change _ + oddHPart ω q + (_ + oddHPart (-ω) q) = _
  rw [h1, h2, auxHPlus_eq_even_add_odd ω hq, auxHPlus_eq_even_add_odd (-ω) hq]; ring

/-- Difference of $[x^\omega] G_1(x)$ and $[x^{-\omega}] G_1(x)$ in terms of `auxHMinus`. -/
theorem residueGenFun_one_two_sub_neg {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] (ω : ℤ) {q : 𝕜} (hq : ‖q‖ < 1) :
    residueGenFun 1 2 ω q - residueGenFun 1 2 (-ω) q = auxHMinus (-ω) q - auxHMinus ω q := by
  rw [residueGenFun_one_two_eq_rs ω hq, residueGenFun_one_two_eq_rs (-ω) hq]
  have h1 : (∑' p : ℤ × ℤ, if p.1 % 2 = p.2 % 2 then
        q ^ (p.1 ^ 2 + p.1 + p.2 ^ 2 + p.2 - ω).toNat /
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (p.1 + p.2).toNat *
          qBinomInt (q ^ 2) (p.1 + p.2) (p.1 - ω) *
          qBinomInt (q ^ 2) (p.1 + p.2 + 1) p.1 else 0) = evenHPart (-ω) q :=
    tsum_congr fun p ↦ by simp only [hTerm, ← sub_eq_add_neg]
  have h2 : (∑' p : ℤ × ℤ, if p.1 % 2 = p.2 % 2 then
        q ^ (p.1 ^ 2 + p.1 + p.2 ^ 2 + p.2 - -ω).toNat /
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (p.1 + p.2).toNat *
          qBinomInt (q ^ 2) (p.1 + p.2) (p.1 - -ω) *
          qBinomInt (q ^ 2) (p.1 + p.2 + 1) p.1 else 0) = evenHPart ω q :=
    tsum_congr fun p ↦ by simp only [hTerm, sub_neg_eq_add]
  change _ + oddHPart ω q - (_ + oddHPart (-ω) q) = _
  rw [h1, h2, auxHMinus_eq_even_sub_odd ω hq, auxHMinus_eq_even_sub_odd (-ω) hq]; ring

/-- At $\omega = 0$, `residueGenFun 1 2 0 q` equals `auxHPlus 0 q`. -/
theorem residueGenFun_one_two_zero_eq_auxHPlus {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    residueGenFun 1 2 0 q = auxHPlus 0 q := by
  rw [residueGenFun_one_two_eq_rs 0 hq, auxHPlus_eq_even_add_odd 0 hq]
  have h1 : (∑' p : ℤ × ℤ, if p.1 % 2 = p.2 % 2 then
        q ^ (p.1 ^ 2 + p.1 + p.2 ^ 2 + p.2 - 0).toNat /
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (p.1 + p.2).toNat *
          qBinomInt (q ^ 2) (p.1 + p.2) (p.1 - 0) *
          qBinomInt (q ^ 2) (p.1 + p.2 + 1) p.1 else 0) = evenHPart 0 q :=
    tsum_congr fun p ↦ by simp only [hTerm, sub_zero, add_zero]
  change _ + oddHPart 0 q = _
  rw [h1]

/-- Reduction of `auxHPlus 0 q` to a sum over `ℕ × ℕ` for Corollary 4.1. -/
theorem auxHPlus_zero_eq_tsum_nat {𝕜 : Type*} [NontriviallyNormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) :
    auxHPlus 0 q =
      ∑' p : ℕ × ℕ, q ^ (p.1 ^ 2 + p.2 ^ 2 + p.1 + p.2) *
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (p.1 + p.2 + 1) /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) p.1 ^ 2 *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) p.2 *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (p.2 + 1)) := by
  have hQ : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq (by decide)
  rw [auxHPlus_def]
  refine (tsum_eq_tsum_of_inj_support (fun p : ℕ × ℕ ↦ ((p.1 : ℤ), (p.2 : ℤ)))
    (fun _ _ h ↦ Prod.ext (Int.ofNat.inj (congrArg Prod.fst h))
      (Int.ofNat.inj (congrArg Prod.snd h)))
    (fun p hp ↦ ?_) (fun p ↦ ?_)).symm
  · by_cases hsup : 0 ≤ p.1 ∧ 0 ≤ p.2
    · exact ⟨(p.1.toNat, p.2.toNat), Prod.ext (Int.toNat_of_nonneg hsup.1)
        (Int.toNat_of_nonneg hsup.2)⟩
    · exact absurd (hTerm_eq_zero_of_not_support (by omega)) hp
  · have hbin1 := qBinomInt_eq_qPochhammer_mul_invQPoch
      (one_sub_pow_ne_zero_of_norm_lt_one hQ) (by omega : 0 ≤ (p.1 : ℤ) + p.2) (p.1 : ℤ)
    have hbin2 := qBinomInt_eq_qPochhammer_mul_invQPoch
      (one_sub_pow_ne_zero_of_norm_lt_one hQ) (by omega : 0 ≤ (p.1 : ℤ) + p.2 + 1) (p.1 : ℤ)
    have hne := qPochhammer_self_ne_zero_of_norm_lt_one hQ (p.1 + p.2)
    have hexp : ((p.1 : ℤ) ^ 2 + p.1 + (p.2 : ℤ) ^ 2 + p.2 + 0).toNat =
        p.1 ^ 2 + p.2 ^ 2 + p.1 + p.2 := by
      have : ((p.1 ^ 2 + p.2 ^ 2 + p.1 + p.2 : ℕ) : ℤ) =
        (p.1 : ℤ) ^ 2 + p.1 + (p.2 : ℤ) ^ 2 + p.2 + 0 := by push_cast; ring
      omega
    dsimp only
    rw [show (p.1 : ℤ) + 0 = (p.1 : ℤ) by ring, hexp,
      hbin1, hbin2, show ((p.1 : ℤ) + p.2).toNat = p.1 + p.2 by omega,
      show ((p.1 : ℤ) + p.2 + 1).toNat = p.1 + p.2 + 1 by omega,
      show (p.1 : ℤ) + p.2 - p.1 = (p.2 : ℤ) by ring,
      show (p.1 : ℤ) + p.2 + 1 - p.1 = ((p.2 + 1 : ℕ) : ℤ) by push_cast; ring,
      QSeries.A2Bailey.invQPoch_natCast, QSeries.A2Bailey.invQPoch_natCast,
      QSeries.A2Bailey.invQPoch_natCast]
    field_simp [hne]

private lemma summable_residueGenFun_mul_zpow {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] (a m : ℕ) {x q : 𝕜} (hx : x ≠ 0) (hq : ‖q‖ < 1) :
    Summable fun ω : ℤ ↦ residueGenFun a m ω q * x ^ ω :=
  ((summable_norm_residueGenFun_uncurry a m hx hq).of_norm.prod).congr fun ω ↦ by
    rw [residueGenFun_def, ← tsum_mul_right]

/-- Decomposition of $G_1(x) + G_1(x^{-1})$ in terms of `auxHPlus`. -/
theorem bivariateGenFun_one_two_add_inv {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {x q : 𝕜} (hx : x ≠ 0) (hq : ‖q‖ < 1) :
    bivariateGenFun 1 2 x q + bivariateGenFun 1 2 x⁻¹ q =
      ∑' ω : ℤ, (x ^ ω + x ^ (-ω)) * auxHPlus ω q := by
  have hsum1 := summable_residueGenFun_mul_zpow 1 2 hx hq
  have hsum2 : Summable fun ω : ℤ ↦ residueGenFun 1 2 (-ω) q * x ^ ω :=
    ((summable_residueGenFun_mul_zpow 1 2 (inv_ne_zero hx) hq).comp_injective neg_injective).congr
      fun ω ↦ by simp [zpow_neg]
  have hGinv : bivariateGenFun 1 2 x⁻¹ q = ∑' ω : ℤ, residueGenFun 1 2 (-ω) q * x ^ ω := by
    rw [bivariateGenFun_def, ← (Equiv.neg ℤ).tsum_eq]
    exact tsum_congr fun ω ↦ by simp [zpow_neg]
  have hHp1 := summable_zpow_mul_auxHPlus hx hq
  have hHp2 : Summable fun ω : ℤ ↦ x ^ (-ω) * auxHPlus ω q :=
    (summable_zpow_mul_auxHPlus (inv_ne_zero hx) hq).congr fun ω ↦ by rw [inv_zpow, zpow_neg]
  have hHpNeg : Summable fun ω : ℤ ↦ x ^ ω * auxHPlus (-ω) q :=
    (hHp2.comp_injective neg_injective).congr fun ω ↦ by simp
  calc bivariateGenFun 1 2 x q + bivariateGenFun 1 2 x⁻¹ q
      = ∑' ω : ℤ, (residueGenFun 1 2 ω q + residueGenFun 1 2 (-ω) q) * x ^ ω := by
        rw [bivariateGenFun_def, hGinv, ← hsum1.tsum_add hsum2]
        exact tsum_congr fun _ ↦ by ring
    _ = (∑' ω : ℤ, x ^ ω * auxHPlus ω q) + ∑' ω : ℤ, x ^ ω * auxHPlus (-ω) q := by
        rw [← hHp1.tsum_add hHpNeg]
        exact tsum_congr fun ω ↦ by rw [residueGenFun_one_two_add_neg ω hq]; ring
    _ = (∑' ω : ℤ, x ^ ω * auxHPlus ω q) + ∑' ω : ℤ, x ^ (-ω) * auxHPlus ω q := by
        congr 1; rw [← (Equiv.neg ℤ).tsum_eq]; exact tsum_congr fun ω ↦ by simp
    _ = ∑' ω : ℤ, (x ^ ω + x ^ (-ω)) * auxHPlus ω q := by
        rw [← hHp1.tsum_add hHp2]; exact tsum_congr fun _ ↦ by ring

/-- Decomposition of $G_1(x) - G_1(x^{-1})$ in terms of `auxHMinus`. -/
theorem bivariateGenFun_one_two_sub_inv {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {x q : 𝕜} (hx : x ≠ 0) (hq : ‖q‖ < 1) :
    bivariateGenFun 1 2 x q - bivariateGenFun 1 2 x⁻¹ q =
      ∑' ω : ℤ, (x ^ (-ω) - x ^ ω) * auxHMinus ω q := by
  have hsum1 := summable_residueGenFun_mul_zpow 1 2 hx hq
  have hsum2 : Summable fun ω : ℤ ↦ residueGenFun 1 2 (-ω) q * x ^ ω :=
    ((summable_residueGenFun_mul_zpow 1 2 (inv_ne_zero hx) hq).comp_injective neg_injective).congr
      fun ω ↦ by simp [zpow_neg]
  have hGinv : bivariateGenFun 1 2 x⁻¹ q = ∑' ω : ℤ, residueGenFun 1 2 (-ω) q * x ^ ω := by
    rw [bivariateGenFun_def, ← (Equiv.neg ℤ).tsum_eq]
    exact tsum_congr fun ω ↦ by simp [zpow_neg]
  have hHm1 := summable_zpow_mul_auxHMinus hx hq
  have hHm2 : Summable fun ω : ℤ ↦ x ^ (-ω) * auxHMinus ω q :=
    (summable_zpow_mul_auxHMinus (inv_ne_zero hx) hq).congr fun ω ↦ by rw [inv_zpow, zpow_neg]
  have hHmNeg : Summable fun ω : ℤ ↦ x ^ ω * auxHMinus (-ω) q :=
    (hHm2.comp_injective neg_injective).congr fun ω ↦ by simp
  calc bivariateGenFun 1 2 x q - bivariateGenFun 1 2 x⁻¹ q
      = ∑' ω : ℤ, (residueGenFun 1 2 ω q - residueGenFun 1 2 (-ω) q) * x ^ ω := by
        rw [bivariateGenFun_def, hGinv, ← hsum1.tsum_sub hsum2]
        exact tsum_congr fun _ ↦ by ring
    _ = (∑' ω : ℤ, x ^ ω * auxHMinus (-ω) q) - ∑' ω : ℤ, x ^ ω * auxHMinus ω q := by
        rw [← hHmNeg.tsum_sub hHm1]
        exact tsum_congr fun ω ↦ by rw [residueGenFun_one_two_sub_neg ω hq]; ring
    _ = (∑' ω : ℤ, x ^ (-ω) * auxHMinus ω q) - ∑' ω : ℤ, x ^ ω * auxHMinus ω q := by
        congr 1; rw [← (Equiv.neg ℤ).tsum_eq]; exact tsum_congr fun ω ↦ by simp
    _ = ∑' ω : ℤ, (x ^ (-ω) - x ^ ω) * auxHMinus ω q := by
        rw [← hHm2.tsum_sub hHm1]; exact tsum_congr fun _ ↦ by ring

end Papers.arxiv_2209_07713
