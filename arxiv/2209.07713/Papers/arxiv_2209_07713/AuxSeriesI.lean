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

public import Papers.arxiv_2209_07713.AuxSums
public import Papers.arxiv_2209_07713.Defs
public import Papers.arxiv_2209_07713.HypergeometricLemmas
public import Papers.arxiv_2209_07713.RestrictedBipartitions
import PaperLib.Analysis.QCalculus.AnalyticBailey

/-!
# Auxiliary Double Series $I^-_\omega$ and $I^+_\omega$ and Functional Relations for $\Lambda^{2,2}$

This module defines the auxiliary double $q$-series $I^-_\omega(q)$ and $I^+_\omega(q)$ from
Section 4.2 of Chern--Li--Stanton--Xue--Yee (`arXiv:2209.07713`), proves their absolute
summability and sign-flip relation $I^+_\omega(q) = (-1)^\omega I^-_\omega(-q)$, reindexes
$[x^\omega] G_2(x, q)$ into $(r, s)$-sums (`\eqref{eq:G2-omega-rs}`), decomposes
$G_2(x) \mp x G_2(x^{-1})$, and establishes the core functional relations
$I^-_\omega(q) - I^-_{1-\omega}(q) = (-1)^\omega q^{\omega^2-\omega}(q;q^2)_\infty/(q^2;q^2)_\infty$
(`\eqref{eq:I^*-relation}`) and
$I^+_\omega(q) + I^+_{1-\omega}(q) = q^{\omega^2-\omega}(-q;q^2)_\infty/(q^2;q^2)_\infty$
(`\eqref{eq:I-relation}`) via confluent Heine transformations and `auxS2_eq_auxS1`, under
standard Lean axioms.

## Main declarations

- `auxIMinus`, `auxIMinus_def`, `auxIPlus`, `auxIPlus_def`, `auxIPlus_eq_neg_one_pow_mul_auxIMinus`:
  auxiliary double $q$-series and sign-flip symmetry.
- `summable_zpow_mul_auxIPlus`, `summable_zpow_mul_auxIMinus`: convergence of the Laurent series
  in $\omega$.
- `residueGenFun_two_two_eq_rs`, `residueGenFun_two_two_sub_one_sub`,
  `residueGenFun_two_two_add_one_sub`, `bivariateGenFun_two_two_sub_mul_inv`,
  `bivariateGenFun_two_two_add_mul_inv`: $(r, s)$-reindexing and symmetrized Laurent splits.
- `auxIMinus_sub_one_sub`, `auxIPlus_add_one_sub`: core difference and sum relations.

## Source correspondence

- `main.tex` Section 4.2 (`lines 1023–1138`).
-/

public section

namespace Papers.arxiv_2209_07713

open scoped BigOperators

/-! ### 1. Auxiliary Double Series $I^-_\omega(q)$ and $I^+_\omega(q)$ -/

/-- Auxiliary alternating double $q$-series $I^-_\omega(q)$ from Section 4.2. -/
noncomputable def auxIMinus {𝕜 : Type*} [NontriviallyNormedField 𝕜] (ω : ℤ) (q : 𝕜) : 𝕜 :=
  ∑' p : ℤ × ℤ, (-1 : 𝕜) ^ (p.1 + p.2) * q ^ (p.1 ^ 2 + p.2 ^ 2 + 2 * p.2 + ω).toNat /
    TauCeti.qPochhammer (q ^ 2) (q ^ 2) (p.1 + p.2).toNat *
    qBinomInt (q ^ 2) (p.1 + p.2) (p.1 - ω) * qBinomInt (q ^ 2) (p.1 + p.2) p.1

/-- Definitional expansion of `auxIMinus`. -/
theorem auxIMinus_def {𝕜 : Type*} [NontriviallyNormedField 𝕜] (ω : ℤ) (q : 𝕜) :
    auxIMinus ω q = ∑' p : ℤ × ℤ,
      (-1 : 𝕜) ^ (p.1 + p.2) * q ^ (p.1 ^ 2 + p.2 ^ 2 + 2 * p.2 + ω).toNat /
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (p.1 + p.2).toNat *
        qBinomInt (q ^ 2) (p.1 + p.2) (p.1 - ω) * qBinomInt (q ^ 2) (p.1 + p.2) p.1 := by rfl

/-- Auxiliary positive-sign double $q$-series $I^+_\omega(q)$ from Section 4.2. -/
noncomputable def auxIPlus {𝕜 : Type*} [NontriviallyNormedField 𝕜] (ω : ℤ) (q : 𝕜) : 𝕜 :=
  ∑' p : ℤ × ℤ, q ^ (p.1 ^ 2 + p.2 ^ 2 + 2 * p.2 + ω).toNat /
    TauCeti.qPochhammer (q ^ 2) (q ^ 2) (p.1 + p.2).toNat *
    qBinomInt (q ^ 2) (p.1 + p.2) (p.1 - ω) * qBinomInt (q ^ 2) (p.1 + p.2) p.1

/-- Definitional expansion of `auxIPlus`. -/
theorem auxIPlus_def {𝕜 : Type*} [NontriviallyNormedField 𝕜] (ω : ℤ) (q : 𝕜) :
    auxIPlus ω q = ∑' p : ℤ × ℤ, q ^ (p.1 ^ 2 + p.2 ^ 2 + 2 * p.2 + ω).toNat /
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) (p.1 + p.2).toNat *
      qBinomInt (q ^ 2) (p.1 + p.2) (p.1 - ω) * qBinomInt (q ^ 2) (p.1 + p.2) p.1 := by rfl

private noncomputable def iTermPlus {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (ω : ℤ) (q : 𝕜) (p : ℤ × ℤ) : 𝕜 :=
  q ^ (p.1 ^ 2 + p.2 ^ 2 + 2 * p.2 + ω).toNat /
    TauCeti.qPochhammer (q ^ 2) (q ^ 2) (p.1 + p.2).toNat *
    qBinomInt (q ^ 2) (p.1 + p.2) (p.1 - ω) * qBinomInt (q ^ 2) (p.1 + p.2) p.1

private noncomputable def iTermMinus {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (ω : ℤ) (q : 𝕜) (p : ℤ × ℤ) : 𝕜 :=
  (-1 : 𝕜) ^ (p.1 + p.2) * q ^ (p.1 ^ 2 + p.2 ^ 2 + 2 * p.2 + ω).toNat /
    TauCeti.qPochhammer (q ^ 2) (q ^ 2) (p.1 + p.2).toNat *
    qBinomInt (q ^ 2) (p.1 + p.2) (p.1 - ω) * qBinomInt (q ^ 2) (p.1 + p.2) p.1

private lemma norm_sq_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero

private lemma one_sub_pow_succ_ne_zero {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) (m : ℕ) :
    1 - q ^ (m + 1) ≠ 0 := fun h0 ↦ by
  have hlt : ‖q ^ (m + 1)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  rw [(sub_eq_zero.mp h0).symm, norm_one] at hlt; exact lt_irrefl 1 hlt

private lemma sq_sub_self_nonneg (ω : ℤ) : 0 ≤ ω ^ 2 - ω := by
  rcases le_or_gt ω 0 with h | h
  · nlinarith
  · have : 1 ≤ ω := by omega
    nlinarith

private lemma two_mul_choose_two_int (m : ℕ) : ((2 * m.choose 2 : ℕ) : ℤ) = (m : ℤ) ^ 2 - m := by
  rw [Nat.choose_two_right]
  have hdvd : 2 ∣ m * (m - 1) := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * k - 1), by simp only [Nat.two_mul]; ring⟩
    · exact ⟨(2 * k + 1) * k, by simp only [Nat.add_sub_cancel, Nat.two_mul]; ring⟩
  rw [Nat.mul_div_cancel' hdvd]
  rcases m with _ | m'
  · simp
  · rw [Nat.add_sub_cancel]; push_cast; ring

private lemma quad_bound_on_support {ω r s : ℤ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hrω : ω ≤ r) (hsω : -ω ≤ s) :
    ω ^ 2 + r ^ 2 + s ^ 2 ≤ 2 * (r ^ 2 + s ^ 2 + 2 * s + ω) := by
  rcases le_or_gt 0 ω with hω | hω <;> nlinarith

private lemma quad_nonneg_on_support {ω r s : ℤ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hrω : ω ≤ r) (hsω : -ω ≤ s) :
    0 ≤ r ^ 2 + s ^ 2 + 2 * s + ω := by
  have h := quad_bound_on_support hr hs hrω hsω
  nlinarith [sq_nonneg ω, sq_nonneg r, sq_nonneg s]

private lemma iTermPlus_eq_zero_of_not_support {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {ω : ℤ} {q : 𝕜} {p : ℤ × ℤ} (h : ¬ (0 ≤ p.1 ∧ 0 ≤ p.2 ∧ ω ≤ p.1 ∧ -ω ≤ p.2)) :
    iTermPlus ω q p = 0 := by
  dsimp only [iTermPlus]
  by_cases h1 : p.1 < 0
  · rw [qBinomInt_of_neg_right _ h1, mul_zero]
  · by_cases h2 : p.2 < 0
    · rw [qBinomInt_of_lt _ (by omega : p.1 + p.2 < p.1), mul_zero]
    · by_cases h3 : p.1 < ω
      · rw [qBinomInt_of_neg_right _ (by omega : p.1 - ω < 0), mul_zero, zero_mul]
      · rw [qBinomInt_of_lt _ (by omega : p.1 + p.2 < p.1 - ω), mul_zero, zero_mul]

private lemma iTermMinus_eq_sign_mul_iTermPlus {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (ω : ℤ) (q : 𝕜) (p : ℤ × ℤ) : iTermMinus ω q p = (-1 : 𝕜) ^ (p.1 + p.2) * iTermPlus ω q p := by
  dsimp only [iTermMinus, iTermPlus]; ring

private lemma neg_one_zpow_even {K : Type*} [DivisionRing K] {n : ℤ} (h : Even n) :
    (-1 : K) ^ n = 1 := by
  obtain ⟨k, rfl⟩ := h
  rw [show k + k = 2 * k by ring, zpow_mul, zpow_two, neg_one_mul, neg_neg, one_zpow]

private lemma neg_one_zpow_odd {K : Type*} [DivisionRing K] {n : ℤ} (h : Odd n) :
    (-1 : K) ^ n = -1 := by
  obtain ⟨k, rfl⟩ := h
  rw [zpow_add₀ (neg_ne_zero.mpr one_ne_zero), zpow_one, neg_one_zpow_even ⟨k, by ring⟩, one_mul]

private lemma neg_one_zpow_neg {K : Type*} [DivisionRing K] (n : ℤ) :
    (-1 : K) ^ (-n) = (-1 : K) ^ n := by rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

/-- Sign-flip relation $I^+_\omega(q) = (-1)^\omega I^-_\omega(-q)$ for all $\omega \in \mathbb{Z}$
and $q \in \mathbb{K}$. -/
theorem auxIPlus_eq_neg_one_pow_mul_auxIMinus {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (ω : ℤ) (q : 𝕜) : auxIPlus ω q = (-1 : 𝕜) ^ ω * auxIMinus ω (-q) := by
  rw [auxIPlus_def, auxIMinus_def, ← tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  change iTermPlus ω q p = (-1 : 𝕜) ^ ω * iTermMinus ω (-q) p
  by_cases hsup : 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ ω ≤ p.1 ∧ -ω ≤ p.2
  · obtain ⟨hr, hs, hrω, hsω⟩ := hsup
    set e : ℕ := (p.1 ^ 2 + p.2 ^ 2 + 2 * p.2 + ω).toNat
    have hpow : (-q) ^ e = (-1 : 𝕜) ^ e * q ^ e := by rw [← mul_pow, neg_one_mul]
    have hsign : (-1 : 𝕜) ^ ω * ((-1 : 𝕜) ^ (p.1 + p.2) * (-1 : 𝕜) ^ e) = 1 := by
      rw [← zpow_natCast (-1 : 𝕜) e, Int.toNat_of_nonneg (quad_nonneg_on_support hr hs hrω hsω),
        ← zpow_add₀ (neg_ne_zero.mpr one_ne_zero), ← zpow_add₀ (neg_ne_zero.mpr one_ne_zero)]
      have hev : ∀ z : ℤ, Even (z + z ^ 2) := fun z ↦ by
        rcases Int.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k + 2 * k ^ 2, by ring⟩
        · exact ⟨2 * k ^ 2 + 3 * k + 1, by ring⟩
      obtain ⟨a, ha⟩ := hev p.1; obtain ⟨b, hb⟩ := hev p.2
      exact neg_one_zpow_even ⟨a + b + p.2 + ω, by linarith⟩
    rw [iTermMinus_eq_sign_mul_iTermPlus]; dsimp only [iTermPlus]
    change q ^ e / _ * _ * _ = (-1 : 𝕜) ^ ω * ((-1 : 𝕜) ^ (p.1 + p.2) * ((-q) ^ e / _ * _ * _))
    rw [neg_sq, hpow]
    calc q ^ e / TauCeti.qPochhammer (q ^ 2) (q ^ 2) (p.1 + p.2).toNat *
            qBinomInt (q ^ 2) (p.1 + p.2) (p.1 - ω) * qBinomInt (q ^ 2) (p.1 + p.2) p.1
        = ((-1 : 𝕜) ^ ω * ((-1 : 𝕜) ^ (p.1 + p.2) * (-1 : 𝕜) ^ e)) *
            (q ^ e / TauCeti.qPochhammer (q ^ 2) (q ^ 2) (p.1 + p.2).toNat *
              qBinomInt (q ^ 2) (p.1 + p.2) (p.1 - ω) * qBinomInt (q ^ 2) (p.1 + p.2) p.1) := by
            rw [hsign, one_mul]
      _ = _ := by ring
  · rw [iTermMinus_eq_sign_mul_iTermPlus, iTermPlus_eq_zero_of_not_support hsup,
      iTermPlus_eq_zero_of_not_support hsup, mul_zero, mul_zero]

/-! #### Convergence Bounds and Fubini Infrastructure -/

private lemma qPochhammer_real_le_one {a t : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (n : ℕ) : TauCeti.qPochhammer a t n ≤ 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [TauCeti.qPochhammer_succ]
    exact (mul_le_of_le_one_right (TauCeti.qPochhammer_pos ha1 ht0 ht1.le m).le
      (by linarith [mul_nonneg ha0 (pow_nonneg ht0 m)])).trans ih

private lemma qPochhammerInf_real_pos {a t : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1) : 0 < TauCeti.qPochhammerInf a t := by
  have htn : ‖t‖ < 1 := by rwa [Real.norm_of_nonneg ht0]
  have han : ‖a‖ < 1 := by rwa [Real.norm_of_nonneg ha0]
  have hge : 0 ≤ TauCeti.qPochhammerInf a t :=
    ge_of_tendsto (TauCeti.tendsto_qPochhammer htn a)
      (Filter.Eventually.of_forall fun m ↦ (TauCeti.qPochhammer_pos ha1 ht0 ht1.le m).le)
  exact lt_of_le_of_ne hge (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one htn han).symm

private lemma qPochhammerInf_norm_le_norm_qPochhammer {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {a q : 𝕜} (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) (n : ℕ) :
    TauCeti.qPochhammerInf ‖a‖ ‖q‖ ≤ ‖TauCeti.qPochhammer a q n‖ := by
  have htn : ‖‖q‖‖ < 1 := by simpa using hq
  have h1 : TauCeti.qPochhammerInf ‖a‖ ‖q‖ ≤ TauCeti.qPochhammer ‖a‖ ‖q‖ n := by
    rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul htn ‖a‖ n]
    refine mul_le_of_le_one_right (TauCeti.qPochhammer_pos ha (norm_nonneg q) hq.le n).le <|
      le_of_tendsto (TauCeti.tendsto_qPochhammer htn (‖a‖ * ‖q‖ ^ n))
        (Filter.Eventually.of_forall fun m ↦ qPochhammer_real_le_one (by positivity)
          ((mul_le_of_le_one_right (norm_nonneg a)
            (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt ha) (norm_nonneg q) hq m)
  have h2 : ∀ k : ℕ, TauCeti.qPochhammer ‖a‖ ‖q‖ k ≤ ‖TauCeti.qPochhammer a q k‖ := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, norm_mul]
      have hfac : 1 - ‖a‖ * ‖q‖ ^ m ≤ ‖1 - a * q ^ m‖ := by
        simpa [norm_mul, norm_pow, norm_one] using norm_sub_norm_le (1 : 𝕜) (a * q ^ m)
      have hfac0 : 0 ≤ 1 - ‖a‖ * ‖q‖ ^ m := by
        have hle := mul_le_of_le_one_right (norm_nonneg a)
          (pow_le_one₀ (n := m) (norm_nonneg q) hq.le)
        linarith
      exact mul_le_mul ih hfac hfac0 (norm_nonneg _)
  exact h1.trans (h2 n)

private lemma norm_qBinomInt_le {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {Q : 𝕜} (hQ : ‖Q‖ < 1) (N M : ℤ) :
    ‖qBinomInt Q N M‖ ≤ Real.exp (‖Q‖ / (1 - ‖Q‖)) / TauCeti.qPochhammerInf ‖Q‖ ‖Q‖ ^ 2 := by
  have hc_pos := qPochhammerInf_real_pos (norm_nonneg Q) hQ (norm_nonneg Q) hQ
  rw [qBinomInt_def]; split_ifs with h
  · rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hQ (by omega : M.toNat ≤ N.toNat),
      norm_div, norm_mul, sq]
    exact div_le_div₀ (Real.exp_nonneg _) (QCalculus.norm_qPochhammer_le_exp Q hQ N.toNat)
      (mul_pos hc_pos hc_pos) (mul_le_mul (qPochhammerInf_norm_le_norm_qPochhammer hQ hQ M.toNat)
        (qPochhammerInf_norm_le_norm_qPochhammer hQ hQ (N.toNat - M.toNat)) hc_pos.le
        (norm_nonneg _))
  · rw [norm_zero]; positivity

private lemma summable_pow_mul_sq_pow_int {M u : ℝ} (hM : 0 ≤ M) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Summable fun n : ℤ ↦ M ^ n.natAbs * u ^ (n.natAbs ^ 2) := by
  have hnat : Summable fun n : ℕ ↦ M ^ n * u ^ (n ^ 2) := by
    have htend : Filter.Tendsto (fun k : ℕ ↦ M * u ^ k) Filter.atTop (nhds 0) := by
      simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hu0 hu1).const_mul M
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num)
    have hMK : M * u ^ K < 1 / 2 := by
      have := hK K le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    rw [← summable_nat_add_iff K]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (by positivity) (by linarith : M * u ^ K < 1)).comp_injective
        (add_left_injective K))
    dsimp only [Function.comp_def]; rw [mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hu0 hu1.le (by nlinarith : K * (n + K) ≤ (n + K) ^ 2)) (by positivity)
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat, by simpa using hnat⟩

private lemma summable_norm_zpow_mul_iTermPlus_triple {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {x q : 𝕜} (hx : x ≠ 0) (hq : ‖q‖ < 1) :
    Summable fun t : ℤ × (ℤ × ℤ) ↦ ‖x ^ t.1 * iTermPlus t.1 q t.2‖ := by
  have hQ := norm_sq_lt_one hq
  set c := TauCeti.qPochhammerInf ‖q ^ 2‖ ‖q ^ 2‖
  have hc_pos := qPochhammerInf_real_pos (norm_nonneg _) hQ (norm_nonneg _) hQ
  set B := Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖)) / c ^ 2; set C := B ^ 2 / c
  set M := max ‖x‖ ‖x‖⁻¹; have hM0 : 0 ≤ M := le_trans (norm_nonneg x) (le_max_left _ _)
  set u := Real.sqrt ‖q‖; have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu1 : u < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hq
  have hu2 : u ^ 2 = ‖q‖ := Real.sq_sqrt (norm_nonneg q)
  have h1 := summable_pow_mul_sq_pow_int hM0 hu0 hu1
  have h2 := summable_pow_mul_sq_pow_int zero_le_one hu0 hu1
  have hprod2 : Summable fun p : ℤ × ℤ ↦ u ^ (p.1.natAbs ^ 2) * u ^ (p.2.natAbs ^ 2) := by
    simpa [one_pow, one_mul] using
      h2.mul_of_nonneg h2 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ⟨ω, r, s⟩ ↦ ?_)
    ((h1.mul_of_nonneg hprod2 (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left C)
  by_cases hsup : 0 ≤ r ∧ 0 ≤ s ∧ ω ≤ r ∧ -ω ≤ s
  · obtain ⟨hr, hs, hrω, hsω⟩ := hsup
    have hnn := quad_nonneg_on_support hr hs hrω hsω
    have hbd := quad_bound_on_support hr hs hrω hsω
    have hnat_bd : ω.natAbs ^ 2 + r.natAbs ^ 2 + s.natAbs ^ 2 ≤
        2 * (r ^ 2 + s ^ 2 + 2 * s + ω).toNat := by
      have : ((ω.natAbs ^ 2 + r.natAbs ^ 2 + s.natAbs ^ 2 : ℕ) : ℤ) = ω ^ 2 + r ^ 2 + s ^ 2 := by
        push_cast; simp [sq_abs]
      omega
    have hq_le : ‖q‖ ^ (r ^ 2 + s ^ 2 + 2 * s + ω).toNat ≤
        u ^ (ω.natAbs ^ 2) * (u ^ (r.natAbs ^ 2) * u ^ (s.natAbs ^ 2)) := by
      rw [← hu2, ← pow_mul, ← pow_add, ← pow_add, ← add_assoc]
      exact pow_le_pow_of_le_one hu0 hu1.le hnat_bd
    have hx_le : ‖x ^ ω‖ ≤ M ^ ω.natAbs := by
      rcases le_or_gt 0 ω with hω | hω
      · lift ω to ℕ using hω
        rw [zpow_natCast, norm_pow, Int.natAbs_natCast]
        exact pow_le_pow_left₀ (norm_nonneg x) (le_max_left _ _) ω
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, ω = -(k : ℤ) := ⟨(-ω).toNat, by omega⟩
        rw [zpow_neg, zpow_natCast, norm_inv, norm_pow, ← inv_pow, Int.natAbs_neg,
          Int.natAbs_natCast]
        exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg x)) (le_max_right _ _) k
    dsimp only [iTermPlus]; rw [norm_mul, norm_mul, norm_mul, norm_div, norm_pow]
    have hdiv := div_le_div₀ (by positivity) hq_le hc_pos
      (qPochhammerInf_norm_le_norm_qPochhammer hQ hQ (r + s).toNat)
    exact (mul_le_mul hx_le (mul_le_mul (mul_le_mul hdiv (norm_qBinomInt_le hQ (r + s) (r - ω))
      (norm_nonneg _) (by positivity)) (norm_qBinomInt_le hQ (r + s) r) (norm_nonneg _)
      (by positivity)) (by positivity) (by positivity)).trans_eq (by dsimp only [C]; ring)
  · rw [iTermPlus_eq_zero_of_not_support hsup, mul_zero, norm_zero]; positivity

private lemma summable_norm_iTermPlus {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (ω : ℤ) {q : 𝕜} (hq : ‖q‖ < 1) : Summable fun p : ℤ × ℤ ↦ ‖iTermPlus ω q p‖ := by
  have hinj : Function.Injective (Prod.mk ω : ℤ × ℤ → ℤ × (ℤ × ℤ)) :=
    fun _ _ h' ↦ congrArg Prod.snd h'
  have h := (summable_norm_zpow_mul_iTermPlus_triple (x := (1 : 𝕜)) one_ne_zero hq).comp_injective
    hinj
  simpa [Function.comp_def] using h

private lemma summable_norm_iTermMinus {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (ω : ℤ) {q : 𝕜} (hq : ‖q‖ < 1) : Summable fun p : ℤ × ℤ ↦ ‖iTermMinus ω q p‖ :=
  (summable_norm_iTermPlus ω hq).congr fun p ↦ by
    rw [iTermMinus_eq_sign_mul_iTermPlus, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow,
      one_mul]

/-- Absolute convergence of $\sum_{\omega \in \mathbb{Z}} x^\omega I^+_\omega(q)$ for
$x \ne 0$ and $\lVert q \rVert < 1$. -/
theorem summable_zpow_mul_auxIPlus {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {x q : 𝕜} (hx : x ≠ 0) (hq : ‖q‖ < 1) : Summable fun ω : ℤ ↦ x ^ ω * auxIPlus ω q := by
  have h := (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mp
    (summable_norm_zpow_mul_iTermPlus_triple hx hq)
  refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ω ↦ ?_) h.2
  rw [auxIPlus_def, ← tsum_mul_left]; exact norm_tsum_le_tsum_norm (h.1 ω)

/-- Absolute convergence of $\sum_{\omega \in \mathbb{Z}} x^\omega I^-_\omega(q)$ for
$x \ne 0$ and $\lVert q \rVert < 1$. -/
theorem summable_zpow_mul_auxIMinus {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {x q : 𝕜} (hx : x ≠ 0) (hq : ‖q‖ < 1) : Summable fun ω : ℤ ↦ x ^ ω * auxIMinus ω q := by
  refine (summable_zpow_mul_auxIPlus (x := -x) (q := -q) (neg_ne_zero.mpr hx)
    (by simpa using hq)).congr fun ω ↦ ?_
  rw [auxIPlus_eq_neg_one_pow_mul_auxIMinus ω (-q), neg_neg,
    show (-x) ^ ω = (-1 : 𝕜) ^ ω * x ^ ω by rw [← mul_zpow, neg_one_mul]]
  have hsq : (-1 : 𝕜) ^ ω * (-1 : 𝕜) ^ ω = 1 := by
    rw [← zpow_add₀ (neg_ne_zero.mpr one_ne_zero)]; exact neg_one_zpow_even ⟨ω, rfl⟩
  calc (-1 : 𝕜) ^ ω * x ^ ω * ((-1 : 𝕜) ^ ω * auxIMinus ω q)
      = ((-1 : 𝕜) ^ ω * (-1 : 𝕜) ^ ω) * (x ^ ω * auxIMinus ω q) := by ring
    _ = x ^ ω * auxIMinus ω q := by rw [hsq, one_mul]

private lemma summable_residueGenFun_two_two_mul_zpow {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {x q : 𝕜} (hx : x ≠ 0) (hq : ‖q‖ < 1) :
    Summable fun ω : ℤ ↦ residueGenFun 2 2 ω q * x ^ ω := by
  have h := (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mp
    (summable_norm_residueGenFun_uncurry 2 2 hx hq)
  refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ω ↦ ?_) h.2
  rw [residueGenFun_def, ← tsum_mul_right]; exact norm_tsum_le_tsum_norm (h.1 ω)

/-! ### 2. $(r, s)$-Reindexing of $[x^\omega] G_2(x, q)$ and Symmetrization -/

/-- Reindexed $(r, s)$-expansion `\eqref{eq:G2-omega-rs}` of `residueGenFun 2 2 ω q` when
$\lVert q \rVert < 1$. -/
theorem residueGenFun_two_two_eq_rs {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (ω : ℤ) {q : 𝕜} (hq : ‖q‖ < 1) :
    residueGenFun 2 2 ω q =
      (∑' p : ℤ × ℤ, if (p.1 + p.2) % 2 = 0 then
          q ^ (p.1 ^ 2 + p.2 ^ 2 + 2 * p.2 + ω).toNat /
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (p.1 + p.2).toNat *
            qBinomInt (q ^ 2) (p.1 + p.2) (p.1 - ω) *
            qBinomInt (q ^ 2) (p.1 + p.2) p.1 else 0) +
        ∑' p : ℤ × ℤ, if (p.1 + p.2) % 2 ≠ 0 then
          q ^ (p.1 ^ 2 + p.2 ^ 2 + 2 * p.2 + 1 - ω).toNat /
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (p.1 + p.2).toNat *
            qBinomInt (q ^ 2) (p.1 + p.2) (p.1 - 1 + ω) *
            qBinomInt (q ^ 2) (p.1 + p.2) p.1 else 0 := by
  rw [residueGenFun_two_two_eq_g2omega ω hq]
  set E : ℤ × ℤ → 𝕜 := fun p ↦ if (p.1 + p.2) % 2 = 0 then iTermPlus ω q p else 0
  set O : ℤ × ℤ → 𝕜 := fun p ↦ if (p.1 + p.2) % 2 ≠ 0 then iTermPlus (1 - ω) q p else 0
  have hE_sum : Summable E := Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun p ↦ by dsimp only [E]; split_ifs <;> simp) (summable_norm_iTermPlus ω hq)
  have hO_sum : Summable O := Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun p ↦ by dsimp only [O]; split_ifs <;> simp) (summable_norm_iTermPlus (1 - ω) hq)
  have hφ1 : Function.Injective (fun u : ℕ × ℤ ↦ ((u.1 : ℤ) + u.2, (u.1 : ℤ) - u.2)) := by
    rintro ⟨_, _⟩ ⟨_, _⟩ h; obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact Prod.ext (by omega) (by omega)
  have hφ2 : Function.Injective (fun u : ℕ × ℤ ↦ ((u.1 : ℤ) - u.2 + 1, (u.1 : ℤ) + u.2)) := by
    rintro ⟨_, _⟩ ⟨_, _⟩ h; obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact Prod.ext (by omega) (by omega)
  have hE_eq : (∑' n : ℕ, ∑' k : ℤ,
        q ^ (2 * ((n : ℤ) ^ 2 + n + k ^ 2 - k) + ω).toNat /
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n) *
          qBinomInt (q ^ 2) (2 * (n : ℤ)) ((n : ℤ) - k + ω) *
          qBinomInt (q ^ 2) (2 * (n : ℤ)) ((n : ℤ) + k)) = ∑' p : ℤ × ℤ, E p := by
    have hcomp : ∀ u : ℕ × ℤ,
        q ^ (2 * ((u.1 : ℤ) ^ 2 + u.1 + u.2 ^ 2 - u.2) + ω).toNat /
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * u.1) *
            qBinomInt (q ^ 2) (2 * (u.1 : ℤ)) ((u.1 : ℤ) - u.2 + ω) *
            qBinomInt (q ^ 2) (2 * (u.1 : ℤ)) ((u.1 : ℤ) + u.2) =
          E ((u.1 : ℤ) + u.2, (u.1 : ℤ) - u.2) := fun ⟨n, k⟩ ↦ by
      dsimp only [E, iTermPlus]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : ((n : ℤ) + k + ((n : ℤ) - k)) % 2 = 0) h),
        show ((n : ℤ) + k + ((n : ℤ) - k)) = 2 * (n : ℤ) by ring,
        show (2 * (n : ℤ)).toNat = 2 * n by omega,
        show ((n : ℤ) + k) ^ 2 + ((n : ℤ) - k) ^ 2 + 2 * ((n : ℤ) - k) + ω =
          2 * ((n : ℤ) ^ 2 + n + k ^ 2 - k) + ω by ring,
        ← qBinomInt_sub (q ^ 2) (by omega : 0 ≤ 2 * (n : ℤ)) ((n : ℤ) + k - ω),
        show 2 * (n : ℤ) - ((n : ℤ) + k - ω) = (n : ℤ) - k + ω by ring]
    rw [← ((hE_sum.comp_injective hφ1).congr fun u ↦ (hcomp u).symm).tsum_prod]
    refine (tsum_congr hcomp).trans (hφ1.tsum_eq fun p hp ↦ ?_)
    by_contra hnot; apply hp; dsimp only [E]; split_ifs with hmod
    · by_cases hnn : 0 ≤ p.1 + p.2
      · exact absurd ⟨(((p.1 + p.2) / 2).toNat, (p.1 - p.2) / 2),
          Prod.ext (by dsimp; omega) (by dsimp; omega)⟩ hnot
      · exact iTermPlus_eq_zero_of_not_support (by omega)
    · rfl
  have hO_eq : (∑' n : ℕ, ∑' k : ℤ,
        q ^ (2 * (((n : ℤ) + 1) ^ 2 + k ^ 2) - ω).toNat /
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n + 1) *
          qBinomInt (q ^ 2) (2 * (n : ℤ) + 1) ((n : ℤ) - k + ω) *
          qBinomInt (q ^ 2) (2 * (n : ℤ) + 1) ((n : ℤ) + k)) = ∑' p : ℤ × ℤ, O p := by
    have hcomp : ∀ u : ℕ × ℤ,
        q ^ (2 * (((u.1 : ℤ) + 1) ^ 2 + u.2 ^ 2) - ω).toNat /
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * u.1 + 1) *
            qBinomInt (q ^ 2) (2 * (u.1 : ℤ) + 1) ((u.1 : ℤ) - u.2 + ω) *
            qBinomInt (q ^ 2) (2 * (u.1 : ℤ) + 1) ((u.1 : ℤ) + u.2) =
          O ((u.1 : ℤ) - u.2 + 1, (u.1 : ℤ) + u.2) := fun ⟨n, k⟩ ↦ by
      dsimp only [O, iTermPlus]
      rw [ite_eq_left_iff.mpr (fun h ↦
          absurd (by omega : ((n : ℤ) - k + 1 + ((n : ℤ) + k)) % 2 ≠ 0) h),
        show ((n : ℤ) - k + 1 + ((n : ℤ) + k)) = 2 * (n : ℤ) + 1 by ring,
        show (2 * (n : ℤ) + 1).toNat = 2 * n + 1 by omega,
        show ((n : ℤ) - k + 1) ^ 2 + ((n : ℤ) + k) ^ 2 + 2 * ((n : ℤ) + k) + (1 - ω) =
          2 * (((n : ℤ) + 1) ^ 2 + k ^ 2) - ω by ring,
        show (n : ℤ) - k + 1 - (1 - ω) = (n : ℤ) - k + ω by ring,
        ← qBinomInt_sub (q ^ 2) (by omega : 0 ≤ 2 * (n : ℤ) + 1) ((n : ℤ) - k + 1),
        show 2 * (n : ℤ) + 1 - ((n : ℤ) - k + 1) = (n : ℤ) + k by ring]
    rw [← ((hO_sum.comp_injective hφ2).congr fun u ↦ (hcomp u).symm).tsum_prod]
    refine (tsum_congr hcomp).trans (hφ2.tsum_eq fun p hp ↦ ?_)
    by_contra hnot; apply hp; dsimp only [O]; split_ifs with hmod
    · by_cases hnn : 0 ≤ p.1 + p.2
      · exact absurd ⟨(((p.1 + p.2 - 1) / 2).toNat, p.2 - (p.1 + p.2 - 1) / 2),
          Prod.ext (by dsimp; omega) (by dsimp; omega)⟩ hnot
      · exact iTermPlus_eq_zero_of_not_support (by omega)
    · rfl
  rw [hE_eq, hO_eq]; congr 1; refine tsum_congr fun p ↦ ?_
  dsimp only [O, iTermPlus]; split_ifs
  · rw [show p.1 ^ 2 + p.2 ^ 2 + 2 * p.2 + (1 - ω) = p.1 ^ 2 + p.2 ^ 2 + 2 * p.2 + 1 - ω by ring,
      show p.1 - (1 - ω) = p.1 - 1 + ω by ring]
  · rfl

private lemma summable_iTermPlus_ite {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (ω : ℤ) {q : 𝕜} (hq : ‖q‖ < 1) (P : ℤ × ℤ → Prop) [DecidablePred P] :
    Summable fun p : ℤ × ℤ ↦ if P p then iTermPlus ω q p else 0 :=
  Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun p ↦ by split_ifs <;> simp) (summable_norm_iTermPlus ω hq)

private lemma auxIMinus_eq_even_sub_odd {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (ω : ℤ) {q : 𝕜} (hq : ‖q‖ < 1) :
    auxIMinus ω q =
      (∑' p : ℤ × ℤ, if (p.1 + p.2) % 2 = 0 then iTermPlus ω q p else 0) -
        ∑' p : ℤ × ℤ, if (p.1 + p.2) % 2 ≠ 0 then iTermPlus ω q p else 0 := by
  rw [← (summable_iTermPlus_ite ω hq _).tsum_sub (summable_iTermPlus_ite ω hq _), auxIMinus_def]
  refine tsum_congr fun p ↦ ?_
  change iTermMinus ω q p = _; rw [iTermMinus_eq_sign_mul_iTermPlus]
  by_cases hmod : (p.1 + p.2) % 2 = 0
  · simp [hmod, neg_one_zpow_even (Int.even_iff.mpr hmod)]
  · have h1 : (p.1 + p.2) % 2 = 1 := by omega
    simp [hmod, neg_one_zpow_odd (Int.odd_iff.mpr h1)]

private lemma auxIPlus_eq_even_add_odd {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (ω : ℤ) {q : 𝕜} (hq : ‖q‖ < 1) :
    auxIPlus ω q =
      (∑' p : ℤ × ℤ, if (p.1 + p.2) % 2 = 0 then iTermPlus ω q p else 0) +
        ∑' p : ℤ × ℤ, if (p.1 + p.2) % 2 ≠ 0 then iTermPlus ω q p else 0 := by
  rw [← (summable_iTermPlus_ite ω hq _).tsum_add (summable_iTermPlus_ite ω hq _), auxIPlus_def]
  refine tsum_congr fun p ↦ ?_
  change iTermPlus ω q p = _; by_cases hmod : (p.1 + p.2) % 2 = 0 <;> simp [hmod]

private lemma residueGenFun_two_two_eq_even_add_odd {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] (μ : ℤ) {q : 𝕜} (hq : ‖q‖ < 1) :
    residueGenFun 2 2 μ q =
      (∑' p : ℤ × ℤ, if (p.1 + p.2) % 2 = 0 then iTermPlus μ q p else 0) +
        ∑' p : ℤ × ℤ, if (p.1 + p.2) % 2 ≠ 0 then iTermPlus (1 - μ) q p else 0 := by
  rw [residueGenFun_two_two_eq_rs μ hq]; congr 1; refine tsum_congr fun p ↦ ?_
  dsimp only [iTermPlus]; split_ifs
  · rw [show p.1 ^ 2 + p.2 ^ 2 + 2 * p.2 + (1 - μ) = p.1 ^ 2 + p.2 ^ 2 + 2 * p.2 + 1 - μ by ring,
      show p.1 - (1 - μ) = p.1 - 1 + μ by ring]
  · rfl

/-- Direct coefficient difference identity $[x^\omega] G_2 - [x^{1-\omega}] G_2 =
I^-_\omega - I^-_{1-\omega}$. -/
theorem residueGenFun_two_two_sub_one_sub {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] (ω : ℤ) {q : 𝕜} (hq : ‖q‖ < 1) :
    residueGenFun 2 2 ω q - residueGenFun 2 2 (1 - ω) q =
      auxIMinus ω q - auxIMinus (1 - ω) q := by
  rw [residueGenFun_two_two_eq_even_add_odd ω hq, residueGenFun_two_two_eq_even_add_odd (1 - ω) hq,
    show (1 : ℤ) - (1 - ω) = ω by ring,
    auxIMinus_eq_even_sub_odd ω hq, auxIMinus_eq_even_sub_odd (1 - ω) hq]
  ring

/-- Direct coefficient sum identity $[x^\omega] G_2 + [x^{1-\omega}] G_2 =
I^+_\omega + I^+_{1-\omega}$. -/
theorem residueGenFun_two_two_add_one_sub {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] (ω : ℤ) {q : 𝕜} (hq : ‖q‖ < 1) :
    residueGenFun 2 2 ω q + residueGenFun 2 2 (1 - ω) q =
      auxIPlus ω q + auxIPlus (1 - ω) q := by
  rw [residueGenFun_two_two_eq_even_add_odd ω hq, residueGenFun_two_two_eq_even_add_odd (1 - ω) hq,
    show (1 : ℤ) - (1 - ω) = ω by ring,
    auxIPlus_eq_even_add_odd ω hq, auxIPlus_eq_even_add_odd (1 - ω) hq]
  ring

private lemma tsum_zpow_sub_one_sub_mul {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {x : 𝕜} (hx : x ≠ 0) {f : ℤ → 𝕜}
    (hf1 : Summable fun ω : ℤ ↦ x ^ ω * f ω) (hf2 : Summable fun ω : ℤ ↦ x⁻¹ ^ ω * f ω) :
    (∑' ω : ℤ, (x ^ ω - x ^ (1 - ω)) * f ω) = ∑' ω : ℤ, x ^ ω * (f ω - f (1 - ω)) := by
  have h1m : Summable fun ω : ℤ ↦ x ^ (1 - ω) * f ω := (hf2.mul_left x).congr fun ω ↦ by
    rw [inv_zpow, zpow_sub₀ hx, zpow_one]; field_simp [hx]
  have h1m' : Summable fun ω : ℤ ↦ x ^ ω * f (1 - ω) :=
    ((Equiv.subLeft (1 : ℤ)).summable_iff.mpr h1m).congr fun ω ↦ by simp
  have hshift : (∑' ω : ℤ, x ^ (1 - ω) * f ω) = ∑' ω : ℤ, x ^ ω * f (1 - ω) := by
    rw [← (Equiv.subLeft (1 : ℤ)).tsum_eq]; exact tsum_congr fun ω ↦ by simp
  calc (∑' ω : ℤ, (x ^ ω - x ^ (1 - ω)) * f ω)
      = (∑' ω : ℤ, x ^ ω * f ω) - ∑' ω : ℤ, x ^ (1 - ω) * f ω :=
        (tsum_congr fun ω ↦ sub_mul _ _ _).trans (hf1.tsum_sub h1m)
    _ = ∑' ω : ℤ, x ^ ω * (f ω - f (1 - ω)) := by
        rw [hshift, ← hf1.tsum_sub h1m']; exact tsum_congr fun ω ↦ (mul_sub _ _ _).symm

private lemma tsum_zpow_add_one_sub_mul {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {x : 𝕜} (hx : x ≠ 0) {f : ℤ → 𝕜}
    (hf1 : Summable fun ω : ℤ ↦ x ^ ω * f ω) (hf2 : Summable fun ω : ℤ ↦ x⁻¹ ^ ω * f ω) :
    (∑' ω : ℤ, (x ^ ω + x ^ (1 - ω)) * f ω) = ∑' ω : ℤ, x ^ ω * (f ω + f (1 - ω)) := by
  have h1m : Summable fun ω : ℤ ↦ x ^ (1 - ω) * f ω := (hf2.mul_left x).congr fun ω ↦ by
    rw [inv_zpow, zpow_sub₀ hx, zpow_one]; field_simp [hx]
  have h1m' : Summable fun ω : ℤ ↦ x ^ ω * f (1 - ω) :=
    ((Equiv.subLeft (1 : ℤ)).summable_iff.mpr h1m).congr fun ω ↦ by simp
  have hshift : (∑' ω : ℤ, x ^ (1 - ω) * f ω) = ∑' ω : ℤ, x ^ ω * f (1 - ω) := by
    rw [← (Equiv.subLeft (1 : ℤ)).tsum_eq]; exact tsum_congr fun ω ↦ by simp
  calc (∑' ω : ℤ, (x ^ ω + x ^ (1 - ω)) * f ω)
      = (∑' ω : ℤ, x ^ ω * f ω) + ∑' ω : ℤ, x ^ (1 - ω) * f ω :=
        (tsum_congr fun ω ↦ add_mul _ _ _).trans (hf1.tsum_add h1m)
    _ = ∑' ω : ℤ, x ^ ω * (f ω + f (1 - ω)) := by
        rw [hshift, ← hf1.tsum_add h1m']; exact tsum_congr fun ω ↦ (mul_add _ _ _).symm

private lemma mul_bivariateGenFun_inv {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {x q : 𝕜} (hx : x ≠ 0) :
    x * bivariateGenFun 2 2 x⁻¹ q = ∑' ω : ℤ, residueGenFun 2 2 (1 - ω) q * x ^ ω := by
  rw [bivariateGenFun_def, ← tsum_mul_left, ← (Equiv.subLeft (1 : ℤ)).tsum_eq]
  refine tsum_congr fun ω ↦ ?_
  rw [Equiv.subLeft_apply, inv_zpow, ← zpow_neg, show -(1 - ω) = ω - 1 by ring, zpow_sub₀ hx,
    zpow_one]; field_simp [hx]

private lemma summable_residueGenFun_one_sub {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {x q : 𝕜} (hx : x ≠ 0) (hq : ‖q‖ < 1) :
    Summable fun ω : ℤ ↦ residueGenFun 2 2 (1 - ω) q * x ^ ω := by
  have hinv := (summable_residueGenFun_two_two_mul_zpow (inv_ne_zero hx) hq).mul_left x
  refine ((Equiv.subLeft (1 : ℤ)).summable_iff.mpr hinv).congr fun ω ↦ ?_
  simp only [Function.comp_def, Equiv.subLeft_apply]
  rw [inv_zpow, ← zpow_neg, show -(1 - ω) = ω - 1 by ring, zpow_sub₀ hx, zpow_one]; field_simp [hx]

/-- Symmetrized difference expansion $G_2(x) - x G_2(x^{-1}) = \sum_{\omega \in \mathbb{Z}}
(x^\omega - x^{1-\omega}) I^-_\omega(q)$. -/
theorem bivariateGenFun_two_two_sub_mul_inv {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {x q : 𝕜} (hx : x ≠ 0) (hq : ‖q‖ < 1) :
    bivariateGenFun 2 2 x q - x * bivariateGenFun 2 2 x⁻¹ q =
      ∑' ω : ℤ, (x ^ ω - x ^ (1 - ω)) * auxIMinus ω q := by
  rw [bivariateGenFun_def, mul_bivariateGenFun_inv hx,
    ← (summable_residueGenFun_two_two_mul_zpow hx hq).tsum_sub
      (summable_residueGenFun_one_sub hx hq),
    tsum_zpow_sub_one_sub_mul hx (summable_zpow_mul_auxIMinus hx hq)
      (summable_zpow_mul_auxIMinus (inv_ne_zero hx) hq)]
  exact tsum_congr fun ω ↦ by rw [← sub_mul, residueGenFun_two_two_sub_one_sub ω hq]; ring

/-- Symmetrized sum expansion $G_2(x) + x G_2(x^{-1}) = \sum_{\omega \in \mathbb{Z}}
(x^\omega + x^{1-\omega}) I^+_\omega(q)$. -/
theorem bivariateGenFun_two_two_add_mul_inv {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {x q : 𝕜} (hx : x ≠ 0) (hq : ‖q‖ < 1) :
    bivariateGenFun 2 2 x q + x * bivariateGenFun 2 2 x⁻¹ q =
      ∑' ω : ℤ, (x ^ ω + x ^ (1 - ω)) * auxIPlus ω q := by
  rw [bivariateGenFun_def, mul_bivariateGenFun_inv hx,
    ← (summable_residueGenFun_two_two_mul_zpow hx hq).tsum_add
      (summable_residueGenFun_one_sub hx hq),
    tsum_zpow_add_one_sub_mul hx (summable_zpow_mul_auxIPlus hx hq)
      (summable_zpow_mul_auxIPlus (inv_ne_zero hx) hq)]
  exact tsum_congr fun ω ↦ by rw [← add_mul, residueGenFun_two_two_add_one_sub ω hq]; ring

/-! ### 3. Core Relations for $I^-_\omega - I^-_{1-\omega}$ and $I^+_\omega + I^+_{1-\omega}$ -/

private lemma auxIMinus_zero_eq {𝕜 : Type*} [NontriviallyNormedField 𝕜] (ω : ℤ) :
    auxIMinus ω (0 : 𝕜) = if ω = 0 then 1 else 0 := by
  rw [auxIMinus_def]
  by_cases hω : ω = 0
  · subst hω
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, tsum_eq_single ((0 : ℤ), (0 : ℤ))]
    · simp
    · rintro ⟨r, s⟩ hne
      by_cases hsup : 0 ≤ r ∧ 0 ≤ s ∧ (0 : ℤ) ≤ r ∧ -(0 : ℤ) ≤ s
      · obtain ⟨hr, hs, hr0, hs0⟩ := hsup
        have hbd := quad_bound_on_support hr hs hr0 hs0
        have hpos : 0 < (r ^ 2 + s ^ 2 + 2 * s + 0).toNat := by
          have : r ≠ 0 ∨ s ≠ 0 := by by_contra h0; push Not at h0; exact hne (Prod.ext h0.1 h0.2)
          have : 0 < r ^ 2 + s ^ 2 := by
            rcases this with h' | h'
            · nlinarith [sq_pos_of_ne_zero h', sq_nonneg s]
            · nlinarith [sq_pos_of_ne_zero h', sq_nonneg r]
          omega
        rw [zero_pow hpos.ne', mul_zero, zero_div, zero_mul, zero_mul]
      · change iTermMinus 0 (0 : 𝕜) (r, s) = 0
        rw [iTermMinus_eq_sign_mul_iTermPlus, iTermPlus_eq_zero_of_not_support hsup, mul_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hω]
    convert tsum_zero with p
    by_cases hsup : 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ ω ≤ p.1 ∧ -ω ≤ p.2
    · obtain ⟨hr, hs, hrω, hsω⟩ := hsup
      have hbd := quad_bound_on_support hr hs hrω hsω
      have hpos : 0 < (p.1 ^ 2 + p.2 ^ 2 + 2 * p.2 + ω).toNat := by
        have : 0 < ω ^ 2 + p.1 ^ 2 + p.2 ^ 2 := by
          nlinarith [sq_pos_of_ne_zero hω, sq_nonneg p.1, sq_nonneg p.2]
        omega
      rw [zero_pow hpos.ne', mul_zero, zero_div, zero_mul, zero_mul]
    · change iTermMinus ω (0 : 𝕜) p = 0
      rw [iTermMinus_eq_sign_mul_iTermPlus, iTermPlus_eq_zero_of_not_support hsup, mul_zero]

private lemma summable_zpow_sq_linear {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (c : ℤ) :
    Summable fun n : ℕ ↦ t ^ ((n : ℤ) ^ 2 + c * (n : ℤ)) := by
  set K : ℕ := c.natAbs + 1; rw [← summable_nat_add_iff K]
  refine Summable.of_nonneg_of_le (fun _ ↦ zpow_nonneg ht0.le _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one ht0.le ht1).comp_injective (add_left_injective K))
  dsimp only [Function.comp_def]; rw [← zpow_natCast]
  exact zpow_le_zpow_right_of_le_one₀ ht0 ht1.le (by
    have hK : (c.natAbs : ℤ) + 1 ≤ ((n + K : ℕ) : ℤ) := by dsimp [K]; omega
    have hc : -(c.natAbs : ℤ) ≤ c := by omega
    nlinarith)

private lemma qPochhammer_shift_self {K : Type*} [Field K] {Q : K}
    (hQ : ∀ m : ℕ, 1 - Q ^ (m + 1) ≠ 0) (s r : ℕ) :
    TauCeti.qPochhammer (Q * Q ^ s) Q r =
      TauCeti.qPochhammer Q Q (r + s) * QSeries.A2Bailey.invQPoch Q (s : ℤ) := by
  have hs := QSeries.A2Bailey.qPochhammer_self_ne_zero hQ s
  rw [QSeries.A2Bailey.invQPoch_natCast, add_comm r s, TauCeti.qPochhammer_add]; field_simp [hs]

private lemma qPochhammer_neg_int_eq_zero {K : Type*} [Field K] {Q : K} (hQ0 : Q ≠ 0)
    {j r : ℕ} (hjr : j < r) : TauCeti.qPochhammer (Q ^ (-(j : ℤ))) Q r = 0 :=
  TauCeti.qPochhammer_eq_zero_iff.mpr
    ⟨j, hjr, by rw [← zpow_natCast, ← zpow_add₀ hQ0, neg_add_cancel, zpow_zero]⟩

private lemma tsum_int_eq_tsum_nat_shift {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (c : ℤ) (f : ℤ → α) (hf : ∀ z : ℤ, z < c → f z = 0) :
    (∑' z : ℤ, f z) = ∑' n : ℕ, f ((n : ℤ) + c) := by
  symm
  have hinj : Function.Injective (fun n : ℕ ↦ (n : ℤ) + c) := fun a b h ↦ by dsimp at h; omega
  refine hinj.tsum_eq fun z hz ↦ ?_
  by_contra hnot; apply hz
  exact hf z (by by_contra hge; exact hnot ⟨(z - c).toNat, by dsimp; omega⟩)

private lemma qPochhammerInf_shift_eq_mul_invQPoch {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {Q : 𝕜} (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) (a : ℤ) (r : ℕ) :
    TauCeti.qPochhammerInf (Q ^ a * Q ^ r) Q =
      TauCeti.qPochhammerInf Q Q * QSeries.A2Bailey.invQPoch Q (a + (r : ℤ) - 1) := by
  have hQQ := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ hQ
  rw [show Q ^ a * Q ^ r = Q ^ (1 + (a + (r : ℤ) - 1)) by
      rw [← zpow_natCast, ← zpow_add₀ hQ0]; congr 1; ring,
    ← qPochhammerInf_shift_div_eq_invQPoch hQ hQ0 (a + (r : ℤ) - 1)]
  field_simp [hQQ]

private lemma auxIMinus_inner_heine {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (ω : ℤ) {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (k : ℕ) :
    (∑' r : ℤ, iTermMinus ω q (r, (k : ℤ) - ω)) =
      (-1 : 𝕜) ^ ω * q ^ (ω ^ 2 - ω).toNat *
        (TauCeti.qPochhammerInf q (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) *
        ∑' m : ℕ, (-1 : 𝕜) ^ (m + k) * q ^ (-2 * ((m + k : ℕ) : ℤ) * ω) *
          TauCeti.qPochhammer q (q ^ 2) (m + k) *
          (q ^ (m ^ 2 + m + k ^ 2 + 2 * k) /
            (TauCeti.qPochhammer (q ^ 2) (q ^ 2) m * TauCeti.qPochhammer q (q ^ 2) m *
              TauCeti.qPochhammer (q ^ 2) (q ^ 2) k * TauCeti.qPochhammer q (q ^ 2) k)) := by
  have hQ0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hQ : ‖q ^ 2‖ < 1 := norm_sq_lt_one hq
  have hQ_ne : ∀ m : ℕ, 1 - (q ^ 2) ^ (m + 1) ≠ 0 := one_sub_pow_succ_ne_zero hQ
  have hQQ_inf : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ hQ
  have hqQ_inf : TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ hq
  have hqk_ne := QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hQ hqQ_inf k
  set s : ℤ := (k : ℤ) - ω
  have hheine := tsum_confluent_heine_second_div ((q ^ 2) ^ (1 + s)) (c := (q ^ 2) ^ (1 - ω))
    (w := q) hQ (zpow_ne_zero _ hQ0) hqQ_inf
  have hLHS : (∑' r : ℤ, iTermMinus ω q (r, s)) =
      (-1 : 𝕜) ^ s * q ^ (s ^ 2 + 2 * s + ω) * QSeries.A2Bailey.invQPoch (q ^ 2) (k : ℤ) /
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
        ∑' r : ℕ, (-1 : 𝕜) ^ r * (q ^ 2) ^ r.choose 2 *
          TauCeti.qPochhammer ((q ^ 2) ^ (1 + s)) (q ^ 2) r *
          TauCeti.qPochhammerInf ((q ^ 2) ^ (1 - ω) * (q ^ 2) ^ r) (q ^ 2) /
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) r * q ^ r := by
    rw [tsum_int_eq_tsum_nat_shift 0 (fun r ↦ iTermMinus ω q (r, s)) fun r hr ↦ by
      rw [iTermMinus_eq_sign_mul_iTermPlus, iTermPlus_eq_zero_of_not_support (by omega), mul_zero]]
    simp only [add_zero]; rw [← tsum_mul_left]; refine tsum_congr fun r ↦ ?_
    have hinf_r : TauCeti.qPochhammerInf ((q ^ 2) ^ (1 - ω) * (q ^ 2) ^ r) (q ^ 2) =
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
          QSeries.A2Bailey.invQPoch (q ^ 2) ((r : ℤ) - ω) := by
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
        qPochhammerInf_shift_eq_mul_invQPoch hQ hQ0 (1 - ω) r
    by_cases hs0 : 0 ≤ s
    · obtain ⟨s', hs'⟩ : ∃ s' : ℕ, s = (s' : ℤ) := ⟨s.toNat, by omega⟩
      by_cases hrω : ω ≤ (r : ℤ)
      · have hnn := quad_nonneg_on_support (Int.natCast_nonneg r) hs0 hrω (by omega)
        have hch : (q ^ 2) ^ r.choose 2 * q ^ r = q ^ (r ^ 2) := by
          rw [← pow_mul, ← pow_add]; congr 1
          have h2 := two_mul_choose_two_int r
          have hz : ((2 * r.choose 2 + r : ℕ) : ℤ) = ((r ^ 2 : ℕ) : ℤ) := by
            push_cast at h2 ⊢; linarith
          exact Int.ofNat.inj hz
        have hqpow : q ^ ((s' : ℤ) ^ 2 + 2 * (s' : ℤ) + ω) * q ^ (r ^ 2) =
            q ^ ((r : ℤ) ^ 2 + (s' : ℤ) ^ 2 + 2 * (s' : ℤ) + ω).toNat := by
          rw [← zpow_natCast q (r ^ 2), ← zpow_add₀ hq0, ← zpow_natCast q (Int.toNat _),
            Int.toNat_of_nonneg (hs' ▸ hnn)]
          congr 1; push_cast; ring
        have hsign : (-1 : 𝕜) ^ (s' : ℤ) * (-1 : 𝕜) ^ r = (-1 : 𝕜) ^ ((r : ℤ) + (s' : ℤ)) := by
          rw [← zpow_natCast (-1 : 𝕜) r, ← zpow_add₀ (neg_ne_zero.mpr one_ne_zero), add_comm]
        have hbin1 := qBinomInt_eq_qPochhammer_mul_invQPoch hQ_ne
          (by omega : 0 ≤ (r : ℤ) + (s' : ℤ)) ((r : ℤ) - ω)
        have hbin2 := qBinomInt_eq_qPochhammer_mul_invQPoch hQ_ne
          (by omega : 0 ≤ (r : ℤ) + (s' : ℤ)) (r : ℤ)
        have htoNat : ((r : ℤ) + (s' : ℤ)).toNat = r + s' := by omega
        rw [show (r : ℤ) + (s' : ℤ) - ((r : ℤ) - ω) = (k : ℤ) by omega, htoNat] at hbin1
        rw [show (r : ℤ) + (s' : ℤ) - (r : ℤ) = (s' : ℤ) by ring, htoNat] at hbin2
        have hrs_ne := QSeries.A2Bailey.qPochhammer_self_ne_zero hQ_ne (r + s')
        have hr_ne := QSeries.A2Bailey.qPochhammer_self_ne_zero hQ_ne r
        dsimp only [iTermMinus]
        rw [hs', htoNat, hbin1, hbin2, hinf_r,
          show (q ^ 2) ^ (1 + (s' : ℤ)) = q ^ 2 * (q ^ 2) ^ s' by
            rw [zpow_add₀ hQ0, zpow_one, zpow_natCast],
          qPochhammer_shift_self hQ_ne s' r, QSeries.A2Bailey.invQPoch_natCast (q ^ 2) r,
          ← hsign, ← hqpow, ← hch]
        field_simp [hrs_ne, hr_ne, hQQ_inf]
      · rw [hinf_r, QSeries.A2Bailey.invQPoch_of_neg _ (by omega : (r : ℤ) - ω < 0), mul_zero,
          iTermMinus_eq_sign_mul_iTermPlus, iTermPlus_eq_zero_of_not_support (by omega)]; ring
    · push Not at hs0
      rw [iTermMinus_eq_sign_mul_iTermPlus, iTermPlus_eq_zero_of_not_support (by omega), mul_zero]
      obtain ⟨j, hj⟩ : ∃ j : ℕ, s = -1 - (j : ℤ) := ⟨(-1 - s).toNat, by omega⟩
      rcases le_or_gt r j with hrj | hjr
      · rw [hinf_r, QSeries.A2Bailey.invQPoch_of_neg _ (by omega : (r : ℤ) - ω < 0)]; ring
      · rw [show 1 + s = -(j : ℤ) by omega, qPochhammer_neg_int_eq_zero hQ0 hjr]; ring
  rw [hLHS, hheine, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hawc : (q ^ 2) ^ (1 + s) * q / (q ^ 2) ^ (1 - ω) = q * (q ^ 2) ^ k := by
    rw [div_eq_mul_inv, ← zpow_neg, show (q ^ 2) ^ (1 + s) * q * (q ^ 2) ^ (-(1 - ω)) =
        q * ((q ^ 2) ^ (1 + s) * (q ^ 2) ^ (-(1 - ω))) by ring, ← zpow_add₀ hQ0,
      show 1 + s + -(1 - ω) = (k : ℤ) by dsimp only [s]; ring, zpow_natCast]
  have hpoch_num : TauCeti.qPochhammer (q * (q ^ 2) ^ k) (q ^ 2) m =
      TauCeti.qPochhammer q (q ^ 2) (m + k) / TauCeti.qPochhammer q (q ^ 2) k := by
    rw [add_comm m k, TauCeti.qPochhammer_add, mul_div_cancel_left₀ _ hqk_ne]
  have hsign : (-1 : 𝕜) ^ s * (-1 : 𝕜) ^ m = (-1 : 𝕜) ^ ω * (-1 : 𝕜) ^ (m + k) := by
    dsimp only [s]
    rw [← zpow_natCast (-1 : 𝕜) m, ← zpow_natCast (-1 : 𝕜) (m + k),
      ← zpow_add₀ (neg_ne_zero.mpr one_ne_zero), ← zpow_add₀ (neg_ne_zero.mpr one_ne_zero),
      show ((k : ℤ) - ω + (m : ℤ)) = (ω + ((m + k : ℕ) : ℤ)) + (-2 * ω) by push_cast; ring,
      zpow_add₀ (neg_ne_zero.mpr one_ne_zero),
      show (-1 : 𝕜) ^ (-2 * ω) = 1 from neg_one_zpow_even ⟨-ω, by ring⟩, mul_one]
  have hqexp : q ^ (s ^ 2 + 2 * s + ω) * (q ^ 2) ^ m.choose 2 * ((q ^ 2) ^ (1 - ω)) ^ m =
      q ^ (ω ^ 2 - ω).toNat * q ^ (-2 * ((m + k : ℕ) : ℤ) * ω) *
        q ^ (m ^ 2 + m + k ^ 2 + 2 * k) := by
    dsimp only [s]
    rw [← pow_mul q 2 (m.choose 2), ← zpow_natCast ((q ^ 2) ^ (1 - ω)) m, ← zpow_mul,
      ← zpow_natCast q 2, ← zpow_mul, ← zpow_natCast q (2 * m.choose 2),
      ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_natCast q (Int.toNat _),
      ← zpow_natCast q (m ^ 2 + m + k ^ 2 + 2 * k), ← zpow_add₀ hq0, ← zpow_add₀ hq0,
      Int.toNat_of_nonneg (sq_sub_self_nonneg ω), two_mul_choose_two_int m]
    congr 1; push_cast; ring
  rw [hawc, hpoch_num, QSeries.A2Bailey.invQPoch_natCast]
  calc (-1 : 𝕜) ^ s * q ^ (s ^ 2 + 2 * s + ω) * (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k)⁻¹ /
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
        (TauCeti.qPochhammerInf q (q ^ 2) *
          ((-1 : 𝕜) ^ m * (q ^ 2) ^ m.choose 2 *
            (TauCeti.qPochhammer q (q ^ 2) (m + k) / TauCeti.qPochhammer q (q ^ 2) k) /
            (TauCeti.qPochhammer (q ^ 2) (q ^ 2) m * TauCeti.qPochhammer q (q ^ 2) m) *
            ((q ^ 2) ^ (1 - ω)) ^ m))
      = ((-1 : 𝕜) ^ s * (-1 : 𝕜) ^ m) *
          (q ^ (s ^ 2 + 2 * s + ω) * (q ^ 2) ^ m.choose 2 * ((q ^ 2) ^ (1 - ω)) ^ m) *
          (TauCeti.qPochhammerInf q (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) *
          TauCeti.qPochhammer q (q ^ 2) (m + k) /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) m * TauCeti.qPochhammer q (q ^ 2) m *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) k * TauCeti.qPochhammer q (q ^ 2) k) := by ring
    _ = _ := by rw [hsign, hqexp]; ring

private lemma auxIMinus_one_sub_inner_heine {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] (ω : ℤ) {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (t : ℕ) :
    (∑' s : ℤ, iTermMinus (1 - ω) q ((t : ℤ) - ω + 1, s)) =
      (-1 : 𝕜) ^ ω * q ^ (ω ^ 2 - ω).toNat *
        (TauCeti.qPochhammerInf q (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) *
        ∑' m : ℕ, (-1 : 𝕜) ^ (t + m + 1) * q ^ (-2 * ((t + m + 1 : ℕ) : ℤ) * ω) *
          TauCeti.qPochhammer q (q ^ 2) (t + m + 1) *
          (q ^ (t ^ 2 + 2 * t + (m + 1) ^ 2 + (m + 1)) /
            (TauCeti.qPochhammer (q ^ 2) (q ^ 2) t * TauCeti.qPochhammer q (q ^ 2) (t + 1) *
              TauCeti.qPochhammer (q ^ 2) (q ^ 2) m * TauCeti.qPochhammer q (q ^ 2) (m + 1))) := by
  have hQ0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hQ : ‖q ^ 2‖ < 1 := norm_sq_lt_one hq
  have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hQ_ne : ∀ m : ℕ, 1 - (q ^ 2) ^ (m + 1) ≠ 0 := one_sub_pow_succ_ne_zero hQ
  have hQQ_inf : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ hQ
  have hqQ_inf : TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ hq
  have hq3_inf : TauCeti.qPochhammerInf (q ^ 3) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ hq3
  have h1q_ne : 1 - q ≠ 0 := by simpa [pow_one] using one_sub_pow_succ_ne_zero hq 0
  have hqt1_ne := QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hQ hqQ_inf (t + 1)
  set r : ℤ := (t : ℤ) - ω + 1
  have hheine := tsum_confluent_heine_second_div ((q ^ 2) ^ (1 + r)) (c := (q ^ 2) ^ (2 - ω))
    (w := q ^ 3) hQ (zpow_ne_zero _ hQ0) hq3_inf
  have hLHS : (∑' s : ℤ, iTermMinus (1 - ω) q (r, s)) =
      (-1 : 𝕜) ^ r * q ^ (r ^ 2 + 1 - ω) * QSeries.A2Bailey.invQPoch (q ^ 2) (t : ℤ) /
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
        ∑' s : ℕ, (-1 : 𝕜) ^ s * (q ^ 2) ^ s.choose 2 *
          TauCeti.qPochhammer ((q ^ 2) ^ (1 + r)) (q ^ 2) s *
          TauCeti.qPochhammerInf ((q ^ 2) ^ (2 - ω) * (q ^ 2) ^ s) (q ^ 2) /
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) s * (q ^ 3) ^ s := by
    rw [tsum_int_eq_tsum_nat_shift 0 (fun s ↦ iTermMinus (1 - ω) q (r, s)) fun s hs ↦ by
      rw [iTermMinus_eq_sign_mul_iTermPlus, iTermPlus_eq_zero_of_not_support (by omega), mul_zero]]
    simp only [add_zero]; rw [← tsum_mul_left]; refine tsum_congr fun s ↦ ?_
    have hinf_s : TauCeti.qPochhammerInf ((q ^ 2) ^ (2 - ω) * (q ^ 2) ^ s) (q ^ 2) =
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
          QSeries.A2Bailey.invQPoch (q ^ 2) ((s : ℤ) - ω + 1) := by
      have h1 := qPochhammerInf_shift_eq_mul_invQPoch hQ hQ0 (2 - ω) s
      rwa [show 2 - ω + (s : ℤ) - 1 = (s : ℤ) - ω + 1 by ring] at h1
    by_cases hr0 : 0 ≤ r
    · obtain ⟨r', hr'⟩ : ∃ r' : ℕ, r = (r' : ℤ) := ⟨r.toNat, by omega⟩
      by_cases hsω : -(1 - ω) ≤ (s : ℤ)
      · have hnn := quad_nonneg_on_support hr0 (Int.natCast_nonneg s) (by omega) hsω
        have hch : (q ^ 2) ^ s.choose 2 * (q ^ 3) ^ s = q ^ (s ^ 2 + 2 * s) := by
          rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1
          have h2 := two_mul_choose_two_int s
          have hz : ((2 * s.choose 2 + 3 * s : ℕ) : ℤ) = ((s ^ 2 + 2 * s : ℕ) : ℤ) := by
            push_cast at h2 ⊢; linarith
          exact Int.ofNat.inj hz
        have hqpow : q ^ ((r' : ℤ) ^ 2 + 1 - ω) * q ^ (s ^ 2 + 2 * s) =
            q ^ ((r' : ℤ) ^ 2 + (s : ℤ) ^ 2 + 2 * (s : ℤ) + (1 - ω)).toNat := by
          rw [← zpow_natCast q (s ^ 2 + 2 * s), ← zpow_add₀ hq0, ← zpow_natCast q (Int.toNat _),
            Int.toNat_of_nonneg (hr' ▸ hnn)]
          congr 1; push_cast; ring
        have hsign : (-1 : 𝕜) ^ (r' : ℤ) * (-1 : 𝕜) ^ s = (-1 : 𝕜) ^ ((r' : ℤ) + (s : ℤ)) := by
          rw [← zpow_natCast (-1 : 𝕜) s, ← zpow_add₀ (neg_ne_zero.mpr one_ne_zero)]
        have hbin1 := qBinomInt_eq_qPochhammer_mul_invQPoch hQ_ne
          (by omega : 0 ≤ (r' : ℤ) + (s : ℤ)) ((r' : ℤ) - (1 - ω))
        have hbin2 := qBinomInt_eq_qPochhammer_mul_invQPoch hQ_ne
          (by omega : 0 ≤ (r' : ℤ) + (s : ℤ)) (r' : ℤ)
        have htoNat : ((r' : ℤ) + (s : ℤ)).toNat = r' + s := by omega
        rw [show (r' : ℤ) + (s : ℤ) - ((r' : ℤ) - (1 - ω)) = (s : ℤ) - ω + 1 by ring,
          show (r' : ℤ) - (1 - ω) = (t : ℤ) by omega, htoNat] at hbin1
        rw [show (r' : ℤ) + (s : ℤ) - (r' : ℤ) = (s : ℤ) by ring, htoNat] at hbin2
        have hrs_ne := QSeries.A2Bailey.qPochhammer_self_ne_zero hQ_ne (r' + s)
        have hs_ne := QSeries.A2Bailey.qPochhammer_self_ne_zero hQ_ne s
        dsimp only [iTermMinus]
        rw [hr', htoNat, show (r' : ℤ) - (1 - ω) = (t : ℤ) by omega, hbin1, hbin2, hinf_s,
          show (q ^ 2) ^ (1 + (r' : ℤ)) = q ^ 2 * (q ^ 2) ^ r' by
            rw [zpow_add₀ hQ0, zpow_one, zpow_natCast],
          qPochhammer_shift_self hQ_ne r' s, add_comm s r',
          QSeries.A2Bailey.invQPoch_natCast (q ^ 2) s, ← hsign, ← hqpow, ← hch]
        field_simp [hrs_ne, hs_ne, hQQ_inf]
      · rw [hinf_s, QSeries.A2Bailey.invQPoch_of_neg _ (by omega : (s : ℤ) - ω + 1 < 0), mul_zero,
          iTermMinus_eq_sign_mul_iTermPlus, iTermPlus_eq_zero_of_not_support (by omega)]; ring
    · push Not at hr0
      rw [iTermMinus_eq_sign_mul_iTermPlus, iTermPlus_eq_zero_of_not_support (by omega), mul_zero]
      obtain ⟨j, hj⟩ : ∃ j : ℕ, r = -1 - (j : ℤ) := ⟨(-1 - r).toNat, by omega⟩
      rcases le_or_gt s j with hsj | hjs
      · rw [hinf_s, QSeries.A2Bailey.invQPoch_of_neg _ (by omega : (s : ℤ) - ω + 1 < 0)]; ring
      · rw [show 1 + r = -(j : ℤ) by omega, qPochhammer_neg_int_eq_zero hQ0 hjs]; ring
  rw [hLHS, hheine, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hawc : (q ^ 2) ^ (1 + r) * q ^ 3 / (q ^ 2) ^ (2 - ω) = q * (q ^ 2) ^ (t + 1) := by
    rw [show q ^ 3 = q * q ^ 2 by ring, div_eq_mul_inv, ← zpow_neg,
      show (q ^ 2) ^ (1 + r) * (q * q ^ 2) * (q ^ 2) ^ (-(2 - ω)) =
        q * ((q ^ 2) ^ (1 + r) * (q ^ 2) ^ (1 : ℤ) * (q ^ 2) ^ (-(2 - ω))) by rw [zpow_one]; ring,
      ← zpow_add₀ hQ0, ← zpow_add₀ hQ0,
      show 1 + r + 1 + -(2 - ω) = ((t + 1 : ℕ) : ℤ) by dsimp only [r]; push_cast; ring,
      zpow_natCast]
  have hpoch_num : TauCeti.qPochhammer (q * (q ^ 2) ^ (t + 1)) (q ^ 2) m =
      TauCeti.qPochhammer q (q ^ 2) (t + m + 1) / TauCeti.qPochhammer q (q ^ 2) (t + 1) := by
    rw [show t + m + 1 = (t + 1) + m by omega, TauCeti.qPochhammer_add,
      mul_div_cancel_left₀ _ hqt1_ne]
  have hratio : TauCeti.qPochhammerInf (q ^ 3) (q ^ 2) / TauCeti.qPochhammer (q ^ 3) (q ^ 2) m =
      TauCeti.qPochhammerInf q (q ^ 2) / TauCeti.qPochhammer q (q ^ 2) (m + 1) := by
    have h1 := TauCeti.qPochhammerInf_eq_mul_shift hQ q
    rw [show q * q ^ 2 = q ^ 3 by ring] at h1
    have h2 := TauCeti.qPochhammer_succ_left q (q ^ 2) m
    rw [show q * q ^ 2 = q ^ 3 by ring] at h2
    have hm_ne := QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hQ hq3_inf m
    rw [h1, h2]; field_simp [h1q_ne, hm_ne]
  have hsign : (-1 : 𝕜) ^ r * (-1 : 𝕜) ^ m = (-1 : 𝕜) ^ ω * (-1 : 𝕜) ^ (t + m + 1) := by
    dsimp only [r]
    rw [← zpow_natCast (-1 : 𝕜) m, ← zpow_natCast (-1 : 𝕜) (t + m + 1),
      ← zpow_add₀ (neg_ne_zero.mpr one_ne_zero), ← zpow_add₀ (neg_ne_zero.mpr one_ne_zero),
      show ((t : ℤ) - ω + 1 + (m : ℤ)) = (ω + ((t + m + 1 : ℕ) : ℤ)) + (-2 * ω) by push_cast; ring,
      zpow_add₀ (neg_ne_zero.mpr one_ne_zero),
      show (-1 : 𝕜) ^ (-2 * ω) = 1 from neg_one_zpow_even ⟨-ω, by ring⟩, mul_one]
  have hqexp : q ^ (r ^ 2 + 1 - ω) * (q ^ 2) ^ m.choose 2 * ((q ^ 2) ^ (2 - ω)) ^ m =
      q ^ (ω ^ 2 - ω).toNat * q ^ (-2 * ((t + m + 1 : ℕ) : ℤ) * ω) *
        q ^ (t ^ 2 + 2 * t + (m + 1) ^ 2 + (m + 1)) := by
    dsimp only [r]
    rw [← pow_mul q 2 (m.choose 2), ← zpow_natCast ((q ^ 2) ^ (2 - ω)) m, ← zpow_mul,
      ← zpow_natCast q 2, ← zpow_mul, ← zpow_natCast q (2 * m.choose 2),
      ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_natCast q (Int.toNat _),
      ← zpow_natCast q (t ^ 2 + 2 * t + (m + 1) ^ 2 + (m + 1)), ← zpow_add₀ hq0, ← zpow_add₀ hq0,
      Int.toNat_of_nonneg (sq_sub_self_nonneg ω), two_mul_choose_two_int m]
    congr 1; push_cast; ring
  rw [hawc, hpoch_num, QSeries.A2Bailey.invQPoch_natCast]
  calc (-1 : 𝕜) ^ r * q ^ (r ^ 2 + 1 - ω) * (TauCeti.qPochhammer (q ^ 2) (q ^ 2) t)⁻¹ /
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
        (TauCeti.qPochhammerInf (q ^ 3) (q ^ 2) *
          ((-1 : 𝕜) ^ m * (q ^ 2) ^ m.choose 2 *
            (TauCeti.qPochhammer q (q ^ 2) (t + m + 1) / TauCeti.qPochhammer q (q ^ 2) (t + 1)) /
            (TauCeti.qPochhammer (q ^ 2) (q ^ 2) m * TauCeti.qPochhammer (q ^ 3) (q ^ 2) m) *
            ((q ^ 2) ^ (2 - ω)) ^ m))
      = ((-1 : 𝕜) ^ r * (-1 : 𝕜) ^ m) *
          (q ^ (r ^ 2 + 1 - ω) * (q ^ 2) ^ m.choose 2 * ((q ^ 2) ^ (2 - ω)) ^ m) *
          ((TauCeti.qPochhammerInf (q ^ 3) (q ^ 2) / TauCeti.qPochhammer (q ^ 3) (q ^ 2) m) /
            TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) *
          TauCeti.qPochhammer q (q ^ 2) (t + m + 1) /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) t * TauCeti.qPochhammer q (q ^ 2) (t + 1) *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) m) := by ring
    _ = _ := by rw [hsign, hqexp, hratio]; ring

private lemma summable_antidiag_of_summable_norm {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {F : ℕ → ℕ → 𝕜} (hF : Summable fun p : ℕ × ℕ ↦ ‖F p.1 p.2‖) :
    Summable fun M : ℕ ↦ ∑ r ∈ Finset.range (M + 1), F (M - r) r := by
  let e : (M : ℕ) × Fin (M + 1) ≃ ℕ × ℕ :=
    { toFun := fun x ↦ (x.1 - x.2.1, x.2.1)
      invFun := fun p ↦ ⟨p.1 + p.2, ⟨p.2, by omega⟩⟩
      left_inv := fun ⟨M, ⟨r, hr⟩⟩ ↦ Sigma.ext (by dsimp; omega)
        ((Fin.heq_ext_iff (by dsimp; omega)).mpr rfl)
      right_inv := fun ⟨k, m⟩ ↦ Prod.ext (by dsimp; omega) rfl }
  have hM := ((summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).mp (e.summable_iff.mpr hF)).2
  refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun M ↦ ?_) hM
  rw [tsum_fintype]
  have hsum : (∑ b : Fin (M + 1), ‖F (e ⟨M, b⟩).1 (e ⟨M, b⟩).2‖) =
      ∑ r ∈ Finset.range (M + 1), ‖F (M - r) r‖ := by
    dsimp only [e]
    exact Fin.sum_univ_eq_sum_range (fun r ↦ ‖F (M - r) r‖) (M + 1)
  rw [hsum]
  exact norm_sum_le _ _

/-- Core difference relation `\eqref{eq:I^*-relation}`:
$I^-_\omega(q) - I^-_{1-\omega}(q) = (-1)^\omega q^{\omega^2 - \omega}
(q; q^2)_\infty / (q^2; q^2)_\infty$ for $\lVert q \rVert < 1$. -/
theorem auxIMinus_sub_one_sub {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (ω : ℤ) {q : 𝕜} (hq : ‖q‖ < 1) :
    auxIMinus ω q - auxIMinus (1 - ω) q =
      (-1 : 𝕜) ^ ω * q ^ (ω ^ 2 - ω).toNat *
        TauCeti.qPochhammerInf q (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [auxIMinus_zero_eq ω, auxIMinus_zero_eq (1 - ω), zero_pow two_ne_zero,
      TauCeti.qPochhammerInf_zero_left, div_one, mul_one]
    by_cases h0 : ω = 0
    · subst h0; simp
    · by_cases h1 : ω = 1
      · subst h1; simp
      · have hpos : 0 < (ω ^ 2 - ω).toNat := by
          have hgt : 0 < ω ^ 2 - ω := by
            rcases lt_or_gt_of_ne h0 with hlt | hgt
            · have : ω ≤ -1 := by omega
              nlinarith
            · have : 2 ≤ ω := by omega
              nlinarith
          omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
          ite_eq_right_iff.mpr (fun h ↦ absurd (by omega) h1), sub_self, zero_pow hpos.ne',
          mul_zero]
  · have hQ : ‖q ^ 2‖ < 1 := norm_sq_lt_one hq
    have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    set cQ := TauCeti.qPochhammerInf ‖q ^ 2‖ ‖q ^ 2‖
    set cq := TauCeti.qPochhammerInf ‖q‖ ‖q ^ 2‖
    have hcQ_pos := qPochhammerInf_real_pos (norm_nonneg (q ^ 2)) hQ (norm_nonneg (q ^ 2)) hQ
    have hcq_pos := qPochhammerInf_real_pos (norm_nonneg q) hq (norm_nonneg (q ^ 2)) hQ
    set E := Real.exp (‖q‖ / (1 - ‖q ^ 2‖)) / (cQ * cq * cQ * cq)
    set P : 𝕜 := (-1 : 𝕜) ^ ω * q ^ (ω ^ 2 - ω).toNat *
      (TauCeti.qPochhammerInf q (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))
    set F₁ : ℕ → ℕ → 𝕜 := fun k m ↦
      (-1 : 𝕜) ^ (m + k) * q ^ (-2 * ((m + k : ℕ) : ℤ) * ω) *
        TauCeti.qPochhammer q (q ^ 2) (m + k) *
        (q ^ (m ^ 2 + m + k ^ 2 + 2 * k) /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) m * TauCeti.qPochhammer q (q ^ 2) m *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) k * TauCeti.qPochhammer q (q ^ 2) k))
    set F₂ : ℕ → ℕ → 𝕜 := fun t m ↦
      (-1 : 𝕜) ^ (t + m + 1) * q ^ (-2 * ((t + m + 1 : ℕ) : ℤ) * ω) *
        TauCeti.qPochhammer q (q ^ 2) (t + m + 1) *
        (q ^ (t ^ 2 + 2 * t + (m + 1) ^ 2 + (m + 1)) /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) t * TauCeti.qPochhammer q (q ^ 2) (t + 1) *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) m * TauCeti.qPochhammer q (q ^ 2) (m + 1)))
    have hF1_norm : Summable fun p : ℕ × ℕ ↦ ‖F₁ p.1 p.2‖ := by
      have hprod := ((summable_zpow_sq_linear hq_pos hq (2 - 2 * ω)).mul_of_nonneg
        (summable_zpow_sq_linear hq_pos hq (1 - 2 * ω)) (fun _ ↦ zpow_nonneg hq_pos.le _)
        (fun _ ↦ zpow_nonneg hq_pos.le _)).mul_left E
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ⟨k, m⟩ ↦ ?_) hprod
      dsimp only [F₁]
      have hden_le : cQ * cq * cQ * cq ≤ ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) m‖ *
          ‖TauCeti.qPochhammer q (q ^ 2) m‖ * ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) k‖ *
          ‖TauCeti.qPochhammer q (q ^ 2) k‖ :=
        mul_le_mul (mul_le_mul (mul_le_mul (qPochhammerInf_norm_le_norm_qPochhammer hQ hQ m)
          (qPochhammerInf_norm_le_norm_qPochhammer hq hQ m) hcq_pos.le (norm_nonneg _))
          (qPochhammerInf_norm_le_norm_qPochhammer hQ hQ k) hcQ_pos.le (by positivity))
          (qPochhammerInf_norm_le_norm_qPochhammer hq hQ k) hcq_pos.le (by positivity)
      have hq_norm : ‖q ^ (-2 * ((m + k : ℕ) : ℤ) * ω)‖ * ‖q ^ (m ^ 2 + m + k ^ 2 + 2 * k)‖ =
          ‖q‖ ^ ((k : ℤ) ^ 2 + (2 - 2 * ω) * k) * ‖q‖ ^ ((m : ℤ) ^ 2 + (1 - 2 * ω) * m) := by
        rw [norm_zpow, norm_pow, ← zpow_natCast ‖q‖, ← zpow_add₀ hq_pos.ne', ← zpow_add₀ hq_pos.ne']
        congr 1; push_cast; ring
      simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      calc ‖q ^ (-2 * ((m + k : ℕ) : ℤ) * ω)‖ * ‖TauCeti.qPochhammer q (q ^ 2) (m + k)‖ *
            (‖q‖ ^ (m ^ 2 + m + k ^ 2 + 2 * k) /
              (‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) m‖ * ‖TauCeti.qPochhammer q (q ^ 2) m‖ *
                ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) k‖ * ‖TauCeti.qPochhammer q (q ^ 2) k‖))
          = (‖TauCeti.qPochhammer q (q ^ 2) (m + k)‖ /
              (‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) m‖ * ‖TauCeti.qPochhammer q (q ^ 2) m‖ *
                ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) k‖ * ‖TauCeti.qPochhammer q (q ^ 2) k‖)) *
              (‖q ^ (-2 * ((m + k : ℕ) : ℤ) * ω)‖ * ‖q ^ (m ^ 2 + m + k ^ 2 + 2 * k)‖) := by
            rw [norm_pow]; ring
        _ ≤ E * (‖q‖ ^ ((k : ℤ) ^ 2 + (2 - 2 * ω) * k) *
              ‖q‖ ^ ((m : ℤ) ^ 2 + (1 - 2 * ω) * m)) := by
            rw [hq_norm]
            exact mul_le_mul_of_nonneg_right (div_le_div₀ (Real.exp_nonneg _)
              (QCalculus.norm_qPochhammer_le_exp q hQ (m + k)) (by positivity) hden_le)
              (mul_nonneg (zpow_nonneg hq_pos.le _) (zpow_nonneg hq_pos.le _))
    have hF2_sum : Summable (Function.uncurry F₂) := by
      have hprod := ((summable_zpow_sq_linear hq_pos hq (2 - 2 * ω)).mul_of_nonneg
        (summable_zpow_sq_linear hq_pos hq (3 - 2 * ω)) (fun _ ↦ zpow_nonneg hq_pos.le _)
        (fun _ ↦ zpow_nonneg hq_pos.le _)).mul_left (E * ‖q‖ ^ (2 - 2 * ω))
      refine Summable.of_norm_bounded hprod fun ⟨t, m⟩ ↦ ?_
      dsimp only [Function.uncurry, F₂]
      have hden_le : cQ * cq * cQ * cq ≤ ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) t‖ *
          ‖TauCeti.qPochhammer q (q ^ 2) (t + 1)‖ * ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) m‖ *
          ‖TauCeti.qPochhammer q (q ^ 2) (m + 1)‖ :=
        mul_le_mul (mul_le_mul (mul_le_mul (qPochhammerInf_norm_le_norm_qPochhammer hQ hQ t)
          (qPochhammerInf_norm_le_norm_qPochhammer hq hQ (t + 1)) hcq_pos.le (norm_nonneg _))
          (qPochhammerInf_norm_le_norm_qPochhammer hQ hQ m) hcQ_pos.le (by positivity))
          (qPochhammerInf_norm_le_norm_qPochhammer hq hQ (m + 1)) hcq_pos.le (by positivity)
      have hq_norm : ‖q ^ (-2 * ((t + m + 1 : ℕ) : ℤ) * ω)‖ *
          ‖q ^ (t ^ 2 + 2 * t + (m + 1) ^ 2 + (m + 1))‖ =
          ‖q‖ ^ (2 - 2 * ω) *
            (‖q‖ ^ ((t : ℤ) ^ 2 + (2 - 2 * ω) * t) * ‖q‖ ^ ((m : ℤ) ^ 2 + (3 - 2 * ω) * m)) := by
        rw [norm_zpow, norm_pow, ← zpow_natCast ‖q‖, ← zpow_add₀ hq_pos.ne',
          ← zpow_add₀ hq_pos.ne', ← zpow_add₀ hq_pos.ne']
        congr 1; push_cast; ring
      simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      calc ‖q ^ (-2 * ((t + m + 1 : ℕ) : ℤ) * ω)‖ * ‖TauCeti.qPochhammer q (q ^ 2) (t + m + 1)‖ *
            (‖q‖ ^ (t ^ 2 + 2 * t + (m + 1) ^ 2 + (m + 1)) /
              (‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) t‖ * ‖TauCeti.qPochhammer q (q ^ 2) (t + 1)‖ *
                ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) m‖ * ‖TauCeti.qPochhammer q (q ^ 2) (m + 1)‖))
          = (‖TauCeti.qPochhammer q (q ^ 2) (t + m + 1)‖ /
              (‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) t‖ * ‖TauCeti.qPochhammer q (q ^ 2) (t + 1)‖ *
                ‖TauCeti.qPochhammer (q ^ 2) (q ^ 2) m‖ *
                ‖TauCeti.qPochhammer q (q ^ 2) (m + 1)‖)) *
              (‖q ^ (-2 * ((t + m + 1 : ℕ) : ℤ) * ω)‖ *
                ‖q ^ (t ^ 2 + 2 * t + (m + 1) ^ 2 + (m + 1))‖) := by
            rw [norm_pow]; ring
        _ ≤ E * (‖q‖ ^ (2 - 2 * ω) *
              (‖q‖ ^ ((t : ℤ) ^ 2 + (2 - 2 * ω) * t) *
                ‖q‖ ^ ((m : ℤ) ^ 2 + (3 - 2 * ω) * m))) := by
            rw [hq_norm]
            exact mul_le_mul_of_nonneg_right (div_le_div₀ (Real.exp_nonneg _)
              (QCalculus.norm_qPochhammer_le_exp q hQ (t + m + 1)) (by positivity) hden_le)
              (mul_nonneg (zpow_nonneg hq_pos.le _)
                (mul_nonneg (zpow_nonneg hq_pos.le _) (zpow_nonneg hq_pos.le _)))
        _ = E * ‖q‖ ^ (2 - 2 * ω) *
              (‖q‖ ^ ((t : ℤ) ^ 2 + (2 - 2 * ω) * t) *
                ‖q‖ ^ ((m : ℤ) ^ 2 + (3 - 2 * ω) * m)) := by ring
    have hI1 : auxIMinus ω q =
        P + P * ∑' N : ℕ, (-1 : 𝕜) ^ (N + 1) * q ^ (-2 * ((N + 1 : ℕ) : ℤ) * ω) *
          TauCeti.qPochhammer q (q ^ 2) (N + 1) * auxS1 (N + 1) q := by
      have hswap : auxIMinus ω q = ∑' s : ℤ, ∑' r : ℤ, iTermMinus ω q (r, s) := by
        rw [auxIMinus_def]
        have hm : Summable (Function.uncurry fun r s ↦ iTermMinus ω q (r, s)) :=
          (summable_norm_iTermMinus ω hq).of_norm
        exact hm.tsum_prod.trans hm.tsum_comm.symm
      rw [hswap, tsum_int_eq_tsum_nat_shift (-ω) (fun s ↦ ∑' r : ℤ, iTermMinus ω q (r, s))
        fun s hs ↦ by
          convert tsum_zero with r
          rw [iTermMinus_eq_sign_mul_iTermPlus,
            iTermPlus_eq_zero_of_not_support (by omega), mul_zero]]
      simp_rw [← sub_eq_add_neg, auxIMinus_inner_heine ω hq hq0]
      rw [tsum_mul_left]
      have htri := QCalculus.tsum_range_triangular (F := fun M r ↦ F₁ (M - r) r)
        (hF1_norm.of_norm.prod_symm.congr fun p ↦ by simp)
      simp_rw [Nat.add_sub_cancel_left] at htri
      change P * (∑' k : ℕ, ∑' m : ℕ, F₁ k m) = _
      rw [(hF1_norm.of_norm.tsum_comm).symm, ← htri,
        (summable_antidiag_of_summable_norm hF1_norm).tsum_eq_zero_add, mul_add]
      have h0 : (∑ r ∈ Finset.range 1, F₁ (0 - r) r) = 1 := by simp [F₁]
      rw [h0, mul_one]; congr 2; refine tsum_congr fun N ↦ ?_
      rw [auxS1_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
      dsimp only [F₁]; rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
    have hI2 : auxIMinus (1 - ω) q =
        P * ∑' N : ℕ, (-1 : 𝕜) ^ (N + 1) * q ^ (-2 * ((N + 1 : ℕ) : ℤ) * ω) *
          TauCeti.qPochhammer q (q ^ 2) (N + 1) * auxS2 (N + 1) q := by
      have hswap : auxIMinus (1 - ω) q = ∑' r : ℤ, ∑' s : ℤ, iTermMinus (1 - ω) q (r, s) := by
        rw [auxIMinus_def]
        exact (summable_norm_iTermMinus (1 - ω) hq).of_norm.tsum_prod
      rw [hswap, tsum_int_eq_tsum_nat_shift (1 - ω) (fun r ↦ ∑' s : ℤ, iTermMinus (1 - ω) q (r, s))
        fun r hr ↦ by
          convert tsum_zero with s
          rw [iTermMinus_eq_sign_mul_iTermPlus,
            iTermPlus_eq_zero_of_not_support (by omega), mul_zero]]
      have hrew : ∀ t : ℕ, (t : ℤ) + (1 - ω) = (t : ℤ) - ω + 1 := fun t ↦ by ring
      simp_rw [hrew, auxIMinus_one_sub_inner_heine ω hq hq0]
      rw [tsum_mul_left]
      have htri := QCalculus.tsum_range_triangular (F := fun N t ↦ F₂ t (N - t))
        (hF2_sum.congr fun p ↦ by dsimp only [Function.uncurry]; rw [Nat.add_sub_cancel_left])
      simp_rw [Nat.add_sub_cancel_left] at htri
      change P * (∑' t : ℕ, ∑' m : ℕ, F₂ t m) = _
      rw [← htri]; congr 1; refine tsum_congr fun N ↦ ?_
      rw [auxS2_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htN : t ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      dsimp only [F₂]
      rw [show t + (N - t) + 1 = N + 1 by omega, show N + 1 - t = N - t + 1 by omega,
        show N - t + 1 - 1 = N - t by omega]
    have htail : (∑' N : ℕ, (-1 : 𝕜) ^ (N + 1) * q ^ (-2 * ((N + 1 : ℕ) : ℤ) * ω) *
          TauCeti.qPochhammer q (q ^ 2) (N + 1) * auxS2 (N + 1) q) =
        ∑' N : ℕ, (-1 : 𝕜) ^ (N + 1) * q ^ (-2 * ((N + 1 : ℕ) : ℤ) * ω) *
          TauCeti.qPochhammer q (q ^ 2) (N + 1) * auxS1 (N + 1) q :=
      tsum_congr fun N ↦ by rw [auxS2_eq_auxS1 (Nat.succ_pos N) hq]
    rw [hI1, hI2, htail, add_sub_cancel_right]; dsimp only [P]; ring

/-- Core sum relation `\eqref{eq:I-relation}`:
$I^+_\omega(q) + I^+_{1-\omega}(q) = q^{\omega^2 - \omega}
(-q; q^2)_\infty / (q^2; q^2)_\infty$ for $\lVert q \rVert < 1$. -/
theorem auxIPlus_add_one_sub {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (ω : ℤ) {q : 𝕜} (hq : ‖q‖ < 1) :
    auxIPlus ω q + auxIPlus (1 - ω) q =
      q ^ (ω ^ 2 - ω).toNat *
        TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  rw [auxIPlus_eq_neg_one_pow_mul_auxIMinus ω q, auxIPlus_eq_neg_one_pow_mul_auxIMinus (1 - ω) q]
  have h1m : (-1 : 𝕜) ^ (1 - ω) = -((-1 : 𝕜) ^ ω) := by
    rw [sub_eq_add_neg, zpow_add₀ (neg_ne_zero.mpr one_ne_zero), zpow_one, neg_one_zpow_neg,
      neg_one_mul]
  rw [h1m, neg_mul, ← sub_eq_add_neg, ← mul_sub,
    auxIMinus_sub_one_sub ω (by simpa using hq : ‖-q‖ < 1), neg_sq]
  have hsq : (-1 : 𝕜) ^ ω * (-1 : 𝕜) ^ ω = 1 := by
    rw [← zpow_add₀ (neg_ne_zero.mpr one_ne_zero)]; exact neg_one_zpow_even ⟨ω, rfl⟩
  have hev : Even (ω ^ 2 - ω).toNat := by
    have hnn := sq_sub_self_nonneg ω
    have h2 : 2 ∣ (ω ^ 2 - ω) := by
      rcases Int.even_or_odd ω with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨2 * k ^ 2 - k, by ring⟩
      · exact ⟨2 * k ^ 2 + k, by ring⟩
    obtain ⟨m, hm⟩ := h2; exact ⟨m.toNat, by omega⟩
  rw [hev.neg_pow]
  calc (-1 : 𝕜) ^ ω * ((-1 : 𝕜) ^ ω * q ^ (ω ^ 2 - ω).toNat *
          TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))
      = ((-1 : 𝕜) ^ ω * (-1 : 𝕜) ^ ω) * (q ^ (ω ^ 2 - ω).toNat *
          TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) := by ring
    _ = _ := by rw [hsq, one_mul]


end Papers.arxiv_2209_07713
