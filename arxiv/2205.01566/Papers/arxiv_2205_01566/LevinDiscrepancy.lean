module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roswitha Hofer, Gerhard Larcher, "The exact
   order of discrepancy for Levin's normal number in base 2", arXiv:2205.01566v2,
   https://arxiv.org/abs/2205.01566v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01566.LevinNumber

/-!
# Levin's Discrepancy Upper Bound and Base-2 Normality

This module builds on `Papers.«arxiv-2205.01566».LevinNumber` to establish the cumulative block
equidistribution lemmas and upper discrepancy theorem from Section 2 (`\label{sect_b}`) and
Section 4 (`\label{sect_d}`) of Hofer and Larcher (`arXiv:2205.01566`), together with the base-$2$
normality of Levin's constant $\alpha$.

## Main declarations

* `Papers.«arxiv-2205.01566».exists_block_count_Ico_zero_eq` (`\label{lem_a}`):
  exact discrepancy estimate $\gamma \cdot 2^m \cdot 2^{2^m} + \varepsilon \cdot 2^m$
  ($|\varepsilon| < 5$) for the $m$-th block $\mathcal{A}_m$ and intervals $[0, \gamma)$.
* `Papers.«arxiv-2205.01566».card_prefix_levinBlockStart_Ico_ge`:
  cumulative prefix lower bound $\#\{0 \le n < n_m : \{2^n \alpha\} \in [a, b)\} \ge
  n_m (b - a) - (20 / \log 2) \log n_m$ used in Section 4 (lines 742–746).
* `Papers.«arxiv-2205.01566».exists_const_seqDiscrepancy_levinNumber_le`:
  Levin's Theorem 2 upper bound $D_N(\{2^n \alpha\}) \le C (\log N)^2 / N$ for all $N \ge 2$.
* `Papers.«arxiv-2205.01566».isNormalBase2_levinNumber`:
  `levinNumber` satisfies `IsNormalBase2 levinNumber`.
* `Papers.«arxiv-2205.01566».isNormalInBase_two_levinNumber`:
  `levinNumber` is normal in base $2$ in the general sense `Real.IsNormalInBase 2 levinNumber`.

## Source correspondence

* Hofer and Larcher (`arXiv:2205.01566`), Section 2 (`\label{sect_b}`, lines 193–204) and
  Section 4 (`\label{sect_d}`, lines 742–746):
  - Lemma 1 (`\label{lem_a}`, lines 198–204): `exists_block_count_Ico_zero_eq` and prefix
    corollary `card_prefix_levinBlockStart_Ico_ge`.
  - Levin's Theorem 2 upper bound and normality (lines 193–194):
    `exists_const_seqDiscrepancy_levinNumber_le`, `isNormalBase2_levinNumber`,
    `isNormalInBase_two_levinNumber`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_01566

private lemma sum_range_two_pow_bound (len : ℕ) :
    ∑ j ∈ Finset.range len, 2 ^ j = 2 ^ len - 1 := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [Finset.sum_range_succ, ih, pow_succ']
    have hpos : 0 < 2 ^ len := Nat.two_pow_pos len
    omega

private lemma card_block_filter_eq_product_Ico {m : ℕ} (Q : ℕ)
    (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.Ico (levinBlockStart m) (levinBlockStart m + 2 ^ m * Q)).filter P).card =
    ((Finset.range (2 ^ m) ×ˢ Finset.range Q).filter fun p ↦
      P (levinBlockStart m + 2 ^ m * p.2 + p.1)).card := by
  refine Finset.card_bij
    (fun n _ ↦ ((n - levinBlockStart m) % 2 ^ m, (n - levinBlockStart m) / 2 ^ m)) ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn
    rcases hn with ⟨⟨hn1, hn2⟩, hP⟩
    have hoff : n - levinBlockStart m < 2 ^ m * Q := by omega
    have hdiv : (n - levinBlockStart m) / 2 ^ m < Q :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m)).mpr (by rw [mul_comm]; exact hoff)
    have hrec : levinBlockStart m + 2 ^ m * ((n - levinBlockStart m) / 2 ^ m) +
        (n - levinBlockStart m) % 2 ^ m = n := by
      have := Nat.div_add_mod (n - levinBlockStart m) (2 ^ m); omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr
      (Nat.mod_lt _ (Nat.two_pow_pos m)), Finset.mem_range.mpr hdiv⟩, ?_⟩
    rwa [hrec]
  · intro n₁ h₁ n₂ h₂ heq
    simp only [Finset.mem_filter, Finset.mem_Ico] at h₁ h₂
    simp only [Prod.mk.injEq] at heq
    have h1 := Nat.div_add_mod (n₁ - levinBlockStart m) (2 ^ m)
    have h2 := Nat.div_add_mod (n₂ - levinBlockStart m) (2 ^ m)
    rw [heq.1, heq.2] at h1
    omega
  · rintro ⟨k, q⟩ hkq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hkq
    rcases hkq with ⟨⟨hk, hq⟩, hP⟩
    let n := levinBlockStart m + 2 ^ m * q + k
    have hbound_n : n < levinBlockStart m + 2 ^ m * Q := by
      have h1 : 2 ^ m * q + k < 2 ^ m * q + 2 ^ m := by omega
      have h2 : 2 ^ m * q + 2 ^ m = 2 ^ m * (q + 1) := by ring
      have h3 : 2 ^ m * (q + 1) ≤ 2 ^ m * Q := Nat.mul_le_mul_left _ hq; omega
    refine ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hbound_n⟩, hP⟩, ?_⟩
    have hoff : n - levinBlockStart m = 2 ^ m * q + k := by omega
    rw [hoff, mul_comm (2 ^ m) q, Nat.mul_add_mod_of_lt hk, mul_comm q (2 ^ m),
      Nat.mul_add_div (Nat.two_pow_pos m), Nat.div_eq_of_lt hk, add_zero]

/-- Single-block equidistribution estimate for `levinNumber`: for every $m \ge 1$ and
$0 \le \gamma < 1$, $\#\{n_m \le n < n_m + 2^m \cdot 2^{2^m} : \{2^n \alpha\} \in [0, \gamma)\}
= \gamma \cdot 2^m \cdot 2^{2^m} + \varepsilon \cdot 2^m$ for some $|\varepsilon| < 5$. -/
theorem exists_block_count_Ico_zero_eq {m : ℕ} (hm : 1 ≤ m) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ ε : ℝ, |ε| < 5 ∧
      (((Finset.Ico (levinBlockStart m) (levinBlockStart m + levinBlockLen m)).filter fun n ↦
          Int.fract ((2 : ℝ) ^ n * levinNumber) ∈ Set.Ico 0 γ).card : ℝ) =
        γ * (2 : ℝ) ^ m * (2 : ℝ) ^ (2 ^ m) + ε * (2 : ℝ) ^ m := by
  classical
  have hB : 0 < 2 ^ (2 ^ m - 2 ^ m) := by simp
  have hbound := subblock_count_Ico_zero_bound (m := m) (i := 2 ^ m) (B := 0) hm le_rfl hB
    hγ0 hγ1.le
  simp only [zero_mul, zero_add, Nat.Ico_zero_eq_range] at hbound
  have hcard := card_block_filter_eq_product_Ico (m := m) (2 ^ (2 ^ m))
    (fun n ↦ Int.fract ((2 : ℝ) ^ n * levinNumber) ∈ Set.Ico 0 γ)
  rw [← levinBlockLen_def] at hcard; rw [← hcard] at hbound
  set cnt := ((Finset.Ico (levinBlockStart m) (levinBlockStart m + levinBlockLen m)).filter
    fun n ↦ Int.fract ((2 : ℝ) ^ n * levinNumber) ∈ Set.Ico 0 γ).card
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  refine ⟨((cnt : ℝ) - γ * (2 : ℝ) ^ m * (2 : ℝ) ^ (2 ^ m)) / (2 : ℝ) ^ m, ?_, ?_⟩
  · rw [abs_div, abs_of_pos h2m_pos, div_lt_iff₀ h2m_pos]; linarith [hbound]
  · field_simp [h2m_pos.ne']; ring

private lemma block_count_Ico_zero_err {r : ℕ} (hr : 1 ≤ r) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    |(((Finset.Ico (levinBlockStart r) (levinBlockStart (r + 1))).filter fun n ↦
        Int.fract ((2 : ℝ) ^ n * levinNumber) ∈ Set.Ico 0 γ).card : ℝ) -
      γ * (levinBlockLen r : ℝ)| ≤ 5 * (2 : ℝ) ^ r := by
  rw [levinBlockStart_succ hr]
  rcases eq_or_lt_of_le hγ1 with rfl | hγ_lt
  · have hfull : ((Finset.Ico (levinBlockStart r) (levinBlockStart r + levinBlockLen r)).filter
        fun n ↦ Int.fract ((2 : ℝ) ^ n * levinNumber) ∈ Set.Ico (0 : ℝ) 1) =
        Finset.Ico (levinBlockStart r) (levinBlockStart r + levinBlockLen r) :=
      Finset.filter_eq_self.mpr fun n _ ↦ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    rw [hfull, Nat.card_Ico, Nat.add_sub_cancel_left, one_mul, sub_self, abs_zero]; positivity
  · obtain ⟨ε, hε, heq⟩ := exists_block_count_Ico_zero_eq hr hγ0 hγ_lt
    rw [heq, levinBlockLen_def]; push_cast
    have hrew : γ * (2 : ℝ) ^ r * (2 : ℝ) ^ (2 ^ r) + ε * (2 : ℝ) ^ r -
        γ * ((2 : ℝ) ^ r * (2 : ℝ) ^ (2 ^ r)) = ε * (2 : ℝ) ^ r := by ring
    rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ r)]
    exact mul_le_mul_of_nonneg_right hε.le (by positivity)

private lemma range_levinBlockStart_biUnion (m : ℕ) (hm : 1 ≤ m) :
    Finset.range (levinBlockStart m) =
      (Finset.Ico 1 m).biUnion fun r ↦
        Finset.Ico (levinBlockStart r) (levinBlockStart (r + 1)) := by
  ext n; simp only [Finset.mem_range, Finset.mem_biUnion, Finset.mem_Ico]
  constructor
  · intro hn
    have hpos := one_le_levinBlockIndex n
    have hlt_m : levinBlockIndex n < m := by
      by_contra hge
      have hst := levinBlockStart_le_of_le hm (show m ≤ levinBlockIndex n by omega)
      have hle := levinBlockStart_le_of_index n; omega
    exact ⟨levinBlockIndex n, ⟨hpos, hlt_m⟩,
      levinBlockStart_le_of_index n, lt_levinBlockStart_succ_of_index n⟩
  · rintro ⟨r, ⟨_, hrm⟩, _, hn2⟩
    exact hn2.trans_le (levinBlockStart_le_of_le (by omega) hrm)

private lemma pairwiseDisjoint_levinBlocks (m : ℕ) :
    Set.PairwiseDisjoint (Finset.Ico 1 m : Set ℕ)
      (fun r ↦ Finset.Ico (levinBlockStart r) (levinBlockStart (r + 1))) := by
  intro r₁ hr₁ r₂ hr₂ hne
  simp only [Finset.mem_coe, Finset.mem_Ico] at hr₁ hr₂
  change Disjoint (Finset.Ico (levinBlockStart r₁) (levinBlockStart (r₁ + 1)))
    (Finset.Ico (levinBlockStart r₂) (levinBlockStart (r₂ + 1)))
  rw [Finset.disjoint_left]; intro n hn₁ hn₂; simp only [Finset.mem_Ico] at hn₁ hn₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle := levinBlockStart_le_of_le (by omega) (show r₁ + 1 ≤ r₂ by omega); omega
  · have hle := levinBlockStart_le_of_le (by omega) (show r₂ + 1 ≤ r₁ by omega); omega

private lemma prefix_levinBlockStart_Ico_zero_err {m : ℕ} (hm : 1 ≤ m) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    |(((Finset.range (levinBlockStart m)).filter fun n ↦
        Int.fract ((2 : ℝ) ^ n * levinNumber) ∈ Set.Ico 0 γ).card : ℝ) -
      γ * (levinBlockStart m : ℝ)| ≤ 5 * (2 : ℝ) ^ m := by
  rcases eq_or_lt_of_le hm with h1 | hm2
  · rw [← h1]; simp
  · have hsum_card :
        ((Finset.range (levinBlockStart m)).filter fun n ↦
          Int.fract ((2 : ℝ) ^ n * levinNumber) ∈ Set.Ico 0 γ).card =
        ∑ r ∈ Finset.Ico 1 m,
          ((Finset.Ico (levinBlockStart r) (levinBlockStart (r + 1))).filter fun n ↦
            Int.fract ((2 : ℝ) ^ n * levinNumber) ∈ Set.Ico 0 γ).card := by
      rw [range_levinBlockStart_biUnion m hm, Finset.filter_biUnion, Finset.card_biUnion]
      intro r₁ hr₁ r₂ hr₂ hne
      exact Finset.disjoint_filter_filter (pairwiseDisjoint_levinBlocks m hr₁ hr₂ hne)
    have hlen_sum : ∑ r ∈ Finset.Ico 1 m, γ * (levinBlockLen r : ℝ) =
        γ * (levinBlockStart m : ℝ) := by
      rw [← Finset.mul_sum, levinBlockStart_def, Nat.cast_sum]
    rw [hsum_card, Nat.cast_sum, ← hlen_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ r ∈ Finset.Ico 1 m,
            |(((Finset.Ico (levinBlockStart r) (levinBlockStart (r + 1))).filter fun n ↦
                Int.fract ((2 : ℝ) ^ n * levinNumber) ∈ Set.Ico 0 γ).card : ℝ) -
              γ * (levinBlockLen r : ℝ)|
        ≤ ∑ r ∈ Finset.Ico 1 m, 5 * (2 : ℝ) ^ r := Finset.sum_le_sum fun r hr ↦
            block_count_Ico_zero_err (Finset.mem_Ico.mp hr).1 hγ0 hγ1
      _ ≤ 5 * (2 : ℝ) ^ m := by
            have hsub : ∑ r ∈ Finset.Ico 1 m, (2 : ℕ) ^ r ≤ 2 ^ m := by
              calc ∑ r ∈ Finset.Ico 1 m, 2 ^ r ≤ ∑ r ∈ Finset.range m, 2 ^ r :=
                    Finset.sum_le_sum_of_subset fun r hr ↦
                      Finset.mem_range.mpr (Finset.mem_Ico.mp hr).2
                _ = 2 ^ m - 1 := sum_range_two_pow_bound m
                _ ≤ 2 ^ m := Nat.sub_le _ _
            have hsubR : ∑ r ∈ Finset.Ico 1 m, (2 : ℝ) ^ r ≤ (2 : ℝ) ^ m := by exact_mod_cast hsub
            rw [← Finset.mul_sum]; nlinarith

private lemma card_filter_Ico_sub {S : Finset ℕ} {x : ℕ → ℝ} (hx : ∀ n, x n ∈ Set.Ico (0 : ℝ) 1)
    {a b : ℝ} (hab : a ≤ b) :
    ((S.filter fun n ↦ x n ∈ Set.Ico a b).card : ℝ) =
      ((S.filter fun n ↦ x n ∈ Set.Ico 0 b).card : ℝ) -
      ((S.filter fun n ↦ x n ∈ Set.Ico 0 a).card : ℝ) := by
  have hunion : (S.filter fun n ↦ x n ∈ Set.Ico 0 a) ∪
      (S.filter fun n ↦ x n ∈ Set.Ico a b) = S.filter fun n ↦ x n ∈ Set.Ico 0 b := by
    ext n; simp only [Finset.mem_union, Finset.mem_filter, Set.mem_Ico]
    exact ⟨fun h ↦ h.elim (fun ⟨hn, h0, ha'⟩ ↦ ⟨hn, h0, ha'.trans_le hab⟩)
        (fun ⟨hn, _, hb'⟩ ↦ ⟨hn, (hx n).1, hb'⟩),
      fun ⟨hn, h0, hb'⟩ ↦ (lt_or_ge (x n) a).imp (⟨hn, h0, ·⟩) (⟨hn, ·, hb'⟩)⟩
  have hdisj : Disjoint (S.filter fun n ↦ x n ∈ Set.Ico 0 a)
      (S.filter fun n ↦ x n ∈ Set.Ico a b) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_le_of_gt h1.2 h2.1
  have hcard : (S.filter fun n ↦ x n ∈ Set.Ico 0 a).card +
      (S.filter fun n ↦ x n ∈ Set.Ico a b).card =
      (S.filter fun n ↦ x n ∈ Set.Ico 0 b).card :=
    (Finset.card_union_of_disjoint hdisj).symm.trans (congrArg Finset.card hunion)
  have hcardR : ((S.filter fun n ↦ x n ∈ Set.Ico 0 a).card : ℝ) +
      ((S.filter fun n ↦ x n ∈ Set.Ico a b).card : ℝ) =
      ((S.filter fun n ↦ x n ∈ Set.Ico 0 b).card : ℝ) := by exact_mod_cast hcard
  linarith

/-- Cumulative prefix lower bound up to `levinBlockStart m`: for every $m \ge 2$ and every
subinterval $[a, b) \subseteq [0, 1]$,
$\#\{0 \le n < n_m : \{2^n \alpha\} \in [a, b)\} \ge n_m (b - a) - \frac{20}{\log 2} \log n_m$. -/
theorem card_prefix_levinBlockStart_Ico_ge {m : ℕ} (hm : 2 ≤ m) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (((Finset.range (levinBlockStart m)).filter fun n ↦
        Int.fract ((2 : ℝ) ^ n * levinNumber) ∈ Set.Ico a b).card : ℝ) ≥
      (levinBlockStart m : ℝ) * (b - a) - (20 / Real.log 2) * Real.log (levinBlockStart m : ℝ) := by
  have hx (n : ℕ) : Int.fract ((2 : ℝ) ^ n * levinNumber) ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hm1 : 1 ≤ m := by omega
  have hsplit := card_filter_Ico_sub (S := Finset.range (levinBlockStart m)) hx hab
  have ha_err := prefix_levinBlockStart_Ico_zero_err hm1 ha (hab.trans hb)
  have hb_err := prefix_levinBlockStart_Ico_zero_err hm1 (ha.trans hab) hb
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hstart_ge : 2 ^ (2 ^ (m - 1)) ≤ levinBlockStart m := by
    have h1 : 1 ≤ m - 1 := by omega
    have hst := levinBlockStart_succ h1
    rw [show (m - 1) + 1 = m by omega] at hst
    have hlen : 2 ^ (2 ^ (m - 1)) ≤ levinBlockLen (m - 1) := by
      rw [levinBlockLen_def]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    omega
  have hpow_leR : (2 : ℝ) ^ (2 ^ (m - 1)) ≤ (levinBlockStart m : ℝ) := by exact_mod_cast hstart_ge
  have hlog_le : ((2 ^ (m - 1) : ℕ) : ℝ) * Real.log 2 ≤ Real.log (levinBlockStart m : ℝ) := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow_leR
  have h2m_eq : (2 : ℝ) ^ m = 2 * ((2 ^ (m - 1) : ℕ) : ℝ) := by
    have hmN : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    exact_mod_cast hmN
  have hmul : (20 / Real.log 2) * (((2 ^ (m - 1) : ℕ) : ℝ) * Real.log 2) =
      20 * ((2 ^ (m - 1) : ℕ) : ℝ) := by field_simp [hlog2.ne']
  have hle_mul := mul_le_mul_of_nonneg_left hlog_le (show 0 ≤ 20 / Real.log 2 by positivity)
  have hlog_bound : 10 * (2 : ℝ) ^ m ≤ (20 / Real.log 2) * Real.log (levinBlockStart m : ℝ) := by
    linarith
  have ha_lo := (abs_le.mp ha_err).2
  have hb_lo := (abs_le.mp hb_err).1
  linarith

private lemma prefix_dyadic_subblock_bound {m Q : ℕ} (hm : 1 ≤ m) (hQ : Q ≤ 2 ^ (2 ^ m))
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    |(((Finset.range (2 ^ m) ×ˢ Finset.range Q).filter fun p ↦
        Int.fract ((2 : ℝ) ^ (levinBlockStart m + 2 ^ m * p.2 + p.1) * levinNumber) ∈
          Set.Ico 0 γ).card : ℝ) - γ * (2 : ℝ) ^ m * (Q : ℝ)| ≤ 2 * (2 : ℝ) ^ (2 * m) := by
  by_cases hQ_eq : Q = 2 ^ (2 ^ m)
  · subst hQ_eq
    have hB : 0 < 2 ^ (2 ^ m - 2 ^ m) := by simp
    have hbound := subblock_count_Ico_zero_bound (m := m) (i := 2 ^ m) (B := 0) hm le_rfl hB hγ0 hγ1
    simp only [zero_mul, zero_add, Nat.Ico_zero_eq_range] at hbound
    have hpow_le : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (2 * m) := by
      exact_mod_cast Nat.pow_le_pow_right Nat.zero_lt_two (by omega : m ≤ 2 * m)
    push_cast at hbound ⊢; exact hbound.trans (by linarith)
  · have hQ_lt : Q < 2 ^ (2 ^ m) := by omega
    have hgen : ∀ i : ℕ, i ≤ 2 ^ m → ∀ B q : ℕ, B < 2 ^ (2 ^ m - i) → q < 2 ^ i →
        |(((Finset.range (2 ^ m) ×ˢ Finset.Ico (B * 2 ^ i) (B * 2 ^ i + q)).filter fun p ↦
            Int.fract ((2 : ℝ) ^ (levinBlockStart m + 2 ^ m * p.2 + p.1) * levinNumber) ∈
              Set.Ico 0 γ).card : ℝ) - γ * (2 : ℝ) ^ m * (q : ℝ)| ≤
          2 * (i : ℝ) * (2 : ℝ) ^ m := by
      intro i
      induction i with
      | zero =>
        intro _ B q _ hq
        simp only [pow_zero, Nat.lt_one_iff] at hq; subst hq; simp
      | succ i ih =>
        intro hi_le B q hB hq
        have hi_lt : i < 2 ^ m := by omega
        have hB2_lt : 2 * B < 2 ^ (2 ^ m - i) := by
          have hexp : 2 ^ m - i = (2 ^ m - (i + 1)) + 1 := by omega
          rw [hexp, pow_succ']; omega
        by_cases hq_small : q < 2 ^ i
        · have hBeq : B * 2 ^ (i + 1) = (2 * B) * 2 ^ i := by rw [pow_succ']; ring
          rw [hBeq]
          exact (ih hi_lt.le (2 * B) q hB2_lt hq_small).trans (by
            have h2m_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
            push_cast; nlinarith)
        · have hB2_succ_lt : 2 * B + 1 < 2 ^ (2 ^ m - i) := by
            have hexp : 2 ^ m - i = (2 ^ m - (i + 1)) + 1 := by omega
            rw [hexp, pow_succ']; omega
          have hrem_lt : q - 2 ^ i < 2 ^ i := by rw [pow_succ'] at hq; omega
          have hsplit_Ico : Finset.Ico (B * 2 ^ (i + 1)) (B * 2 ^ (i + 1) + q) =
              Finset.Ico ((2 * B) * 2 ^ i) ((2 * B) * 2 ^ i + 2 ^ i) ∪
              Finset.Ico ((2 * B + 1) * 2 ^ i) ((2 * B + 1) * 2 ^ i + (q - 2 ^ i)) := by
            have hBeq : B * 2 ^ (i + 1) = (2 * B) * 2 ^ i := by rw [pow_succ']; ring
            have hmid : (2 * B) * 2 ^ i + 2 ^ i = (2 * B + 1) * 2 ^ i := by ring
            have hhi : (2 * B + 1) * 2 ^ i + (q - 2 ^ i) = B * 2 ^ (i + 1) + q := by
              rw [← hmid, ← hBeq]; omega
            rw [hBeq, hhi]; ext n; simp only [Finset.mem_Ico, Finset.mem_union]; omega
          have hdisj : Disjoint
              (Finset.Ico ((2 * B) * 2 ^ i) ((2 * B) * 2 ^ i + 2 ^ i))
              (Finset.Ico ((2 * B + 1) * 2 ^ i) ((2 * B + 1) * 2 ^ i + (q - 2 ^ i))) := by
            rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Ico] at h1 h2
            have : (2 * B) * 2 ^ i + 2 ^ i = (2 * B + 1) * 2 ^ i := by ring
            omega
          have hdisj_prod : Disjoint
              (Finset.range (2 ^ m) ×ˢ Finset.Ico ((2 * B) * 2 ^ i) ((2 * B) * 2 ^ i + 2 ^ i))
              (Finset.range (2 ^ m) ×ˢ
                Finset.Ico ((2 * B + 1) * 2 ^ i) ((2 * B + 1) * 2 ^ i + (q - 2 ^ i))) := by
            rw [Finset.disjoint_left]; intro p hp1 hp2
            exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp hp1).2
              (Finset.mem_product.mp hp2).2
          have hprod_split :
              ((Finset.range (2 ^ m) ×ˢ Finset.Ico (B * 2 ^ (i + 1)) (B * 2 ^ (i + 1) + q)).filter
                fun p ↦ Int.fract ((2 : ℝ) ^ (levinBlockStart m + 2 ^ m * p.2 + p.1) *
                  levinNumber) ∈ Set.Ico 0 γ).card =
              ((Finset.range (2 ^ m) ×ˢ
                Finset.Ico ((2 * B) * 2 ^ i) ((2 * B) * 2 ^ i + 2 ^ i)).filter
                fun p ↦ Int.fract ((2 : ℝ) ^ (levinBlockStart m + 2 ^ m * p.2 + p.1) *
                  levinNumber) ∈ Set.Ico 0 γ).card +
              ((Finset.range (2 ^ m) ×ˢ
                Finset.Ico ((2 * B + 1) * 2 ^ i) ((2 * B + 1) * 2 ^ i + (q - 2 ^ i))).filter
                fun p ↦ Int.fract ((2 : ℝ) ^ (levinBlockStart m + 2 ^ m * p.2 + p.1) *
                  levinNumber) ∈ Set.Ico 0 γ).card := by
            rw [hsplit_Ico, Finset.product_union, Finset.filter_union,
              Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_prod)]
          have hb_dyad := subblock_count_Ico_zero_bound (m := m) (i := i) (B := 2 * B) hm
            hi_lt.le hB2_lt hγ0 hγ1
          have hb_rem := ih hi_lt.le (2 * B + 1) (q - 2 ^ i) hB2_succ_lt hrem_lt
          rw [hprod_split, Nat.cast_add]
          have hqR : (q : ℝ) = (2 : ℝ) ^ i + ((q - 2 ^ i : ℕ) : ℝ) := by
            have hsubN : q = 2 ^ i + (q - 2 ^ i) := (Nat.add_sub_cancel' (not_lt.mp hq_small)).symm
            exact_mod_cast hsubN
          rw [hqR]
          have h1 := (abs_le.mp hb_dyad).1; have h2 := (abs_le.mp hb_dyad).2
          have h3 := (abs_le.mp hb_rem).1; have h4 := (abs_le.mp hb_rem).2
          push_cast; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hB0 : 0 < 2 ^ (2 ^ m - 2 ^ m) := by simp
    have hres := hgen (2 ^ m) le_rfl 0 Q hB0 hQ_lt
    simp only [zero_mul, zero_add, Nat.Ico_zero_eq_range] at hres
    have hpow_le : (2 : ℝ) * ((2 ^ m : ℕ) : ℝ) * (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (2 * m) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, mul_assoc, ← pow_add, ← two_mul]
    have hres_mul : |(((Finset.range (2 ^ m) ×ˢ Finset.range Q).filter fun p ↦
        Int.fract ((2 : ℝ) ^ (levinBlockStart m + 2 ^ m * p.2 + p.1) * levinNumber) ∈
          Set.Ico 0 γ).card : ℝ) - γ * (2 : ℝ) ^ m * (Q : ℝ)| ≤
        2 * ((2 ^ m : ℕ) : ℝ) * (2 : ℝ) ^ m := by
      simpa only [mul_assoc] using hres
    exact hres_mul.trans_eq hpow_le

/-- Upper bound on the discrepancy of Levin's normal number in base $2$: there exists an absolute
constant $C > 0$ such that for all $N \ge 2$,
$D_N(\{2^n \alpha\}) \le C (\log N)^2 / N$. -/
theorem exists_const_seqDiscrepancy_levinNumber_le :
    ∃ C > 0, ∀ N : ℕ, 2 ≤ N →
      seqDiscrepancy (fun n ↦ Int.fract ((2 : ℝ) ^ n * levinNumber)) N ≤
        C * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C : ℝ := 72 / (Real.log 2) ^ 2
  refine ⟨C, by positivity, fun N hN2 ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let x (n : ℕ) : ℝ := Int.fract ((2 : ℝ) ^ n * levinNumber)
  have hx (n : ℕ) : x n ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  let m : ℕ := levinBlockIndex (N - 1)
  have hm1 : 1 ≤ m := one_le_levinBlockIndex (N - 1)
  have hm_lo : levinBlockStart m ≤ N - 1 := levinBlockStart_le_of_index (N - 1)
  have hm_hi : N - 1 < levinBlockStart (m + 1) := lt_levinBlockStart_succ_of_index (N - 1)
  have hN_le_succ : N ≤ levinBlockStart (m + 1) := by omega
  have hrem_le : N - levinBlockStart m ≤ levinBlockLen m := by
    rw [levinBlockStart_succ hm1] at hN_le_succ; omega
  have hprefix_zero (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
      |(((Finset.range N).filter fun n ↦ x n ∈ Set.Ico 0 γ).card : ℝ) - γ * (N : ℝ)| ≤
        9 * (2 : ℝ) ^ (2 * m) := by
    let rem := N - levinBlockStart m
    let Q := rem / 2 ^ m
    let R := rem % 2 ^ m
    have hrem_eq : rem = 2 ^ m * Q + R := (Nat.div_add_mod rem (2 ^ m)).symm
    have hR_lt : R < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)
    have hQ_le : Q ≤ 2 ^ (2 ^ m) := by
      have hmul : 2 ^ m * Q ≤ 2 ^ m * 2 ^ (2 ^ m) := by rw [← levinBlockLen_def]; omega
      exact Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos m)
    have hhead_err := prefix_levinBlockStart_Ico_zero_err hm1 hγ0 hγ1
    let S_main := Finset.Ico (levinBlockStart m) (levinBlockStart m + 2 ^ m * Q)
    let S_rem := Finset.Ico (levinBlockStart m + 2 ^ m * Q) N
    have hpart_Ico : Finset.Ico (levinBlockStart m) N = S_main ∪ S_rem := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_union, S_main, S_rem]; omega
    have hdisj_sr : Disjoint S_main S_rem := by
      rw [Finset.disjoint_left]; intro n h1 h2; simp only [S_main, S_rem, Finset.mem_Ico] at h1 h2
      omega
    have hcard_split : ((Finset.Ico (levinBlockStart m) N).filter fun n ↦ x n ∈ Set.Ico 0 γ).card =
        (S_main.filter fun n ↦ x n ∈ Set.Ico 0 γ).card +
        (S_rem.filter fun n ↦ x n ∈ Set.Ico 0 γ).card := by
      rw [hpart_Ico, Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_sr)]
    have hmain_bij := card_block_filter_eq_product_Ico (m := m) Q (fun n ↦ x n ∈ Set.Ico 0 γ)
    have hmain_err := prefix_dyadic_subblock_bound hm1 hQ_le hγ0 hγ1
    have hrem_err : |((S_rem.filter fun n ↦ x n ∈ Set.Ico 0 γ).card : ℝ) - γ * (R : ℝ)| ≤
        (2 : ℝ) ^ m := by
      have hSrem_card : S_rem.card = R := by
        dsimp [S_rem]
        rw [Nat.card_Ico]
        exact (Nat.sub_eq_iff_eq_add (by omega : levinBlockStart m + 2 ^ m * Q ≤ N)).mpr
          (by omega : N = R + (levinBlockStart m + 2 ^ m * Q))
      have h0 : 0 ≤ ((S_rem.filter fun n ↦ x n ∈ Set.Ico 0 γ).card : ℝ) := Nat.cast_nonneg _
      have h1 : ((S_rem.filter fun n ↦ x n ∈ Set.Ico 0 γ).card : ℝ) ≤ (R : ℝ) :=
        Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans_eq hSrem_card)
      have h2 : (R : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast hR_lt
      have h3 : 0 ≤ γ * (R : ℝ) := mul_nonneg hγ0 (Nat.cast_nonneg _)
      have h4 : γ * (R : ℝ) ≤ (R : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) R]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hN_split : Finset.range N =
        Finset.range (levinBlockStart m) ∪ Finset.Ico (levinBlockStart m) N := by
      ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj_N :
        Disjoint (Finset.range (levinBlockStart m)) (Finset.Ico (levinBlockStart m) N) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
    have hN_card : ((Finset.range N).filter fun n ↦ x n ∈ Set.Ico 0 γ).card =
        ((Finset.range (levinBlockStart m)).filter fun n ↦ x n ∈ Set.Ico 0 γ).card +
        ((Finset.Ico (levinBlockStart m) N).filter fun n ↦ x n ∈ Set.Ico 0 γ).card := by
      rw [hN_split, Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_N)]
    have hremR : (rem : ℝ) = (2 : ℝ) ^ m * (Q : ℝ) + (R : ℝ) := by exact_mod_cast hrem_eq
    have hNR : (N : ℝ) = (levinBlockStart m : ℝ) + (rem : ℝ) := by
      exact_mod_cast (show N = levinBlockStart m + rem by omega)
    have hpow_le : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (2 * m) := by
      exact_mod_cast Nat.pow_le_pow_right Nat.zero_lt_two (by omega : m ≤ 2 * m)
    rw [hN_card, hcard_split, hmain_bij, Nat.cast_add, Nat.cast_add, hNR, hremR]
    have h1 := (abs_le.mp hhead_err).1; have h2 := (abs_le.mp hhead_err).2
    have h3 := (abs_le.mp hmain_err).1; have h4 := (abs_le.mp hmain_err).2
    have h5 := (abs_le.mp hrem_err).1; have h6 := (abs_le.mp hrem_err).2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hdisc_bound : seqDiscrepancy x N ≤ 18 * (2 : ℝ) ^ (2 * m) / (N : ℝ) := by
    rw [seqDiscrepancy_le_iff (by positivity)]
    intro a b ha hab hb
    have hpart_ab := card_filter_Ico_sub (S := Finset.range N) hx hab.le
    have hrew :
        (((Finset.range N).filter fun n ↦ a ≤ x n ∧ x n < b).card : ℝ) / (N : ℝ) - (b - a) =
        ((((Finset.range N).filter fun n ↦ x n ∈ Set.Ico 0 b).card : ℝ) - b * (N : ℝ) -
          ((((Finset.range N).filter fun n ↦ x n ∈ Set.Ico 0 a).card : ℝ) - a * (N : ℝ))) /
          (N : ℝ) := by
      rw [show ((Finset.range N).filter fun n ↦ a ≤ x n ∧ x n < b) =
          (Finset.range N).filter fun n ↦ x n ∈ Set.Ico a b from rfl, hpart_ab]
      field_simp [hNpos.ne']; ring
    rw [hrew, abs_div, abs_of_pos hNpos]
    refine div_le_div_of_nonneg_right ?_ hNpos.le
    exact (abs_sub _ _).trans (by
      linarith [hprefix_zero b (ha.trans hab.le) hb, hprefix_zero a ha (hab.le.trans hb)])
  have hlog_bound : 18 * (2 : ℝ) ^ (2 * m) ≤ C * (Real.log (N : ℝ)) ^ 2 := by
    rcases eq_or_lt_of_le hm1 with hm_eq | hm2
    · rw [← hm_eq]
      have hlog_ge : Real.log 2 ≤ Real.log (N : ℝ) :=
        Real.log_le_log zero_lt_two (by exact_mod_cast hN2)
      have hsq : (Real.log 2) ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
      have hmul : C * (Real.log 2) ^ 2 = 72 := by dsimp [C]; field_simp [hlog2.ne']
      have hle : 72 ≤ C * (Real.log (N : ℝ)) ^ 2 := by
        calc (72 : ℝ) = C * (Real.log 2) ^ 2 := hmul.symm
          _ ≤ C * (Real.log (N : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      norm_num; linarith
    · have hN_ge_pow : 2 ^ (2 ^ (m - 1)) ≤ N := by
        have h1 : 1 ≤ m - 1 := by omega
        have hst := levinBlockStart_succ h1
        rw [show (m - 1) + 1 = m by omega] at hst
        have hlen : 2 ^ (2 ^ (m - 1)) ≤ levinBlockLen (m - 1) := by
          rw [levinBlockLen_def]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
        omega
      have hpow_leR : (2 : ℝ) ^ (2 ^ (m - 1)) ≤ (N : ℝ) := by exact_mod_cast hN_ge_pow
      have hlog_ge : ((2 ^ (m - 1) : ℕ) : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow_leR
      have hsq : (((2 ^ (m - 1) : ℕ) : ℝ) * Real.log 2) ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 := by
        have h0 : 0 ≤ ((2 ^ (m - 1) : ℕ) : ℝ) * Real.log 2 := by positivity
        nlinarith
      have hpow_sq : (((2 ^ (m - 1) : ℕ) : ℝ)) ^ 2 * 4 = (2 : ℝ) ^ (2 * m) := by
        have hnat : (2 ^ (m - 1)) ^ 2 * 4 = 2 ^ (2 * m) := by
          rw [← pow_mul, show 4 = 2 ^ 2 by norm_num, ← pow_add,
            show (m - 1) * 2 + 2 = 2 * m by omega]
        exact_mod_cast hnat
      have hmul : C * (((2 ^ (m - 1) : ℕ) : ℝ) * Real.log 2) ^ 2 = 18 * (2 : ℝ) ^ (2 * m) := by
        dsimp [C]; rw [mul_pow, ← hpow_sq]; field_simp [hlog2.ne']; ring
      calc 18 * (2 : ℝ) ^ (2 * m)
          = C * (((2 ^ (m - 1) : ℕ) : ℝ) * Real.log 2) ^ 2 := hmul.symm
        _ ≤ C * (Real.log (N : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
  exact hdisc_bound.trans (div_le_div_of_nonneg_right hlog_bound hNpos.le)

/-- **Normality of Levin's number in base 2**: since
$D_N(\{2^n \alpha\}) = O((\log N)^2 / N) \to 0$, `levinNumber` is normal in base $2$. -/
theorem isNormalBase2_levinNumber : IsNormalBase2 levinNumber := by
  rw [isNormalBase2_iff_tendsto_seqDiscrepancy levinNumber_mem_Ico]
  obtain ⟨C, hC_pos, hC⟩ := exists_const_seqDiscrepancy_levinNumber_le
  have hlog_sq_div : Filter.Tendsto (fun N : ℕ ↦ C * (Real.log (N : ℝ)) ^ 2 / (N : ℝ))
      Filter.atTop (nhds 0) := by
    have hbound : ∀ N : ℕ, 2 ≤ N →
        0 ≤ C * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) ∧
        C * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) ≤ 16 * C / Real.sqrt (N : ℝ) := by
      intro N hN2
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      let s : ℝ := Real.sqrt (Real.sqrt (N : ℝ))
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hN_pos)
      have hs2 : s ^ 2 = Real.sqrt (N : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
      have hs4 : s ^ 4 = (N : ℝ) := by
        calc s ^ 4 = (s ^ 2) ^ 2 := by ring
          _ = (Real.sqrt (N : ℝ)) ^ 2 := by rw [hs2]
          _ = (N : ℝ) := Real.sq_sqrt hN_pos.le
      have hlog_le : Real.log (N : ℝ) ≤ 4 * s := by
        have h1 := Real.log_le_sub_one_of_pos hs_pos
        calc Real.log (N : ℝ) = Real.log (s ^ 4) := by rw [hs4]
          _ = (4 : ℕ) * Real.log s := Real.log_pow s 4
          _ = 4 * Real.log s := by norm_num
          _ ≤ 4 * (s - 1) := by linarith
          _ ≤ 4 * s := by linarith
      have hlog_nonneg : 0 ≤ Real.log (N : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
      have hsq_le : (Real.log (N : ℝ)) ^ 2 ≤ 16 * Real.sqrt (N : ℝ) := by
        calc (Real.log (N : ℝ)) ^ 2 ≤ (4 * s) ^ 2 := by nlinarith
          _ = 16 * s ^ 2 := by ring
          _ = 16 * Real.sqrt (N : ℝ) := by rw [hs2]
      refine ⟨by positivity, ?_⟩
      have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
      have hdiv_eq : 16 * C * Real.sqrt (N : ℝ) / (N : ℝ) = 16 * C / Real.sqrt (N : ℝ) := by
        have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
        calc 16 * C * Real.sqrt (N : ℝ) / (N : ℝ)
            = (16 * C * Real.sqrt (N : ℝ)) / (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by rw [hsqN]
          _ = 16 * C / Real.sqrt (N : ℝ) := by rw [mul_div_mul_right _ _ hsqrt_pos.ne']
      calc C * (Real.log (N : ℝ)) ^ 2 / (N : ℝ)
          ≤ C * (16 * Real.sqrt (N : ℝ)) / (N : ℝ) := by gcongr
        _ = 16 * C / Real.sqrt (N : ℝ) := by rw [← hdiv_eq]; ring
    have hsqrt_atTop : Filter.Tendsto (fun N : ℕ ↦ 16 * C / Real.sqrt (N : ℝ))
        Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_gt (16 * C / ε)
      refine ⟨(K + 1) ^ 2, fun N hN ↦ ?_⟩
      have hN_pos : (0 : ℝ) < (N : ℝ) := by
        have : 1 ≤ (K + 1) ^ 2 := Nat.one_le_pow 2 (K + 1) (by omega)
        exact_mod_cast (by omega : 0 < N)
      have hK_le : ((K + 1 : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := by
        have hleR : (((K + 1) ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have hsq_eq : Real.sqrt ((((K + 1 : ℕ) : ℝ)) ^ 2) = ((K + 1 : ℕ) : ℝ) :=
          Real.sqrt_sq (by positivity)
        rw [← hsq_eq]; exact Real.sqrt_le_sqrt (by push_cast at hleR ⊢; exact hleR)
      have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
      have hlt : 16 * C / Real.sqrt (N : ℝ) < ε := by
        rw [div_lt_iff₀ hsqrt_pos]
        have h1 : 16 * C / ε < ((K + 1 : ℕ) : ℝ) := by push_cast; linarith
        have h2 : 16 * C < ε * ((K + 1 : ℕ) : ℝ) := by
          have := mul_lt_mul_of_pos_left h1 hε
          rw [mul_div_cancel₀ _ hε.ne'] at this; linarith
        nlinarith [hK_le]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      exact hlt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_atTop ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2] with N hN; exact (hbound N hN).1
    · filter_upwards [Filter.eventually_ge_atTop 2] with N hN; exact (hbound N hN).2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog_sq_div ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with N _; exact seqDiscrepancy_nonneg _ N
  · filter_upwards [Filter.eventually_ge_atTop 2] with N hN; exact hC N hN

private def splitBlockWord {L k : ℕ} (W : Fin (L * k) → Fin 2) (s : Fin L) : Fin k → Fin 2 :=
  fun t ↦ W ⟨s.val * k + t.val, by
    have hs : (s.val + 1) * k ≤ L * k := Nat.mul_le_mul_right k (Nat.succ_le_of_lt s.isLt)
    rw [Nat.succ_mul] at hs
    omega⟩

private def joinBlockWord {L k : ℕ} (hk : 0 < k) (f : Fin L → Fin k → Fin 2) :
    Fin (L * k) → Fin 2 :=
  fun i ↦
    f ⟨i.val / k, (Nat.div_lt_iff_lt_mul hk).mpr i.isLt⟩
      ⟨i.val % k, Nat.mod_lt _ hk⟩

private def blockWordEquiv (L k : ℕ) (hk : 0 < k) :
    (Fin (L * k) → Fin 2) ≃ (Fin L → Fin k → Fin 2) where
  toFun := splitBlockWord
  invFun := joinBlockWord hk
  left_inv W := by
    funext i
    dsimp [joinBlockWord, splitBlockWord]
    congr 1
    exact Fin.ext (Nat.div_add_mod' i.val k)
  right_inv f := by
    funext s
    funext t
    dsimp [splitBlockWord, joinBlockWord]
    have hdiv : (s.val * k + t.val) / k = s.val := by
      rw [mul_comm s.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt t.isLt, add_zero]
    have hmod : (s.val * k + t.val) % k = t.val :=
      Nat.mul_add_mod_of_lt t.isLt
    congr 1
    · exact Fin.ext hdiv
    · exact Fin.ext hmod

private def wordSubblockCount {L k : ℕ} (w : Fin k → Fin 2) (W : Fin (L * k) → Fin 2) : ℕ :=
  (Finset.univ.filter fun s : Fin L ↦ splitBlockWord W s = w).card

private def piSplitAtEquiv {L : ℕ} {β : Type*} (s₁ : Fin L) :
    (Fin L → β) ≃ β × ({s : Fin L // s ≠ s₁} → β) where
  toFun f := (f s₁, fun j ↦ f j.1)
  invFun p s := if h : s = s₁ then p.1 else p.2 ⟨s, h⟩
  left_inv f := by
    ext s
    dsimp
    split_ifs with h
    · subst h; rfl
    · rfl
  right_inv p :=
    Prod.ext (by simp) (funext fun j ↦ by simp [j.2])

private lemma sum_indicator_sub_sq_le (L k : ℕ) (w : Fin k → Fin 2) :
    ∑ f : Fin L → Fin k → Fin 2,
      (((Finset.univ.filter fun s : Fin L ↦ f s = w).card : ℝ) -
        (L : ℝ) * (1 / (2 : ℝ) ^ k)) ^ 2 ≤
      (L : ℝ) * (2 : ℝ) ^ (L * k) := by
  classical
  let p : ℝ := 1 / (2 : ℝ) ^ k
  let ind (f : Fin L → Fin k → Fin 2) (s : Fin L) : ℝ := if f s = w then 1 else 0
  have hterm (f : Fin L → Fin k → Fin 2) :
      (((Finset.univ.filter fun s : Fin L ↦ f s = w).card : ℝ) - (L : ℝ) * p) ^ 2 =
        ∑ s₁ : Fin L, ∑ s₂ : Fin L, (ind f s₁ - p) * (ind f s₂ - p) := by
    have hcard : ((Finset.univ.filter fun s : Fin L ↦ f s = w).card : ℝ) =
        ∑ s : Fin L, ind f s := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp only [ind]
      split_ifs <;> norm_cast
    have hLp : (L : ℝ) * p = ∑ _s : Fin L, p := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hcard, hLp, ← Finset.sum_sub_distrib, sq, Finset.sum_mul_sum]
  have hsum_eq :
      (∑ f : Fin L → Fin k → Fin 2,
        (((Finset.univ.filter fun s : Fin L ↦ f s = w).card : ℝ) -
          (L : ℝ) * (1 / (2 : ℝ) ^ k)) ^ 2) =
      ∑ f : Fin L → Fin k → Fin 2,
        ∑ s₁ : Fin L, ∑ s₂ : Fin L, (ind f s₁ - p) * (ind f s₂ - p) :=
    Finset.sum_congr rfl fun f _ ↦ hterm f
  rw [hsum_eq, Finset.sum_comm]
  have hswap :
      (∑ x : Fin L, ∑ f : Fin L → Fin k → Fin 2,
        ∑ y : Fin L, (ind f x - p) * (ind f y - p)) =
      ∑ x : Fin L, ∑ y : Fin L,
        ∑ f : Fin L → Fin k → Fin 2, (ind f x - p) * (ind f y - p) := by
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
  rw [hswap]
  have hcard_fn : (Fintype.card (Fin L → Fin k → Fin 2) : ℝ) = (2 : ℝ) ^ (L * k) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul,
      mul_comm k L]
  have hdiag (s₁ : Fin L) :
      (∑ f : Fin L → Fin k → Fin 2, (ind f s₁ - p) * (ind f s₁ - p)) ≤ (2 : ℝ) ^ (L * k) := by
    calc ∑ f : Fin L → Fin k → Fin 2, (ind f s₁ - p) * (ind f s₁ - p)
        ≤ ∑ _f : Fin L → Fin k → Fin 2, (1 : ℝ) := by
          refine Finset.sum_le_sum fun f _ ↦ ?_
          have hp0 : 0 ≤ p := by positivity
          have hp1 : p ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)
          have hi0 : 0 ≤ ind f s₁ := by dsimp [ind]; split_ifs <;> norm_num
          have hi1 : ind f s₁ ≤ 1 := by dsimp [ind]; split_ifs <;> norm_num
          nlinarith
      _ = (2 : ℝ) ^ (L * k) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard_fn]
  have hoff (s₁ s₂ : Fin L) (hne : s₁ ≠ s₂) :
      (∑ f : Fin L → Fin k → Fin 2, (ind f s₁ - p) * (ind f s₂ - p)) = 0 := by
    rw [← Equiv.sum_comp (piSplitAtEquiv s₁).symm]
    rw [Fintype.sum_prod_type]
    have hfac :
        (∑ u : Fin k → Fin 2, ∑ g : {s : Fin L // s ≠ s₁} → Fin k → Fin 2,
          (ind ((piSplitAtEquiv s₁).symm (u, g)) s₁ - p) *
          (ind ((piSplitAtEquiv s₁).symm (u, g)) s₂ - p)) =
        (∑ u : Fin k → Fin 2, ((if u = w then (1 : ℝ) else 0) - p)) *
          (∑ g : {s : Fin L // s ≠ s₁} → Fin k → Fin 2,
            ((if g ⟨s₂, hne.symm⟩ = w then (1 : ℝ) else 0) - p)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      have h1 : ind ((piSplitAtEquiv s₁).symm (u, g)) s₁ = if u = w then 1 else 0 := by
        simp [ind, piSplitAtEquiv]
      have h2 : ind ((piSplitAtEquiv s₁).symm (u, g)) s₂ =
          if g ⟨s₂, hne.symm⟩ = w then 1 else 0 := by
        simp [ind, piSplitAtEquiv, hne.symm]
      rw [h1, h2]
    rw [hfac]
    have hzero : (∑ u : Fin k → Fin 2, ((if u = w then (1 : ℝ) else 0) - p)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ w (fun _ ↦ (1 : ℝ))]
      simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hpow : (2 : ℝ) ^ k ≠ 0 := by positivity
      dsimp [p]
      field_simp [hpow]
      ring
    rw [hzero, zero_mul]
  calc ∑ s₁ : Fin L, ∑ s₂ : Fin L,
        ∑ f : Fin L → Fin k → Fin 2, (ind f s₁ - p) * (ind f s₂ - p)
      = ∑ s₁ : Fin L,
          ∑ f : Fin L → Fin k → Fin 2, (ind f s₁ - p) * (ind f s₁ - p) := by
        refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
        rw [Finset.sum_eq_single s₁]
        · intro s₂ _ hne; exact hoff s₁ s₂ hne.symm
        · intro hmem; exact absurd (Finset.mem_univ s₁) hmem
    _ ≤ ∑ _s₁ : Fin L, (2 : ℝ) ^ (L * k) := Finset.sum_le_sum fun s₁ _ ↦ hdiag s₁
    _ = (L : ℝ) * (2 : ℝ) ^ (L * k) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma sum_sq_wordSubblockCount_sub_le {L k : ℕ} (hk : 0 < k) (w : Fin k → Fin 2) :
    ∑ W : Fin (L * k) → Fin 2,
      ((wordSubblockCount w W : ℝ) - (L : ℝ) * (1 / (2 : ℝ) ^ k)) ^ 2 ≤
      (L : ℝ) * (2 : ℝ) ^ (L * k) := by
  rw [← Equiv.sum_comp (blockWordEquiv L k hk).symm]
  have heq (f : Fin L → Fin k → Fin 2) :
      wordSubblockCount w ((blockWordEquiv L k hk).symm f) =
        (Finset.univ.filter fun s : Fin L ↦ f s = w).card := by
    dsimp [wordSubblockCount]
    congr 1
    refine Finset.filter_congr fun s _ ↦ ?_
    have happ : splitBlockWord ((blockWordEquiv L k hk).symm f) s = f s :=
      congrFun ((blockWordEquiv L k hk).apply_symm_apply f) s
    rw [happ]
  simp_rw [heq]
  exact sum_indicator_sub_sq_le L k w

private noncomputable def badBlockWords (L k : ℕ) (w : Fin k → Fin 2) (δ : ℝ) :
    Finset (Fin (L * k) → Fin 2) :=
  Finset.univ.filter fun W ↦
    δ * (L : ℝ) ≤ |(wordSubblockCount w W : ℝ) - (L : ℝ) * (1 / (2 : ℝ) ^ k)|

private lemma card_badBlockWords_div_le {L k : ℕ} (hL : 0 < L) (hk : 0 < k)
    (w : Fin k → Fin 2) {δ : ℝ} (hδ : 0 < δ) :
    ((badBlockWords L k w δ).card : ℝ) / (2 : ℝ) ^ (L * k) ≤ 1 / (δ ^ 2 * (L : ℝ)) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (L * k) := by positivity
  have hcheb :
      ((badBlockWords L k w δ).card : ℝ) * (δ * (L : ℝ)) ^ 2 ≤
        (L : ℝ) * (2 : ℝ) ^ (L * k) := by
    calc ((badBlockWords L k w δ).card : ℝ) * (δ * (L : ℝ)) ^ 2
        = ∑ _W ∈ badBlockWords L k w δ, (δ * (L : ℝ)) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ W ∈ badBlockWords L k w δ,
            ((wordSubblockCount w W : ℝ) - (L : ℝ) * (1 / (2 : ℝ) ^ k)) ^ 2 := by
          refine Finset.sum_le_sum fun W hW ↦ ?_
          have hmem := (Finset.mem_filter.mp hW).2
          have h0 : 0 ≤ δ * (L : ℝ) := by positivity
          calc (δ * (L : ℝ)) ^ 2
              ≤ |(wordSubblockCount w W : ℝ) - (L : ℝ) * (1 / (2 : ℝ) ^ k)| ^ 2 := by nlinarith
            _ = ((wordSubblockCount w W : ℝ) - (L : ℝ) * (1 / (2 : ℝ) ^ k)) ^ 2 := sq_abs _
      _ ≤ ∑ W : Fin (L * k) → Fin 2,
            ((wordSubblockCount w W : ℝ) - (L : ℝ) * (1 / (2 : ℝ) ^ k)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
      _ ≤ (L : ℝ) * (2 : ℝ) ^ (L * k) := sum_sq_wordSubblockCount_sub_le hk w
  rw [div_le_div_iff₀ hpow_pos (by positivity)]
  have hmul_eq : ((badBlockWords L k w δ).card : ℝ) * (δ ^ 2 * (L : ℝ)) * (L : ℝ) =
      ((badBlockWords L k w δ).card : ℝ) * (δ * (L : ℝ)) ^ 2 := by ring
  nlinarith

private lemma splitBlockWord_digitBlock (α : ℝ) (L k j m : ℕ) (s : Fin L) :
    splitBlockWord (digitBlock α (j * k + m) (L * k)) s =
      digitBlock α ((j + s.val) * k + m) k := by
  ext t
  simp only [splitBlockWord, digitBlock_apply]
  congr 1
  ring

private lemma mul_card_filter_arith_le_sum_wordSubblockCount (α : ℝ) (L k m N : ℕ) (hLN : L ≤ N)
    (w : Fin k → Fin 2) :
    L * ((Finset.range N).filter fun r ↦ digitBlock α (r * k + m) k = w).card ≤
      L * L + ∑ j ∈ Finset.range N, wordSubblockCount w (digitBlock α (j * k + m) (L * k)) := by
  classical
  have hsplit : Finset.range N = Finset.range L ∪ Finset.Ico L N := by
    ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range L) (Finset.Ico L N) := by
    rw [Finset.disjoint_left]; intro r h1 h2
    rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
  have hcard_split :
      ((Finset.range N).filter fun r ↦ digitBlock α (r * k + m) k = w).card =
        ((Finset.range L).filter fun r ↦ digitBlock α (r * k + m) k = w).card +
        ((Finset.Ico L N).filter fun r ↦ digitBlock α (r * k + m) k = w).card := by
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  have hhead : ((Finset.range L).filter fun r ↦ digitBlock α (r * k + m) k = w).card ≤ L :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_range L)
  let I := (Finset.Ico L N).filter fun r ↦ digitBlock α (r * k + m) k = w
  let P := (Finset.range N ×ˢ (Finset.univ : Finset (Fin L))).filter fun p : ℕ × Fin L ↦
    digitBlock α ((p.1 + p.2.val) * k + m) k = w
  have hle_P : (I ×ˢ (Finset.univ : Finset (Fin L))).card ≤ P.card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ (p.1 - p.2.val, p.2)) ?_ ?_
    · rintro ⟨r, s⟩ hp
      simp only [I, P, Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_Ico,
        Finset.mem_range, Finset.mem_univ, and_true] at hp ⊢
      have hs := s.isLt
      have hrs : r - s.val + s.val = r := Nat.sub_add_cancel (by omega)
      refine ⟨by omega, ?_⟩
      rw [hrs]
      exact hp.2
    · rintro ⟨r₁, s₁⟩ h1 ⟨r₂, s₂⟩ h2 heq
      simp only [I, Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_Ico,
        Finset.mem_univ, and_true] at h1 h2
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨hr_eq, hs_eq⟩
      subst hs_eq
      have hs := s₁.isLt
      exact Prod.ext (by omega) rfl
  have hP_sum :
      P.card = ∑ j ∈ Finset.range N, wordSubblockCount w (digitBlock α (j * k + m) (L * k)) := by
    dsimp only [P, wordSubblockCount]
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [splitBlockWord_digitBlock]
  have hI_mul : L * I.card ≤ P.card := by
    calc L * I.card = I.card * L := mul_comm _ _
      _ = (I ×ˢ (Finset.univ : Finset (Fin L))).card := by simp
      _ ≤ P.card := hle_P
  rw [hP_sum] at hI_mul
  rw [hcard_split, mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left L hhead) hI_mul

private lemma eventually_arith_word_freq_le {α : ℝ} (hα : IsNormalBase2 α) {k : ℕ} (hk : 1 ≤ k)
    (m : ℕ) (hm : m < k) (w : Fin k → Fin 2) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (((Finset.range N).filter fun r ↦ digitBlock α (r * k + m) k = w).card : ℝ) / (N : ℝ) ≤
        1 / (2 : ℝ) ^ k + η := by
  classical
  have hk_pos : 0 < k := by omega
  have hkR_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  let δ : ℝ := min (η / 3) 1
  have hδ_pos : 0 < δ := lt_min (by positivity) zero_lt_one
  have hδ_le_eta : δ ≤ η / 3 := min_le_left _ _
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt ((k : ℝ) / (δ ^ 2 * (η / 3)))
  let L : ℕ := L₀ + 1
  have hL_pos : 0 < L := Nat.succ_pos L₀
  have hLR_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hL_gt : (k : ℝ) / (δ ^ 2 * (η / 3)) < (L : ℝ) := by
    have : (L₀ : ℝ) < (L : ℝ) := by dsimp [L]; push_cast; linarith
    linarith
  have hbad_ratio : ((badBlockWords L k w δ).card : ℝ) / (2 : ℝ) ^ (L * k) < η / (3 * (k : ℝ)) := by
    refine (card_badBlockWords_div_le hL_pos hk_pos w hδ_pos).trans_lt ?_
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hmul : (k : ℝ) < (L : ℝ) * (δ ^ 2 * (η / 3)) :=
      (div_lt_iff₀ (by positivity)).mp hL_gt
    linarith
  have hbad_tendsto :
      Filter.Tendsto
        (fun M : ℕ ↦
          (((Finset.range M).filter fun n ↦
            digitBlock α n (L * k) ∈ badBlockWords L k w δ).card : ℝ) / (M : ℝ))
        Filter.atTop (nhds (((badBlockWords L k w δ).card : ℝ) / (2 : ℝ) ^ (L * k))) := by
    have hsum_eq :
        (fun M : ℕ ↦
          (((Finset.range M).filter fun n ↦
            digitBlock α n (L * k) ∈ badBlockWords L k w δ).card : ℝ) / (M : ℝ)) =
        fun M : ℕ ↦ ∑ W ∈ badBlockWords L k w δ,
          (((Finset.range M).filter fun n ↦ digitBlock α n (L * k) = W).card : ℝ) / (M : ℝ) := by
      ext M
      rw [← Finset.sum_div, ← Nat.cast_sum]
      congr 2
      have hbi :
          ((Finset.range M).filter fun n ↦ digitBlock α n (L * k) ∈ badBlockWords L k w δ) =
            (badBlockWords L k w δ).biUnion fun W ↦
              (Finset.range M).filter fun n ↦ digitBlock α n (L * k) = W := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_biUnion]
        exact ⟨fun ⟨hn, hW⟩ ↦ ⟨digitBlock α n (L * k), hW, hn, rfl⟩,
          fun ⟨W, hW, hn, heq⟩ ↦ ⟨hn, heq.symm ▸ hW⟩⟩
      rw [hbi, Finset.card_biUnion]
      intro W₁ _ W₂ _ hne
      exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
    rw [hsum_eq, div_eq_mul_inv, ← nsmul_eq_mul, ← Finset.sum_const]
    refine tendsto_finsetSum _ fun W _ ↦ ?_
    simpa only [one_div] using hα.2 (L * k) (Nat.mul_pos hL_pos hk_pos) W
  have hmul_k_tendsto : Filter.Tendsto (fun N : ℕ ↦ N * k) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun B ↦
      ⟨B, fun N hN ↦ hN.trans (Nat.le_mul_of_pos_right N hk_pos)⟩
  have hbad_mul_tendsto := hbad_tendsto.comp hmul_k_tendsto
  have hbad_ev :
      ∀ᶠ N : ℕ in Filter.atTop,
        (((Finset.range (N * k)).filter fun n ↦
          digitBlock α n (L * k) ∈ badBlockWords L k w δ).card : ℝ) / ((N * k : ℕ) : ℝ) <
          η / (3 * (k : ℝ)) :=
    (tendsto_order.mp hbad_mul_tendsto).2 _ hbad_ratio
  have hL_div_tendsto : Filter.Tendsto (fun N : ℕ ↦ (L : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hL_div_ev : ∀ᶠ N : ℕ in Filter.atTop, (L : ℝ) / (N : ℝ) < η / 3 :=
    (tendsto_order.mp hL_div_tendsto).2 _ (by positivity)
  filter_upwards [Filter.eventually_ge_atTop (max L 1), hbad_ev, hL_div_ev] with N hN hbad hLdiv
  have hLN : L ≤ N := (le_max_left L 1).trans hN
  have hN1 : 1 ≤ N := (le_max_right L 1).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  let badJ := (Finset.range N).filter fun j ↦
    digitBlock α (j * k + m) (L * k) ∈ badBlockWords L k w δ
  let goodJ := (Finset.range N).filter fun j ↦
    digitBlock α (j * k + m) (L * k) ∉ badBlockWords L k w δ
  have hbadJ_le :
      badJ.card ≤
        ((Finset.range (N * k)).filter fun n ↦
          digitBlock α n (L * k) ∈ badBlockWords L k w δ).card := by
    refine Finset.card_le_card_of_injOn (fun j ↦ j * k + m) ?_ ?_
    · intro j hj
      simp only [badJ, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj ⊢
      have hj1 : (j + 1) * k ≤ N * k := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hj.1)
      rw [Nat.succ_mul] at hj1
      exact ⟨by omega, hj.2⟩
    · intro j₁ _ j₂ _ heq
      dsimp at heq
      have hmul_eq : j₁ * k = j₂ * k := by omega
      exact Nat.eq_of_mul_eq_mul_right hk_pos hmul_eq
  have hsum_split :
      (∑ j ∈ Finset.range N, (wordSubblockCount w (digitBlock α (j * k + m) (L * k)) : ℝ)) =
        (∑ j ∈ goodJ, (wordSubblockCount w (digitBlock α (j * k + m) (L * k)) : ℝ)) +
        (∑ j ∈ badJ, (wordSubblockCount w (digitBlock α (j * k + m) (L * k)) : ℝ)) := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not (Finset.range N)
      (fun j ↦ digitBlock α (j * k + m) (L * k) ∈ badBlockWords L k w δ) _).symm
  have hgood_sum :
      (∑ j ∈ goodJ, (wordSubblockCount w (digitBlock α (j * k + m) (L * k)) : ℝ)) ≤
        (N : ℝ) * ((L : ℝ) * (1 / (2 : ℝ) ^ k + δ)) := by
    calc ∑ j ∈ goodJ, (wordSubblockCount w (digitBlock α (j * k + m) (L * k)) : ℝ)
        ≤ ∑ _j ∈ goodJ, (L : ℝ) * (1 / (2 : ℝ) ^ k + δ) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          simp only [goodJ, badBlockWords, Finset.mem_filter, Finset.mem_univ, true_and,
            not_le] at hj
          have hlt := (abs_lt.mp hj.2).2
          linarith
      _ = (goodJ.card : ℝ) * ((L : ℝ) * (1 / (2 : ℝ) ^ k + δ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * ((L : ℝ) * (1 / (2 : ℝ) ^ k + δ)) := by
          have hcard_le : (goodJ.card : ℝ) ≤ (N : ℝ) :=
            Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans_eq (Finset.card_range N))
          refine mul_le_mul_of_nonneg_right hcard_le (by positivity)
  have hbad_sum :
      (∑ j ∈ badJ, (wordSubblockCount w (digitBlock α (j * k + m) (L * k)) : ℝ)) ≤
        (L : ℝ) *
          (((Finset.range (N * k)).filter fun n ↦
            digitBlock α n (L * k) ∈ badBlockWords L k w δ).card : ℝ) := by
    calc ∑ j ∈ badJ, (wordSubblockCount w (digitBlock α (j * k + m) (L * k)) : ℝ)
        ≤ ∑ _j ∈ badJ, (L : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          dsimp [wordSubblockCount]
          have hle : ((Finset.univ.filter fun s : Fin L ↦
              splitBlockWord (digitBlock α (j * k + m) (L * k)) s = w).card : ℝ) ≤ (L : ℝ) := by
            exact_mod_cast (Finset.card_filter_le _ _).trans_eq
              (by simp [Finset.card_univ, Fintype.card_fin])
          exact hle
      _ = (badJ.card : ℝ) * (L : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L : ℝ) *
            (((Finset.range (N * k)).filter fun n ↦
              digitBlock α n (L * k) ∈ badBlockWords L k w δ).card : ℝ) := by
          have hleR : (badJ.card : ℝ) ≤
              (((Finset.range (N * k)).filter fun n ↦
                digitBlock α n (L * k) ∈ badBlockWords L k w δ).card : ℝ) :=
            Nat.cast_le.mpr hbadJ_le
          nlinarith
  have hmainN := mul_card_filter_arith_le_sum_wordSubblockCount α L k m N hLN w
  have hmainR :
      (L : ℝ) * (((Finset.range N).filter fun r ↦ digitBlock α (r * k + m) k = w).card : ℝ) ≤
        (L : ℝ) * (L : ℝ) +
          ∑ j ∈ Finset.range N, (wordSubblockCount w (digitBlock α (j * k + m) (L * k)) : ℝ) := by
    exact_mod_cast hmainN
  have hbad_N :
      (((Finset.range (N * k)).filter fun n ↦
        digitBlock α n (L * k) ∈ badBlockWords L k w δ).card : ℝ) / (N : ℝ) < η / 3 := by
    have hcast : ((N * k : ℕ) : ℝ) = (N : ℝ) * (k : ℝ) := by push_cast; ring
    rw [hcast] at hbad
    have hmul := (div_lt_iff₀ (mul_pos hNpos hkR_pos)).mp hbad
    rw [div_lt_iff₀ hNpos]
    have h3 : η / (3 * (k : ℝ)) * ((N : ℝ) * (k : ℝ)) = (η / 3) * (N : ℝ) := by
      field_simp [hkR_pos.ne']
    linarith
  have hdiv_all :
      (((Finset.range N).filter fun r ↦ digitBlock α (r * k + m) k = w).card : ℝ) / (N : ℝ) ≤
        (L : ℝ) / (N : ℝ) + (1 / (2 : ℝ) ^ k + δ) +
          (((Finset.range (N * k)).filter fun n ↦
            digitBlock α n (L * k) ∈ badBlockWords L k w δ).card : ℝ) / (N : ℝ) := by
    rw [div_le_iff₀ hNpos]
    refine le_of_mul_le_mul_left ?_ hLR_pos
    have hrhs :
        (L : ℝ) * (((L : ℝ) / (N : ℝ) + (1 / (2 : ℝ) ^ k + δ) +
          (((Finset.range (N * k)).filter fun n ↦
            digitBlock α n (L * k) ∈ badBlockWords L k w δ).card : ℝ) / (N : ℝ)) * (N : ℝ)) =
        (L : ℝ) * (L : ℝ) + (N : ℝ) * ((L : ℝ) * (1 / (2 : ℝ) ^ k + δ)) +
          (L : ℝ) *
            (((Finset.range (N * k)).filter fun n ↦
              digitBlock α n (L * k) ∈ badBlockWords L k w δ).card : ℝ) := by
      field_simp [hNpos.ne']
    linarith
  linarith

private lemma tendsto_arith_word_freq {α : ℝ} (hα : IsNormalBase2 α) {k : ℕ} (hk : 1 ≤ k)
    (m : ℕ) (hm : m < k) (w : Fin k → Fin 2) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (((Finset.range N).filter fun r ↦ digitBlock α (r * k + m) k = w).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 / (2 : ℝ) ^ k)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2k_ge_one : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
  let η : ℝ := ε / (2 : ℝ) ^ k
  have hη_pos : 0 < η := div_pos hε h2k_pos
  have hall_ev :
      ∀ᶠ N : ℕ in Filter.atTop,
        ∀ u : Fin k → Fin 2,
          (((Finset.range N).filter fun r ↦ digitBlock α (r * k + m) k = u).card : ℝ) / (N : ℝ) ≤
            1 / (2 : ℝ) ^ k + η :=
    Filter.eventually_all.mpr fun u ↦ eventually_arith_word_freq_le hα hk m hm u hη_pos
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hall_ev.and (Filter.eventually_ge_atTop 1))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨hu_le, hN1⟩ := hN₀ N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  let freq (u : Fin k → Fin 2) : ℝ :=
    (((Finset.range N).filter fun r ↦ digitBlock α (r * k + m) k = u).card : ℝ) / (N : ℝ)
  have hsum_one : ∑ u : Fin k → Fin 2, freq u = 1 := by
    dsimp only [freq]
    rw [← Finset.sum_div, ← Nat.cast_sum]
    have hcard_sum :
        ∑ u : Fin k → Fin 2,
          ((Finset.range N).filter fun r ↦ digitBlock α (r * k + m) k = u).card = N :=
      (Finset.card_eq_sum_card_fiberwise (f := fun r ↦ digitBlock α (r * k + m) k)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm.trans (Finset.card_range N)
    rw [hcard_sum, div_self hNpos.ne']
  have hη_lt : η < ε := by
    dsimp [η]
    exact div_lt_self hε (lt_of_lt_of_le one_lt_two (le_self_pow₀ one_le_two (by omega)))
  have hupper : freq w < 1 / (2 : ℝ) ^ k + ε := by
    linarith [hu_le w]
  have hrest_sum :
      ∑ u ∈ Finset.univ.erase w, freq u ≤ ((2 : ℝ) ^ k - 1) * (1 / (2 : ℝ) ^ k + η) := by
    calc ∑ u ∈ Finset.univ.erase w, freq u
        ≤ ∑ _u ∈ Finset.univ.erase w, (1 / (2 : ℝ) ^ k + η) :=
          Finset.sum_le_sum fun u _ ↦ hu_le u
      _ = ((Finset.univ.erase w).card : ℝ) * (1 / (2 : ℝ) ^ k + η) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((2 : ℝ) ^ k - 1) * (1 / (2 : ℝ) ^ k + η) := by
          have hcard_er : ((Finset.univ.erase w).card : ℝ) = (2 : ℝ) ^ k - 1 := by
            simp only [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ,
              Fintype.card_fun, Fintype.card_fin, Nat.cast_sub Nat.one_le_two_pow,
              Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
          rw [hcard_er]
  have hw_eq : freq w = 1 - ∑ u ∈ Finset.univ.erase w, freq u := by
    have hadd := Finset.add_sum_erase Finset.univ freq (Finset.mem_univ w)
    linarith
  have hident :
      1 - ((2 : ℝ) ^ k - 1) * (1 / (2 : ℝ) ^ k + η) =
        1 / (2 : ℝ) ^ k - ((2 : ℝ) ^ k - 1) * η := by
    field_simp [h2k_pos.ne']
    ring
  have hlower : 1 / (2 : ℝ) ^ k - ε < freq w := by
    have hmul_lt : ((2 : ℝ) ^ k - 1) * η < ε := by
      have : ((2 : ℝ) ^ k - 1) * η < (2 : ℝ) ^ k * η := by nlinarith
      have hcancel : (2 : ℝ) ^ k * η = ε := by dsimp [η]; field_simp [h2k_pos.ne']
      linarith
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private theorem isNormalInBase_two_of_isNormalBase2 {α : ℝ} (hα : IsNormalBase2 α) :
    Real.IsNormalInBase 2 α := by
  refine Real.isNormalInBase_of_isSimplyNormal_pow_mul_lt one_lt_two fun k hk m hm ↦ ?_
  have h2k_gt : 1 < 2 ^ k := Nat.one_lt_pow hk.ne' one_lt_two
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  rw [Real.isSimplyNormal_iff_fin h2k_gt]
  intro b
  let w : Fin k → Fin 2 := (Fin.radixBlockEquiv 2 k).symm b
  have hcount_eq (N : ℕ) :
      Real.digitCount (2 ^ k) (((2 : ℕ) : ℝ) ^ m * α) (b : ℕ) N =
        ((Finset.range N).filter fun j ↦ digitBlock α (j * k + m) k = w).card := by
    rw [Real.digitCount_eq_card_digits]
    congr 1
    refine Finset.filter_congr fun j _ ↦ ?_
    rw [Real.digits_fract_pow_mul_pow one_lt_two hk α m j, Int.fract_eq_self.mpr hα.1]
    have hblock :
        (fun t : Fin k ↦ Real.digits α 2 (j * k + m + (t : ℕ))) = digitBlock α (j * k + m) k :=
      rfl
    rw [hblock]
    exact ⟨fun h ↦ by dsimp [w]; rw [← h, Equiv.symm_apply_apply],
      fun h ↦ by rw [h]; exact Equiv.apply_symm_apply _ b⟩
  have hcongr :
      (fun N : ℕ ↦
        (Real.digitCount (2 ^ k) (((2 : ℕ) : ℝ) ^ m * α) (b : ℕ) N : ℝ) / (N : ℝ)) =
      fun N : ℕ ↦
        (((Finset.range N).filter fun j ↦ digitBlock α (j * k + m) k = w).card : ℝ) / (N : ℝ) := by
    ext N
    rw [hcount_eq]
  rw [hcongr]
  have hpow_cast : (1 / ((2 ^ k : ℕ) : ℝ)) = 1 / (2 : ℝ) ^ k := by push_cast; rfl
  rw [hpow_cast]
  exact tendsto_arith_word_freq hα hk m hm w

/-- **Full base-2 normality of Levin's number**: `levinNumber` is normal in base $2$ in the
general sense `Real.IsNormalInBase 2 levinNumber`. -/
theorem isNormalInBase_two_levinNumber : Real.IsNormalInBase 2 levinNumber :=
  isNormalInBase_two_of_isNormalBase2 isNormalBase2_levinNumber

end Papers.arxiv_2205_01566
