module

public import Papers.arxiv_2204_04331.Exponent
public import Papers.arxiv_2204_04331.MaximalOperator

/-!
# Calderón–Zygmund Decomposition for Sequences on `ℤ`

Discrete dyadic Calderón–Zygmund stopping-time decomposition, covering theorem for the uncentered
discrete fractional Hardy–Littlewood maximal operator `M_α`, and weak-type `(1, 1/(1 - α))`
cardinality estimate for `arXiv:2204.04331` (`main.tex`). The
variable-exponent Calderón–Zygmund template inequality and sharpness counterexamples live in
`Papers.arxiv_2204_04331.CalderonZygmundTemplate`.

## Main declarations

* Doubled discrete dyadic intervals: `Papers.arxiv_2204_04331.discreteDyadicDouble` with
  membership, interval, inclusion, cardinality (`|2 I_{N,j}| = 2 |I_{N,j}|`), and small-interval
  capture API (`Papers.arxiv_2204_04331.interval_subset_discreteDyadicDouble`).
* Maximal dyadic Calderón–Zygmund stopping-time pairs:
  `Papers.arxiv_2204_04331.IsCZDyadicPair`,
  `Papers.arxiv_2204_04331.exists_dyadic_scale_le`,
  `Papers.arxiv_2204_04331.isCZDyadicPair_disjoint`,
  `Papers.arxiv_2204_04331.finite_isCZDyadicPair`, and
  `Papers.arxiv_2204_04331.czDyadicFinset`.
* Discrete Calderón–Zygmund decomposition:
  `Papers.arxiv_2204_04331.exists_isCZDyadicPair_superset`,
  `Papers.arxiv_2204_04331.calderon_zygmund_seq_bounds`,
  `Papers.arxiv_2204_04331.calderon_zygmund_seq_le_of_notMem`,
  `Papers.arxiv_2204_04331.calderon_zygmund_seq_mono`, and
  `Papers.arxiv_2204_04331.calderon_zygmund_seq`.
* Weak-type covering and cardinality estimate:
  `Papers.arxiv_2204_04331.calderon_zygmund_weak_cov`,
  `Papers.arxiv_2204_04331.calderon_zygmund_weak_cov_real`, and
  `Papers.arxiv_2204_04331.discreteFracMaximal_weak_one_cov_card`.

## Source correspondence

* `main.tex` (up to `\end{document}` at line 1150), Section 4
  (lines 663–725):
  - Theorem 4.1 (, lines 664–671):
    `Papers.arxiv_2204_04331.calderon_zygmund_seq`.
  - Theorem 4.2 (, lines 706–709):
    `Papers.arxiv_2204_04331.calderon_zygmund_weak_cov`,
    `Papers.arxiv_2204_04331.calderon_zygmund_weak_cov_real`,
    `Papers.arxiv_2204_04331.discreteFracMaximal_weak_one_cov_card`.

## Formalization Notes

* Theorem 4.1 (, `main.tex` lines 664–671) assumes `1 ≤ p < ∞`, `a ∈ ℓ^p(ℤ)`,
  and `0 ≤ α < 1`, omitting the sharp integrability condition `α * p ≤ 1` (`p ≤ 1 / α` when
  `α > 0`) needed for fractional averages over large dyadic intervals to decay below `t`.
  Adding `α * p ≤ 1` alongside `0 ≤ α < 1` yields
  `Papers.arxiv_2204_04331.calderon_zygmund_seq` and the sharp upper bound
  `2 ^ (1 - α) * t ≤ 2 * t` in (i) (the proof in line 691 misprints `|2 I_{r,j}|^{1-α}` as the
  parent cardinality). Note that `Papers.arxiv_2204_04331.exists_dyadic_scale_le`,
  `Papers.arxiv_2204_04331.calderon_zygmund_seq_le_of_notMem`, and
  `Papers.arxiv_2204_04331.calderon_zygmund_seq_mono` hold without `0 ≤ α`, while
  `Papers.arxiv_2204_04331.finite_isCZDyadicPair` holds without `0 ≤ α` or `α < 1`.
-/

public section

namespace Papers.arxiv_2204_04331

open MeasureTheory Filter Finset Set Topology
open scoped BigOperators ENNReal

/-! ### 1. Doubled Discrete Dyadic Intervals `2 I_{N, j}` -/

/-- The doubled discrete dyadic interval `2 I_{N, j}` centered around `I_{N, j}`, with
`2 I_{0, j} = {j, j + 1}` and `2 I_{N, j} = [(j - 1) 2^N + 1 - 2^(N - 1), j 2^N + 2^(N - 1)]`
for `N ≥ 1`. -/
def discreteDyadicDouble (N : ℕ) (j : ℤ) : Finset ℤ :=
  if N = 0 then Finset.Icc j (j + 1)
  else Finset.Icc ((j - 1) * (2 ^ N : ℤ) + 1 - (2 ^ (N - 1) : ℤ))
    (j * (2 ^ N : ℤ) + (2 ^ (N - 1) : ℤ))

theorem discreteDyadicDouble_def (N : ℕ) (j : ℤ) :
    discreteDyadicDouble N j =
      if N = 0 then Finset.Icc j (j + 1)
      else Finset.Icc ((j - 1) * (2 ^ N : ℤ) + 1 - (2 ^ (N - 1) : ℤ))
        (j * (2 ^ N : ℤ) + (2 ^ (N - 1) : ℤ)) := by rfl

@[simp] theorem discreteDyadicDouble_zero (j : ℤ) :
    discreteDyadicDouble 0 j = Finset.Icc j (j + 1) := by
  simp [discreteDyadicDouble_def]

theorem discreteDyadicDouble_of_pos {N : ℕ} (hN : 1 ≤ N) (j : ℤ) :
    discreteDyadicDouble N j =
      Finset.Icc ((j - 1) * (2 ^ N : ℤ) + 1 - (2 ^ (N - 1) : ℤ))
        (j * (2 ^ N : ℤ) + (2 ^ (N - 1) : ℤ)) := by
  rw [discreteDyadicDouble_def]
  split_ifs with h
  · omega
  · rfl

@[simp, grind =] theorem mem_discreteDyadicDouble {N : ℕ} {j k : ℤ} :
    k ∈ discreteDyadicDouble N j ↔
      if N = 0 then j ≤ k ∧ k ≤ j + 1
      else (j - 1) * (2 ^ N : ℤ) + 1 - (2 ^ (N - 1) : ℤ) ≤ k ∧
        k ≤ j * (2 ^ N : ℤ) + (2 ^ (N - 1) : ℤ) := by
  by_cases hN : N = 0 <;> simp [discreteDyadicDouble_def, hN]

theorem mem_discreteDyadicDouble_of_pos {N : ℕ} (hN : 1 ≤ N) {j k : ℤ} :
    k ∈ discreteDyadicDouble N j ↔
      (j - 1) * (2 ^ N : ℤ) + 1 - (2 ^ (N - 1) : ℤ) ≤ k ∧
        k ≤ j * (2 ^ N : ℤ) + (2 ^ (N - 1) : ℤ) := by
  rw [mem_discreteDyadicDouble]
  split_ifs with h
  · omega
  · rfl

/-- Every doubled discrete dyadic interval `discreteDyadicDouble N j` is a discrete interval. -/
@[simp] theorem isDiscreteInterval_discreteDyadicDouble (N : ℕ) (j : ℤ) :
    IsDiscreteInterval (discreteDyadicDouble N j) := by
  rw [discreteDyadicDouble_def]
  split_ifs with hN
  · exact isDiscreteInterval_Icc (by omega)
  · have h2N : (1 : ℤ) ≤ (2 ^ N : ℤ) := by exact_mod_cast Nat.one_le_pow N 2 (by omega)
    have h2Nm : (0 : ℤ) ≤ (2 ^ (N - 1) : ℤ) := by positivity
    exact isDiscreteInterval_Icc (by nlinarith)

@[simp] theorem discreteDyadicDouble_nonempty (N : ℕ) (j : ℤ) :
    (discreteDyadicDouble N j).Nonempty :=
  (isDiscreteInterval_discreteDyadicDouble N j).nonempty

/-- Every discrete dyadic interval `I_{N, j}` is contained in its double `2 I_{N, j}`. -/
theorem discreteDyadicInterval_subset_discreteDyadicDouble (N : ℕ) (j : ℤ) :
    discreteDyadicInterval N j ⊆ discreteDyadicDouble N j := by
  intro k hk
  rw [mem_discreteDyadicInterval] at hk
  rw [mem_discreteDyadicDouble]
  split_ifs with hN
  · subst hN
    simp only [pow_zero, mul_one] at hk
    omega
  · have h2Nm : (0 : ℤ) ≤ (2 ^ (N - 1) : ℤ) := by positivity
    omega

/-- The cardinality of `discreteDyadicDouble N j` equals `2 * (discreteDyadicInterval N j).card`. -/
theorem card_discreteDyadicDouble (N : ℕ) (j : ℤ) :
    (discreteDyadicDouble N j).card = 2 * (discreteDyadicInterval N j).card := by
  rw [discreteDyadicDouble_def, card_discreteDyadicInterval]
  split_ifs with hN
  · subst hN; rw [Int.card_Icc]; omega
  · rw [Int.card_Icc]
    have hpow : (2 ^ N : ℤ) = 2 * (2 ^ (N - 1) : ℤ) := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
      rw [Nat.succ_sub_one, pow_succ]
      ring
    have hdiff :
        j * (2 ^ N : ℤ) + (2 ^ (N - 1) : ℤ) + 1 -
            ((j - 1) * (2 ^ N : ℤ) + 1 - (2 ^ (N - 1) : ℤ)) =
          ((2 * 2 ^ N : ℕ) : ℤ) := by
      push_cast
      linear_combination -hpow
    rw [hdiff, Int.toNat_natCast]

/-- Any discrete interval `I` intersecting `I_{N, j}` (`1 ≤ N`) with `2 * I.card ≤ 2 ^ N` is
contained in the doubled dyadic interval `2 I_{N, j}`. -/
theorem interval_subset_discreteDyadicDouble {I : Finset ℤ} {N : ℕ} {j : ℤ}
    (hI : IsDiscreteInterval I) (hne : (I ∩ discreteDyadicInterval N j).Nonempty)
    (hN : 1 ≤ N) (hcard : 2 * I.card ≤ 2 ^ N) :
    I ⊆ discreteDyadicDouble N j := by
  rcases isDiscreteInterval_iff.mp hI with ⟨a, b, hab, rfl⟩
  obtain ⟨x, hx⟩ := hne
  rw [Finset.mem_inter, Finset.mem_Icc, mem_discreteDyadicInterval] at hx
  have hcard_eq : ((Finset.Icc a b).card : ℤ) = b + 1 - a := by rw [Int.card_Icc]; omega
  have hpow : (2 ^ N : ℤ) = 2 * (2 ^ (N - 1) : ℤ) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
    rw [Nat.add_sub_cancel, pow_succ]
    ring
  have hcard_le : ((Finset.Icc a b).card : ℤ) ≤ (2 ^ (N - 1) : ℤ) := by
    have hcardZ : 2 * ((Finset.Icc a b).card : ℤ) ≤ (2 ^ N : ℤ) := by exact_mod_cast hcard
    linarith
  intro k hk
  rw [Finset.mem_Icc] at hk
  rw [mem_discreteDyadicDouble_of_pos hN]
  omega

/-! ### 2. Maximal Dyadic Calderón–Zygmund Stopping-Time Pairs -/

/-- A dyadic pair `u = (N, j) : ℕ × ℤ` is a maximal Calderón–Zygmund stopping-time pair for
`a : ℤ → ℝ` at exponent `α` and height `t` if `|I_{N, j}|^{α - 1} ∑_{I_{N, j}} |a| > t` and every
strictly larger dyadic interval `I_{M, j'}` containing `I_{N, j}` (`N < M`) has fractional average
at most `t`. -/
def IsCZDyadicPair (α : ℝ) (a : ℤ → ℝ) (t : ℝ) (u : ℕ × ℤ) : Prop :=
  t < ((discreteDyadicInterval u.1 u.2).card : ℝ) ^ (α - 1) *
      ∑ k ∈ discreteDyadicInterval u.1 u.2, |a k| ∧
    ∀ (M : ℕ) (j' : ℤ), u.1 < M →
      discreteDyadicInterval u.1 u.2 ⊆ discreteDyadicInterval M j' →
      ((discreteDyadicInterval M j').card : ℝ) ^ (α - 1) *
        ∑ k ∈ discreteDyadicInterval M j', |a k| ≤ t

theorem isCZDyadicPair_def (α : ℝ) (a : ℤ → ℝ) (t : ℝ) (u : ℕ × ℤ) :
    IsCZDyadicPair α a t u ↔
      t < ((discreteDyadicInterval u.1 u.2).card : ℝ) ^ (α - 1) *
          ∑ k ∈ discreteDyadicInterval u.1 u.2, |a k| ∧
        ∀ (M : ℕ) (j' : ℤ), u.1 < M →
          discreteDyadicInterval u.1 u.2 ⊆ discreteDyadicInterval M j' →
          ((discreteDyadicInterval M j').card : ℝ) ^ (α - 1) *
            ∑ k ∈ discreteDyadicInterval M j', |a k| ≤ t := by
  rfl

@[simp, grind =] theorem isCZDyadicPair_iff {α : ℝ} {a : ℤ → ℝ} {t : ℝ} {u : ℕ × ℤ} :
    IsCZDyadicPair α a t u ↔
      t < ((discreteDyadicInterval u.1 u.2).card : ℝ) ^ (α - 1) *
          ∑ k ∈ discreteDyadicInterval u.1 u.2, |a k| ∧
        ∀ (M : ℕ) (j' : ℤ), u.1 < M →
          discreteDyadicInterval u.1 u.2 ⊆ discreteDyadicInterval M j' →
          ((discreteDyadicInterval M j').card : ℝ) ^ (α - 1) *
            ∑ k ∈ discreteDyadicInterval M j', |a k| ≤ t := by
  rfl

/-- Non-tautology witness: the zero sequence has no Calderón–Zygmund stopping-time pairs at
nonnegative height `t ≥ 0`. -/
theorem not_isCZDyadicPair_zero {α t : ℝ} (ht : 0 ≤ t) (u : ℕ × ℤ) :
    ¬ IsCZDyadicPair α 0 t u := by
  intro hu
  rw [isCZDyadicPair_iff] at hu
  simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero, mul_zero] at hu
  linarith

/-- Non-vacuity witness: for `a = Pi.single 0 1` and `t = 1 / 2`, `(0, 0)` is a maximal
Calderón–Zygmund dyadic pair at `α = 0`. -/
theorem isCZDyadicPair_single_zero :
    IsCZDyadicPair 0 (Pi.single 0 1) (1 / 2) (0, 0) := by
  rw [isCZDyadicPair_iff]
  refine ⟨by simp [discreteDyadicInterval_zero]; norm_num, fun M j' hM _ ↦ ?_⟩
  have hsum_le : ∑ k ∈ discreteDyadicInterval M j', |(Pi.single (0 : ℤ) (1 : ℝ)) k| ≤ 1 := by
    by_cases h0 : (0 : ℤ) ∈ discreteDyadicInterval M j'
    · rw [Finset.sum_eq_single 0 (fun b _ hb ↦ by simp [hb]) (fun h ↦ absurd h0 h)]
      simp
    · rw [Finset.sum_eq_zero fun b hb ↦ by
        have hb0 : b ≠ 0 := fun h ↦ h0 (h ▸ hb)
        simp [hb0]]
      norm_num
  have hcard : (2 : ℝ) ≤ ((discreteDyadicInterval M j').card : ℝ) := by
    rw [card_discreteDyadicInterval]
    exact_mod_cast (calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) hM)
  have hinv : ((discreteDyadicInterval M j').card : ℝ) ^ (0 - 1 : ℝ) ≤ 1 / 2 := by
    rw [zero_sub, Real.rpow_neg_one, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hcard
  calc
    ((discreteDyadicInterval M j').card : ℝ) ^ (0 - 1 : ℝ) *
        ∑ k ∈ discreteDyadicInterval M j', |(Pi.single (0 : ℤ) (1 : ℝ)) k|
      ≤ (1 / 2 : ℝ) * 1 :=
        mul_le_mul hinv hsum_le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)
    _ = 1 / 2 := mul_one _

private lemma interval_frac_avg_le_rpow_sum_fin (α : ℝ) {p : ℝ} (hp : 1 ≤ p)
    {I : Finset ℤ} (hI : IsDiscreteInterval I) (a : ℤ → ℝ) :
    (I.card : ℝ) ^ (α - 1) * ∑ k ∈ I, |a k| ≤
      (I.card : ℝ) ^ (α - 1 / p) * (∑ k ∈ I, |a k| ^ p) ^ (1 / p) := by
  have hcard_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
  rcases eq_or_lt_of_le hp with rfl | hp1
  · simp only [div_one, Real.rpow_one, le_refl]
  · set q : ℝ := p / (p - 1)
    have hpq : p.HolderConjugate q := by
      rw [Real.holderConjugate_iff]
      refine ⟨hp1, ?_⟩
      have hpm1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp1.ne'
      dsimp only [q]; field_simp; ring
    have hinvq : 1 / q = 1 - 1 / p := by
      have h := hpq.inv_add_inv_eq_inv
      simp only [one_div] at h ⊢
      linarith
    have hholder :
        ∑ k ∈ I, |a k| ≤ (∑ k ∈ I, |a k| ^ p) ^ (1 / p) * (I.card : ℝ) ^ (1 - 1 / p) := by
      have h := Real.inner_le_Lp_mul_Lq_of_nonneg I hpq
        (fun k _ ↦ abs_nonneg (a k)) (fun _ _ ↦ zero_le_one)
      simpa only [mul_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul, hinvq] using h
    calc
      (I.card : ℝ) ^ (α - 1) * ∑ k ∈ I, |a k|
        ≤ (I.card : ℝ) ^ (α - 1) *
            ((∑ k ∈ I, |a k| ^ p) ^ (1 / p) * (I.card : ℝ) ^ (1 - 1 / p)) :=
          mul_le_mul_of_nonneg_left hholder (Real.rpow_nonneg hcard_pos.le _)
      _ = ((I.card : ℝ) ^ (α - 1) * (I.card : ℝ) ^ (1 - 1 / p)) *
            (∑ k ∈ I, |a k| ^ p) ^ (1 / p) := by ring
      _ = (I.card : ℝ) ^ (α - 1 / p) * (∑ k ∈ I, |a k| ^ p) ^ (1 / p) := by
          rw [← Real.rpow_add hcard_pos]; congr 2; ring

/-- Uniform large-scale decay of dyadic fractional averages: if `α < 1`, `1 ≤ p`, `α * p ≤ 1`,
`a ∈ ℓ^p(ℤ)`, and `0 < t`, then for all sufficiently large scales `N`, every dyadic interval
`I_{N, j}` has fractional average at most `t`. -/
theorem exists_dyadic_scale_le {α p : ℝ} (hα1 : α < 1) (hp : 1 ≤ p) (hαp : α * p ≤ 1)
    {a : ℤ → ℝ} (ha : Summable (fun k : ℤ ↦ |a k| ^ p)) {t : ℝ} (ht : 0 < t) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ j : ℤ,
      ((discreteDyadicInterval N j).card : ℝ) ^ (α - 1) *
        ∑ k ∈ discreteDyadicInterval N j, |a k| ≤ t := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hhalf_pos : 0 < t / 2 := half_pos ht
  have hε_pos : 0 < (t / 2) ^ p := Real.rpow_pos_of_pos hhalf_pos p
  obtain ⟨s, hs⟩ := Metric.tendsto_atTop.1 ha.hasSum ((t / 2) ^ p) hε_pos
  have hdist : ∑' k : ℤ, |a k| ^ p - ∑ k ∈ s, |a k| ^ p ≤ (t / 2) ^ p := by
    have h1 := hs s le_rfl
    rw [Real.dist_eq] at h1
    exact (le_abs_self _).trans (by rw [abs_sub_comm]; exact h1.le)
  let a_in : ℤ → ℝ := fun k ↦ if k ∈ s then a k else 0
  let a_out : ℤ → ℝ := fun k ↦ if k ∈ s then 0 else a k
  have h_out_le : ∀ k : ℤ, |a_out k| ^ p ≤ |a k| ^ p := fun k ↦ by
    dsimp only [a_out]
    split_ifs
    · rw [abs_zero, Real.zero_rpow hp0.ne']
      exact Real.rpow_nonneg (abs_nonneg _) p
    · exact le_rfl
  have h_in_sum : Summable (fun k : ℤ ↦ |a_in k| ^ p) :=
    summable_of_ne_finset_zero (s := s) fun k hk ↦ by
      simp [a_in, hk, Real.zero_rpow hp0.ne']
  have h_out_sum : Summable (fun k : ℤ ↦ |a_out k| ^ p) :=
    Summable.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (abs_nonneg _) p) h_out_le ha
  have h_split_p : ∀ k : ℤ, |a k| ^ p = |a_in k| ^ p + |a_out k| ^ p := fun k ↦ by
    dsimp only [a_in, a_out]
    split_ifs <;> simp [Real.zero_rpow hp0.ne']
  have h_tsum_split : ∑ k ∈ s, |a k| ^ p + ∑' k : ℤ, |a_out k| ^ p = ∑' k : ℤ, |a k| ^ p := by
    have hin_eq : ∑' k : ℤ, |a_in k| ^ p = ∑ k ∈ s, |a k| ^ p := by
      rw [tsum_eq_sum (s := s) fun k hk ↦ by simp [a_in, hk, Real.zero_rpow hp0.ne']]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [a_in, hk]
    rw [← hin_eq, ← h_in_sum.tsum_add h_out_sum]
    exact tsum_congr fun k ↦ (h_split_p k).symm
  have h_out_tsum : ∑' k : ℤ, |a_out k| ^ p ≤ (t / 2) ^ p := by linarith
  set S_in : ℝ := ∑ k ∈ s, |a k|
  have hr_pos : 0 < (2 : ℝ) ^ (α - 1) := Real.rpow_pos_of_pos zero_lt_two _
  have hr_lt : (2 : ℝ) ^ (α - 1) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hα1)
  have htend : Tendsto (fun N : ℕ ↦ ((2 : ℝ) ^ (α - 1)) ^ N * S_in) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt).mul_const S_in
  obtain ⟨N₀, hN₀⟩ := (htend.eventually_le_const hhalf_pos).exists_forall_of_atTop
  refine ⟨N₀, fun N hN j ↦ ?_⟩
  set I : Finset ℤ := discreteDyadicInterval N j
  have hI : IsDiscreteInterval I := isDiscreteInterval_discreteDyadicInterval N j
  have hsum_split : ∑ k ∈ I, |a k| = ∑ k ∈ I, |a_in k| + ∑ k ∈ I, |a_out k| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [a_in, a_out]
    split_ifs <;> simp
  have h_in_le_S : ∑ k ∈ I, |a_in k| ≤ S_in := by
    calc
      ∑ k ∈ I, |a_in k| ≤ ∑ k ∈ I ∪ s, |a_in k| :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          fun _ _ _ ↦ abs_nonneg _
      _ = ∑ k ∈ s, |a_in k| :=
        (Finset.sum_subset Finset.subset_union_right fun k _ hk ↦ by simp [a_in, hk]).symm
      _ = S_in := Finset.sum_congr rfl fun k hk ↦ by simp [a_in, hk]
  have hcard_pow_in : ((I.card : ℝ)) ^ (α - 1) = ((2 : ℝ) ^ (α - 1)) ^ N := by
    rw [card_discreteDyadicInterval, Nat.cast_pow, Nat.cast_ofNat,
      ← Real.rpow_natCast (2 : ℝ) N, ← Real.rpow_mul zero_le_two, mul_comm,
      Real.rpow_mul zero_le_two, Real.rpow_natCast]
  have h_in_bound : (I.card : ℝ) ^ (α - 1) * ∑ k ∈ I, |a_in k| ≤ t / 2 := by
    calc
      (I.card : ℝ) ^ (α - 1) * ∑ k ∈ I, |a_in k|
        ≤ (I.card : ℝ) ^ (α - 1) * S_in :=
          mul_le_mul_of_nonneg_left h_in_le_S (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = ((2 : ℝ) ^ (α - 1)) ^ N * S_in := by rw [hcard_pow_in]
      _ ≤ t / 2 := hN₀ N hN
  have hfin_out := interval_frac_avg_le_rpow_sum_fin α hp hI a_out
  have hcard1 : (1 : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hI.card_pos
  have hexp_le0 : α - 1 / p ≤ 0 := sub_nonpos.mpr ((le_div_iff₀ hp0).mpr hαp)
  have hpow_le1 : (I.card : ℝ) ^ (α - 1 / p) ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le hcard1 hexp_le0).trans_eq (Real.rpow_zero _)
  have hsum_out_le_tsum : ∑ k ∈ I, |a_out k| ^ p ≤ (t / 2) ^ p :=
    (h_out_sum.sum_le_tsum I fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) p).trans h_out_tsum
  have hrpow_out_le : (∑ k ∈ I, |a_out k| ^ p) ^ (1 / p) ≤ t / 2 := by
    calc
      (∑ k ∈ I, |a_out k| ^ p) ^ (1 / p) ≤ ((t / 2) ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
          hsum_out_le_tsum (one_div_nonneg.mpr hp0.le)
      _ = t / 2 := by rw [← Real.rpow_mul hhalf_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
  have h_out_bound : (I.card : ℝ) ^ (α - 1) * ∑ k ∈ I, |a_out k| ≤ t / 2 := by
    calc
      (I.card : ℝ) ^ (α - 1) * ∑ k ∈ I, |a_out k|
        ≤ (I.card : ℝ) ^ (α - 1 / p) * (∑ k ∈ I, |a_out k| ^ p) ^ (1 / p) := hfin_out
      _ ≤ 1 * (t / 2) :=
          mul_le_mul hpow_le1 hrpow_out_le
            (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _)
            zero_le_one
      _ = t / 2 := one_mul _
  calc
    (I.card : ℝ) ^ (α - 1) * ∑ k ∈ I, |a k|
      = (I.card : ℝ) ^ (α - 1) * ∑ k ∈ I, |a_in k| +
          (I.card : ℝ) ^ (α - 1) * ∑ k ∈ I, |a_out k| := by rw [hsum_split, mul_add]
    _ ≤ t / 2 + t / 2 := add_le_add h_in_bound h_out_bound
    _ = t := add_halves t

private lemma isCZDyadicPair_not_subset {α : ℝ} {a : ℤ → ℝ} {t : ℝ} {u₁ u₂ : ℕ × ℤ}
    (hu₁ : IsCZDyadicPair α a t u₁) (hu₂ : IsCZDyadicPair α a t u₂) (hne : u₁ ≠ u₂) :
    ¬ (discreteDyadicInterval u₁.1 u₁.2 ⊆ discreteDyadicInterval u₂.1 u₂.2) := by
  intro hsub
  have hcard := Finset.card_le_card hsub
  simp only [card_discreteDyadicInterval] at hcard
  have hle : u₁.1 ≤ u₂.1 := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hcard
  rcases eq_or_lt_of_le hle with heq | hlt
  · obtain ⟨x, hx⟩ := discreteDyadicInterval_nonempty u₁.1 u₁.2
    have h2eq : u₁.2 = u₂.2 := by
      by_contra h2ne
      exact Finset.disjoint_left.mp (heq ▸ discreteDyadicInterval_disjoint_of_ne h2ne) hx (hsub hx)
    exact hne (Prod.ext heq h2eq)
  · exact absurd ((isCZDyadicPair_iff.mp hu₁).2 u₂.1 u₂.2 hlt hsub)
      (not_le_of_gt (isCZDyadicPair_iff.mp hu₂).1)

/-- Distinct maximal Calderón–Zygmund stopping-time pairs have disjoint dyadic intervals. -/
theorem isCZDyadicPair_disjoint {α : ℝ} {a : ℤ → ℝ} {t : ℝ} {u₁ u₂ : ℕ × ℤ}
    (hu₁ : IsCZDyadicPair α a t u₁) (hu₂ : IsCZDyadicPair α a t u₂) (hne : u₁ ≠ u₂) :
    Disjoint (discreteDyadicInterval u₁.1 u₁.2) (discreteDyadicInterval u₂.1 u₂.2) := by
  rcases discreteDyadicInterval_nested_or_disjoint u₁.1 u₂.1 u₁.2 u₂.2 with hsub | hsub | hdisj
  · exact absurd hsub (isCZDyadicPair_not_subset hu₁ hu₂ hne)
  · exact absurd hsub (isCZDyadicPair_not_subset hu₂ hu₁ hne.symm)
  · exact hdisj

/-- Under `1 ≤ p`, `α * p ≤ 1`, `a ∈ ℓ^p(ℤ)`, and `0 < t`, there are only finitely many
maximal Calderón–Zygmund stopping-time pairs. -/
theorem finite_isCZDyadicPair {α p : ℝ} (hp : 1 ≤ p) (hαp : α * p ≤ 1)
    {a : ℤ → ℝ} (ha : Summable (fun k : ℤ ↦ |a k| ^ p)) {t : ℝ} (ht : 0 < t) :
    {u : ℕ × ℤ | IsCZDyadicPair α a t u}.Finite := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hαp_nonneg : α - 1 / p ≤ 0 := sub_nonpos.mpr ((le_div_iff₀ hp0).mpr hαp)
  have hpair_lb : ∀ u : ℕ × ℤ, IsCZDyadicPair α a t u →
      t ^ p ≤ ∑ k ∈ discreteDyadicInterval u.1 u.2, |a k| ^ p := by
    intro u hu
    have hfin := interval_frac_avg_le_rpow_sum_fin α hp
      (isDiscreteInterval_discreteDyadicInterval u.1 u.2) a
    have hcard1 : (1 : ℝ) ≤ ((discreteDyadicInterval u.1 u.2).card : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (isDiscreteInterval_discreteDyadicInterval u.1 u.2).card_pos
    have hpow1 : ((discreteDyadicInterval u.1 u.2).card : ℝ) ^ (α - 1 / p) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le hcard1 hαp_nonneg).trans_eq (Real.rpow_zero _)
    have ht_lt : t < (∑ k ∈ discreteDyadicInterval u.1 u.2, |a k| ^ p) ^ (1 / p) := by
      refine (isCZDyadicPair_iff.mp hu).1.trans_le (hfin.trans ?_)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow1
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
    have hrpow := Real.rpow_le_rpow ht.le ht_lt.le hp0.le
    rwa [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      one_div_mul_cancel hp0.ne', Real.rpow_one] at hrpow
  by_contra hinf
  have hinf' : {u : ℕ × ℤ | IsCZDyadicPair α a t u}.Infinite := hinf
  set K : ℕ := Nat.ceil ((∑' k : ℤ, |a k| ^ p) / t ^ p) + 1
  obtain ⟨F, hFsub, hFcard⟩ := hinf'.exists_subset_card_eq K
  have hFdisj : (F : Set (ℕ × ℤ)).PairwiseDisjoint (fun u ↦ discreteDyadicInterval u.1 u.2) :=
    fun u₁ hu₁ u₂ hu₂ hne ↦ isCZDyadicPair_disjoint (hFsub hu₁) (hFsub hu₂) hne
  have hsum_lb : (F.card : ℝ) * t ^ p ≤ ∑' k : ℤ, |a k| ^ p := by
    calc
      (F.card : ℝ) * t ^ p = ∑ _u ∈ F, t ^ p := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ F, ∑ k ∈ discreteDyadicInterval u.1 u.2, |a k| ^ p :=
        Finset.sum_le_sum fun u hu ↦ hpair_lb u (hFsub hu)
      _ = ∑ k ∈ F.biUnion (fun u ↦ discreteDyadicInterval u.1 u.2), |a k| ^ p := by
        rw [Finset.sum_biUnion hFdisj]
      _ ≤ ∑' k : ℤ, |a k| ^ p :=
        ha.sum_le_tsum _ fun k _ ↦ Real.rpow_nonneg (abs_nonneg (a k)) p
  have hFcardR : (F.card : ℝ) = (K : ℝ) := by exact_mod_cast hFcard
  have hK_le : (K : ℝ) ≤ (∑' k : ℤ, |a k| ^ p) / t ^ p :=
    (le_div_iff₀ (Real.rpow_pos_of_pos ht p)).mpr (hFcardR ▸ hsum_lb)
  have hK_gt : (∑' k : ℤ, |a k| ^ p) / t ^ p < (K : ℝ) := by
    have hceil : (∑' k : ℤ, |a k| ^ p) / t ^ p ≤
        (Nat.ceil ((∑' k : ℤ, |a k| ^ p) / t ^ p) : ℝ) := Nat.le_ceil _
    have hsucc : (Nat.ceil ((∑' k : ℤ, |a k| ^ p) / t ^ p) : ℝ) < (K : ℝ) := by
      exact_mod_cast Nat.lt_succ_self (Nat.ceil ((∑' k : ℤ, |a k| ^ p) / t ^ p))
    exact hceil.trans_lt hsucc
  linarith

/-- The finite set of maximal Calderón–Zygmund stopping-time dyadic pairs `(N, j) : ℕ × ℤ` at
exponent `α` and height `t` (empty if infinitely many pairs satisfy `IsCZDyadicPair α a t`). -/
noncomputable def czDyadicFinset (α : ℝ) (a : ℤ → ℝ) (t : ℝ) : Finset (ℕ × ℤ) :=
  @dite _ ({u : ℕ × ℤ | IsCZDyadicPair α a t u}.Finite) (Classical.propDecidable _)
    (fun h ↦ h.toFinset) (fun _ ↦ ∅)

theorem czDyadicFinset_def (α : ℝ) (a : ℤ → ℝ) (t : ℝ) :
    czDyadicFinset α a t =
      @dite _ ({u : ℕ × ℤ | IsCZDyadicPair α a t u}.Finite) (Classical.propDecidable _)
        (fun h ↦ h.toFinset) (fun _ ↦ ∅) := by rfl

theorem czDyadicFinset_eq_toFinset {α : ℝ} {a : ℤ → ℝ} {t : ℝ}
    (h : {u : ℕ × ℤ | IsCZDyadicPair α a t u}.Finite) :
    czDyadicFinset α a t = h.toFinset := by
  rw [czDyadicFinset_def]
  split_ifs
  rfl

theorem czDyadicFinset_eq_empty {α : ℝ} {a : ℤ → ℝ} {t : ℝ}
    (h : ¬ {u : ℕ × ℤ | IsCZDyadicPair α a t u}.Finite) :
    czDyadicFinset α a t = ∅ := by
  rw [czDyadicFinset_def]
  split_ifs
  rfl

theorem mem_czDyadicFinset_iff {α : ℝ} {a : ℤ → ℝ} {t : ℝ}
    (h : {u : ℕ × ℤ | IsCZDyadicPair α a t u}.Finite) {u : ℕ × ℤ} :
    u ∈ czDyadicFinset α a t ↔ IsCZDyadicPair α a t u := by
  rw [czDyadicFinset_eq_toFinset h, h.mem_toFinset]
  rfl

theorem mem_czDyadicFinset_iff_of_summable {α p : ℝ} (hp : 1 ≤ p)
    (hαp : α * p ≤ 1) {a : ℤ → ℝ} (ha : Summable (fun k : ℤ ↦ |a k| ^ p))
    {t : ℝ} (ht : 0 < t) {u : ℕ × ℤ} :
    u ∈ czDyadicFinset α a t ↔ IsCZDyadicPair α a t u :=
  mem_czDyadicFinset_iff (finite_isCZDyadicPair hp hαp ha ht)

/-- The dyadic intervals indexed by `czDyadicFinset α a t` are pairwise disjoint. -/
theorem pairwiseDisjoint_czDyadicFinset (α : ℝ) (a : ℤ → ℝ) (t : ℝ) :
    (czDyadicFinset α a t : Set (ℕ × ℤ)).PairwiseDisjoint
      (fun u ↦ discreteDyadicInterval u.1 u.2) := by
  by_cases hfin : {u : ℕ × ℤ | IsCZDyadicPair α a t u}.Finite
  · intro u₁ hu₁ u₂ hu₂ hne
    rw [Finset.mem_coe, mem_czDyadicFinset_iff hfin] at hu₁ hu₂
    exact isCZDyadicPair_disjoint hu₁ hu₂ hne
  · rw [czDyadicFinset_eq_empty hfin, Finset.coe_empty]
    exact Set.pairwiseDisjoint_empty

/-! ### 3. Discrete Calderón–Zygmund Decomposition -/

private def dyadicAncestorIndex (j : ℤ) : ℕ → ℤ
  | 0 => j
  | d + 1 => discreteDyadicParentIndex (dyadicAncestorIndex j d)

private lemma discreteDyadicInterval_subset_ancestor (N : ℕ) (j : ℤ) :
    ∀ d : ℕ, discreteDyadicInterval N j ⊆ discreteDyadicInterval (N + d) (dyadicAncestorIndex j d)
  | 0 => by simp [dyadicAncestorIndex]
  | d + 1 =>
    (discreteDyadicInterval_subset_ancestor N j d).trans
      (discreteDyadicInterval_subset_parent (N + d) (dyadicAncestorIndex j d))

/-- Every dyadic interval `I_{N, j}` whose fractional average strictly exceeds `t` is contained
in a maximal Calderón–Zygmund stopping-time dyadic interval `I_u` with
`u ∈ czDyadicFinset α a t` and `N ≤ u.1`. -/
theorem exists_isCZDyadicPair_superset {α p : ℝ} (hα1 : α < 1) (hp : 1 ≤ p)
    (hαp : α * p ≤ 1) {a : ℤ → ℝ} (ha : Summable (fun k : ℤ ↦ |a k| ^ p))
    {t : ℝ} (ht : 0 < t) {N : ℕ} {j : ℤ}
    (hN : t < ((discreteDyadicInterval N j).card : ℝ) ^ (α - 1) *
      ∑ k ∈ discreteDyadicInterval N j, |a k|) :
    ∃ u ∈ czDyadicFinset α a t,
      N ≤ u.1 ∧ discreteDyadicInterval N j ⊆ discreteDyadicInterval u.1 u.2 := by
  obtain ⟨N₀, hN₀⟩ := exists_dyadic_scale_le hα1 hp hαp ha ht
  have hlt_N₀ : N < N₀ := by
    by_contra hge
    exact absurd (hN₀ N (le_of_not_gt hge) j) (not_le_of_gt hN)
  let S : Finset ℕ := (Finset.range (N₀ - N + 1)).filter fun d ↦
    t < ((discreteDyadicInterval (N + d) (dyadicAncestorIndex j d)).card : ℝ) ^ (α - 1) *
      ∑ k ∈ discreteDyadicInterval (N + d) (dyadicAncestorIndex j d), |a k|
  have h0S : 0 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by simpa [dyadicAncestorIndex] using hN⟩
  obtain ⟨dmax, hdmaxS, hdmax⟩ := Finset.exists_max_image S id ⟨0, h0S⟩
  rw [Finset.mem_filter, Finset.mem_range] at hdmaxS
  refine ⟨(N + dmax, dyadicAncestorIndex j dmax), ?_, Nat.le_add_right N dmax,
    discreteDyadicInterval_subset_ancestor N j dmax⟩
  rw [mem_czDyadicFinset_iff_of_summable hp hαp ha ht, isCZDyadicPair_iff]
  refine ⟨hdmaxS.2, fun M j' hM hsub ↦ ?_⟩
  by_cases hMN₀ : N₀ ≤ M
  · exact hN₀ M hMN₀ j'
  · obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le (by omega : N ≤ M)
    have hj'_eq : j' = dyadicAncestorIndex j d' := by
      have hsub1 := discreteDyadicInterval_subset_ancestor N j d'
      have hsub2 := (discreteDyadicInterval_subset_ancestor N j dmax).trans hsub
      obtain ⟨x, hx⟩ := discreteDyadicInterval_nonempty N j
      by_contra hne
      exact Finset.disjoint_left.mp (discreteDyadicInterval_disjoint_of_ne hne)
        (hsub2 hx) (hsub1 hx)
    rw [hj'_eq]
    by_contra hgt
    rw [not_le] at hgt
    have hd'le : d' ≤ dmax := hdmax d'
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hgt⟩)
    dsimp only at hM
    omega

/-- Bounds on the fractional averages of intervals in `czDyadicFinset α a t`, giving both the
sharp upper bound `2 ^ (1 - α) * t` and `2 * t`. -/
theorem calderon_zygmund_seq_bounds {α p : ℝ} (hα : 0 ≤ α) (hp : 1 ≤ p) (hαp : α * p ≤ 1)
    {a : ℤ → ℝ} (ha : Summable (fun k : ℤ ↦ |a k| ^ p)) {t : ℝ} (ht : 0 < t)
    {u : ℕ × ℤ} (hu : u ∈ czDyadicFinset α a t) :
    t < ((discreteDyadicInterval u.1 u.2).card : ℝ) ^ (α - 1) *
        ∑ k ∈ discreteDyadicInterval u.1 u.2, |a k| ∧
      ((discreteDyadicInterval u.1 u.2).card : ℝ) ^ (α - 1) *
        ∑ k ∈ discreteDyadicInterval u.1 u.2, |a k| ≤ 2 ^ (1 - α) * t ∧
      ((discreteDyadicInterval u.1 u.2).card : ℝ) ^ (α - 1) *
        ∑ k ∈ discreteDyadicInterval u.1 u.2, |a k| ≤ 2 * t := by
  rw [mem_czDyadicFinset_iff_of_summable hp hαp ha ht, isCZDyadicPair_iff] at hu
  have hparent := hu.2 (u.1 + 1) (discreteDyadicParentIndex u.2) (Nat.lt_succ_self u.1)
    (discreteDyadicInterval_subset_parent u.1 u.2)
  have hsum_le :
      ∑ k ∈ discreteDyadicInterval u.1 u.2, |a k| ≤
        ∑ k ∈ discreteDyadicInterval (u.1 + 1) (discreteDyadicParentIndex u.2), |a k| :=
    Finset.sum_le_sum_of_subset_of_nonneg (discreteDyadicInterval_subset_parent u.1 u.2)
      fun _ _ _ ↦ abs_nonneg _
  have hcard_eq :
      ((discreteDyadicInterval (u.1 + 1) (discreteDyadicParentIndex u.2)).card : ℝ) =
        2 * ((discreteDyadicInterval u.1 u.2).card : ℝ) := by
    simp only [card_discreteDyadicInterval, pow_succ', Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hcard_pos : (0 : ℝ) < ((discreteDyadicInterval u.1 u.2).card : ℝ) :=
    Nat.cast_pos.mpr (isDiscreteInterval_discreteDyadicInterval u.1 u.2).card_pos
  have hpow_eq :
      ((discreteDyadicInterval (u.1 + 1) (discreteDyadicParentIndex u.2)).card : ℝ) ^ (α - 1) =
        (2 : ℝ) ^ (α - 1) * ((discreteDyadicInterval u.1 u.2).card : ℝ) ^ (α - 1) := by
    rw [hcard_eq, Real.mul_rpow zero_le_two hcard_pos.le]
  have hinv : (2 : ℝ) ^ (1 - α) * (2 : ℝ) ^ (α - 1) = 1 := by
    rw [← Real.rpow_add zero_lt_two, show (1 - α) + (α - 1) = 0 by ring, Real.rpow_zero]
  have hsharp :
      ((discreteDyadicInterval u.1 u.2).card : ℝ) ^ (α - 1) *
          ∑ k ∈ discreteDyadicInterval u.1 u.2, |a k| ≤ (2 : ℝ) ^ (1 - α) * t := by
    calc
      ((discreteDyadicInterval u.1 u.2).card : ℝ) ^ (α - 1) *
          ∑ k ∈ discreteDyadicInterval u.1 u.2, |a k|
        ≤ ((discreteDyadicInterval u.1 u.2).card : ℝ) ^ (α - 1) *
            ∑ k ∈ discreteDyadicInterval (u.1 + 1) (discreteDyadicParentIndex u.2), |a k| :=
          mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg hcard_pos.le _)
      _ = (2 : ℝ) ^ (1 - α) *
            (((discreteDyadicInterval (u.1 + 1) (discreteDyadicParentIndex u.2)).card : ℝ) ^
              (α - 1) *
              ∑ k ∈ discreteDyadicInterval (u.1 + 1) (discreteDyadicParentIndex u.2), |a k|) := by
          rw [hpow_eq, ← mul_assoc, ← mul_assoc, hinv, one_mul]
      _ ≤ (2 : ℝ) ^ (1 - α) * t :=
          mul_le_mul_of_nonneg_left hparent (Real.rpow_nonneg zero_le_two _)
  have h2le : (2 : ℝ) ^ (1 - α) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq (Real.rpow_one 2)
  exact ⟨hu.1, hsharp, hsharp.trans (mul_le_mul_of_nonneg_right h2le ht.le)⟩

/-- Outside the union of the stopping-time dyadic intervals `czDyadicFinset α a t`, every entry
satisfies `|a n| ≤ t`. -/
theorem calderon_zygmund_seq_le_of_notMem {α p : ℝ} (hα1 : α < 1) (hp : 1 ≤ p)
    (hαp : α * p ≤ 1) {a : ℤ → ℝ} (ha : Summable (fun k : ℤ ↦ |a k| ^ p))
    {t : ℝ} (ht : 0 < t) {n : ℤ}
    (hn : ∀ u ∈ czDyadicFinset α a t, n ∉ discreteDyadicInterval u.1 u.2) :
    |a n| ≤ t := by
  by_contra hgt
  rw [not_le] at hgt
  have h0 :
      t < ((discreteDyadicInterval 0 n).card : ℝ) ^ (α - 1) *
        ∑ k ∈ discreteDyadicInterval 0 n, |a k| := by
    simpa [discreteDyadicInterval_zero] using hgt
  obtain ⟨u, hu, -, hsub⟩ := exists_isCZDyadicPair_superset hα1 hp hαp ha ht h0
  exact hn u hu (hsub (by simp [discreteDyadicInterval_zero]))

/-- Monotonicity of the Calderón–Zygmund decomposition in the height parameter: for `0 < t₂ < t₁`,
every stopping-time interval at height `t₁` is contained in one at height `t₂`. -/
theorem calderon_zygmund_seq_mono {α p : ℝ} (hα1 : α < 1) (hp : 1 ≤ p) (hαp : α * p ≤ 1)
    {a : ℤ → ℝ} (ha : Summable (fun k : ℤ ↦ |a k| ^ p)) {t₁ t₂ : ℝ}
    (ht₂ : 0 < t₂) (ht : t₂ < t₁) {u : ℕ × ℤ} (hu : u ∈ czDyadicFinset α a t₁) :
    ∃ v ∈ czDyadicFinset α a t₂,
      discreteDyadicInterval u.1 u.2 ⊆ discreteDyadicInterval v.1 v.2 := by
  rw [mem_czDyadicFinset_iff_of_summable hp hαp ha (ht₂.trans ht), isCZDyadicPair_iff] at hu
  obtain ⟨v, hv, -, hsub⟩ := exists_isCZDyadicPair_superset hα1 hp hαp ha ht₂ (ht.trans hu.1)
  exact ⟨v, hv, hsub⟩

/-- Discrete fractional Calderón–Zygmund decomposition for `a ∈ ℓ^p(ℤ)` with `0 ≤ α < 1`,
`1 ≤ p`, `α * p ≤ 1`, and `t > 0`: pairwise disjointness of `czDyadicFinset α a t`, two-sided
fractional average bounds with sharp upper constant `2 ^ (1 - α) * t ≤ 2 * t`, pointwise
domination `|a n| ≤ t` off the union, and nested monotonicity in the height parameter. -/
theorem calderon_zygmund_seq {α p : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hp : 1 ≤ p)
    (hαp : α * p ≤ 1) {a : ℤ → ℝ} (ha : Summable (fun k : ℤ ↦ |a k| ^ p)) {t : ℝ}
    (ht : 0 < t) :
    (czDyadicFinset α a t : Set (ℕ × ℤ)).PairwiseDisjoint
        (fun u ↦ discreteDyadicInterval u.1 u.2) ∧
      (∀ u ∈ czDyadicFinset α a t,
        t < ((discreteDyadicInterval u.1 u.2).card : ℝ) ^ (α - 1) *
            ∑ k ∈ discreteDyadicInterval u.1 u.2, |a k| ∧
          ((discreteDyadicInterval u.1 u.2).card : ℝ) ^ (α - 1) *
            ∑ k ∈ discreteDyadicInterval u.1 u.2, |a k| ≤ 2 ^ (1 - α) * t ∧
          ((discreteDyadicInterval u.1 u.2).card : ℝ) ^ (α - 1) *
            ∑ k ∈ discreteDyadicInterval u.1 u.2, |a k| ≤ 2 * t) ∧
      (∀ n : ℤ, (∀ u ∈ czDyadicFinset α a t, n ∉ discreteDyadicInterval u.1 u.2) →
        |a n| ≤ t) ∧
      (∀ t₁ t₂ : ℝ, 0 < t₂ → t₂ < t₁ → ∀ u ∈ czDyadicFinset α a t₁,
        ∃ v ∈ czDyadicFinset α a t₂,
          discreteDyadicInterval u.1 u.2 ⊆ discreteDyadicInterval v.1 v.2) :=
  ⟨pairwiseDisjoint_czDyadicFinset α a t,
    fun _ hu ↦ calderon_zygmund_seq_bounds hα hp hαp ha ht hu,
    fun _ hn ↦ calderon_zygmund_seq_le_of_notMem hα1 hp hαp ha ht hn,
    fun _ _ ht₂ ht _ hu ↦ calderon_zygmund_seq_mono hα1 hp hαp ha ht₂ ht hu⟩

/-! ### 4. Weak-Type Covering and `(1, 1 / (1 - α))` Cardinality Bound -/

/-- Superlevel covering theorem for the uncentered discrete fractional maximal operator `M_α`
(`ℝ≥0∞`-valued): if `0 ≤ α < 1`, `1 ≤ p`, `α * p ≤ 1`, `a ∈ ℓ^p(ℤ)`, and `0 < t`, then
`{n ∈ ℤ | M_α a(n) > 9t}` is covered by the doubled dyadic intervals `2 I_u` for
`u ∈ czDyadicFinset α a t`. -/
theorem calderon_zygmund_weak_cov {α p : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hp : 1 ≤ p)
    (hαp : α * p ≤ 1) {a : ℤ → ℝ} (ha : Summable (fun k : ℤ ↦ |a k| ^ p)) {t : ℝ}
    (ht : 0 < t) :
    ∀ n : ℤ, ENNReal.ofReal (9 * t) < discreteFracMaximalENorm α a n →
      ∃ u ∈ czDyadicFinset α a t, n ∈ discreteDyadicDouble u.1 u.2 := by
  intro n hn_lt
  rw [lt_discreteFracMaximalENorm_iff] at hn_lt
  obtain ⟨I, hI, hnI, hI_lt⟩ := hn_lt
  have havg_gt : 9 * t < (I.card : ℝ) ^ (α - 1) * ∑ k ∈ I, |a k| :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg (by norm_num) ht.le)).mp hI_lt
  set L : ℕ := I.card
  have hL_pos : 1 ≤ L := hI.card_pos
  set m : ℕ := Nat.log 2 (2 * L - 1)
  have hm_lt : 2 ^ m < 2 * L := by
    have hle : 2 ^ m ≤ 2 * L - 1 := Nat.pow_log_le_self 2 (by omega)
    omega
  have hm_ge : L ≤ 2 ^ m := by
    have hlt : 2 * L - 1 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (2 * L - 1)
    rw [pow_succ'] at hlt
    omega
  rcases isDiscreteInterval_iff.mp hI with ⟨x, y, hxy, hI_eq⟩
  set j₀ : ℤ := discreteDyadicIndex m x
  have hx_mem : x ∈ discreteDyadicInterval m j₀ := mem_discreteDyadicInterval_self m x
  rw [mem_discreteDyadicInterval] at hx_mem
  have hI_card_eq : (y + 1 - x : ℤ) = (L : ℤ) := by
    have h1 : (L : ℤ) = ((Finset.Icc x y).card : ℤ) := by dsimp only [L]; rw [hI_eq]
    rw [h1, Int.card_Icc]; omega
  have hI_sub : I ⊆ discreteDyadicInterval m j₀ ∪ discreteDyadicInterval m (j₀ + 1) := by
    intro k hk
    rw [hI_eq, Finset.mem_Icc] at hk
    rw [Finset.mem_union, mem_discreteDyadicInterval, mem_discreteDyadicInterval]
    have hLm : (L : ℤ) ≤ (2 ^ m : ℤ) := by exact_mod_cast hm_ge
    by_cases hmid : k ≤ j₀ * (2 ^ m : ℤ)
    · exact Or.inl ⟨by omega, hmid⟩
    · have hmul : (j₀ + 1) * (2 ^ m : ℤ) = j₀ * (2 ^ m : ℤ) + (2 ^ m : ℤ) := by ring
      exact Or.inr ⟨by nlinarith, by omega⟩
  have hsum_split :
      ∑ k ∈ I, |a k| ≤
        ∑ k ∈ I ∩ discreteDyadicInterval m j₀, |a k| +
          ∑ k ∈ I ∩ discreteDyadicInterval m (j₀ + 1), |a k| := by
    have hdisj : Disjoint (I ∩ discreteDyadicInterval m j₀)
        (I ∩ discreteDyadicInterval m (j₀ + 1)) :=
      Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right
          (discreteDyadicInterval_disjoint_of_ne (by omega)))
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun _ _ _ ↦ abs_nonneg _)
    rw [Finset.mem_union, Finset.mem_inter, Finset.mem_inter]
    rcases Finset.mem_union.mp (hI_sub hk) with h0 | h1
    · exact Or.inl ⟨hk, h0⟩
    · exact Or.inr ⟨hk, h1⟩
  obtain ⟨j₁, hj₁⟩ : ∃ j₁ : ℤ,
      (1 / 2 : ℝ) * ∑ k ∈ I, |a k| ≤ ∑ k ∈ I ∩ discreteDyadicInterval m j₁, |a k| := by
    by_cases h0 : (1 / 2 : ℝ) * ∑ k ∈ I, |a k| ≤ ∑ k ∈ I ∩ discreteDyadicInterval m j₀, |a k|
    · exact ⟨j₀, h0⟩
    · exact ⟨j₀ + 1, by linarith⟩
  have hsumI_pos : 0 < ∑ k ∈ I, |a k| := by
    have hL_posR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
    have hpow_pos : (0 : ℝ) < (L : ℝ) ^ (α - 1) := Real.rpow_pos_of_pos hL_posR _
    nlinarith
  have hne₁ : (I ∩ discreteDyadicInterval m j₁).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hj₁
    linarith
  set j' : ℤ := discreteDyadicParentIndex j₁
  have hsub_parent : discreteDyadicInterval m j₁ ⊆ discreteDyadicInterval (m + 1) j' :=
    discreteDyadicInterval_subset_parent m j₁
  have hne' : (I ∩ discreteDyadicInterval (m + 1) j').Nonempty := by
    obtain ⟨w, hw⟩ := hne₁
    exact ⟨w, Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp hw).1, hsub_parent (Finset.mem_inter.mp hw).2⟩⟩
  have hsum_parent :
      (1 / 2 : ℝ) * ∑ k ∈ I, |a k| ≤ ∑ k ∈ discreteDyadicInterval (m + 1) j', |a k| :=
    hj₁.trans ((Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      fun _ _ _ ↦ abs_nonneg _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_parent fun _ _ _ ↦ abs_nonneg _))
  have hcard_lt : ((discreteDyadicInterval (m + 1) j').card : ℝ) < 4 * (L : ℝ) := by
    rw [card_discreteDyadicInterval, pow_succ']
    exact_mod_cast (by omega : 2 * 2 ^ m < 4 * L)
  have hcard_pos : (0 : ℝ) < ((discreteDyadicInterval (m + 1) j').card : ℝ) :=
    Nat.cast_pos.mpr (isDiscreteInterval_discreteDyadicInterval (m + 1) j').card_pos
  have hpow_gt : (4 * (L : ℝ)) ^ (α - 1) <
      ((discreteDyadicInterval (m + 1) j').card : ℝ) ^ (α - 1) :=
    Real.rpow_lt_rpow_of_neg hcard_pos hcard_lt (sub_neg.mpr hα1)
  have h4pow : (1 / 4 : ℝ) ≤ (4 : ℝ) ^ (α - 1) := by
    rw [show (1 / 4 : ℝ) = (4 : ℝ) ^ (-1 : ℝ) by norm_num]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hparent_gt :
      t < ((discreteDyadicInterval (m + 1) j').card : ℝ) ^ (α - 1) *
        ∑ k ∈ discreteDyadicInterval (m + 1) j', |a k| := by
    have hL_posR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
    calc
      t < (1 / 4 : ℝ) * (1 / 2 : ℝ) * (9 * t) := by linarith
      _ ≤ (4 : ℝ) ^ (α - 1) * (1 / 2 : ℝ) * (9 * t) := by gcongr
      _ < (4 : ℝ) ^ (α - 1) * (1 / 2 : ℝ) * ((L : ℝ) ^ (α - 1) * ∑ k ∈ I, |a k|) :=
          mul_lt_mul_of_pos_left havg_gt (by positivity)
      _ = (4 * (L : ℝ)) ^ (α - 1) * ((1 / 2 : ℝ) * ∑ k ∈ I, |a k|) := by
          rw [Real.mul_rpow (by norm_num) hL_posR.le]; ring
      _ ≤ ((discreteDyadicInterval (m + 1) j').card : ℝ) ^ (α - 1) *
            ((1 / 2 : ℝ) * ∑ k ∈ I, |a k|) :=
          mul_le_mul_of_nonneg_right hpow_gt.le (mul_nonneg (by norm_num) hsumI_pos.le)
      _ ≤ ((discreteDyadicInterval (m + 1) j').card : ℝ) ^ (α - 1) *
            ∑ k ∈ discreteDyadicInterval (m + 1) j', |a k| :=
          mul_le_mul_of_nonneg_left hsum_parent (Real.rpow_nonneg hcard_pos.le _)
  obtain ⟨u, hu_mem, hm1_le, hsub_u⟩ :=
    exists_isCZDyadicPair_superset hα1 hp hαp ha ht hparent_gt
  refine ⟨u, hu_mem, ?_⟩
  obtain ⟨w, hw⟩ := hne'
  have hne_u : (I ∩ discreteDyadicInterval u.1 u.2).Nonempty :=
    ⟨w, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, hsub_u (Finset.mem_inter.mp hw).2⟩⟩
  have h2L : 2 * I.card ≤ 2 ^ (m + 1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 hm_ge
  exact interval_subset_discreteDyadicDouble hI hne_u (by omega)
    (h2L.trans (Nat.pow_le_pow_right (by omega) hm1_le)) hnI

/-- Real-valued superlevel covering theorem for the uncentered discrete fractional maximal operator
`M_α`: for `0 ≤ α < 1`, `1 ≤ p`, `α * p ≤ 1`, `a ∈ ℓ^p(ℤ)`, and `0 < t`,
`{n ∈ ℤ | M_α a(n) > 9t} ⊆ ⋃ u ∈ czDyadicFinset α a t, 2 I_u`. -/
theorem calderon_zygmund_weak_cov_real {α p : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hp : 1 ≤ p)
    (hαp : α * p ≤ 1) {a : ℤ → ℝ} (ha : Summable (fun k : ℤ ↦ |a k| ^ p))
    {t : ℝ} (ht : 0 < t) :
    ∀ n : ℤ, 9 * t < discreteFracMaximal α a n →
      ∃ u ∈ czDyadicFinset α a t, n ∈ discreteDyadicDouble u.1 u.2 := by
  intro n hn
  have hfin : discreteFracMaximalENorm α a n < ⊤ :=
    discreteFracMaximalENorm_lt_top_of_summable_rpow hp hαp ha n
  have hlt : ENNReal.ofReal (9 * t) < discreteFracMaximalENorm α a n := by
    rw [← ENNReal.ofReal_toReal hfin.ne, ← discreteFracMaximal_def]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hn
  exact calderon_zygmund_weak_cov hα hα1 hp hαp ha ht n hlt

private lemma sum_rpow_le_sum_rpow_of_one_le {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {r : ℝ} (hr : 1 ≤ r) :
    ∑ i ∈ s, f i ^ r ≤ (∑ i ∈ s, f i) ^ r := by
  set S : ℝ := ∑ i ∈ s, f i
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg hf
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
  · have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
    have hzero : ∀ i ∈ s, f i = 0 := fun i hi ↦
      le_antisymm (hS0 ▸ Finset.single_le_sum hf hi) (hf i hi)
    rw [← hS0, Real.zero_rpow hr0]
    exact (Finset.sum_eq_zero fun i hi ↦ by rw [hzero i hi, Real.zero_rpow hr0]).le
  · have hdiv_le : ∑ i ∈ s, (f i / S) ^ r ≤ 1 := by
      calc
        ∑ i ∈ s, (f i / S) ^ r ≤ ∑ i ∈ s, f i / S := Finset.sum_le_sum fun i hi ↦
          Real.rpow_le_self_of_le_one (div_nonneg (hf i hi) hS_pos.le)
            ((div_le_one hS_pos).mpr (Finset.single_le_sum hf hi)) hr
        _ = (∑ i ∈ s, f i) / S := (Finset.sum_div _ _ _).symm
        _ = 1 := div_self hS_pos.ne'
    have hSr_pos : 0 < S ^ r := Real.rpow_pos_of_pos hS_pos r
    calc
      ∑ i ∈ s, f i ^ r = S ^ r * ∑ i ∈ s, (f i / S) ^ r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Real.div_rpow (hf i hi) hS_pos.le, mul_div_cancel₀ _ hSr_pos.ne']
      _ ≤ S ^ r * 1 := mul_le_mul_of_nonneg_left hdiv_le hSr_pos.le
      _ = S ^ r := mul_one _

/-- Weak `(1, 1 / (1 - α))` cardinality estimate for the uncentered discrete fractional
Hardy–Littlewood maximal operator `M_α` on `ℓ^1(ℤ)`: for `0 ≤ α < 1`, `a ∈ ℓ^1(ℤ)`, and `t > 0`,
the superlevel set `{n ∈ ℤ | 9t < M_α a(n)}` is finite with cardinality at most
`2 * ((∑_{k ∈ ℤ} |a(k)|) / t) ^ (1 / (1 - α))`. -/
theorem discreteFracMaximal_weak_one_cov_card {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {a : ℤ → ℝ} (ha : Summable (fun k : ℤ ↦ |a k|)) {t : ℝ} (ht : 0 < t) :
    {n : ℤ | 9 * t < discreteFracMaximal α a n}.Finite ∧
      (({n : ℤ | 9 * t < discreteFracMaximal α a n}).ncard : ℝ) ≤
        2 * ((∑' k : ℤ, |a k|) / t) ^ (1 / (1 - α)) := by
  have ha1 : Summable (fun k : ℤ ↦ |a k| ^ (1 : ℝ)) := by simpa only [Real.rpow_one] using ha
  have hαp : α * 1 ≤ 1 := by linarith
  set U : Finset ℤ := (czDyadicFinset α a t).biUnion fun u ↦ discreteDyadicDouble u.1 u.2
  have hsub : {n : ℤ | 9 * t < discreteFracMaximal α a n} ⊆ (U : Set ℤ) := by
    intro n hn
    rw [Set.mem_ofPred_eq] at hn
    obtain ⟨u, hu, hnu⟩ := calderon_zygmund_weak_cov_real hα0 hα1 le_rfl hαp ha1 ht n hn
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨u, hu, hnu⟩)
  refine ⟨U.finite_toSet.subset hsub, ?_⟩
  have hncard_le : ({n : ℤ | 9 * t < discreteFracMaximal α a n}).ncard ≤ U.card :=
    (Set.ncard_le_ncard hsub U.finite_toSet).trans_eq (Set.ncard_coe_finset U)
  have hU_card :
      (U.card : ℝ) ≤
        2 * ∑ u ∈ czDyadicFinset α a t, ((discreteDyadicInterval u.1 u.2).card : ℝ) := by
    have hnat :
        U.card ≤ 2 * ∑ u ∈ czDyadicFinset α a t, (discreteDyadicInterval u.1 u.2).card := by
      calc
        U.card ≤ ∑ u ∈ czDyadicFinset α a t, (discreteDyadicDouble u.1 u.2).card :=
          Finset.card_biUnion_le
        _ = ∑ u ∈ czDyadicFinset α a t, 2 * (discreteDyadicInterval u.1 u.2).card :=
          Finset.sum_congr rfl fun u _ ↦ card_discreteDyadicDouble u.1 u.2
        _ = 2 * ∑ u ∈ czDyadicFinset α a t, (discreteDyadicInterval u.1 u.2).card :=
          (Finset.mul_sum _ _ _).symm
    exact_mod_cast hnat
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hexp_ge : 1 ≤ 1 / (1 - α) := (one_le_div h1α_pos).mpr (by linarith)
  have hcard_u : ∀ u ∈ czDyadicFinset α a t,
      ((discreteDyadicInterval u.1 u.2).card : ℝ) ≤
        ((∑ k ∈ discreteDyadicInterval u.1 u.2, |a k|) / t) ^ (1 / (1 - α)) := by
    intro u hu
    have hlt := (calderon_zygmund_seq_bounds hα0 le_rfl hαp ha1 ht hu).1
    have hcard_pos : (0 : ℝ) < ((discreteDyadicInterval u.1 u.2).card : ℝ) :=
      Nat.cast_pos.mpr (isDiscreteInterval_discreteDyadicInterval u.1 u.2).card_pos
    have hinv :
        ((discreteDyadicInterval u.1 u.2).card : ℝ) ^ (1 - α) <
          (∑ k ∈ discreteDyadicInterval u.1 u.2, |a k|) / t := by
      rw [lt_div_iff₀ ht]
      calc
        ((discreteDyadicInterval u.1 u.2).card : ℝ) ^ (1 - α) * t
          < ((discreteDyadicInterval u.1 u.2).card : ℝ) ^ (1 - α) *
              (((discreteDyadicInterval u.1 u.2).card : ℝ) ^ (α - 1) *
                ∑ k ∈ discreteDyadicInterval u.1 u.2, |a k|) :=
            mul_lt_mul_of_pos_left hlt (Real.rpow_pos_of_pos hcard_pos _)
        _ = ∑ k ∈ discreteDyadicInterval u.1 u.2, |a k| := by
            rw [← mul_assoc, ← Real.rpow_add hcard_pos, show (1 - α) + (α - 1) = 0 by ring,
              Real.rpow_zero, one_mul]
    have hrpow :=
      Real.rpow_le_rpow (Real.rpow_nonneg hcard_pos.le _) hinv.le (one_div_nonneg.mpr h1α_pos.le)
    rwa [← Real.rpow_mul hcard_pos.le, mul_one_div_cancel h1α_pos.ne', Real.rpow_one] at hrpow
  have hsum_card :
      ∑ u ∈ czDyadicFinset α a t, ((discreteDyadicInterval u.1 u.2).card : ℝ) ≤
        ((∑' k : ℤ, |a k|) / t) ^ (1 / (1 - α)) := by
    have hsum_disj :
        ∑ u ∈ czDyadicFinset α a t, (∑ k ∈ discreteDyadicInterval u.1 u.2, |a k|) / t ≤
          (∑' k : ℤ, |a k|) / t := by
      rw [← Finset.sum_div, ← Finset.sum_biUnion (pairwiseDisjoint_czDyadicFinset α a t)]
      exact div_le_div_of_nonneg_right (ha.sum_le_tsum _ fun k _ ↦ abs_nonneg (a k)) ht.le
    calc
      ∑ u ∈ czDyadicFinset α a t, ((discreteDyadicInterval u.1 u.2).card : ℝ)
        ≤ ∑ u ∈ czDyadicFinset α a t,
            ((∑ k ∈ discreteDyadicInterval u.1 u.2, |a k|) / t) ^ (1 / (1 - α)) :=
          Finset.sum_le_sum hcard_u
      _ ≤ (∑ u ∈ czDyadicFinset α a t,
            (∑ k ∈ discreteDyadicInterval u.1 u.2, |a k|) / t) ^ (1 / (1 - α)) :=
          sum_rpow_le_sum_rpow_of_one_le (czDyadicFinset α a t)
            (fun u _ ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) ht.le) hexp_ge
      _ ≤ ((∑' k : ℤ, |a k|) / t) ^ (1 / (1 - α)) :=
          Real.rpow_le_rpow
            (Finset.sum_nonneg fun _ _ ↦
              div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) ht.le)
            hsum_disj (one_div_nonneg.mpr h1α_pos.le)
  have hncardR :
      (({n : ℤ | 9 * t < discreteFracMaximal α a n}).ncard : ℝ) ≤ (U.card : ℝ) := by
    exact_mod_cast hncard_le
  exact hncardR.trans (hU_card.trans (mul_le_mul_of_nonneg_left hsum_card zero_le_two))

end Papers.arxiv_2204_04331

