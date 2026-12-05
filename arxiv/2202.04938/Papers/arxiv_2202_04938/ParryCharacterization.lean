module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Émilie Charlier, Célia Cisternino, Manon
   Stipulanti, "A full characterization of Bertrand numeration systems", arXiv:2202.04938,
   https://arxiv.org/abs/2202.04938. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_04938.BetaExpansion
public import Papers.arxiv_2202_04938.PositionalSystem
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Parry's Characterization of $d_\beta(1)$ and Order Bridges

Bridges the finite and infinite lexicographic orders and shifts of `PositionalSystem` and
`BetaExpansion`, establishes strict monotonicity and injectivity of $\beta \mapsto d_\beta(1)$ and
$\beta \mapsto d_\beta^*(1)$ on $(1, \infty)$, and proves Parry's existence and uniqueness theorem
characterizing the sequences $d_\beta(1)$ (Parry 1960; Lothaire 2002, Corollary 7.2.10), together
with the recovery of $d_\beta(1)$ or $d_\beta^*(1)$ from Bertrand shift-maximal sequences.

## Main declarations

- `le_zero_of_toLex_shift_le`, `le_zero_of_toLex_shift_lt`: automatic upper bound
  $d_i \le d_0$ for shift-maximal sequences.
- `eq_of_isBetaRepresentation_one_of_exists_pos`, `betaExpansion_one_inj`,
  `quasiGreedyBetaExpansion_inj`, `betaExpansion_one_eq_quasiGreedyBetaExpansion_iff`:
  uniqueness and separation of $\beta > 1$ from $d_\beta(1)$ and $d_\beta^*(1)$.
- `parry_existsUnique_beta`, `exists_beta_betaExpansion_one_eq_iff`: Parry's existence and
  uniqueness characterization of $d_\beta(1)$.
- `existsUnique_beta_of_bertrand_seq`: constructs the unique $\beta > 1$ for a shift-maximal
  sequence $a \neq 10^\omega$ with $a_0 \ge 1$ and identifies $a$ with $d_\beta^*(1)$ or
  $d_\beta(1)$ according to pure periodicity.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2202.04938v1`):
- Section 2 (`\label{Sec : Preli}`): order and shift bridges.
- Section 3 (`\label{Thm : NewBertrand}`, proof paragraph invoking Parry 1960 / Lothaire 2002
  Corollary 7.2.10): `parry_existsUnique_beta`, `exists_beta_betaExpansion_one_eq_iff`,
  `existsUnique_beta_of_bertrand_seq`, and base uniqueness `betaExpansion_one_inj` /
  `quasiGreedyBetaExpansion_inj`.

-/

@[expose] public section

namespace Papers.arxiv_2202_04938

open SymbolicDynamics.FullShift

section DigitBounds

/-- If every shift `shift i d` (`i ≥ 1`) is lexicographically at most `d`, then `d i ≤ d 0`
for all `i`. -/
lemma le_zero_of_toLex_shift_le {d : ℕ → ℕ}
    (hshift : ∀ i ≥ 1, toLex (shift i d) ≤ toLex d) (i : ℕ) : d i ≤ d 0 := by
  cases i with
  | zero => exact le_rfl
  | succ k =>
    by_contra hlt
    have hgt : toLex d < toLex (shift (k + 1) d) :=
      toLex_lt_iff.mpr ⟨0, fun _ hj ↦ absurd hj (Nat.not_lt_zero _),
        by simpa [shift_apply] using Nat.lt_of_not_ge hlt⟩
    exact not_le_of_gt hgt (hshift (k + 1) (Nat.succ_pos k))

/-- If every shift `shift i d` (`i ≥ 1`) is strictly lexicographically smaller than `d`, then
`d i ≤ d 0` for all `i`. -/
lemma le_zero_of_toLex_shift_lt {d : ℕ → ℕ}
    (hshift : ∀ i ≥ 1, toLex (shift i d) < toLex d) (i : ℕ) : d i ≤ d 0 :=
  le_zero_of_toLex_shift_le (fun k hk ↦ le_of_lt (hshift k hk)) i

private lemma exists_min_period {a : ℕ → ℕ} (hper : InfiniteWord.IsPeriodicOneSided a) :
    ∃ n : ℕ, 1 ≤ n ∧ (∀ k : ℕ, a (k + n) = a k) ∧
      ∀ m : ℕ, 1 ≤ m → (∀ k : ℕ, a (k + m) = a k) → n ≤ m := by
  classical
  exact ⟨Nat.find hper, (Nat.find_spec hper).1, (Nat.find_spec hper).2,
    fun m hm1 hm2 ↦ Nat.find_min' hper ⟨hm1, hm2⟩⟩

/-- If `1 ≤ a 0`, then `1 ≤ bertrandSeq a 0`. -/
lemma one_le_bertrandSeq_zero {a : ℕ → ℕ} (ha0 : 1 ≤ a 0) : 1 ≤ bertrandSeq a 0 := by
  by_cases hper : InfiniteWord.IsPeriodicOneSided a
  · obtain ⟨n, hn1, hn2, hmin⟩ := exists_min_period hper
    rcases eq_or_lt_of_le hn1 with hn_eq | hn_gt
    · have h0 : n - 1 = 0 := by omega
      rw [← h0, bertrandSeq_apply_sub_one hn1 hn2 hmin]; omega
    · rw [bertrandSeq_apply_lt hn1 hn2 hmin (by omega)]; exact ha0
  · rw [bertrandSeq_of_not_isPeriodicOneSided hper]; exact ha0

/-- If `a ≠ 10^ω` and `1 ≤ a 0`, then `bertrandSeq a ≠ 10^ω`. -/
lemma bertrandSeq_ne_one_zero {a : ℕ → ℕ} (ha0 : 1 ≤ a 0)
    (hne : a ≠ fun i ↦ if i = 0 then 1 else 0) :
    bertrandSeq a ≠ fun i ↦ if i = 0 then 1 else 0 := by
  by_cases hper : InfiniteWord.IsPeriodicOneSided a
  · obtain ⟨n, hn1, hn2, hmin⟩ := exists_min_period hper
    intro heq
    have hval := congrFun heq (n - 1)
    rw [bertrandSeq_apply_sub_one hn1 hn2 hmin] at hval
    rcases eq_or_lt_of_le hn1 with hn_eq | hn_gt
    · have h0 : n - 1 = 0 := by omega
      rw [h0] at hval; simp at hval; omega
    · have h0 : n - 1 ≠ 0 := by omega
      simp [h0] at hval
  · rwa [bertrandSeq_of_not_isPeriodicOneSided hper]

end DigitBounds

section BetaUniqueness

private lemma summable_mul_pow_of_bdd {d : ℕ → ℕ} {M : ℕ} (hd : ∀ i, d i ≤ M)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun i : ℕ ↦ (d i : ℝ) * x ^ (i + 1)) := by
  have hgeom : Summable (fun i : ℕ ↦ (M : ℝ) * x ^ (i + 1)) :=
    (((summable_geometric_of_lt_one hx0 hx1).mul_left x).mul_left (M : ℝ)).congr
      fun i ↦ by rw [pow_succ']
  exact Summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 _))
    (fun i ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd i)) (pow_nonneg hx0 _)) hgeom

private lemma summable_div_pow_of_bdd {d : ℕ → ℕ} {M : ℕ} (hd : ∀ i, d i ≤ M)
    {β : ℝ} (hβ : 1 < β) :
    Summable (fun i : ℕ ↦ (d i : ℝ) / β ^ (i + 1)) := by
  have hβpos : 0 < β := zero_lt_one.trans hβ
  refine (summable_mul_pow_of_bdd hd (inv_nonneg.mpr hβpos.le)
    (inv_lt_one_of_one_lt₀ hβ)).congr fun i ↦ ?_
  rw [inv_pow, div_eq_mul_inv]

/-- Strict antimonotonicity of `β ↦ ∑' i, b i / β ^ (i + 1)` on `(1, ∞)` when some `b i > 0`. -/
lemma tsum_div_pow_lt_of_lt {β₁ β₂ : ℝ} {b : ℕ → ℕ} (hβ₁ : 1 < β₁) (hlt : β₁ < β₂)
    (hpos : ∃ i : ℕ, 0 < b i) (hs₁ : Summable (fun i : ℕ ↦ (b i : ℝ) / β₁ ^ (i + 1))) :
    (∑' i : ℕ, (b i : ℝ) / β₂ ^ (i + 1)) < ∑' i : ℕ, (b i : ℝ) / β₁ ^ (i + 1) := by
  have hβ₁pos : 0 < β₁ := zero_lt_one.trans hβ₁
  have hβ₂pos : 0 < β₂ := hβ₁pos.trans hlt
  have hle : ∀ i : ℕ, (b i : ℝ) / β₂ ^ (i + 1) ≤ (b i : ℝ) / β₁ ^ (i + 1) := fun i ↦
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hβ₁pos _)
      (pow_le_pow_left₀ hβ₁pos.le hlt.le _)
  have hs₂ : Summable (fun i : ℕ ↦ (b i : ℝ) / β₂ ^ (i + 1)) :=
    Summable.of_nonneg_of_le (fun i ↦ div_nonneg (Nat.cast_nonneg _) (pow_nonneg hβ₂pos.le _))
      hle hs₁
  obtain ⟨i₀, hi₀⟩ := hpos
  have hstrict : (b i₀ : ℝ) / β₂ ^ (i₀ + 1) < (b i₀ : ℝ) / β₁ ^ (i₀ + 1) :=
    div_lt_div_of_pos_left (Nat.cast_pos.mpr hi₀) (pow_pos hβ₁pos _)
      (pow_lt_pow_left₀ hlt hβ₁pos.le (Nat.succ_ne_zero i₀))
  exact Summable.tsum_lt_tsum hle hstrict hs₂ hs₁

/-- A non-identically-zero sequence `b : ℕ → ℕ` can be a `β`-representation of `1` for at most one
base `β > 1`. -/
theorem eq_of_isBetaRepresentation_one_of_exists_pos {β₁ β₂ : ℝ} {b : ℕ → ℕ}
    (hβ₁ : 1 < β₁) (hβ₂ : 1 < β₂) (hpos : ∃ i : ℕ, 0 < b i)
    (h₁ : IsBetaRepresentation β₁ 1 b) (h₂ : IsBetaRepresentation β₂ 1 b) : β₁ = β₂ := by
  have h₁' := isBetaRepresentation_iff.mp h₁
  have h₂' := isBetaRepresentation_iff.mp h₂
  rcases lt_trichotomy β₁ β₂ with hlt | heq | hgt
  · have hstrict := tsum_div_pow_lt_of_lt hβ₁ hlt hpos h₁'.summable
    rw [h₁'.tsum_eq, h₂'.tsum_eq] at hstrict
    exact absurd hstrict (lt_irrefl 1)
  · exact heq
  · have hstrict := tsum_div_pow_lt_of_lt hβ₂ hgt hpos h₂'.summable
    rw [h₁'.tsum_eq, h₂'.tsum_eq] at hstrict
    exact absurd hstrict (lt_irrefl 1)

/-- Injectivity of `β ↦ betaExpansion β 1` on `(1, ∞)`. -/
theorem betaExpansion_one_inj {β₁ β₂ : ℝ} (hβ₁ : 1 < β₁) (hβ₂ : 1 < β₂)
    (heq : betaExpansion β₁ 1 = betaExpansion β₂ 1) : β₁ = β₂ :=
  eq_of_isBetaRepresentation_one_of_exists_pos hβ₁ hβ₂
    ⟨0, betaExpansion_one_zero_pos hβ₁⟩
    (isBetaRepresentation_betaExpansion hβ₁ zero_le_one le_rfl)
    (heq ▸ isBetaRepresentation_betaExpansion hβ₂ zero_le_one le_rfl)

/-- Injectivity of `β ↦ quasiGreedyBetaExpansion β` on `(1, ∞)`. -/
theorem quasiGreedyBetaExpansion_inj {β₁ β₂ : ℝ} (hβ₁ : 1 < β₁) (hβ₂ : 1 < β₂)
    (heq : quasiGreedyBetaExpansion β₁ = quasiGreedyBetaExpansion β₂) : β₁ = β₂ :=
  eq_of_isBetaRepresentation_one_of_exists_pos hβ₁ hβ₂
    ⟨0, one_le_quasiGreedyBetaExpansion_zero hβ₁⟩
    (isBetaRepresentation_quasiGreedyBetaExpansion hβ₁)
    (heq ▸ isBetaRepresentation_quasiGreedyBetaExpansion hβ₂)

/-- `betaExpansion β₁ 1 = quasiGreedyBetaExpansion β₂` iff `β₁ = β₂` and `β₁` is not a simple
Parry number. -/
theorem betaExpansion_one_eq_quasiGreedyBetaExpansion_iff {β₁ β₂ : ℝ}
    (hβ₁ : 1 < β₁) (hβ₂ : 1 < β₂) :
    betaExpansion β₁ 1 = quasiGreedyBetaExpansion β₂ ↔ β₁ = β₂ ∧ ¬ IsSimpleParry β₁ := by
  constructor
  · intro heq
    have hβeq : β₁ = β₂ := eq_of_isBetaRepresentation_one_of_exists_pos hβ₁ hβ₂
      ⟨0, betaExpansion_one_zero_pos hβ₁⟩
      (isBetaRepresentation_betaExpansion hβ₁ zero_le_one le_rfl)
      (heq ▸ isBetaRepresentation_quasiGreedyBetaExpansion hβ₂)
    subst hβeq
    refine ⟨rfl, fun hsp ↦ ?_⟩
    obtain ⟨p, hp, hper⟩ := (isSimpleParry_iff_isPeriodicOneSided_quasiGreedy hβ₁).mp hsp
    rw [← heq] at hper
    have hshift : shift p (betaExpansion β₁ 1) = betaExpansion β₁ 1 :=
      funext fun k ↦ by simpa only [shift_apply, Nat.add_comm] using hper k
    have hlt := toLex_shift_betaExpansion_one_lt hβ₁ hp
    rw [hshift] at hlt
    exact lt_irrefl _ hlt
  · rintro ⟨rfl, hnot⟩
    exact (quasiGreedyBetaExpansion_of_not_isSimpleParry hβ₁ hnot).symm

end BetaUniqueness

section ParryTheorem

private lemma exists_beta_isBetaRepresentation_one {d : ℕ → ℕ}
    (hd0 : 1 ≤ d 0) (hne : d ≠ fun i ↦ if i = 0 then 1 else 0)
    (hd_le : ∀ i : ℕ, d i ≤ d 0) :
    ∃ β : ℝ, 1 < β ∧ IsBetaRepresentation β 1 d := by
  let f : ℝ → ℝ := fun x ↦ ∑' i : ℕ, (d i : ℝ) * x ^ (i + 1)
  have hf_zero : f 0 = 0 := by simp [f]
  have hf_cont : ∀ r : ℝ, 0 ≤ r → r < 1 → ContinuousOn f (Set.Icc 0 r) := by
    intro r hr0 hr1
    refine continuousOn_tsum (u := fun i : ℕ ↦ (d 0 : ℝ) * r ^ (i + 1))
      (fun i ↦ by fun_prop) ?_ fun i x hx ↦ ?_
    · exact (((summable_geometric_of_lt_one hr0 hr1).mul_left r).mul_left (d 0 : ℝ)).congr
        fun i ↦ by rw [pow_succ']
    · rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1 _))]
      exact mul_le_mul (Nat.cast_le.mpr (hd_le i))
        (pow_le_pow_left₀ hx.1 hx.2 _) (pow_nonneg hx.1 _) (Nat.cast_nonneg _)
  have hex_gt : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ 1 < f r := by
    rcases eq_or_lt_of_le hd0 with hd0_eq | hd0_gt
    · have hex_k : ∃ k : ℕ, 1 ≤ k ∧ 1 ≤ d k := by
        by_contra hnone
        push Not at hnone
        apply hne; ext k
        cases k with
        | zero => simp [← hd0_eq]
        | succ k => simp [Nat.lt_one_iff.mp (hnone (k + 1) (Nat.succ_pos k))]
      obtain ⟨k, hk1, hdk⟩ := hex_k
      have hcont_g : Continuous (fun r : ℝ ↦ r + r ^ (k + 1)) := by fun_prop
      obtain ⟨δ, hδ, hclose⟩ :=
        Metric.continuousAt_iff.mp (hcont_g.continuousAt (x := 1)) (1 / 2) (by norm_num)
      let r : ℝ := max (1 / 2) (1 - δ / 2)
      have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hr1 : r < 1 := max_lt (by norm_num) (by linarith)
      have hdist : dist r 1 < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr1)]
        have : 1 - δ / 2 ≤ r := le_max_right _ _
        linarith
      have hgr : 1 < r + r ^ (k + 1) := by
        have hlt := hclose hdist
        rw [Real.dist_eq] at hlt
        have hval : (1 : ℝ) + (1 : ℝ) ^ (k + 1) = 2 := by norm_num
        rw [hval] at hlt
        linarith [(abs_lt.mp hlt).1]
      have hfr_ge : r + r ^ (k + 1) ≤ f r := by
        have hs := summable_mul_pow_of_bdd hd_le hr0.le hr1
        have hpair : ∑ i ∈ ({0, k} : Finset ℕ), (d i : ℝ) * r ^ (i + 1) ≤ f r :=
          hs.sum_le_tsum {0, k} fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0.le _)
        have h0k : (0 : ℕ) ≠ k := by omega
        rw [Finset.sum_pair h0k, pow_one] at hpair
        have hd0r : r ≤ (d 0 : ℝ) * r := by
          rw [← hd0_eq, Nat.cast_one, one_mul]
        have hdkr : r ^ (k + 1) ≤ (d k : ℝ) * r ^ (k + 1) :=
          le_mul_of_one_le_left (pow_nonneg hr0.le _) (Nat.one_le_cast.mpr hdk)
        linarith
      exact ⟨r, hr0, hr1, hgr.trans_le hfr_ge⟩
    · refine ⟨3 / 4, by norm_num, by norm_num, ?_⟩
      have hs := summable_mul_pow_of_bdd hd_le (x := (3 / 4 : ℝ)) (by norm_num) (by norm_num)
      have hle : (d 0 : ℝ) * (3 / 4 : ℝ) ^ 1 ≤ f (3 / 4) :=
        hs.le_tsum 0 fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
      have hd0_two : (2 : ℝ) ≤ (d 0 : ℝ) := by exact_mod_cast hd0_gt
      linarith [pow_one (3 / 4 : ℝ)]
  obtain ⟨r, hr0, hr1, hfr⟩ := hex_gt
  have hmem : (1 : ℝ) ∈ Set.Icc (f 0) (f r) := ⟨by linarith [hf_zero], hfr.le⟩
  obtain ⟨x₀, hx₀, hfx₀⟩ := intermediate_value_Icc hr0.le (hf_cont r hr0.le hr1) hmem
  have hx₀_pos : 0 < x₀ := lt_of_le_of_ne hx₀.1 fun h0 ↦ by
    rw [← h0, hf_zero] at hfx₀; norm_num at hfx₀
  have hx₀_lt : x₀ < 1 := hx₀.2.trans_lt hr1
  refine ⟨x₀⁻¹, one_lt_inv₀ hx₀_pos |>.mpr hx₀_lt, ?_⟩
  rw [isBetaRepresentation_iff]
  have hs := summable_mul_pow_of_bdd hd_le hx₀_pos.le hx₀_lt
  have hhas : HasSum (fun i : ℕ ↦ (d i : ℝ) * x₀ ^ (i + 1)) 1 := hfx₀ ▸ hs.hasSum
  exact hhas.congr_fun fun i ↦ by rw [inv_pow, div_inv_eq_mul]

private lemma tail_split_eq {d : ℕ → ℕ} {β : ℝ} (hβ : 1 < β) (hd_le : ∀ i, d i ≤ d 0)
    (n j : ℕ) :
    (∑' k : ℕ, (d (n + k) : ℝ) / β ^ (k + 1)) =
      ∑ k ∈ Finset.range j, (d (n + k) : ℝ) / β ^ (k + 1) +
        (∑' k : ℕ, (d (n + j + k) : ℝ) / β ^ (k + 1)) / β ^ j := by
  have hs : Summable (fun k : ℕ ↦ (d (n + k) : ℝ) / β ^ (k + 1)) :=
    summable_div_pow_of_bdd (fun k ↦ hd_le (n + k)) hβ
  rw [← hs.sum_add_tsum_nat_add j, ← tsum_div_const]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [div_div, show n + (k + j) = n + j + k by omega,
    show k + j + 1 = k + 1 + j by omega, pow_add]

private lemma betaExpansion_one_eq_of_isBetaRepresentation_of_shift_lt {d : ℕ → ℕ} {β : ℝ}
    (hβ : 1 < β) (hrep : IsBetaRepresentation β 1 d)
    (hshift : ∀ i ≥ 1, toLex (shift i d) < toLex d) :
    betaExpansion β 1 = d := by
  have hβpos : 0 < β := zero_lt_one.trans hβ
  have hd_le : ∀ i, d i ≤ d 0 := le_zero_of_toLex_shift_lt hshift
  let s : ℕ → ℝ := fun n ↦ ∑' k : ℕ, (d (n + k) : ℝ) / β ^ (k + 1)
  have hs_summ : ∀ n : ℕ, Summable (fun k : ℕ ↦ (d (n + k) : ℝ) / β ^ (k + 1)) :=
    fun n ↦ summable_div_pow_of_bdd (fun k ↦ hd_le (n + k)) hβ
  have hs_nonneg : ∀ n : ℕ, 0 ≤ s n := fun n ↦
    tsum_nonneg fun k ↦ div_nonneg (Nat.cast_nonneg _) (pow_nonneg hβpos.le _)
  have hs_zero : s 0 = 1 := by
    simpa only [s, Nat.zero_add] using (isBetaRepresentation_iff.mp hrep).tsum_eq
  have hs_bdd : ∃ C : ℝ, ∀ n : ℕ, s n ≤ C := by
    refine ⟨∑' k : ℕ, (d 0 : ℝ) / β ^ (k + 1), fun n ↦ ?_⟩
    exact (hs_summ n).tsum_le_tsum
      (fun k ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr (hd_le (n + k))) (pow_nonneg hβpos.le _))
      (summable_div_pow_of_bdd (d := fun _ ↦ d 0) (fun _ ↦ le_rfl) hβ)
  have hdiff : ∀ m ≥ 1, ∃ j₀ : ℕ, (d (m + j₀) : ℝ) + 1 ≤ (d j₀ : ℝ) ∧
      s m - 1 = ((d (m + j₀) : ℝ) - (d j₀ : ℝ) + s (m + j₀ + 1) - s (j₀ + 1)) / β ^ (j₀ + 1) := by
    intro m hm
    obtain ⟨j₀, hpre, hlt⟩ := toLex_lt_iff.mp (hshift m hm)
    simp only [shift_apply] at hpre hlt
    refine ⟨j₀, by exact_mod_cast hlt, ?_⟩
    have hm_split : s m = ∑ k ∈ Finset.range j₀, (d (m + k) : ℝ) / β ^ (k + 1) +
        (d (m + j₀) : ℝ) / β ^ (j₀ + 1) + s (m + j₀ + 1) / β ^ (j₀ + 1) := by
      have h := tail_split_eq hβ hd_le m (j₀ + 1)
      rw [Finset.sum_range_succ, ← Nat.add_assoc] at h
      exact h
    have h0_split : s 0 = ∑ k ∈ Finset.range j₀, (d k : ℝ) / β ^ (k + 1) +
        (d j₀ : ℝ) / β ^ (j₀ + 1) + s (j₀ + 1) / β ^ (j₀ + 1) := by
      have h := tail_split_eq hβ hd_le 0 (j₀ + 1)
      rw [Finset.sum_range_succ] at h
      simpa only [s, Nat.zero_add] using h
    have hsum_eq : ∑ k ∈ Finset.range j₀, (d (m + k) : ℝ) / β ^ (k + 1) =
        ∑ k ∈ Finset.range j₀, (d k : ℝ) / β ^ (k + 1) :=
      Finset.sum_congr rfl fun k hk ↦ by rw [hpre k (Finset.mem_range.mp hk)]
    rw [← hs_zero, hm_split, h0_split, hsum_eq]
    ring
  have hs_le_one : ∀ n : ℕ, s n ≤ 1 := by
    let M : ℝ := ⨆ n : ℕ, (s n - 1)
    have hbdd_sub : BddAbove (Set.range fun n : ℕ ↦ s n - 1) := by
      obtain ⟨C, hC⟩ := hs_bdd
      exact ⟨C - 1, by rintro _ ⟨n, rfl⟩; linarith [hC n]⟩
    have hM_nonneg : 0 ≤ M := by
      have h0 : s 0 - 1 ≤ M := le_ciSup hbdd_sub 0
      linarith [hs_zero]
    have hle_div : ∀ n : ℕ, s n - 1 ≤ M / β := by
      intro n
      cases n with
      | zero => rw [hs_zero, sub_self]; exact div_nonneg hM_nonneg hβpos.le
      | succ k =>
        obtain ⟨j₀, hdig, heq⟩ := hdiff (k + 1) (Nat.succ_pos k)
        have hpow_pos : 0 < β ^ (j₀ + 1) := pow_pos hβpos _
        have hβ_le_pow : β ≤ β ^ (j₀ + 1) := by
          simpa only [pow_one] using pow_le_pow_right₀ hβ.le (Nat.succ_pos j₀)
        have hnum : (d (k + 1 + j₀) : ℝ) - (d j₀ : ℝ) + s (k + 1 + j₀ + 1) - s (j₀ + 1) ≤ M := by
          have hM_next : s (k + 1 + j₀ + 1) - 1 ≤ M := le_ciSup hbdd_sub _
          linarith [hs_nonneg (j₀ + 1)]
        calc s (k + 1) - 1
            = ((d (k + 1 + j₀) : ℝ) - (d j₀ : ℝ) + s (k + 1 + j₀ + 1) - s (j₀ + 1)) /
                β ^ (j₀ + 1) := heq
          _ ≤ M / β ^ (j₀ + 1) := div_le_div_of_nonneg_right hnum hpow_pos.le
          _ ≤ M / β := div_le_div_of_nonneg_left hM_nonneg hβpos hβ_le_pow
    have hM_le : M ≤ M / β := ciSup_le hle_div
    have hM_zero : M = 0 := by
      have hmul : M * β ≤ M := (le_div_iff₀ hβpos).mp hM_le
      nlinarith
    intro n
    have hle := le_ciSup hbdd_sub n
    linarith
  have hs_lt_one : ∀ m ≥ 1, s m < 1 := by
    intro m hm
    refine lt_of_le_of_ne (hs_le_one m) fun hsm_eq ↦ ?_
    obtain ⟨j₀, hdig, heq⟩ := hdiff m hm
    rw [hsm_eq, sub_self] at heq
    have hnum_zero :
        (d (m + j₀) : ℝ) - (d j₀ : ℝ) + s (m + j₀ + 1) - s (j₀ + 1) = 0 :=
      (div_eq_zero_iff.mp heq.symm).resolve_right (pow_pos hβpos (j₀ + 1)).ne'
    have hs_j_zero : s (j₀ + 1) = 0 := by linarith [hs_le_one (m + j₀ + 1), hs_nonneg (j₀ + 1)]
    have hs_mj_one : s (m + j₀ + 1) = 1 := by linarith [hs_le_one (m + j₀ + 1), hs_nonneg (j₀ + 1)]
    have hd_zero : ∀ k : ℕ, d (j₀ + 1 + k) = 0 := by
      intro k
      have hterm_le : (d (j₀ + 1 + k) : ℝ) / β ^ (k + 1) ≤ s (j₀ + 1) :=
        (hs_summ (j₀ + 1)).le_tsum k fun i _ ↦
          div_nonneg (Nat.cast_nonneg _) (pow_nonneg hβpos.le _)
      have hterm_nonneg : 0 ≤ (d (j₀ + 1 + k) : ℝ) / β ^ (k + 1) :=
        div_nonneg (Nat.cast_nonneg _) (pow_nonneg hβpos.le _)
      have hterm_zero : (d (j₀ + 1 + k) : ℝ) / β ^ (k + 1) = 0 := by linarith
      have hcast_zero : (d (j₀ + 1 + k) : ℝ) = 0 := by
        rcases div_eq_zero_iff.mp hterm_zero with h | h
        · exact h
        · exact absurd h (pow_pos hβpos _).ne'
      exact Nat.cast_eq_zero.mp hcast_zero
    have hs_mj_zero : s (m + j₀ + 1) = 0 := by
      change (∑' k : ℕ, (d (m + j₀ + 1 + k) : ℝ) / β ^ (k + 1)) = 0
      have hfun : (fun k : ℕ ↦ (d (m + j₀ + 1 + k) : ℝ) / β ^ (k + 1)) = fun _ ↦ 0 := by
        ext k
        rw [show m + j₀ + 1 + k = j₀ + 1 + (m + k) by omega, hd_zero (m + k)]
        simp
      rw [hfun, tsum_zero]
    linarith
  have hs_step : ∀ n : ℕ, β * s n = (d n : ℝ) + s (n + 1) := by
    intro n
    have hsp : s n = (d n : ℝ) / β + s (n + 1) / β := by
      simpa only [Finset.sum_range_one, Nat.add_zero, Nat.zero_add, pow_one] using
        tail_split_eq hβ hd_le n 1
    have hmul := congrArg (β * ·) hsp
    rw [mul_add, mul_div_cancel₀ _ hβpos.ne', mul_div_cancel₀ _ hβpos.ne'] at hmul
    exact hmul
  have hrem_eq : ∀ n : ℕ, betaRemainder β 1 n = s n := by
    intro n
    induction n with
    | zero => rw [betaRemainder_zero, hs_zero]
    | succ n ih =>
      have hfloor : Nat.floor (β * s n) = d n := by
        refine (Nat.floor_eq_iff (mul_nonneg hβpos.le (hs_nonneg n))).mpr ⟨?_, ?_⟩
        · linarith [hs_step n, hs_nonneg (n + 1)]
        · linarith [hs_step n, hs_lt_one (n + 1) (Nat.succ_pos n)]
      rw [betaRemainder_succ, betaExpansion_apply, ih, hfloor]
      linarith [hs_step n]
  ext n
  rw [betaExpansion_apply, hrem_eq n]
  refine (Nat.floor_eq_iff (mul_nonneg hβpos.le (hs_nonneg n))).mpr ⟨?_, ?_⟩
  · linarith [hs_step n, hs_nonneg (n + 1)]
  · linarith [hs_step n, hs_lt_one (n + 1) (Nat.succ_pos n)]

/-- Parry's existence and uniqueness theorem: every sequence `d : ℕ → ℕ` with `d 0 ≥ 1`,
`d ≠ 10^ω`, and `σ^i(d) <_{lex} d` for all `i ≥ 1` is the greedy `β`-expansion `d_β(1)` for a
unique real base `β > 1`. -/
theorem parry_existsUnique_beta {d : ℕ → ℕ}
    (hd0 : 1 ≤ d 0) (hne : d ≠ fun i ↦ if i = 0 then 1 else 0)
    (hshift : ∀ i ≥ 1, toLex (shift i d) < toLex d) :
    ∃! β : ℝ, 1 < β ∧ betaExpansion β 1 = d := by
  obtain ⟨β, hβ, hrep⟩ :=
    exists_beta_isBetaRepresentation_one hd0 hne (le_zero_of_toLex_shift_lt hshift)
  refine ⟨β, ⟨hβ, betaExpansion_one_eq_of_isBetaRepresentation_of_shift_lt hβ hrep hshift⟩, ?_⟩
  rintro β' ⟨hβ', hEq'⟩
  exact betaExpansion_one_inj hβ' hβ
    (hEq'.trans (betaExpansion_one_eq_of_isBetaRepresentation_of_shift_lt hβ hrep hshift).symm)

/-- Necessary and sufficient Parry characterization of sequences of the form `betaExpansion β 1`
for some real base `β > 1`. -/
theorem exists_beta_betaExpansion_one_eq_iff {d : ℕ → ℕ} :
    (∃ β : ℝ, 1 < β ∧ betaExpansion β 1 = d) ↔
      1 ≤ d 0 ∧ d ≠ (fun i ↦ if i = 0 then 1 else 0) ∧
        ∀ i ≥ 1, toLex (shift i d) < toLex d := by
  constructor
  · rintro ⟨β, hβ, rfl⟩
    refine ⟨betaExpansion_one_zero_pos hβ, ?_,
      fun i hi ↦ toLex_shift_betaExpansion_one_lt hβ hi⟩
    intro heq
    have hhas := betaExpansion_hasSum hβ zero_le_one le_rfl
    rw [heq] at hhas
    have hsingle : HasSum (fun i : ℕ ↦ ((if i = 0 then (1 : ℕ) else 0 : ℕ) : ℝ) / β ^ (i + 1))
        (1 / β) := by
      convert hasSum_ite_eq (0 : ℕ) (1 / β) using 1
      ext i; split_ifs with hi <;> simp [hi]
    have hβ1 : 1 / β = 1 := hsingle.unique hhas
    have hβpos : 0 < β := zero_lt_one.trans hβ
    have : β = 1 := by rw [div_eq_iff hβpos.ne', one_mul] at hβ1; exact hβ1.symm
    linarith
  · rintro ⟨hd0, hne, hshift⟩
    obtain ⟨β, hβ, _⟩ := parry_existsUnique_beta hd0 hne hshift
    exact ⟨β, hβ⟩

/-- For any shift-maximal sequence `a : ℕ → ℕ` with `1 ≤ a 0` and `a ≠ 10^ω`, there exists a unique
`β > 1` with `betaExpansion β 1 = bertrandSeq a`; moreover, `a = quasiGreedyBetaExpansion β` (with
`IsSimpleParry β`) if `a` is purely periodic, and `a = betaExpansion β 1` otherwise. -/
theorem existsUnique_beta_of_bertrand_seq {a : ℕ → ℕ}
    (ha0 : 1 ≤ a 0) (hne : a ≠ fun i ↦ if i = 0 then 1 else 0)
    (hshift : ∀ i ≥ 1, toLex (shift i a) ≤ toLex a) :
    ∃! β : ℝ, 1 < β ∧ betaExpansion β 1 = bertrandSeq a ∧
      (InfiniteWord.IsPeriodicOneSided a → IsSimpleParry β ∧ a = quasiGreedyBetaExpansion β) ∧
      (¬ InfiniteWord.IsPeriodicOneSided a → a = betaExpansion β 1) := by
  have hd0 : 1 ≤ bertrandSeq a 0 := one_le_bertrandSeq_zero ha0
  have hdne : bertrandSeq a ≠ fun i ↦ if i = 0 then 1 else 0 := bertrandSeq_ne_one_zero ha0 hne
  have hdshift : ∀ i ≥ 1, toLex (shift i (bertrandSeq a)) < toLex (bertrandSeq a) :=
    lem_bertrand hshift
  obtain ⟨β, ⟨hβ, hd_eq⟩, huniq⟩ := parry_existsUnique_beta hd0 hdne hdshift
  refine ⟨β, ⟨hβ, hd_eq, ?_, ?_⟩, fun β' ⟨hβ', hd_eq', _, _⟩ ↦ huniq β' ⟨hβ', hd_eq'⟩⟩
  · intro hper
    obtain ⟨n, hn1, hn2, hmin⟩ := exists_min_period hper
    have hnz : betaExpansion β 1 (n - 1) ≠ 0 := by
      rw [hd_eq, bertrandSeq_apply_sub_one hn1 hn2 hmin]; omega
    have hz : ∀ i ≥ n, betaExpansion β 1 i = 0 := fun i hi ↦ by
      rw [hd_eq, bertrandSeq_apply_ge hn1 hn2 hmin hi]
    refine ⟨isSimpleParry_iff.mpr ⟨hβ, n, hz⟩, ?_⟩
    rw [quasiGreedyBetaExpansion_of_isSimpleParry hβ hn1 hnz hz]
    have ha_mod : ∀ i : ℕ, a i = a (i % n) := fun i ↦ by
      conv_lhs =>
        rw [show i = i % n + (i / n) * n by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]]
      induction i / n with
      | zero => simp
      | succ q ih => rw [Nat.succ_mul, ← Nat.add_assoc, hn2, ih]
    ext i
    rw [ha_mod i, hd_eq]
    have hmod_lt : i % n < n := Nat.mod_lt i hn1
    split_ifs with heq
    · rw [bertrandSeq_apply_sub_one hn1 hn2 hmin, Nat.add_sub_cancel, heq]
    · rw [bertrandSeq_apply_lt hn1 hn2 hmin (by omega)]
  · intro hnot
    rw [hd_eq, bertrandSeq_of_not_isPeriodicOneSided hnot]

end ParryTheorem

end Papers.arxiv_2202_04938
