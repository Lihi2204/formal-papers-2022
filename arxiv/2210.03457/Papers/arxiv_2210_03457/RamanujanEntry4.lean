module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Archit Agarwal, Subhash Chand Bhoria,
   Pramod Eyyunni, Bibekananda Maji, "Bressoud-Subbarao type weighted partition identities for a
   generalized divisor function", arXiv:2210.03457, https://arxiv.org/abs/2210.03457. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.QBinomial

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Ramanujan's Entry 4, Meromorphic Lambert Expansion, and Kluyver's Identity

This module formalizes with standard Lean axioms Ramanujan's Entry 4 and Kluyver's identity from
Section 1 of Agarwal, Bhoria, Eyyunni, and Maji (`arXiv:2210.03457v1`):
- proves summability of $\sum_{n = 1}^\infty (-1)^{n - 1} c^n q^{n(n + 1)/2} / ((1 - q^n)
  (c q; q)_n)$ across the full meromorphic domain $\lVert q \rVert < 1$, $1 - c q^n \ne 0$
  ($n \ge 1$);
- evaluates that series to $\sum_{n = 1}^\infty c q^n / (1 - c q^n)$ via telescoping and
  dominated convergence;
- deduces the geometric-Lambert identity $\sum_{n = 1}^\infty c^n q^n / (1 - q^n)$ when
  $\lVert c q \rVert < 1$;
- exhibits divergence of that geometric right-hand side and inequality of `tsum` values at
  $(q, c) = (1 / 2, 3)$;
- specializes to Kluyver's $c = 1$ identity.

## Main declarations
- `Papers.arxiv_2210_03457.summable_ramanujan_entry4_lhs`
- `Papers.arxiv_2210_03457.tsum_ramanujan_entry4_meromorphic`
- `Papers.arxiv_2210_03457.hasSum_ramanujan_entry4_meromorphic`
- `Papers.arxiv_2210_03457.hasSum_ramanujan_entry4`
- `Papers.arxiv_2210_03457.tsum_ramanujan_entry4`
- `Papers.arxiv_2210_03457.ramanujan_entry4_rhs_not_summable_witness`
- `Papers.arxiv_2210_03457.hasSum_kluyver`
- `Papers.arxiv_2210_03457.tsum_kluyver`

## Source correspondence
Source file: `main.tex` (`arXiv:2210.03457v1`):
- : `summable_ramanujan_entry4_lhs`, `tsum_ramanujan_entry4_meromorphic`,
  `hasSum_ramanujan_entry4_meromorphic`, `hasSum_ramanujan_entry4`, `tsum_ramanujan_entry4`,
  `ramanujan_entry4_rhs_not_summable_witness`.
- : `hasSum_kluyver`, `tsum_kluyver`.

## Formalization Notes
Statement discrepancies and formalization notes:
- In Equation , the source states the identity for $|q| < 1$, $c \in \mathbb{C}$,
  and $1 - c q^n \ne 0$ ($n \ge 1$) with right-hand side $\sum_{n = 1}^\infty c^n q^n / (1 - q^n)$.
  Since $|c^n q^n / (1 - q^n)| \sim |c q|^n$, that geometric right-hand side requires $|c q| < 1$
  to converge (`ramanujan_entry4_rhs_not_summable_witness` at $q = 1 / 2, c = 3$, where also the
  totalized `tsum`s are unequal). On the full stated domain, the left-hand side converges
  (`summable_ramanujan_entry4_lhs`) to $\sum_{n = 1}^\infty c q^n / (1 - c q^n)$
  (`tsum_ramanujan_entry4_meromorphic`), which equals $\sum_{n = 1}^\infty c^n q^n / (1 - q^n)$
  when $|c q| < 1$ (`tsum_ramanujan_entry4`).
-/

public section

namespace Papers.arxiv_2210_03457

open scoped Finset Topology
open QCalculus

section Helpers

private lemma choose_two_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right, add_comm]
private lemma tri_eq_choose_two (n : ℕ) : n * (n + 1) / 2 = (n + 1).choose 2 := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]
private lemma tri_succ (k : ℕ) : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
  rw [tri_eq_choose_two (k + 1), tri_eq_choose_two k, choose_two_succ]
private lemma one_sub_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {n : ℕ} (hn : 1 ≤ n) :
    1 - q ^ n ≠ 0 := fun h ↦ by
  have hlt : ‖q ^ n‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  rw [(sub_eq_zero.mp h).symm, norm_one] at hlt; exact lt_irrefl 1 hlt
private lemma norm_mul_pow_lt_one {q c : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) (n : ℕ) :
    ‖c * q ^ (n + 1)‖ < 1 := by
  rw [pow_succ', ← mul_assoc, norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hcq
private lemma tendsto_pow_succ_zero {q : ℂ} (hq : ‖q‖ < 1) :
    Filter.Tendsto (fun n : ℕ ↦ q ^ (n + 1)) Filter.atTop (nhds 0) :=
  (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp (Filter.tendsto_add_atTop_nat 1)
private lemma tendsto_qPochhammer_at_zero (q : ℂ) (m : ℕ) :
    Filter.Tendsto (fun a : ℂ ↦ TauCeti.qPochhammer a q m) (nhds 0) (nhds 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [TauCeti.qPochhammer_succ]
    have h : Continuous fun a : ℂ ↦ 1 - a * q ^ m :=
      continuous_const.sub (continuous_id.mul continuous_const)
    simpa using ih.mul (h.tendsto 0)
private lemma norm_qPochhammer_pow_le {q : ℂ} (hq : ‖q‖ < 1) (d m : ℕ) :
    ‖TauCeti.qPochhammer (q ^ d) q m‖ ≤ Real.exp (1 / (1 - ‖q‖)) := by
  refine (norm_qPochhammer_le_exp (q ^ d) hq m).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_pow]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg q) hq.le) (sub_pos.mpr hq).le
private lemma tendsto_sum_qPochhammer_pow_sub_mul {q : ℂ} (hq : ‖q‖ < 1) {g : ℕ → ℂ}
    (hg : Summable fun k : ℕ ↦ ‖g k‖) : Filter.Tendsto
      (fun M : ℕ ↦ ∑ k ∈ Finset.range M, TauCeti.qPochhammer (q ^ (M - k)) q (k + 1) * g k)
      Filter.atTop (nhds (∑' k : ℕ, g k)) := by
  let f : ℕ → ℕ → ℂ := fun M k ↦
    if k < M then TauCeti.qPochhammer (q ^ (M - k)) q (k + 1) * g k else 0
  have hf_sum : ∀ M : ℕ, (∑' k : ℕ, f M k) =
      ∑ k ∈ Finset.range M, TauCeti.qPochhammer (q ^ (M - k)) q (k + 1) * g k := fun M ↦ by
    rw [tsum_eq_sum (s := Finset.range M) fun k hk ↦ by simp [f, Finset.mem_range.not.mp hk]]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [f, Finset.mem_range.mp hk]
  have hpt : ∀ k : ℕ, Filter.Tendsto (fun M : ℕ ↦ f M k) Filter.atTop (nhds (g k)) := fun k ↦ by
    have hpow :=
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp (Filter.tendsto_sub_atTop_nat k)
    have hmul : Filter.Tendsto (fun M : ℕ ↦ TauCeti.qPochhammer (q ^ (M - k)) q (k + 1) * g k)
        Filter.atTop (nhds (g k)) := by
      simpa only [Function.comp_apply, one_mul] using
        ((tendsto_qPochhammer_at_zero q (k + 1)).comp hpow).mul_const (g k)
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop k] with M hM; simp [f, hM]
  have hbnd : ∀ᶠ M : ℕ in Filter.atTop, ∀ k : ℕ,
      ‖f M k‖ ≤ Real.exp (1 / (1 - ‖q‖)) * ‖g k‖ := Filter.Eventually.of_forall fun M k ↦ by
    dsimp only [f]; split_ifs
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_qPochhammer_pow_le hq (M - k) (k + 1)) (norm_nonneg _)
    · rw [norm_zero]; positivity
  exact (tendsto_tsum_of_dominated_convergence (hg.mul_left _) hpt hbnd).congr hf_sum
private lemma summable_norm_div_of_tendsto {num den : ℕ → ℂ} {u : ℕ → ℝ} {L : ℂ}
    (hL : L ≠ 0) (hu : Summable u) (hden : Filter.Tendsto den Filter.atTop (nhds L))
    (hnum : ∀ n : ℕ, ‖num n‖ ≤ u n) : Summable fun n : ℕ ↦ ‖num n / den n‖ := by
  have hinv := hden.inv₀ hL
  refine Summable.of_norm_bounded_eventually_nat (hu.mul_left (‖L⁻¹‖ + 1)) ?_
  filter_upwards [hinv.eventually (Metric.ball_mem_nhds L⁻¹ one_pos)] with n hn
  rw [dist_eq_norm] at hn
  have hle : ‖(den n)⁻¹‖ ≤ ‖L⁻¹‖ + 1 := by linarith [norm_le_norm_sub_add (den n)⁻¹ L⁻¹]
  rw [norm_norm, div_eq_mul_inv, norm_mul, mul_comm (‖L⁻¹‖ + 1)]
  exact mul_le_mul (hnum n) hle (norm_nonneg _) ((norm_nonneg _).trans (hnum n))
private lemma summable_pow_mul_pow_tri {q : ℂ} (hq : ‖q‖ < 1) (C : ℝ) (hC : 0 ≤ C) :
    Summable fun k : ℕ ↦ C ^ (k + 1) * ‖q‖ ^ ((k + 1) * (k + 2) / 2) := by
  have hlim : Filter.Tendsto (fun k : ℕ ↦ C * ‖q‖ ^ (k + 2)) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).comp
      (Filter.tendsto_add_atTop_nat 2)).const_mul C
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
  have hnn : 0 ≤ C ^ (k + 1) * ‖q‖ ^ ((k + 1) * (k + 2) / 2) := by positivity
  have hnn1 : 0 ≤ C ^ (k + 1 + 1) * ‖q‖ ^ ((k + 1 + 1) * (k + 1 + 2) / 2) := by positivity
  have hstep : C ^ (k + 1 + 1) * ‖q‖ ^ ((k + 1 + 1) * (k + 1 + 2) / 2) =
      (C * ‖q‖ ^ (k + 2)) * (C ^ (k + 1) * ‖q‖ ^ ((k + 1) * (k + 2) / 2)) := by
    rw [show (k + 1 + 1) * (k + 1 + 2) / 2 = (k + 1) * (k + 2) / 2 + (k + 2) from
      tri_succ (k + 1), pow_add, pow_add]; ring
  rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn, hstep]
  exact mul_le_mul_of_nonneg_right hk.le hnn
private lemma summable_norm_meromorphic_lambert {q : ℂ} (hq : ‖q‖ < 1) (c : ℂ) :
    Summable fun n : ℕ ↦ ‖c * q ^ (n + 1) / (1 - c * q ^ (n + 1))‖ := by
  have hpow : Filter.Tendsto (fun n : ℕ ↦ c * q ^ (n + 1)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_succ_zero hq).const_mul c
  have hu : Summable fun n : ℕ ↦ ‖c‖ * ‖q‖ ^ (n + 1) :=
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (‖c‖ * ‖q‖)).congr
      fun n ↦ by rw [pow_succ]; ring
  exact summable_norm_div_of_tendsto one_ne_zero hu
    (by simpa using tendsto_const_nhds.sub hpow) fun n ↦ by rw [norm_mul, norm_pow]

end Helpers

section RamanujanEntry4

private noncomputable def ramanujanEntry4Term (q c : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * c ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) /
    ((1 - q ^ (n + 1)) * TauCeti.qPochhammer (c * q) q (n + 1))
private noncomputable def ramanujanPartTerm (q c : ℂ) (M k : ℕ) : ℂ :=
  (-1 : ℂ) ^ k * TauCeti.qPochhammer (q ^ (M - k)) q (k + 1) /
    TauCeti.qPochhammer (c * q) q (k + 1) *
    (c ^ (k + 1) * q ^ ((k + 1) * (k + 2) / 2) / (1 - q ^ (k + 1)))
private noncomputable def ramanujanPartial (q c : ℂ) (M : ℕ) : ℂ :=
  ∑ k ∈ Finset.range M, ramanujanPartTerm q c M k
private lemma qPochhammer_cq_ne_zero {q c : ℂ} (hc : ∀ n : ℕ, 1 - c * q ^ (n + 1) ≠ 0) (m : ℕ) :
    TauCeti.qPochhammer (c * q) q m ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro k _ h; apply hc k; rw [pow_succ', ← mul_assoc, h, sub_self]
private lemma summable_norm_ramanujanEntry4Term {q : ℂ} (hq : ‖q‖ < 1) {c : ℂ}
    (hc : ∀ n : ℕ, 1 - c * q ^ (n + 1) ≠ 0) :
    Summable fun n : ℕ ↦ ‖ramanujanEntry4Term q c n‖ := by
  have hL : TauCeti.qPochhammerInf (c * q) q ≠ 0 := TauCeti.qPochhammerInf_ne_zero hq fun k hk ↦
    hc k (by rw [pow_succ', ← mul_assoc, hk, sub_self])
  have h1q : Filter.Tendsto (fun n : ℕ ↦ 1 - q ^ (n + 1)) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_pow_succ_zero hq)
  have hpoch := (TauCeti.tendsto_qPochhammer hq (c * q)).comp (Filter.tendsto_add_atTop_nat 1)
  refine summable_norm_div_of_tendsto hL (summable_pow_mul_pow_tri hq ‖c‖ (norm_nonneg c))
    (by simpa only [Function.comp_apply, one_mul] using h1q.mul hpoch) fun n ↦ ?_
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_pow]

/-- Summability of the left-hand side of Ramanujan's Entry 4 across the full meromorphic domain
$\lVert q \rVert < 1$ and $1 - c q^{n + 1} \ne 0$ for all $n \in \mathbb{N}$. -/
theorem summable_ramanujan_entry4_lhs {q : ℂ} (hq : ‖q‖ < 1) {c : ℂ}
    (hc : ∀ n : ℕ, 1 - c * q ^ (n + 1) ≠ 0) :
    Summable fun n : ℕ ↦ (-1 : ℂ) ^ n * c ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) /
      ((1 - q ^ (n + 1)) * TauCeti.qPochhammer (c * q) q (n + 1)) :=
  (summable_norm_ramanujanEntry4Term hq hc).of_norm

private lemma ramanujan_inner_telescope {q c : ℂ} (hc : ∀ n : ℕ, 1 - c * q ^ (n + 1) ≠ 0)
    (M : ℕ) :
    (∑ k ∈ Finset.range (M + 1), (-1 : ℂ) ^ k * TauCeti.qPochhammer (q ^ (M + 1 - k)) q k /
      TauCeti.qPochhammer (c * q) q (k + 1) * c ^ k * q ^ (k * (k + 1) / 2)) =
      1 / (1 - c * q ^ (M + 1)) := by
  let A : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ k * TauCeti.qPochhammer (q ^ (M + 1 - k)) q k /
    TauCeti.qPochhammer (c * q) q k * c ^ k * q ^ (k * (k + 1) / 2)
  have hstep : ∀ k ∈ Finset.range (M + 1), A k - A (k + 1) =
      ((-1 : ℂ) ^ k * TauCeti.qPochhammer (q ^ (M + 1 - k)) q k /
        TauCeti.qPochhammer (c * q) q (k + 1) * c ^ k * q ^ (k * (k + 1) / 2)) *
        (1 - c * q ^ (M + 1)) := fun k hk ↦ by
    have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hnum : TauCeti.qPochhammer (q ^ (M + 1 - (k + 1))) q (k + 1) =
        (1 - q ^ (M - k)) * TauCeti.qPochhammer (q ^ (M + 1 - k)) q k := by
      rw [show M + 1 - (k + 1) = M - k by omega, TauCeti.qPochhammer_succ_left, ← pow_succ,
        show M - k + 1 = M + 1 - k by omega]
    have hden : TauCeti.qPochhammer (c * q) q (k + 1) =
        TauCeti.qPochhammer (c * q) q k * (1 - c * q ^ (k + 1)) := by
      rw [TauCeti.qPochhammer_succ, mul_assoc c q (q ^ k), ← pow_succ' q k]
    dsimp only [A]
    rw [hnum, hden, tri_succ k, pow_add q (k * (k + 1) / 2) (k + 1), pow_succ (-1 : ℂ) k,
      pow_succ c k, show q ^ (M + 1) = q ^ (M - k) * q ^ (k + 1) by
        rw [← pow_add, show M - k + (k + 1) = M + 1 by omega]]
    field_simp [qPochhammer_cq_ne_zero hc k, hc k]; ring
  have hsum := Finset.sum_congr rfl hstep
  rw [Finset.sum_range_sub' A (M + 1), ← Finset.sum_mul, show A 0 - A (M + 1) = 1 by simp [A]]
    at hsum
  exact eq_div_of_mul_eq (hc M) hsum.symm
private lemma ramanujanPartial_succ_sub {q : ℂ} (hq : ‖q‖ < 1) {c : ℂ}
    (hc : ∀ n : ℕ, 1 - c * q ^ (n + 1) ≠ 0) (M : ℕ) :
    ramanujanPartial q c (M + 1) - ramanujanPartial q c M =
      c * q ^ (M + 1) / (1 - c * q ^ (M + 1)) := by
  rw [ramanujanPartial, show ramanujanPartial q c M =
    ∑ k ∈ Finset.range (M + 1), ramanujanPartTerm q c M k by
      rw [ramanujanPartial, Finset.sum_range_succ]; simp [ramanujanPartTerm],
    ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range (M + 1),
      ramanujanPartTerm q c (M + 1) k - ramanujanPartTerm q c M k =
        c * q ^ (M + 1) * ((-1 : ℂ) ^ k * TauCeti.qPochhammer (q ^ (M + 1 - k)) q k /
          TauCeti.qPochhammer (c * q) q (k + 1) * c ^ k * q ^ (k * (k + 1) / 2)) := fun k hk ↦ by
    have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hdiff : TauCeti.qPochhammer (q ^ (M + 1 - k)) q (k + 1) -
        TauCeti.qPochhammer (q ^ (M - k)) q (k + 1) =
        q ^ (M - k) * (1 - q ^ (k + 1)) * TauCeti.qPochhammer (q ^ (M + 1 - k)) q k := by
      have h := qPochhammer_sub_mul_succ (q ^ (M - k)) q k
      rw [← pow_succ, show M - k + 1 = M + 1 - k by omega] at h; linear_combination -h
    have hpow : q ^ (M - k) * q ^ ((k + 1) * (k + 2) / 2) =
        q ^ (M + 1) * q ^ (k * (k + 1) / 2) := by
      rw [tri_succ k, ← pow_add, ← pow_add,
        show M - k + (k * (k + 1) / 2 + (k + 1)) = M + 1 + k * (k + 1) / 2 by omega]
    calc ramanujanPartTerm q c (M + 1) k - ramanujanPartTerm q c M k
        = (-1 : ℂ) ^ k * TauCeti.qPochhammer (q ^ (M + 1 - k)) q k /
            TauCeti.qPochhammer (c * q) q (k + 1) *
            (c ^ (k + 1) * (q ^ (M - k) * q ^ ((k + 1) * (k + 2) / 2))) := by
          dsimp only [ramanujanPartTerm]; rw [← sub_mul, ← sub_div, ← mul_sub, hdiff]
          field_simp [one_sub_pow_ne_zero hq (Nat.succ_pos k), qPochhammer_cq_ne_zero hc (k + 1)]
      _ = c * q ^ (M + 1) * ((-1 : ℂ) ^ k * TauCeti.qPochhammer (q ^ (M + 1 - k)) q k /
            TauCeti.qPochhammer (c * q) q (k + 1) * c ^ k * q ^ (k * (k + 1) / 2)) := by
          rw [hpow, pow_succ c k]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ramanujan_inner_telescope hc M, mul_one_div]
private lemma ramanujanPartial_eq_sum {q : ℂ} (hq : ‖q‖ < 1) {c : ℂ}
    (hc : ∀ n : ℕ, 1 - c * q ^ (n + 1) ≠ 0) (M : ℕ) :
    ramanujanPartial q c M =
      ∑ k ∈ Finset.range M, c * q ^ (k + 1) / (1 - c * q ^ (k + 1)) := by
  induction M with
  | zero => simp [ramanujanPartial]
  | succ M ih => rw [Finset.sum_range_succ, ← ih, ← ramanujanPartial_succ_sub hq hc M]; ring

/-- Meromorphic form of Ramanujan's Entry 4 (`tsum` version) for $\lVert q \rVert < 1$ and
$1 - c q^{n + 1} \ne 0$ ($n \in \mathbb{N}$). -/
theorem tsum_ramanujan_entry4_meromorphic {q : ℂ} (hq : ‖q‖ < 1) {c : ℂ}
    (hc : ∀ n : ℕ, 1 - c * q ^ (n + 1) ≠ 0) :
    (∑' n : ℕ, (-1 : ℂ) ^ n * c ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) /
      ((1 - q ^ (n + 1)) * TauCeti.qPochhammer (c * q) q (n + 1))) =
      ∑' n : ℕ, c * q ^ (n + 1) / (1 - c * q ^ (n + 1)) := by
  have hLHS : Filter.Tendsto (ramanujanPartial q c) Filter.atTop
      (nhds (∑' k : ℕ, ramanujanEntry4Term q c k)) := by
    refine (tendsto_sum_qPochhammer_pow_sub_mul hq
        (summable_norm_ramanujanEntry4Term hq hc)).congr
      fun M ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [ramanujanEntry4Term, ramanujanPartTerm, div_eq_mul_inv, mul_inv]; ring
  have hRHS := ((summable_norm_meromorphic_lambert hq c).of_norm.hasSum.tendsto_sum_nat).congr
    fun M ↦ (ramanujanPartial_eq_sum hq hc M).symm
  exact tendsto_nhds_unique hLHS hRHS

/-- Meromorphic form of Ramanujan's Entry 4 (`HasSum` version) for $\lVert q \rVert < 1$ and
$1 - c q^{n + 1} \ne 0$ ($n \in \mathbb{N}$). -/
theorem hasSum_ramanujan_entry4_meromorphic {q : ℂ} (hq : ‖q‖ < 1) {c : ℂ}
    (hc : ∀ n : ℕ, 1 - c * q ^ (n + 1) ≠ 0) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * c ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) /
      ((1 - q ^ (n + 1)) * TauCeti.qPochhammer (c * q) q (n + 1)))
      (∑' n : ℕ, c * q ^ (n + 1) / (1 - c * q ^ (n + 1))) :=
  tsum_ramanujan_entry4_meromorphic hq hc ▸ (summable_ramanujan_entry4_lhs hq hc).hasSum

private lemma tsum_meromorphic_lambert_eq_geom {q c : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) :
    (∑' n : ℕ, c * q ^ (n + 1) / (1 - c * q ^ (n + 1))) =
      ∑' m : ℕ, c ^ (m + 1) * q ^ (m + 1) / (1 - q ^ (m + 1)) := by
  let H : ℕ → ℕ → ℂ := fun n m ↦ c ^ (m + 1) * q ^ ((n + 1) * (m + 1))
  have hH_sum : Summable (Function.uncurry H) := by
    have h1 : Summable fun n : ℕ ↦ ‖(‖q‖ ^ n : ℝ)‖ := by
      simpa [Real.norm_of_nonneg (pow_nonneg (norm_nonneg q) _)] using
        summable_geometric_of_lt_one (norm_nonneg q) hq
    have h2 : Summable fun m : ℕ ↦ ‖(‖c * q‖ ^ (m + 1) : ℝ)‖ :=
      ((summable_geometric_of_lt_one (norm_nonneg (c * q)) hcq).mul_right ‖c * q‖).congr
        fun m ↦ by rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), pow_succ]
    refine Summable.of_norm_bounded (summable_mul_of_summable_norm h1 h2) fun ⟨n, m⟩ ↦ ?_
    dsimp only [Function.uncurry, H]
    rw [show c ^ (m + 1) * q ^ ((n + 1) * (m + 1)) = (q ^ (m + 1)) ^ n * (c * q) ^ (m + 1) by
      rw [show (n + 1) * (m + 1) = (m + 1) + (m + 1) * n by ring,
        pow_add q (m + 1) ((m + 1) * n), pow_mul q (m + 1) n, mul_pow]; ring,
      norm_mul, norm_pow, norm_pow, norm_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (pow_le_of_le_one (norm_nonneg q) hq.le (Nat.succ_ne_zero m)) n) (by positivity)
  have hrow : ∀ n : ℕ, (∑' m : ℕ, H n m) = c * q ^ (n + 1) / (1 - c * q ^ (n + 1)) := fun n ↦ by
    rw [tsum_congr (fun m ↦ show H n m = (c * q ^ (n + 1)) * (c * q ^ (n + 1)) ^ m by
      dsimp only [H]; rw [mul_pow, ← pow_mul, mul_comm (n + 1) (m + 1), pow_succ' c m,
        show (m + 1) * (n + 1) = (n + 1) + m * (n + 1) by ring,
        pow_add q (n + 1) (m * (n + 1)), pow_mul q (n + 1) m]; ring),
      tsum_mul_left, tsum_geometric_of_norm_lt_one (norm_mul_pow_lt_one hq hcq n), div_eq_mul_inv]
  have hcol : ∀ m : ℕ, (∑' n : ℕ, H n m) = c ^ (m + 1) * q ^ (m + 1) / (1 - q ^ (m + 1)) :=
    fun m ↦ by
      have hnorm : ‖q ^ (m + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)
      rw [tsum_congr (fun n ↦ show H n m = (c ^ (m + 1) * q ^ (m + 1)) * (q ^ (m + 1)) ^ n by
        dsimp only [H]; rw [show (n + 1) * (m + 1) = (m + 1) + (m + 1) * n by ring,
          pow_add q (m + 1) ((m + 1) * n), pow_mul q (m + 1) n, mul_assoc]),
        tsum_mul_left, tsum_geometric_of_norm_lt_one hnorm, div_eq_mul_inv]
  rw [tsum_congr fun n ↦ (hrow n).symm, ← hH_sum.tsum_comm, tsum_congr hcol]

/-- Ramanujan's Entry 4 (`HasSum` version) for $\lVert q \rVert < 1$ and $\lVert c q \rVert < 1$. -/
theorem hasSum_ramanujan_entry4 {q c : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * c ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) /
      ((1 - q ^ (n + 1)) * TauCeti.qPochhammer (c * q) q (n + 1)))
      (∑' n : ℕ, c ^ (n + 1) * q ^ (n + 1) / (1 - q ^ (n + 1))) := by
  have hc : ∀ n : ℕ, 1 - c * q ^ (n + 1) ≠ 0 := fun n h ↦ by
    have hlt := norm_mul_pow_lt_one hq hcq n
    rw [(sub_eq_zero.mp h).symm, norm_one] at hlt; exact lt_irrefl 1 hlt
  exact tsum_meromorphic_lambert_eq_geom hq hcq ▸ hasSum_ramanujan_entry4_meromorphic hq hc

/-- Ramanujan's Entry 4 (`tsum` version) for $\lVert q \rVert < 1$ and $\lVert c q \rVert < 1$. -/
theorem tsum_ramanujan_entry4 {q c : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) :
    (∑' n : ℕ, (-1 : ℂ) ^ n * c ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) /
      ((1 - q ^ (n + 1)) * TauCeti.qPochhammer (c * q) q (n + 1))) =
      ∑' n : ℕ, c ^ (n + 1) * q ^ (n + 1) / (1 - q ^ (n + 1)) :=
  (hasSum_ramanujan_entry4 hq hcq).tsum_eq

/-- Concrete counterexample witness at $q = 1 / 2$ and $c = 3$: $\lVert q \rVert < 1$ and
$1 - c q^{n + 1} \ne 0$ ($n \in \mathbb{N}$) hold and the Entry 4 left-hand side is summable,
while $\sum_{n = 1}^\infty c^n q^n / (1 - q^n)$ diverges and its totalized `tsum` ($0$) differs
from the convergent left-hand side. -/
theorem ramanujan_entry4_rhs_not_summable_witness :
    ‖(1 / 2 : ℂ)‖ < 1 ∧ (∀ n : ℕ, 1 - (3 : ℂ) * (1 / 2 : ℂ) ^ (n + 1) ≠ 0) ∧
      Summable (fun n : ℕ ↦ (-1 : ℂ) ^ n * (3 : ℂ) ^ (n + 1) *
        (1 / 2 : ℂ) ^ ((n + 1) * (n + 2) / 2) / ((1 - (1 / 2 : ℂ) ^ (n + 1)) *
          TauCeti.qPochhammer ((3 : ℂ) * (1 / 2 : ℂ)) (1 / 2 : ℂ) (n + 1))) ∧
      (¬ Summable fun n : ℕ ↦
        (3 : ℂ) ^ (n + 1) * (1 / 2 : ℂ) ^ (n + 1) / (1 - (1 / 2 : ℂ) ^ (n + 1))) ∧
      ((∑' n : ℕ, (-1 : ℂ) ^ n * (3 : ℂ) ^ (n + 1) *
        (1 / 2 : ℂ) ^ ((n + 1) * (n + 2) / 2) / ((1 - (1 / 2 : ℂ) ^ (n + 1)) *
          TauCeti.qPochhammer ((3 : ℂ) * (1 / 2 : ℂ)) (1 / 2 : ℂ) (n + 1))) ≠
        ∑' n : ℕ,
          (3 : ℂ) ^ (n + 1) * (1 / 2 : ℂ) ^ (n + 1) / (1 - (1 / 2 : ℂ) ^ (n + 1))) := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hc : ∀ n : ℕ, 1 - (3 : ℂ) * (1 / 2 : ℂ) ^ (n + 1) ≠ 0 := by
    rintro (_ | n); · norm_num
    intro h
    have hlt : ‖(3 : ℂ) * (1 / 2 : ℂ) ^ (n + 2)‖ < 1 := by
      rw [show (3 : ℂ) * (1 / 2 : ℂ) ^ (n + 2) = (3 / 4 : ℂ) * (1 / 2 : ℂ) ^ n by ring,
        norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (by norm_num)
        (pow_le_one₀ (by norm_num) (by norm_num))).trans_lt (by norm_num)
    rw [(sub_eq_zero.mp h).symm, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hnot : ¬ Summable fun n : ℕ ↦
      (3 : ℂ) ^ (n + 1) * (1 / 2 : ℂ) ^ (n + 1) / (1 - (1 / 2 : ℂ) ^ (n + 1)) := by
    intro hs
    have hzero : Filter.Tendsto
        (fun n : ℕ ↦ ‖(3 : ℂ) ^ (n + 1) * (1 / 2 : ℂ) ^ (n + 1) / (1 - (1 / 2 : ℂ) ^ (n + 1))‖)
        Filter.atTop (nhds 0) := by simpa using hs.tendsto_atTop_zero.norm
    have hge : ∀ n : ℕ,
        (1 : ℝ) ≤ ‖(3 : ℂ) ^ (n + 1) * (1 / 2 : ℂ) ^ (n + 1) / (1 - (1 / 2 : ℂ) ^ (n + 1))‖ :=
      fun n ↦ by
        have hden_pos := norm_pos_iff.mpr (one_sub_pow_ne_zero hq (Nat.succ_pos n))
        have hden_le1 : ‖(1 : ℂ) - (1 / 2 : ℂ) ^ (n + 1)‖ ≤ 1 := by
          rw [show (1 : ℂ) - (1 / 2 : ℂ) ^ (n + 1) = ((1 - (1 / 2 : ℝ) ^ (n + 1) : ℝ) : ℂ) by
            push_cast; rfl, Complex.norm_real,
            Real.norm_of_nonneg (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))]
          linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (n + 1)]
        have hnum_ge : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
        rw [← mul_pow, show (3 : ℂ) * (1 / 2 : ℂ) = (3 / 2 : ℂ) by norm_num, norm_div, norm_pow,
          show ‖(3 / 2 : ℂ)‖ = (3 / 2 : ℝ) by norm_num]
        exact (hnum_ge.trans_eq (div_one _).symm).trans
          (div_le_div_of_nonneg_left (by positivity) hden_pos hden_le1)
    linarith [le_of_tendsto_of_tendsto tendsto_const_nhds hzero (Filter.Eventually.of_forall hge)]
  refine ⟨hq, hc, summable_ramanujan_entry4_lhs hq hc, hnot, ?_⟩
  rw [tsum_ramanujan_entry4_meromorphic hq hc, tsum_eq_zero_of_not_summable hnot]
  let fR : ℕ → ℝ := fun n ↦
    (3 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) / (1 - (3 : ℝ) * (1 / 2 : ℝ) ^ (n + 1))
  have hcast : (fun n : ℕ ↦ ((fR n : ℝ) : ℂ)) = fun n : ℕ ↦
      (3 : ℂ) * (1 / 2 : ℂ) ^ (n + 1) / (1 - (3 : ℂ) * (1 / 2 : ℂ) ^ (n + 1)) := by
    ext n; dsimp only [fR]; push_cast; rfl
  have hfR_sum : Summable fR :=
    Complex.summable_ofReal.mp (hcast ▸ (summable_norm_meromorphic_lambert hq (3 : ℂ)).of_norm)
  rw [← hcast, ← Complex.ofReal_tsum]
  apply Complex.ofReal_ne_zero.mpr
  rw [← hfR_sum.sum_add_tsum_nat_add 2]
  have h01 : (∑ i ∈ Finset.range 2, fR i) = 0 := by norm_num [Finset.sum_range_succ, fR]
  rw [h01, zero_add]
  have hfR2_sum : Summable fun n : ℕ ↦ fR (n + 2) :=
    hfR_sum.comp_injective (add_left_injective 2)
  have hfR2_nn : ∀ n : ℕ, 0 ≤ fR (n + 2) := fun n ↦ by
    dsimp only [fR]
    have hle : (3 : ℝ) * (1 / 2 : ℝ) ^ (n + 2 + 1) ≤ 3 / 8 := by
      rw [show n + 2 + 1 = 3 + n by omega, pow_add]
      nlinarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
        (n := n)]
    exact div_nonneg (by positivity) (by linarith)
  exact (hfR2_sum.tsum_pos hfR2_nn 0 (by norm_num [fR])).ne'

/-- Kluyver's $q$-series identity (`HasSum` version) for $\lVert q \rVert < 1$. -/
theorem hasSum_kluyver {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * q ^ ((n + 1) * (n + 2) / 2) /
      ((1 - q ^ (n + 1)) * TauCeti.qPochhammer q q (n + 1)))
      (∑' n : ℕ, q ^ (n + 1) / (1 - q ^ (n + 1))) := by
  simpa using hasSum_ramanujan_entry4 (c := 1) hq (by simpa using hq)

/-- Kluyver's $q$-series identity (`tsum` version) for $\lVert q \rVert < 1$. -/
theorem tsum_kluyver {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1) * (n + 2) / 2) /
      ((1 - q ^ (n + 1)) * TauCeti.qPochhammer q q (n + 1))) =
      ∑' n : ℕ, q ^ (n + 1) / (1 - q ^ (n + 1)) :=
  (hasSum_kluyver hq).tsum_eq

end RamanujanEntry4

end Papers.arxiv_2210_03457
