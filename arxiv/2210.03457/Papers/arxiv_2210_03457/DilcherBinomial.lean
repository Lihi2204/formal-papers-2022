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
# Dilcher's Binomial $q$-Series Identity and Uchimura's Identity

This module formalizes with standard Lean axioms Dilcher's binomial $q$-series identity and
Uchimura's identity from Section 1 of Agarwal, Bhoria, Eyyunni, and Maji (`arXiv:2210.03457v1`):
- defines the nested Lambert sums `dilcherNestedPartial` and `dilcherNestedSum`, proves
  summability and partial-sum convergence for $k \ge 1$ and $\lVert q \rVert < 1$;
- equates both $q^{-\binom{k}{2}} \sum_{n = 1}^\infty (-1)^{n - 1} q^{\binom{n + k}{2}} /
  ((1 - q^n)^k (q; q)_n)$ and $\sum_{n = k}^\infty \binom{n}{k} q^n (q^{n + 1}; q)_\infty$ to
  `dilcherNestedSum k q`;
- deduces Uchimura's $k = 1$ three-way identity and gives a concrete nonvanishing witness at
  $(k, q) = (2, 1 / 2)$.

## Main declarations
- `Papers.arxiv_2210_03457.dilcherNestedPartial`, `dilcherNestedPartial_def`,
  `dilcherNestedPartial_zero`, `dilcherNestedPartial_succ`
- `Papers.arxiv_2210_03457.dilcherNestedSum`, `dilcherNestedSum_def`, `dilcherNestedSum_zero`,
  `dilcherNestedSum_succ`, `dilcherNestedSum_one`, `dilcherNestedSum_two`
- `Papers.arxiv_2210_03457.summable_dilcherNestedSum`, `tendsto_dilcherNestedPartial`
- `Papers.arxiv_2210_03457.dilcher_binomial_qseries`, `dilcher_binomial_qseries_zpow`
- `Papers.arxiv_2210_03457.uchimura_qseries_identity`, `dilcher_qseries_half_witness`

## Source correspondence
Source file: `main.tex` (`arXiv:2210.03457v1`):
- : `uchimura_qseries_identity`.
- : `dilcherNestedPartial`, `dilcherNestedSum`,
  `tendsto_dilcherNestedPartial`, `dilcher_binomial_qseries`, `dilcher_binomial_qseries_zpow`,
  `dilcher_qseries_half_witness`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2210_03457

open scoped Finset Topology
open QCalculus

section Helpers

private lemma choose_two_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right, add_comm]
private lemma choose_two_add (a b : ℕ) : (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  induction b with
  | zero => simp
  | succ b ih => rw [← add_assoc, choose_two_succ, ih, choose_two_succ, Nat.mul_succ]; omega
private lemma tri_eq_choose_two (n : ℕ) : n * (n + 1) / 2 = (n + 1).choose 2 := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]
private lemma tri_succ (k : ℕ) : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
  rw [tri_eq_choose_two (k + 1), tri_eq_choose_two k, choose_two_succ]
private lemma one_sub_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {n : ℕ} (hn : 1 ≤ n) :
    1 - q ^ n ≠ 0 := fun h ↦ by
  have hlt : ‖q ^ n‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  rw [(sub_eq_zero.mp h).symm, norm_one] at hlt; exact lt_irrefl 1 hlt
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
private noncomputable def lambertNormSum (q : ℂ) : ℝ :=
  ∑' j : ℕ, ‖q ^ (j + 1) / (1 - q ^ (j + 1))‖
private lemma summable_lambertNorm {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun j : ℕ ↦ ‖q ^ (j + 1) / (1 - q ^ (j + 1))‖ := by
  have hu : Summable fun n : ℕ ↦ ‖q‖ ^ (n + 1) :=
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖q‖).congr
      fun n ↦ by rw [pow_succ]; ring
  exact summable_norm_div_of_tendsto one_ne_zero hu
    (by simpa using tendsto_const_nhds.sub (tendsto_pow_succ_zero hq)) fun n ↦ by rw [norm_pow]
private lemma lambertNormSum_nonneg (q : ℂ) : 0 ≤ lambertNormSum q :=
  tsum_nonneg fun _ ↦ norm_nonneg _
private lemma norm_sum_mul_le {ι : Type*} (s : Finset ι) (f g : ι → ℂ) (B : ℝ)
    (hg : ∀ i ∈ s, ‖g i‖ ≤ B) : ‖∑ i ∈ s, f i * g i‖ ≤ (∑ i ∈ s, ‖f i‖) * B := by
  rw [Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hg i hi) (norm_nonneg _)

end Helpers

section DilcherNestedSums

/-- Finite nested Lambert partial sum of depth `r` up to `M`. -/
noncomputable def dilcherNestedPartial : ℕ → ℕ → ℂ → ℂ
  | 0, _, _ => 1
  | r + 1, M, q => ∑ j ∈ Finset.Icc 1 M, q ^ j / (1 - q ^ j) * dilcherNestedPartial r j q

/-- Structural unfolding of `dilcherNestedPartial`. -/
theorem dilcherNestedPartial_def (r M : ℕ) (q : ℂ) :
    dilcherNestedPartial r M q = match r with
      | 0 => 1
      | r + 1 => ∑ j ∈ Finset.Icc 1 M, q ^ j / (1 - q ^ j) * dilcherNestedPartial r j q := by
  cases r <;> rfl

/-- At depth `0`, `dilcherNestedPartial 0 M q` equals `1`. -/
@[simp, grind =]
theorem dilcherNestedPartial_zero (M : ℕ) (q : ℂ) : dilcherNestedPartial 0 M q = 1 := by rfl

/-- Successor recurrence for `dilcherNestedPartial`. -/
@[simp, grind =]
theorem dilcherNestedPartial_succ (r M : ℕ) (q : ℂ) : dilcherNestedPartial (r + 1) M q =
    ∑ j ∈ Finset.Icc 1 M, q ^ j / (1 - q ^ j) * dilcherNestedPartial r j q := by rfl

/-- Infinite nested Lambert sum of depth `k`: `1` at `k = 0`, and for `k ≥ 1` equal to
$\sum_{j_1 = 1}^\infty \frac{q^{j_1}}{1 - q^{j_1}} \cdots
\sum_{j_k = 1}^{j_{k - 1}} \frac{q^{j_k}}{1 - q^{j_k}}$. -/
noncomputable def dilcherNestedSum (k : ℕ) (q : ℂ) : ℂ :=
  if k = 0 then 1
  else ∑' j : ℕ, q ^ (j + 1) / (1 - q ^ (j + 1)) * dilcherNestedPartial (k - 1) (j + 1) q

/-- Definitional unfolding of `dilcherNestedSum`. -/
theorem dilcherNestedSum_def (k : ℕ) (q : ℂ) : dilcherNestedSum k q = if k = 0 then 1 else
    ∑' j : ℕ, q ^ (j + 1) / (1 - q ^ (j + 1)) * dilcherNestedPartial (k - 1) (j + 1) q := by rfl

/-- At depth `0`, `dilcherNestedSum 0 q` equals `1`. -/
@[simp, grind =]
theorem dilcherNestedSum_zero (q : ℂ) : dilcherNestedSum 0 q = 1 := by simp [dilcherNestedSum_def]

/-- Successor formula for `dilcherNestedSum`. -/
theorem dilcherNestedSum_succ (r : ℕ) (q : ℂ) : dilcherNestedSum (r + 1) q =
    ∑' j : ℕ, q ^ (j + 1) / (1 - q ^ (j + 1)) * dilcherNestedPartial r (j + 1) q := by
  simp [dilcherNestedSum_def]

/-- At depth $k = 1$, `dilcherNestedSum 1 q` equals $\sum_{j = 1}^\infty q^j / (1 - q^j)$. -/
theorem dilcherNestedSum_one (q : ℂ) :
    dilcherNestedSum 1 q = ∑' j : ℕ, q ^ (j + 1) / (1 - q ^ (j + 1)) := by
  simp [dilcherNestedSum_succ]

/-- At depth $k = 2$, `dilcherNestedSum 2 q` expands as the double nested Lambert sum. -/
theorem dilcherNestedSum_two (q : ℂ) :
    dilcherNestedSum 2 q = ∑' j₁ : ℕ, q ^ (j₁ + 1) / (1 - q ^ (j₁ + 1)) *
      ∑ j₂ ∈ Finset.Icc 1 (j₁ + 1), q ^ j₂ / (1 - q ^ j₂) := by
  simp [dilcherNestedSum_succ]

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (M : ℕ) :
    (∑ j ∈ Finset.Icc 1 M, f j) = ∑ j ∈ Finset.range M, f (j + 1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos M), Finset.sum_range_succ, ih]
private lemma norm_dilcherNestedPartial_le {q : ℂ} (hq : ‖q‖ < 1) (r M : ℕ) :
    ‖dilcherNestedPartial r M q‖ ≤ lambertNormSum q ^ r := by
  induction r generalizing M with
  | zero => simp
  | succ r ih =>
    rw [dilcherNestedPartial_succ, sum_Icc_one_eq_sum_range, pow_succ']
    exact (norm_sum_mul_le _ _ _ _ fun j _ ↦ ih (j + 1)).trans
      (mul_le_mul_of_nonneg_right
        ((summable_lambertNorm hq).sum_le_tsum (Finset.range M) fun _ _ ↦ norm_nonneg _)
        (pow_nonneg (lambertNormSum_nonneg q) r))

/-- Summability of the outer series defining `dilcherNestedSum (r + 1) q` for
$\lVert q \rVert < 1$. -/
theorem summable_dilcherNestedSum {q : ℂ} (hq : ‖q‖ < 1) (r : ℕ) :
    Summable fun j : ℕ ↦ q ^ (j + 1) / (1 - q ^ (j + 1)) * dilcherNestedPartial r (j + 1) q :=
  Summable.of_norm_bounded ((summable_lambertNorm hq).mul_right (lambertNormSum q ^ r)) fun j ↦ by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_dilcherNestedPartial_le hq r (j + 1)) (norm_nonneg _)

/-- For $k \ge 1$ and $\lVert q \rVert < 1$, `dilcherNestedPartial k M q` converges to
`dilcherNestedSum k q` as $M \to \infty$. -/
theorem tendsto_dilcherNestedPartial {k : ℕ} (hk : 1 ≤ k) {q : ℂ} (hq : ‖q‖ < 1) :
    Filter.Tendsto (fun M : ℕ ↦ dilcherNestedPartial k M q) Filter.atTop
      (nhds (dilcherNestedSum k q)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); rw [dilcherNestedSum_succ]
  exact (summable_dilcherNestedSum hq r).hasSum.tendsto_sum_nat.congr fun M ↦ by
    rw [dilcherNestedPartial_succ, sum_Icc_one_eq_sum_range]

end DilcherNestedSums

section DilcherPartA

private noncomputable def dilcherBinomPartial (q : ℂ) (k M : ℕ) : ℂ :=
  ∑ m ∈ Finset.range M, (-1 : ℂ) ^ m * QAnalogue.qBinom q M (m + 1) *
    q ^ ((m + 1 + k).choose 2 - k.choose 2) / (1 - q ^ (m + 1)) ^ k
private lemma cauchy_qBinom_alternating_eq_zero {R : Type*} [CommRing R] (q : R) (M : ℕ) :
    (∑ n ∈ Finset.range (M + 2), (-1 : R) ^ n * QAnalogue.qBinom q (M + 1) n * q ^ (n.choose 2)) =
      0 := by
  let g : ℕ → ℕ → R := fun m n ↦ (-1 : R) ^ n * QAnalogue.qBinom q m n * q ^ (n.choose 2)
  have hstep : ∀ m : ℕ, (∑ n ∈ Finset.range (m + 2), g (m + 1) n) =
      (1 - q ^ m) * ∑ n ∈ Finset.range (m + 1), g m n := fun m ↦ by
    rw [Finset.sum_range_succ' (g (m + 1)) (m + 1)]
    have hsplit : (∑ n ∈ Finset.range (m + 1), g (m + 1) (n + 1)) =
        (∑ n ∈ Finset.range (m + 1), g m (n + 1)) - q ^ m * ∑ n ∈ Finset.range (m + 1), g m n := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnm : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      dsimp only [g]
      rw [QAnalogue.qBinom_succ_succ', choose_two_succ n, pow_add q (n.choose 2) n,
        pow_succ (-1 : R) n]
      have hpow : q ^ (m - n) * q ^ n = q ^ m := by rw [← pow_add, Nat.sub_add_cancel hnm]
      linear_combination ((-1 : R) ^ n * QAnalogue.qBinom q m n * q ^ (n.choose 2)) * (-hpow)
    have hfirst : (∑ n ∈ Finset.range (m + 1), g m (n + 1)) + 1 =
        ∑ n ∈ Finset.range (m + 1), g m n := by
      rw [Finset.sum_range_succ (fun n ↦ g m (n + 1)) m, Finset.sum_range_succ' (g m) m]; simp [g]
    rw [show g (m + 1) 0 = 1 by simp [g], hsplit]; linear_combination hfirst
  induction M with
  | zero => rw [hstep 0, pow_zero, sub_self, zero_mul]
  | succ M ih => rw [hstep (M + 1), ih, mul_zero]
private lemma dilcherBinomPartial_zero_succ (q : ℂ) (M : ℕ) :
    dilcherBinomPartial q 0 (M + 1) = 1 := by
  have hcauchy := cauchy_qBinom_alternating_eq_zero q M
  rw [Finset.sum_range_succ'] at hcauchy
  simp only [Nat.choose_zero_succ, pow_zero, QAnalogue.qBinom_zero_right, mul_one] at hcauchy
  rw [dilcherBinomPartial]
  simp only [add_zero, Nat.choose_zero_succ, Nat.sub_zero, pow_zero, div_one]
  have hneg : ∀ j : ℕ, (-1 : ℂ) ^ (j + 1) * QAnalogue.qBinom q (M + 1) (j + 1) *
      q ^ ((j + 1).choose 2) = -((-1 : ℂ) ^ j * QAnalogue.qBinom q (M + 1) (j + 1) *
        q ^ ((j + 1).choose 2)) := fun j ↦ by rw [pow_succ (-1 : ℂ) j]; ring
  simp only [hneg, Finset.sum_neg_distrib] at hcauchy; linear_combination -hcauchy
private lemma qBinom_mul_one_sub_pow (q : ℂ) (M m : ℕ) :
    QAnalogue.qBinom q (M + 1) (m + 1) * (1 - q ^ (m + 1)) =
      (1 - q ^ (M + 1)) * QAnalogue.qBinom q M m := by
  calc QAnalogue.qBinom q (M + 1) (m + 1) * (1 - q ^ (m + 1))
      = (1 - q) * (QAnalogue.qBinom q (M + 1) (m + 1) * QAnalogue.qInt q (m + 1)) := by
        rw [← QAnalogue.one_sub_mul_qInt]; ring
    _ = ((1 - q) * QAnalogue.qInt q (M + 1)) * QAnalogue.qBinom q M m := by
        rw [QAnalogue.qBinom_succ_mul_qInt]; ring
    _ = (1 - q ^ (M + 1)) * QAnalogue.qBinom q M m := by rw [QAnalogue.one_sub_mul_qInt]
private lemma dilcherBinomPartial_succ_sub {q : ℂ} (hq : ‖q‖ < 1) (k M : ℕ) :
    dilcherBinomPartial q (k + 1) (M + 1) - dilcherBinomPartial q (k + 1) M =
      q ^ (M + 1) / (1 - q ^ (M + 1)) * dilcherBinomPartial q k (M + 1) := by
  have hpad : dilcherBinomPartial q (k + 1) M =
      ∑ m ∈ Finset.range (M + 1), (-1 : ℂ) ^ m * QAnalogue.qBinom q M (m + 1) *
        q ^ ((m + 1 + (k + 1)).choose 2 - (k + 1).choose 2) / (1 - q ^ (m + 1)) ^ (k + 1) := by
    rw [dilcherBinomPartial, Finset.sum_range_succ,
      QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self M), mul_zero, zero_mul, zero_div, add_zero]
  rw [dilcherBinomPartial, hpad, ← Finset.sum_sub_distrib, dilcherBinomPartial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hdiff : QAnalogue.qBinom q (M + 1) (m + 1) - QAnalogue.qBinom q M (m + 1) =
      q ^ (M - m) * QAnalogue.qBinom q M m := by rw [QAnalogue.qBinom_succ_succ']; ring
  have hpow : q ^ (M - m) * q ^ ((m + 1 + (k + 1)).choose 2 - (k + 1).choose 2) =
      q ^ (M + 1) * q ^ ((m + 1 + k).choose 2 - k.choose 2) := by
    rw [← pow_add, ← pow_add, choose_two_add (m + 1) (k + 1), choose_two_add (m + 1) k,
      Nat.mul_succ (m + 1) k,
      show (M - m) + ((m + 1).choose 2 + (k + 1).choose 2 + ((m + 1) * k + (m + 1)) -
        (k + 1).choose 2) =
        (M + 1) + ((m + 1).choose 2 + k.choose 2 + (m + 1) * k - k.choose 2) by omega]
  have habs := qBinom_mul_one_sub_pow q M m
  rw [← sub_div, ← sub_mul, ← mul_sub, hdiff, pow_succ' (1 - q ^ (m + 1)) k]
  field_simp [one_sub_pow_ne_zero hq (Nat.succ_pos m), one_sub_pow_ne_zero hq (Nat.succ_pos M)]
  calc q ^ (M - m) * QAnalogue.qBinom q M m *
        q ^ ((m + 1 + (k + 1)).choose 2 - (k + 1).choose 2) * (1 - q ^ (M + 1))
      = ((1 - q ^ (M + 1)) * QAnalogue.qBinom q M m) *
          (q ^ (M - m) * q ^ ((m + 1 + (k + 1)).choose 2 - (k + 1).choose 2)) := by ring
    _ = (1 - q ^ (m + 1)) * q ^ (M + 1) * QAnalogue.qBinom q (M + 1) (m + 1) *
          q ^ ((m + 1 + k).choose 2 - k.choose 2) := by rw [← habs, hpow]; ring
private lemma dilcherBinomPartial_eq_nested {q : ℂ} (hq : ‖q‖ < 1) :
    ∀ k M : ℕ, (1 ≤ k ∨ 1 ≤ M) → dilcherBinomPartial q k M = dilcherNestedPartial k M q := by
  intro k; induction k with
  | zero =>
    rintro M (hk | hM); · omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
    rw [dilcherBinomPartial_zero_succ, dilcherNestedPartial_zero]
  | succ k ih =>
    intro M _; induction M with
    | zero => simp [dilcherBinomPartial]
    | succ M ihM =>
      rw [dilcherNestedPartial_succ, Finset.sum_Icc_succ_top (Nat.succ_pos M),
        ← dilcherNestedPartial_succ, ← ihM (Or.inl (Nat.succ_pos k)),
        ← ih (M + 1) (Or.inr (Nat.succ_pos M))]
      linear_combination dilcherBinomPartial_succ_sub hq k M
private noncomputable def dilcherMidTerm (q : ℂ) (k n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ ((n + 1 + k).choose 2 - k.choose 2) /
    ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1))
private lemma qBinom_eq_qPochhammer_pow_div {q : ℂ} (hq : ‖q‖ < 1) {M n : ℕ} (h : n + 1 ≤ M) :
    QAnalogue.qBinom q M (n + 1) =
      TauCeti.qPochhammer (q ^ (M - n)) q (n + 1) / TauCeti.qPochhammer q q (n + 1) := by
  rw [qBinom_eq_qPochhammer_div_of_norm_lt_one hq h]
  have hsplit : TauCeti.qPochhammer q q M =
      TauCeti.qPochhammer q q (M - (n + 1)) * TauCeti.qPochhammer (q ^ (M - n)) q (n + 1) := by
    conv_lhs => rw [show M = (M - (n + 1)) + (n + 1) by omega]
    rw [TauCeti.qPochhammer_add, ← pow_succ', show M - (n + 1) + 1 = M - n by omega]
  rw [hsplit]
  field_simp [qPochhammer_self_ne_zero_of_norm_lt_one hq (M - (n + 1)),
    qPochhammer_self_ne_zero_of_norm_lt_one hq (n + 1)]
private lemma summable_norm_dilcherMidTerm {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    Summable fun n : ℕ ↦ ‖dilcherMidTerm q k n‖ := by
  have hL : TauCeti.qPochhammerInf q q ≠ 0 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have h1q : Filter.Tendsto (fun n : ℕ ↦ (1 - q ^ (n + 1)) ^ k) Filter.atTop (nhds 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℂ))).sub (tendsto_pow_succ_zero hq)).pow k
  have hpoch := (TauCeti.tendsto_qPochhammer hq q).comp (Filter.tendsto_add_atTop_nat 1)
  refine summable_norm_div_of_tendsto hL (summable_pow_mul_pow_tri hq 1 zero_le_one)
    (by simpa only [Function.comp_apply, one_mul] using h1q.mul hpoch) fun n ↦ ?_
  have hexp_ge : (n + 1) * (n + 2) / 2 ≤ (n + 1 + k).choose 2 - k.choose 2 := by
    rw [tri_eq_choose_two (n + 1), choose_two_succ (n + 1), choose_two_add (n + 1) k]
    have := Nat.le_mul_of_pos_right (n + 1) hk; omega
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, one_pow, one_mul]
  exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hexp_ge
private lemma dilcher_mid_eq_nested {k : ℕ} (hk : 1 ≤ k) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1 + k).choose 2 - k.choose 2) /
        ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1))) = dilcherNestedSum k q := by
  have hLHS : Filter.Tendsto (dilcherBinomPartial q k) Filter.atTop
      (nhds (∑' n : ℕ, dilcherMidTerm q k n)) := by
    refine (tendsto_sum_qPochhammer_pow_sub_mul hq (summable_norm_dilcherMidTerm hq hk)).congr
      fun M ↦ Finset.sum_congr rfl fun n hn ↦ ?_
    simp only [dilcherMidTerm, qBinom_eq_qPochhammer_pow_div hq (Finset.mem_range.mp hn),
      div_eq_mul_inv, mul_inv]; ring
  have hRHS := (tendsto_dilcherNestedPartial hk hq).congr fun M ↦
    (dilcherBinomPartial_eq_nested hq k M (Or.inl hk)).symm
  exact tendsto_nhds_unique hLHS hRHS

end DilcherPartA

section DilcherPartB

private noncomputable def dilcherTailTerm (q : ℂ) (k m n : ℕ) : ℂ :=
  ((n + k).choose k : ℂ) * (q ^ (m + 1)) ^ (n + k) / TauCeti.qPochhammer q q (n + k)
private noncomputable def dilcherTailRaw (q : ℂ) (k m : ℕ) : ℂ :=
  ∑' n : ℕ, dilcherTailTerm q k m n
private noncomputable def dilcherTail (q : ℂ) (k m : ℕ) : ℂ :=
  TauCeti.qPochhammerInf (q ^ (m + 1)) q * dilcherTailRaw q k m
private lemma exists_inv_qPochhammer_self_le {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ C > (0 : ℝ), ∀ N : ℕ, ‖(TauCeti.qPochhammer q q N)⁻¹‖ ≤ C := by
  have hL : TauCeti.qPochhammerInf q q ≠ 0 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  obtain ⟨B, hB⟩ := (((TauCeti.tendsto_qPochhammer hq q).inv₀ hL).norm).bddAbove_range
  exact ⟨max B 1, by positivity, fun N ↦ (hB ⟨N, rfl⟩).trans (le_max_left B 1)⟩
private lemma norm_dilcherTailTerm_le {q : ℂ} (hq : ‖q‖ < 1) {C : ℝ}
    (hC : ∀ N : ℕ, ‖(TauCeti.qPochhammer q q N)⁻¹‖ ≤ C) (k m n : ℕ) :
    ‖dilcherTailTerm q k m n‖ ≤
      C * (‖q‖ ^ k) ^ (m + 1) * (((n + k).choose k : ℝ) * ‖q‖ ^ n) := by
  have hexp : ‖(q ^ (m + 1)) ^ (n + k)‖ = (‖q‖ ^ (m + 1)) ^ n * (‖q‖ ^ k) ^ (m + 1) := by
    rw [norm_pow, norm_pow, pow_add (‖q‖ ^ (m + 1)) n k,
      ← pow_mul ‖q‖ (m + 1) k, mul_comm (m + 1) k, pow_mul ‖q‖ k (m + 1)]
  have hqmn : (‖q‖ ^ (m + 1)) ^ n ≤ ‖q‖ ^ n :=
    pow_le_pow_left₀ (by positivity)
      (pow_le_of_le_one (norm_nonneg q) hq.le (Nat.succ_ne_zero m)) n
  rw [dilcherTailTerm, div_eq_mul_inv, norm_mul, norm_mul, Complex.norm_natCast, hexp]
  calc ((n + k).choose k : ℝ) * ((‖q‖ ^ (m + 1)) ^ n * (‖q‖ ^ k) ^ (m + 1)) *
        ‖(TauCeti.qPochhammer q q (n + k))⁻¹‖
      ≤ ((n + k).choose k : ℝ) * (‖q‖ ^ n * (‖q‖ ^ k) ^ (m + 1)) * C := by gcongr; exact hC _
    _ = C * (‖q‖ ^ k) ^ (m + 1) * (((n + k).choose k : ℝ) * ‖q‖ ^ n) := by ring
private lemma summable_norm_dilcherTailTerm {q : ℂ} (hq : ‖q‖ < 1) (k m : ℕ) :
    Summable fun n : ℕ ↦ ‖dilcherTailTerm q k m n‖ := by
  obtain ⟨C, _, hC⟩ := exists_inv_qPochhammer_self_le hq
  exact Summable.of_norm_bounded ((summable_choose_mul_geometric_of_norm_lt_one k
    (by rwa [Real.norm_of_nonneg (norm_nonneg q)])).mul_left (C * (‖q‖ ^ k) ^ (m + 1))) fun n ↦ by
      rw [norm_norm]; exact norm_dilcherTailTerm_le hq hC k m n
private lemma dilcherTail_zero {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) : dilcherTail q 0 m = 1 := by
  have hqm : ‖q ^ (m + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)
  simp only [dilcherTail, dilcherTailRaw, dilcherTailTerm, add_zero, Nat.choose_zero_right,
    Nat.cast_one, one_mul, tsum_inv_qPochhammer_mul_pow hq hqm, mul_one_div,
    div_self (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hqm)]
private lemma dilcherTailRaw_recurrence {q : ℂ} (hq : ‖q‖ < 1) (r m : ℕ) :
    (1 - q ^ (m + 1)) * dilcherTailRaw q (r + 1) m - dilcherTailRaw q (r + 1) (m + 1) =
      q ^ (m + 1) * dilcherTailRaw q r m := by
  have hs_r1_m := (summable_norm_dilcherTailTerm hq (r + 1) m).of_norm
  have hs_r1_m1 := (summable_norm_dilcherTailTerm hq (r + 1) (m + 1)).of_norm
  have hs_r_m := (summable_norm_dilcherTailTerm hq r m).of_norm
  let u : ℕ → ℂ := fun n ↦ ((n + r + 1).choose (r + 1) : ℂ) * (q ^ (m + 1)) ^ (n + r + 1) /
    TauCeti.qPochhammer q q (n + r)
  have hterm : ∀ n : ℕ, dilcherTailTerm q (r + 1) m n - dilcherTailTerm q (r + 1) (m + 1) n =
      u n := fun n ↦ by
    have hpoch : TauCeti.qPochhammer q q (n + (r + 1)) =
        TauCeti.qPochhammer q q (n + r) * (1 - q ^ (n + r + 1)) := by
      rw [← add_assoc, TauCeti.qPochhammer_succ, ← pow_succ']
    dsimp only [dilcherTailTerm, u]
    rw [pow_succ q (m + 1), mul_pow, hpoch, show n + (r + 1) = n + r + 1 by omega]
    field_simp [one_sub_pow_ne_zero hq (Nat.succ_pos _),
      qPochhammer_self_ne_zero_of_norm_lt_one hq (n + r)]
  have hdiff : dilcherTailRaw q (r + 1) m - dilcherTailRaw q (r + 1) (m + 1) = ∑' n : ℕ, u n := by
    rw [dilcherTailRaw, dilcherTailRaw, ← hs_r1_m.tsum_sub hs_r1_m1]; exact tsum_congr hterm
  have hcomb_sum : Summable u := (hs_r1_m.sub hs_r1_m1).congr hterm
  have hs_r_shift : Summable fun n : ℕ ↦ dilcherTailTerm q r m (n + 1) :=
    hs_r_m.comp_injective Nat.succ_injective
  have hpascal : (∑' n : ℕ, u n) =
      q ^ (m + 1) * dilcherTailRaw q (r + 1) m + q ^ (m + 1) * dilcherTailRaw q r m := by
    rw [hcomb_sum.tsum_eq_zero_add, dilcherTailRaw, dilcherTailRaw, hs_r_m.tsum_eq_zero_add,
      mul_add]
    have htail : (∑' n : ℕ, u (n + 1)) =
        q ^ (m + 1) * (∑' n : ℕ, dilcherTailTerm q (r + 1) m n) +
        q ^ (m + 1) * (∑' n : ℕ, dilcherTailTerm q r m (n + 1)) := by
      rw [← tsum_mul_left, ← tsum_mul_left,
        ← (hs_r1_m.mul_left (q ^ (m + 1))).tsum_add (hs_r_shift.mul_left (q ^ (m + 1)))]
      refine tsum_congr fun n ↦ ?_
      dsimp only [u, dilcherTailTerm]
      have hch : (n + 1 + r + 1).choose (r + 1) =
          (n + (r + 1)).choose (r + 1) + (n + 1 + r).choose r := by
        rw [show n + 1 + r + 1 = (n + 1 + r) + 1 by omega, Nat.choose_succ_succ',
          show n + 1 + r = n + (r + 1) by omega, add_comm]
      rw [hch, Nat.cast_add, show n + 1 + r + 1 = (n + (r + 1)) + 1 by omega,
        pow_succ' (q ^ (m + 1)) (n + (r + 1)), show n + 1 + r = n + (r + 1) by omega]; ring
    have h0 : u 0 = q ^ (m + 1) * dilcherTailTerm q r m 0 := by
      simp [u, dilcherTailTerm, pow_succ']; ring
    rw [h0, htail]; ring
  rw [hpascal] at hdiff; linear_combination hdiff
private lemma dilcherTail_sub_succ {q : ℂ} (hq : ‖q‖ < 1) (r m : ℕ) :
    dilcherTail q (r + 1) m - dilcherTail q (r + 1) (m + 1) =
      q ^ (m + 1) / (1 - q ^ (m + 1)) * dilcherTail q r m := by
  have hrec := dilcherTailRaw_recurrence hq r m
  have hshift : TauCeti.qPochhammerInf (q ^ (m + 1)) q =
      (1 - q ^ (m + 1)) * TauCeti.qPochhammerInf (q ^ (m + 2)) q := by
    rw [TauCeti.qPochhammerInf_eq_mul_shift hq (q ^ (m + 1)), ← pow_succ]
  calc dilcherTail q (r + 1) m - dilcherTail q (r + 1) (m + 1)
      = TauCeti.qPochhammerInf (q ^ (m + 2)) q *
          ((1 - q ^ (m + 1)) * dilcherTailRaw q (r + 1) m - dilcherTailRaw q (r + 1) (m + 1)) := by
        dsimp only [dilcherTail]; rw [hshift]; ring
    _ = TauCeti.qPochhammerInf (q ^ (m + 2)) q * (q ^ (m + 1) * dilcherTailRaw q r m) := by
        rw [hrec]
    _ = q ^ (m + 1) / (1 - q ^ (m + 1)) * dilcherTail q r m := by
        dsimp only [dilcherTail]; rw [hshift]; field_simp [one_sub_pow_ne_zero hq (Nat.succ_pos m)]
private lemma tendsto_dilcherTail_atTop {q : ℂ} (hq : ‖q‖ < 1) (r : ℕ) :
    Filter.Tendsto (dilcherTail q (r + 1)) Filter.atTop (nhds 0) := by
  obtain ⟨C, _, hC⟩ := exists_inv_qPochhammer_self_le hq
  have hchoose_sum : Summable fun n : ℕ ↦ ((n + (r + 1)).choose (r + 1) : ℝ) * ‖q‖ ^ n :=
    summable_choose_mul_geometric_of_norm_lt_one (r + 1)
      (by rwa [Real.norm_of_nonneg (norm_nonneg q)])
  set S : ℝ := ∑' n : ℕ, ((n + (r + 1)).choose (r + 1) : ℝ) * ‖q‖ ^ n
  have hraw : Filter.Tendsto (dilcherTailRaw q (r + 1)) Filter.atTop (nhds 0) := by
    have hqr : ‖q‖ ^ (r + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero r)
    have hbound : Filter.Tendsto (fun m : ℕ ↦ C * (‖q‖ ^ (r + 1)) ^ (m + 1) * S)
        Filter.atTop (nhds 0) := by
      simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hqr).comp
        (Filter.tendsto_add_atTop_nat 1)).const_mul C).mul_const S
    refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hbound
    rw [sub_zero, dilcherTailRaw]
    have hs := summable_norm_dilcherTailTerm hq (r + 1) m
    refine (norm_tsum_le_tsum_norm hs).trans ?_
    rw [← tsum_mul_left]
    exact hs.tsum_le_tsum (norm_dilcherTailTerm_le hq hC (r + 1) m) (hchoose_sum.mul_left _)
  have hmul :=
    (TauCeti.tendsto_qPochhammerInf_of_tendsto_zero hq (tendsto_pow_succ_zero hq)).mul hraw
  rw [mul_zero] at hmul; exact hmul.congr fun _ ↦ rfl
private lemma tendsto_dilcherTail_sub {q : ℂ} (hq : ‖q‖ < 1) (r m : ℕ) :
    Filter.Tendsto (fun N : ℕ ↦ dilcherTail q (r + 1) m - dilcherTail q (r + 1) (N + m))
      Filter.atTop (nhds (dilcherTail q (r + 1) m)) := by
  simpa only [Function.comp_apply, sub_zero] using
    tendsto_const_nhds.sub ((tendsto_dilcherTail_atTop hq r).comp (Filter.tendsto_add_atTop_nat m))
private lemma dilcherTail_sub_add {q : ℂ} (hq : ‖q‖ < 1) (r m N : ℕ) :
    dilcherTail q (r + 1) m - dilcherTail q (r + 1) (N + m) =
      ∑ d ∈ Finset.range N,
        q ^ (d + m + 1) / (1 - q ^ (d + m + 1)) * dilcherTail q r (d + m) := by
  have h := Finset.sum_range_sub' (fun d ↦ dilcherTail q (r + 1) (d + m)) N
  rw [zero_add] at h; rw [← h]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [Nat.succ_add, dilcherTail_sub_succ hq r (d + m)]
private lemma norm_dilcherTail_le {q : ℂ} (hq : ‖q‖ < 1) (r m : ℕ) :
    ‖dilcherTail q r m‖ ≤ lambertNormSum q ^ r := by
  induction r generalizing m with
  | zero => simp [dilcherTail_zero hq m]
  | succ r ih =>
    refine le_of_tendsto (tendsto_dilcherTail_sub hq r m).norm (Filter.Eventually.of_forall
      fun N ↦ ?_)
    rw [dilcherTail_sub_add hq r m N, pow_succ']
    refine (norm_sum_mul_le _ _ _ _ fun d _ ↦ ih (d + m)).trans
      (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (lambertNormSum_nonneg q) r))
    have hmap := (summable_lambertNorm hq).sum_le_tsum
      ((Finset.range N).map ⟨fun d ↦ d + m, add_left_injective m⟩) fun _ _ ↦ norm_nonneg _
    rwa [Finset.sum_map] at hmap
private lemma dilcherTail_succ_eq_tsum_ite {q : ℂ} (hq : ‖q‖ < 1) (r m : ℕ) :
    dilcherTail q (r + 1) m =
      ∑' j : ℕ, if m ≤ j then q ^ (j + 1) / (1 - q ^ (j + 1)) * dilcherTail q r j else 0 := by
  let g : ℕ → ℂ := fun j ↦
    if m ≤ j then q ^ (j + 1) / (1 - q ^ (j + 1)) * dilcherTail q r j else 0
  have hg_norm : Summable fun j : ℕ ↦ ‖g j‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      ((summable_lambertNorm hq).mul_right (lambertNormSum q ^ r))
    dsimp only [g]; split_ifs
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_dilcherTail_le hq r j) (norm_nonneg _)
    · rw [norm_zero]; exact mul_nonneg (norm_nonneg _) (pow_nonneg (lambertNormSum_nonneg q) r)
  have htel : HasSum (fun d : ℕ ↦ g (d + m)) (dilcherTail q (r + 1) m) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm (hg_norm.comp_injective (add_left_injective m))]
    refine (tendsto_dilcherTail_sub hq r m).congr fun N ↦ ?_
    rw [dilcherTail_sub_add hq r m N]; exact Finset.sum_congr rfl fun d _ ↦ by simp [g]
  have hvan : ∑ j ∈ Finset.range m, g j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [g, not_le_of_gt (Finset.mem_range.mp hj)]
  rw [← hg_norm.of_norm.sum_add_tsum_nat_add m, hvan, zero_add, htel.tsum_eq]
private lemma dilcher_left_eq_nested {k : ℕ} (hk : 1 ≤ k) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((n + k).choose k : ℂ) * q ^ (n + k) *
        TauCeti.qPochhammerInf (q ^ (n + k + 1)) q) = dilcherNestedSum k q := by
  have hF0 : dilcherTail q k 0 = ∑' n : ℕ, ((n + k).choose k : ℂ) * q ^ (n + k) *
      TauCeti.qPochhammerInf (q ^ (n + k + 1)) q := by
    rw [dilcherTail, dilcherTailRaw, ← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    have hfac : TauCeti.qPochhammerInf q q =
        TauCeti.qPochhammer q q (n + k) * TauCeti.qPochhammerInf (q ^ (n + k + 1)) q := by
      rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q (n + k), ← pow_succ']
    dsimp only [dilcherTailTerm]
    rw [pow_one, hfac]; field_simp [qPochhammer_self_ne_zero_of_norm_lt_one hq (n + k)]
  rw [← hF0]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let w : ℕ → ℂ := fun j ↦ q ^ (j + 1) / (1 - q ^ (j + 1))
  let Φ : ℕ → ℕ → ℂ := fun a b ↦
    ∑' j : ℕ, w j * dilcherNestedPartial a (j + 1) q * dilcherTail q b j
  have hswap : ∀ a b : ℕ, Φ a (b + 1) = Φ (a + 1) b := fun a b ↦ by
    let K : ℕ → ℕ → ℂ := fun j i ↦
      if j ≤ i then w j * dilcherNestedPartial a (j + 1) q * (w i * dilcherTail q b i) else 0
    have hnn_pow : ∀ c j : ℕ, 0 ≤ ‖w j‖ * lambertNormSum q ^ c := fun c _ ↦
      mul_nonneg (norm_nonneg _) (pow_nonneg (lambertNormSum_nonneg q) c)
    have hB : ∀ c : ℕ, Summable fun j : ℕ ↦ ‖(‖w j‖ * lambertNormSum q ^ c : ℝ)‖ := fun c ↦
      ((summable_lambertNorm hq).mul_right _).congr fun j ↦
        (Real.norm_of_nonneg (hnn_pow c j)).symm
    have hK_sum : Summable (Function.uncurry K) := by
      refine Summable.of_norm_bounded (summable_mul_of_summable_norm (hB a) (hB b)) fun ⟨j, i⟩ ↦ ?_
      dsimp only [Function.uncurry, K]; split_ifs
      · rw [norm_mul, norm_mul, norm_mul]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (norm_dilcherNestedPartial_le hq a (j + 1)) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (norm_dilcherTail_le hq b i) (norm_nonneg _))
          (by positivity) (hnn_pow a j)
      · rw [norm_zero]; exact mul_nonneg (hnn_pow a j) (hnn_pow b i)
    have hrow : ∀ j : ℕ, (∑' i : ℕ, K j i) =
        w j * dilcherNestedPartial a (j + 1) q * dilcherTail q (b + 1) j := fun j ↦ by
      rw [dilcherTail_succ_eq_tsum_ite hq b j, ← tsum_mul_left]
      exact tsum_congr fun i ↦ by dsimp only [K, w]; split_ifs <;> ring
    have hcol : ∀ i : ℕ, (∑' j : ℕ, K j i) =
        w i * dilcherNestedPartial (a + 1) (i + 1) q * dilcherTail q b i := fun i ↦ by
      rw [tsum_eq_sum (s := Finset.range (i + 1)) fun j hj ↦ by
        simp [K, show ¬ j ≤ i by have := Finset.mem_range.not.mp hj; omega]]
      have hfin : (∑ j ∈ Finset.range (i + 1), K j i) =
          (∑ j ∈ Finset.range (i + 1), w j * dilcherNestedPartial a (j + 1) q) *
            (w i * dilcherTail q b i) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j hj ↦ by
          simp [K, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)]
      rw [hfin, dilcherNestedPartial_succ, sum_Icc_one_eq_sum_range]; dsimp only [w]; ring
    rw [show Φ a (b + 1) = ∑' j : ℕ, ∑' i : ℕ, K j i from tsum_congr fun j ↦ (hrow j).symm,
      ← hK_sum.tsum_comm, tsum_congr hcol]
  have hiter : ∀ b a : ℕ, Φ a b = Φ (a + b) 0 := by
    intro b; induction b with
    | zero => simp
    | succ b ih => intro a; rw [hswap a b, ih (a + 1), show a + 1 + b = a + (b + 1) by omega]
  calc dilcherTail q (r + 1) 0 = Φ 0 r := by
        rw [dilcherTail_succ_eq_tsum_ite hq r 0]; exact tsum_congr fun j ↦ by simp [w]
    _ = Φ r 0 := by simpa using hiter r 0
    _ = dilcherNestedSum (r + 1) q := by
        rw [dilcherNestedSum_succ]; exact tsum_congr fun j ↦ by simp [w, dilcherTail_zero hq j]

end DilcherPartB

section DilcherMainTheorems

/-- Dilcher's binomial $q$-series identity for $k \ge 1$ and $\lVert q \rVert < 1$. -/
theorem dilcher_binomial_qseries {k : ℕ} (hk : 1 ≤ k) {q : ℂ} (hq : ‖q‖ < 1) :
    ((∑' n : ℕ, ((n + k).choose k : ℂ) * q ^ (n + k) *
        TauCeti.qPochhammerInf (q ^ (n + k + 1)) q) =
      ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1 + k).choose 2 - k.choose 2) /
        ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1))) ∧
    ((∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1 + k).choose 2 - k.choose 2) /
        ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1))) = dilcherNestedSum k q) := by
  have hmid := dilcher_mid_eq_nested hk hq
  exact ⟨(dilcher_left_eq_nested hk hq).trans hmid.symm, hmid⟩

/-- Integer-power (`zpow`) formulation of Dilcher's binomial $q$-series identity for $k \ge 1$,
$\lVert q \rVert < 1$, and $q \ne 0$, factoring $q^{-\binom{k}{2}}$ outside the middle series. -/
theorem dilcher_binomial_qseries_zpow {k : ℕ} (hk : 1 ≤ k) {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    ((∑' n : ℕ, ((n + k).choose k : ℂ) * q ^ (n + k) *
        TauCeti.qPochhammerInf (q ^ (n + k + 1)) q) =
      q ^ (-(k.choose 2 : ℤ)) * ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1 + k).choose 2) /
        ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1))) ∧
    (q ^ (-(k.choose 2 : ℤ)) * (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1 + k).choose 2) /
        ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1))) =
      dilcherNestedSum k q) := by
  have hsplit : ∀ n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1 + k).choose 2) /
      ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1)) =
      q ^ (k.choose 2) * dilcherMidTerm q k n := fun n ↦ by
    have hle : k.choose 2 ≤ (n + 1 + k).choose 2 := by rw [choose_two_add (n + 1) k]; omega
    dsimp only [dilcherMidTerm]
    conv_lhs =>
      rw [show (n + 1 + k).choose 2 = k.choose 2 + ((n + 1 + k).choose 2 - k.choose 2) by omega]
    rw [pow_add]; ring
  have hpull : q ^ (-(k.choose 2 : ℤ)) * (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1 + k).choose 2) /
      ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1))) =
      ∑' n : ℕ, dilcherMidTerm q k n := by
    rw [tsum_congr hsplit, tsum_mul_left, zpow_neg, zpow_natCast,
      inv_mul_cancel_left₀ (pow_ne_zero _ hq0)]
  obtain ⟨h1, h2⟩ := dilcher_binomial_qseries hk hq
  exact ⟨h1.trans hpull.symm, hpull.trans h2⟩

/-- Uchimura's three-way $q$-series identity ($k = 1$ specialization) for $\lVert q \rVert < 1$. -/
theorem uchimura_qseries_identity {q : ℂ} (hq : ‖q‖ < 1) :
    ((∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * q ^ (n + 1) *
        TauCeti.qPochhammerInf (q ^ (n + 2)) q) =
      ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1) * (n + 2) / 2) /
        ((1 - q ^ (n + 1)) * TauCeti.qPochhammer q q (n + 1))) ∧
    ((∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1) * (n + 2) / 2) /
        ((1 - q ^ (n + 1)) * TauCeti.qPochhammer q q (n + 1))) =
      ∑' n : ℕ, q ^ (n + 1) / (1 - q ^ (n + 1))) := by
  obtain ⟨h1, h2⟩ := dilcher_binomial_qseries (le_refl 1) hq
  simp only [Nat.choose_one_right, show (1 : ℕ).choose 2 = 0 from rfl, Nat.sub_zero, pow_one,
    dilcherNestedSum_one, show ∀ n : ℕ, (n + 1 + 1).choose 2 = (n + 1) * (n + 2) / 2 from
      fun n ↦ (tri_eq_choose_two (n + 1)).symm] at h1 h2
  exact ⟨h1, h2⟩

/-- Concrete non-vacuity and nonvanishing witness for Dilcher's binomial $q$-series identity at
$k = 2$ and $q = 1 / 2$. -/
theorem dilcher_qseries_half_witness :
    ((∑' n : ℕ, ((n + 2).choose 2 : ℂ) * (1 / 2 : ℂ) ^ (n + 2) *
        TauCeti.qPochhammerInf ((1 / 2 : ℂ) ^ (n + 3)) (1 / 2 : ℂ)) =
      ∑' n : ℕ, (-1 : ℂ) ^ n * (1 / 2 : ℂ) ^ ((n + 3).choose 2 - 1) /
        ((1 - (1 / 2 : ℂ) ^ (n + 1)) ^ 2 *
          TauCeti.qPochhammer (1 / 2 : ℂ) (1 / 2 : ℂ) (n + 1))) ∧
    ((∑' n : ℕ, (-1 : ℂ) ^ n * (1 / 2 : ℂ) ^ ((n + 3).choose 2 - 1) /
        ((1 - (1 / 2 : ℂ) ^ (n + 1)) ^ 2 *
          TauCeti.qPochhammer (1 / 2 : ℂ) (1 / 2 : ℂ) (n + 1))) =
      dilcherNestedSum 2 (1 / 2 : ℂ)) ∧ dilcherNestedSum 2 (1 / 2 : ℂ) ≠ 0 := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  obtain ⟨h1, h2⟩ := dilcher_binomial_qseries (by decide : 1 ≤ 2) hq
  refine ⟨by simpa only [show (2 : ℕ).choose 2 = 1 from rfl,
      show ∀ n : ℕ, n + 1 + 2 = n + 3 from fun _ ↦ rfl] using h1,
    by simpa only [show (2 : ℕ).choose 2 = 1 from rfl,
      show ∀ n : ℕ, n + 1 + 2 = n + 3 from fun _ ↦ rfl] using h2, ?_⟩
  let gR : ℕ → ℝ := fun j₁ ↦ (1 / 2 : ℝ) ^ (j₁ + 1) / (1 - (1 / 2 : ℝ) ^ (j₁ + 1)) *
    ∑ j₂ ∈ Finset.Icc 1 (j₁ + 1), (1 / 2 : ℝ) ^ j₂ / (1 - (1 / 2 : ℝ) ^ j₂)
  have hcast : (fun j₁ : ℕ ↦ ((gR j₁ : ℝ) : ℂ)) = fun j₁ : ℕ ↦
      (1 / 2 : ℂ) ^ (j₁ + 1) / (1 - (1 / 2 : ℂ) ^ (j₁ + 1)) *
        dilcherNestedPartial 1 (j₁ + 1) (1 / 2 : ℂ) := by ext j₁; simp [gR]
  have hgR_sum := Complex.summable_ofReal.mp (hcast ▸ summable_dilcherNestedSum hq 1)
  have hgR_nn : ∀ j₁ : ℕ, 0 ≤ gR j₁ := fun _ ↦
    mul_nonneg (div_nonneg (by positivity) (sub_nonneg.mpr (pow_le_one₀ (by norm_num)
      (by norm_num)))) (Finset.sum_nonneg fun _ _ ↦ div_nonneg (by positivity)
        (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))))
  rw [dilcherNestedSum_succ, ← hcast, ← Complex.ofReal_tsum]
  exact Complex.ofReal_ne_zero.mpr (hgR_sum.tsum_pos hgR_nn 0 (by norm_num [gR])).ne'

end DilcherMainTheorems

end Papers.arxiv_2210_03457
