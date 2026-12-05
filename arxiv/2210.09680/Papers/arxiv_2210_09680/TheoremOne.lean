module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin-Hui Fang and Csaba Sándor,
   "On function SX of additive complements", arXiv:2210.09680 (2022-10-18),
   https://arxiv.org/abs/2210.09680. Original paper copyright (c) 2022 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.PerfectComplement
public import Papers.arxiv_2210_09680.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Theorem 1: Upper Bound on $\limsup \log(\min(A(x), B(x))) / \log x$

Formalization of Theorem 1 of Fang–Sándor, *On function $SX$ of additive
complements* (`arXiv:2210.09680v1`): for additive complements $A, B \subseteq \mathbb{N}$ with
$\limsup_{x \to \infty} A(x) B(x) / x \le 1 + \delta$ and $0 \le \delta < C_0$,
$\limsup_{x \to \infty} \log \min(A(x), B(x)) / \log x \le f(\delta)$.

Theorem A (Narkiewicz 1959), Corollaries 1–2, and Theorem 2 are formalized in
`Papers.arxiv_2210_09680.TheoremTwo`.

## Main declarations

- **Theorem 1**:
  - `Papers.arxiv_2210_09680.limsup_log_min_div_log_le_fDelta_of_limsup_le`
  - `Papers.arxiv_2210_09680.limsup_log_min_div_log_le_fDelta`
  - `Papers.arxiv_2210_09680.limsup_log_min_div_log_le_fDelta_real`

## Source correspondence

- `main.tex` (`arXiv:2210.09680v1`):
  - Theorem 1 (, lines 251–258, proof lines 319–356):
    `limsup_log_min_div_log_le_fDelta_of_limsup_le`, `limsup_log_min_div_log_le_fDelta`,
    `limsup_log_min_div_log_le_fDelta_real`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_09680

section Helpers

private lemma prod_div_nonneg (A B : Set ℕ) (x : ℝ) :
    0 ≤ (A.realCount x * B.realCount x : ℝ) / x := by
  by_cases hx : x < 0
  · rw [Set.realCount_of_neg A hx, Set.realCount_of_neg B hx]
    simp
  · exact div_nonneg (by positivity) (not_lt.mp hx)

private lemma prod_div_isCoboundedUnder (A B : Set ℕ) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun x : ℝ ↦ (A.realCount x * B.realCount x : ℝ) / x) :=
  Filter.IsCoboundedUnder.of_frequently_ge
    (Filter.Frequently.of_forall (prod_div_nonneg A B))

private lemma realCount_one_le_eventually {A : Set ℕ} (hA : A.Nonempty) :
    ∀ᶠ x : ℝ in Filter.atTop, 1 ≤ A.realCount x := by
  obtain ⟨a, ha⟩ := hA
  refine Filter.eventually_atTop.mpr ⟨(a : ℝ), fun x hx ↦ ?_⟩
  have hx0 : 0 ≤ x := (Nat.cast_nonneg a).trans hx
  rw [Set.realCount_eq_natCount_floor A hx0]
  exact Set.natCount_pos_of_mem_le ha (Nat.le_floor hx)

private lemma log_min_div_log_nonneg_eventually {A B : Set ℕ}
    (hAB : A.IsAdditiveComplement B) :
    ∀ᶠ x : ℝ in Filter.atTop,
      0 ≤ Real.log (min (A.realCount x) (B.realCount x) : ℝ) / Real.log x := by
  filter_upwards [realCount_one_le_eventually hAB.nonempty_left,
    realCount_one_le_eventually hAB.nonempty_right, Filter.eventually_ge_atTop (2 : ℝ)]
    with x hAx hBx hx2
  have hmin : (1 : ℝ) ≤ min (A.realCount x : ℝ) (B.realCount x : ℝ) :=
    le_min (by exact_mod_cast hAx) (by exact_mod_cast hBx)
  have hlog_min : 0 ≤ Real.log (min (A.realCount x) (B.realCount x) : ℝ) :=
    Real.log_nonneg hmin
  have hlog_x : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  exact div_nonneg hlog_min hlog_x

private lemma coe_limsup_eq_limsup_coe {g : ℝ → ℝ}
    (hb : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop g)
    (hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop g) :
    Filter.limsup (fun x : ℝ ↦ (g x : EReal)) Filter.atTop =
      ((Filter.limsup g Filter.atTop : ℝ) : EReal) := by
  apply le_antisymm
  · rw [Filter.limsup_le_iff]
    intro y hy
    induction y using EReal.rec with
    | bot => exact (not_lt_of_ge (EReal.bot_lt_coe _).le hy).elim
    | coe r =>
        have hlt : Filter.limsup g Filter.atTop < r := EReal.coe_lt_coe_iff.mp hy
        exact (Filter.eventually_lt_of_limsup_lt hlt hb).mono fun x hx ↦
          EReal.coe_lt_coe_iff.mpr hx
    | top => exact Filter.Eventually.of_forall fun _ ↦ EReal.coe_lt_top _
  · rw [Filter.le_limsup_iff]
    intro y hy
    induction y using EReal.rec with
    | bot => exact Filter.Frequently.of_forall fun _ ↦ EReal.bot_lt_coe _
    | coe r =>
        have hlt : r < Filter.limsup g Filter.atTop := EReal.coe_lt_coe_iff.mp hy
        exact (Filter.frequently_lt_of_lt_limsup hcob hlt).mono fun x hx ↦
          EReal.coe_lt_coe_iff.mpr hx
    | top => exact (not_lt_of_ge (EReal.coe_lt_top _).le hy).elim

private lemma real_limsup_le_of_coe_limsup_le {g : ℝ → ℝ} {L : ℝ}
    (hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop g)
    (h : Filter.limsup (fun x : ℝ ↦ (g x : EReal)) Filter.atTop ≤ (L : EReal)) :
    Filter.limsup g Filter.atTop ≤ L := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt : Filter.limsup (fun x : ℝ ↦ (g x : EReal)) Filter.atTop < ((L + ε : ℝ) : EReal) :=
    lt_of_le_of_lt h (EReal.coe_lt_coe_iff.mpr (by linarith))
  have hev : ∀ᶠ x : ℝ in Filter.atTop, g x ≤ L + ε := by
    filter_upwards [Filter.eventually_lt_of_limsup_lt hlt] with x hx
    exact (EReal.coe_lt_coe_iff.mp hx).le
  exact Filter.limsup_le_of_le hcob hev

private lemma coe_limsup_le_of_forall_add_pos {g : ℝ → ℝ} {L : ℝ}
    (h : ∀ η > 0, ∀ᶠ x : ℝ in Filter.atTop, g x ≤ L + η) :
    Filter.limsup (fun x : ℝ ↦ (g x : EReal)) Filter.atTop ≤ (L : EReal) := by
  rw [Filter.limsup_le_iff]
  intro y hy
  induction y using EReal.rec with
  | bot => exact (not_lt_of_ge (EReal.bot_lt_coe _).le hy).elim
  | coe r =>
      have hLr : L < r := EReal.coe_lt_coe_iff.mp hy
      have hη : 0 < (r - L) / 2 := by linarith
      filter_upwards [h ((r - L) / 2) hη] with x hx
      exact EReal.coe_lt_coe_iff.mpr (by linarith)
  | top => exact Filter.Eventually.of_forall fun _ ↦ EReal.coe_lt_top _

private lemma log_div_log_tendsto_zero (C : ℝ) :
    Filter.Tendsto (fun x : ℝ ↦ C / Real.log x) Filter.atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop Real.tendsto_log_atTop

private lemma rpow_logb_two_eq {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    r ^ (Real.logb 2 x) = x ^ (Real.logb 2 r) := by
  rw [Real.rpow_def_of_pos hr, Real.rpow_def_of_pos hx, Real.logb, Real.logb]
  ring_nf

private lemma exists_theta_logb_bounds {δ η : ℝ} (h0 : 0 ≤ δ) (hC : δ < constC0) (hη : 0 < η) :
    ∃ θ > 0,
      Real.logb 2 (rootOne δ + θ) ≤ Real.logb 2 (rootOne δ) + η / 2 ∧
      0 < rootTwo δ - θ ∧
      1 - Real.logb 2 (rootTwo δ - θ) ≤ 1 - Real.logb 2 (rootTwo δ) + η / 2 := by
  have hr1_ge : 1 ≤ rootOne δ := one_le_rootOne h0 hC.le
  have hr1_pos : 0 < rootOne δ := by linarith
  have hr2_gt : Real.sqrt 2 < rootTwo δ := sqrt_two_lt_rootTwo h0 hC
  have hr2_pos : 0 < rootTwo δ := lt_trans (Real.sqrt_pos.mpr (by norm_num)) hr2_gt
  have hp1_pos : 0 < (2 : ℝ) ^ (η / 2) - 1 := by
    have : 1 < (2 : ℝ) ^ (η / 2) := Real.one_lt_rpow (by norm_num) (by linarith)
    linarith
  have hp2_pos : 0 < 1 - (2 : ℝ) ^ (-(η / 2)) := by
    have : (2 : ℝ) ^ (-(η / 2)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    linarith
  let θ : ℝ := min (rootOne δ * ((2 : ℝ) ^ (η / 2) - 1) / 2)
    (rootTwo δ * (1 - (2 : ℝ) ^ (-(η / 2))) / 2)
  have hθ_pos : 0 < θ := lt_min (by positivity) (by positivity)
  have hθ₁ : θ ≤ rootOne δ * ((2 : ℝ) ^ (η / 2) - 1) :=
    (min_le_left _ _).trans (half_le_self (by positivity))
  have hθ₂ : θ < rootTwo δ * (1 - (2 : ℝ) ^ (-(η / 2))) :=
    (min_le_right _ _).trans_lt (half_lt_self (by positivity))
  have h1_le : rootOne δ + θ ≤ rootOne δ * (2 : ℝ) ^ (η / 2) := by linarith
  have h2_lt : rootTwo δ * (2 : ℝ) ^ (-(η / 2)) < rootTwo δ - θ := by linarith
  have h2_pos : 0 < rootTwo δ - θ :=
    lt_trans (mul_pos hr2_pos (Real.rpow_pos_of_pos (by norm_num) _)) h2_lt
  have hlog1 :
      Real.logb 2 (rootOne δ + θ) ≤ Real.logb 2 (rootOne δ) + η / 2 := by
    have hmul :
        Real.logb 2 (rootOne δ * (2 : ℝ) ^ (η / 2)) = Real.logb 2 (rootOne δ) + η / 2 := by
      rw [Real.logb_mul hr1_pos.ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
        Real.logb_rpow (by norm_num) (by norm_num)]
    calc
      Real.logb 2 (rootOne δ + θ) ≤ Real.logb 2 (rootOne δ * (2 : ℝ) ^ (η / 2)) :=
        Real.logb_le_logb_of_le (by norm_num) (by linarith) h1_le
      _ = Real.logb 2 (rootOne δ) + η / 2 := hmul
  have hlog2 :
      1 - Real.logb 2 (rootTwo δ - θ) ≤ 1 - Real.logb 2 (rootTwo δ) + η / 2 := by
    have hmul :
        Real.logb 2 (rootTwo δ * (2 : ℝ) ^ (-(η / 2))) = Real.logb 2 (rootTwo δ) - η / 2 := by
      rw [Real.logb_mul hr2_pos.ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
        Real.logb_rpow (by norm_num) (by norm_num)]
      ring
    have hle : Real.logb 2 (rootTwo δ) - η / 2 ≤ Real.logb 2 (rootTwo δ - θ) := by
      rw [← hmul]
      exact Real.logb_le_logb_of_le (by norm_num)
        (mul_pos hr2_pos (Real.rpow_pos_of_pos (by norm_num) _)) h2_lt.le
    linarith
  exact ⟨θ, hθ_pos, hlog1, h2_pos, hlog2⟩

end Helpers

section TheoremOneProof

private lemma log_min_div_log_eventually_le_of_finite_left {A B : Set ℕ} {δ η : ℝ}
    (hAB : A.IsAdditiveComplement B) (h0 : 0 ≤ δ) (hC : δ < constC0) (hAfin : A.Finite)
    (hη : 0 < η) :
    ∀ᶠ x : ℝ in Filter.atTop,
      Real.log (min (A.realCount x) (B.realCount x) : ℝ) / Real.log x ≤ fDelta δ + η := by
  have htend :
      ∀ᶠ x : ℝ in Filter.atTop, Real.log (A.ncard : ℝ) / Real.log x ≤ η :=
    (log_div_log_tendsto_zero (Real.log (A.ncard : ℝ))).eventually_le_const hη
  filter_upwards [realCount_one_le_eventually hAB.nonempty_left,
    realCount_one_le_eventually hAB.nonempty_right,
    Filter.eventually_ge_atTop (2 : ℝ), htend] with x hAx hBx hx2 hlog_le
  have hx0 : 0 ≤ x := by linarith
  have hA_le : A.realCount x ≤ A.ncard := by
    rw [Set.realCount_eq_natCount_floor A hx0, Set.natCount_def]
    exact Set.ncard_le_ncard Set.inter_subset_left hAfin
  have hmin_ge : (1 : ℝ) ≤ min (A.realCount x : ℝ) (B.realCount x : ℝ) :=
    le_min (by exact_mod_cast hAx) (by exact_mod_cast hBx)
  have hmin_le : min (A.realCount x : ℝ) (B.realCount x : ℝ) ≤ (A.ncard : ℝ) :=
    (min_le_left _ _).trans (by exact_mod_cast hA_le)
  have hlog_min_le :
      Real.log (min (A.realCount x) (B.realCount x) : ℝ) ≤ Real.log (A.ncard : ℝ) :=
    Real.log_le_log (by linarith) hmin_le
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hf_nn : 0 ≤ fDelta δ := fDelta_nonneg h0 hC.le
  calc
    Real.log (min (A.realCount x) (B.realCount x) : ℝ) / Real.log x
        ≤ Real.log (A.ncard : ℝ) / Real.log x :=
          div_le_div_of_nonneg_right hlog_min_le hlogx_pos.le
    _ ≤ η := hlog_le
    _ ≤ fDelta δ + η := by linarith

private lemma step_ratio_diff_le_real {a a₁ a' a'₁ : ℝ}
    (ha_nn : 0 ≤ a) (ha'_pos : 0 < a') (ha_le : a ≤ a₁) (ha₁_le : a₁ ≤ a + 1)
    (ha'_le : a' ≤ a'₁) (ha'₁_le : a'₁ ≤ a' + 1) :
    |a₁ / a'₁ - a / a'| ≤ (1 + a / a') / a' := by
  have ha'₁_pos : 0 < a'₁ := lt_of_lt_of_le ha'_pos ha'_le
  have hupper : a₁ / a'₁ - a / a' ≤ (1 + a / a') / a' := by
    have h1 : a₁ / a'₁ ≤ (a + 1) / a' := by
      calc
        a₁ / a'₁ ≤ (a + 1) / a'₁ := div_le_div_of_nonneg_right ha₁_le ha'₁_pos.le
        _ ≤ (a + 1) / a' := div_le_div_of_nonneg_left (by positivity) ha'_pos ha'_le
    have h2 : (a + 1) / a' - a / a' = 1 / a' := by ring
    have h3 : 1 / a' ≤ (1 + a / a') / a' :=
      div_le_div_of_nonneg_right (by have : 0 ≤ a / a' := div_nonneg ha_nn ha'_pos.le; linarith)
        ha'_pos.le
    linarith only [h1, h2, h3]
  have hlower : a / a' - a₁ / a'₁ ≤ (1 + a / a') / a' := by
    have h1 : a / (a' + 1) ≤ a₁ / a'₁ := by
      calc
        a / (a' + 1) ≤ a / a'₁ := div_le_div_of_nonneg_left ha_nn ha'₁_pos ha'₁_le
        _ ≤ a₁ / a'₁ := div_le_div_of_nonneg_right ha_le ha'₁_pos.le
    have h2 : a / a' - a / (a' + 1) = a / (a' * (a' + 1)) := by
      field_simp [ha'_pos.ne', (by linarith : a' + 1 ≠ 0)]
      ring
    have h3 : a / (a' * (a' + 1)) ≤ a / (a' * a') :=
      div_le_div_of_nonneg_left ha_nn (mul_pos ha'_pos ha'_pos)
        (mul_le_mul_of_nonneg_left (by linarith) ha'_pos.le)
    have h4 : a / (a' * a') = (a / a') / a' := by ring
    have h5 : (a / a') / a' ≤ (1 + a / a') / a' :=
      div_le_div_of_nonneg_right (by linarith) ha'_pos.le
    linarith only [h1, h2, h3, h4, h5]
  exact abs_le.mpr ⟨by linarith only [hlower], hupper⟩

private lemma natCount_step_ratio_diff_le {A : Set ℕ} {n : ℕ}
    (hpos : 0 < A.natCount (n / 2)) :
    |(A.natCount (n + 1) : ℝ) / (A.natCount ((n + 1) / 2) : ℝ) -
        (A.natCount n : ℝ) / (A.natCount (n / 2) : ℝ)| ≤
      (1 + (A.natCount n : ℝ) / (A.natCount (n / 2) : ℝ)) / (A.natCount (n / 2) : ℝ) := by
  classical
  have ha₁_le : (A.natCount (n + 1) : ℝ) ≤ (A.natCount n : ℝ) + 1 := by
    have hs := A.natCount_succ n
    have hle : A.natCount (n + 1) ≤ A.natCount n + 1 := by split_ifs at hs <;> omega
    exact_mod_cast hle
  have ha'₁_le : (A.natCount ((n + 1) / 2) : ℝ) ≤ (A.natCount (n / 2) : ℝ) + 1 := by
    have hdiv : (n + 1) / 2 ≤ n / 2 + 1 := by omega
    have hm := A.natCount_mono hdiv
    have hs := A.natCount_succ (n / 2)
    have hle : A.natCount (n / 2 + 1) ≤ A.natCount (n / 2) + 1 := by
      split_ifs at hs <;> omega
    exact_mod_cast hm.trans hle
  exact step_ratio_diff_le_real (Nat.cast_nonneg _) (Nat.cast_pos.mpr hpos)
    (Nat.cast_le.mpr (A.natCount_mono (Nat.le_succ n))) ha₁_le
    (Nat.cast_le.mpr (A.natCount_mono (by omega : n / 2 ≤ (n + 1) / 2))) ha'₁_le

private lemma natCount_mul_natCount_ge_sub {A B : Set ℕ} {c₀ : ℕ}
    (hc₀ : ∀ m ≥ c₀, 1 ≤ Set.sumRepCount A B m) (X : ℕ) :
    X + 1 - c₀ ≤ A.natCount X * B.natCount X := by
  have hrect := Set.natCount_mul_natCount_eq_sum_add_upperTailCount A B X
  have h1 : ∑ _k ∈ Finset.Ico c₀ (X + 1), 1 ≤
      ∑ k ∈ Finset.Ico c₀ (X + 1), Set.sumRepCount A B k :=
    Finset.sum_le_sum fun k hk ↦ hc₀ k (Finset.mem_Ico.mp hk).1
  have h2 : ∑ k ∈ Finset.Ico c₀ (X + 1), Set.sumRepCount A B k ≤
      ∑ k ∈ Finset.range (X + 1), Set.sumRepCount A B k :=
    Finset.sum_le_sum_of_subset fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
  simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one] at h1
  omega

private lemma ratio_quad_of_bounds {δ ε a₀ a₁ b₀ b₁ c₀ n η₁ ε₁ : ℝ}
    (h0 : 0 ≤ δ) (hδ1 : δ < 1) (hε : 0 < ε) (hε₁_pos : 0 < ε₁) (hε₁_le1 : ε₁ ≤ 1)
    (hε₁_leη : ε₁ ≤ η₁ / 3) (hη₁_eq : η₁ = ε / (2 * (1 + δ)))
    (hc₀_nn : 0 ≤ c₀) (hn_pos : 0 < n) (hnc_pos : 0 < n - c₀)
    (hsum_num_nn : 0 ≤ (3 / 2 : ℝ) * n - 2 * c₀)
    (hNc1 : 3 * c₀ / η₁ + c₀ + 1 ≤ n) (hNc2 : 4 * c₀ / η₁ ≤ n)
    (ha₀_pos : 0 < a₀) (ha₁_pos : 0 < a₁) (hb₁_pos : 0 < b₁)
    (hprod₁_lt : a₁ * b₁ < (1 + δ + ε₁) * n) (hprod₀_lt : a₀ * b₀ < (1 + δ + ε₁) * (n / 2))
    (hprod₁_ge : n - c₀ ≤ a₁ * b₁) (hcross_ge : (3 / 2 : ℝ) * n - 2 * c₀ ≤ a₁ * b₀ + a₀ * b₁) :
    0 ≤ ((1 + δ) ^ 2 + ε) * (a₁ / a₀) ^ 2 - (3 - 2 * δ - ε) * (a₁ / a₀) + 2 * (1 + δ) := by
  have h1δ_pos : 0 < 1 + δ := by linarith only [h0]
  have hη₁_pos : 0 < η₁ := by rw [hη₁_eq]; positivity
  have hz_pos : 0 < a₁ / a₀ := div_pos ha₁_pos ha₀_pos
  have hdiv_ge : (3 / 2 - δ) / (1 + δ) - η₁ ≤ a₀ / a₁ + b₀ / b₁ := by
    have hsum_eq : a₀ / a₁ + b₀ / b₁ = (a₁ * b₀ + a₀ * b₁) / (a₁ * b₁) := by
      field_simp [ha₁_pos.ne', hb₁_pos.ne']
      ring
    have h1 : ((3 / 2 : ℝ) * n - 2 * c₀) / ((1 + δ + ε₁) * n) ≤
        (a₁ * b₀ + a₀ * b₁) / (a₁ * b₁) := by
      calc
        ((3 / 2 : ℝ) * n - 2 * c₀) / ((1 + δ + ε₁) * n)
            ≤ ((3 / 2 : ℝ) * n - 2 * c₀) / (a₁ * b₁) :=
              div_le_div_of_nonneg_left hsum_num_nn (mul_pos ha₁_pos hb₁_pos) hprod₁_lt.le
        _ ≤ (a₁ * b₀ + a₀ * b₁) / (a₁ * b₁) :=
            div_le_div_of_nonneg_right hcross_ge (mul_pos ha₁_pos hb₁_pos).le
    have h2 :
        ((3 / 2 : ℝ) * n - 2 * c₀) / ((1 + δ + ε₁) * n) =
          (3 / 2 : ℝ) / (1 + δ + ε₁) - (2 * c₀) / ((1 + δ + ε₁) * n) := by
      field_simp [hn_pos.ne', (by linarith only [h1δ_pos, hε₁_pos] : 1 + δ + ε₁ ≠ 0)]
    have h3 : (3 / 2 : ℝ) / (1 + δ) - (3 / 2 : ℝ) / (1 + δ + ε₁) ≤ η₁ / 2 := by
      have hdiff :
          (3 / 2 : ℝ) / (1 + δ) - (3 / 2 : ℝ) / (1 + δ + ε₁) =
            3 * ε₁ / (2 * (1 + δ) * (1 + δ + ε₁)) := by
        field_simp [h1δ_pos.ne', (by linarith only [h1δ_pos, hε₁_pos] : 1 + δ + ε₁ ≠ 0)]
        ring
      have hden : (2 : ℝ) ≤ 2 * (1 + δ) * (1 + δ + ε₁) := by nlinarith only [h0, hε₁_pos]
      have hdiv : 3 * ε₁ / (2 * (1 + δ) * (1 + δ + ε₁)) ≤ 3 * ε₁ / 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      linarith only [hdiff, hdiv, hε₁_leη]
    have h4 : (2 * c₀) / ((1 + δ + ε₁) * n) ≤ η₁ / 2 := by
      have h2c_le : 2 * c₀ / n ≤ η₁ / 2 := by
        rw [div_le_iff₀ hn_pos]
        have hmul : 4 * c₀ ≤ n * η₁ := (div_le_iff₀ hη₁_pos).mp hNc2
        linarith only [hmul]
      have hden : n ≤ (1 + δ + ε₁) * n := by nlinarith only [h0, hε₁_pos, hn_pos]
      exact (div_le_div_of_nonneg_left (by positivity) hn_pos hden).trans h2c_le
    have h5 : (3 / 2 - δ) / (1 + δ) ≤ (3 / 2 : ℝ) / (1 + δ) :=
      div_le_div_of_nonneg_right (by linarith only [h0]) h1δ_pos.le
    linarith only [hsum_eq, h1, h2, h3, h4, h5]
  have hb_ratio_le : b₀ / b₁ ≤ (a₁ / a₀) * ((1 + δ) / 2 + η₁) := by
    have hbeq : b₀ / b₁ = (a₁ / a₀) * ((a₀ * b₀) / (a₁ * b₁)) := by
      field_simp [ha₀_pos.ne', ha₁_pos.ne', hb₁_pos.ne']
    have h1 : (a₀ * b₀) / (a₁ * b₁) ≤ ((1 + δ + ε₁) * (n / 2)) / (n - c₀) := by
      calc
        (a₀ * b₀) / (a₁ * b₁) ≤ ((1 + δ + ε₁) * (n / 2)) / (a₁ * b₁) :=
          div_le_div_of_nonneg_right hprod₀_lt.le (mul_pos ha₁_pos hb₁_pos).le
        _ ≤ ((1 + δ + ε₁) * (n / 2)) / (n - c₀) :=
          div_le_div_of_nonneg_left (by positivity) hnc_pos hprod₁_ge
    have h2 :
        ((1 + δ + ε₁) * (n / 2)) / (n - c₀) - (1 + δ + ε₁) / 2 =
          ((1 + δ + ε₁) / 2) * (c₀ / (n - c₀)) := by
      field_simp [hnc_pos.ne']
      ring
    have h3 : ((1 + δ + ε₁) / 2) * (c₀ / (n - c₀)) ≤ η₁ / 2 := by
      have hc_div : c₀ / (n - c₀) ≤ η₁ / 3 := by
        rw [div_le_iff₀ hnc_pos]
        have hsub : 3 * c₀ / η₁ ≤ n - c₀ - 1 := by linarith only [hNc1]
        have hmul : 3 * c₀ ≤ (n - c₀ - 1) * η₁ := (div_le_iff₀ hη₁_pos).mp hsub
        nlinarith only [hmul, hη₁_pos]
      have hhalf : (1 + δ + ε₁) / 2 ≤ 3 / 2 := by linarith only [hδ1, hε₁_le1]
      have hcd_nn : 0 ≤ c₀ / (n - c₀) := div_nonneg hc₀_nn hnc_pos.le
      nlinarith only [hc_div, hhalf, hcd_nn, h0, hε₁_pos]
    have h4 : (1 + δ + ε₁) / 2 ≤ (1 + δ) / 2 + η₁ / 2 := by linarith only [hε₁_leη, hη₁_pos]
    have h5 : (a₀ * b₀) / (a₁ * b₁) ≤ (1 + δ) / 2 + η₁ := by linarith only [h1, h2, h3, h4]
    rw [hbeq]
    exact mul_le_mul_of_nonneg_left h5 hz_pos.le
  have ha_eq : a₀ / a₁ = 1 / (a₁ / a₀) := by field_simp [ha₀_pos.ne', ha₁_pos.ne']
  have hineq : (3 / 2 - δ) / (1 + δ) - η₁ ≤ 1 / (a₁ / a₀) + (a₁ / a₀) * ((1 + δ) / 2 + η₁) := by
    linarith only [ha_eq, hdiv_ge, hb_ratio_le]
  have hmul := mul_le_mul_of_nonneg_left hineq (by positivity : 0 ≤ 2 * (1 + δ) * (a₁ / a₀))
  have hL :
      2 * (1 + δ) * (a₁ / a₀) * ((3 / 2 - δ) / (1 + δ) - η₁) =
        (3 - 2 * δ - 2 * (1 + δ) * η₁) * (a₁ / a₀) := by
    field_simp [h1δ_pos.ne']
  have hR :
      2 * (1 + δ) * (a₁ / a₀) * (1 / (a₁ / a₀) + (a₁ / a₀) * ((1 + δ) / 2 + η₁)) =
        2 * (1 + δ) + ((1 + δ) ^ 2 + 2 * (1 + δ) * η₁) * (a₁ / a₀) ^ 2 := by
    field_simp [hz_pos.ne']
  have hε_eq : 2 * (1 + δ) * η₁ = ε := by
    rw [hη₁_eq]; field_simp [h1δ_pos.ne']
  rw [hL, hR, hε_eq] at hmul
  linarith only [hmul]

private lemma natCount_ratio_dichotomy_eventually {A B : Set ℕ} {δ ε r₁ r₂ : ℝ}
    (hAB : A.IsAdditiveComplement B) (hA : A.Infinite) (hB : B.Infinite)
    (h0 : 0 ≤ δ) (hC : δ < constC0)
    (hlim : Filter.limsup
      (fun x : ℝ ↦ (((A.realCount x * B.realCount x : ℝ) / x : ℝ) : EReal))
      Filter.atTop ≤ ((1 + δ : ℝ) : EReal))
    (hε : 0 < ε) (hr₁₂ : r₁ < r₂)
    (hquad : ∀ z : ℝ, 0 < z →
      0 ≤ ((1 + δ) ^ 2 + ε) * z ^ 2 - (3 - 2 * δ - ε) * z + 2 * (1 + δ) →
      z ≤ r₁ ∨ r₂ ≤ z) :
    ∃ N : ℕ, 1 ≤ N ∧ (∀ n ≥ N, 0 < A.natCount (n / 2)) ∧
      ((∀ n ≥ N, (A.natCount n : ℝ) / (A.natCount (n / 2) : ℝ) ≤ r₁) ∨
        (∀ n ≥ N, r₂ ≤ (A.natCount n : ℝ) / (A.natCount (n / 2) : ℝ))) := by
  obtain ⟨c₀, hc₀⟩ := Set.isAdditiveComplement_iff.mp hAB
  have hrep : ∀ m ≥ c₀, 1 ≤ Set.sumRepCount A B m :=
    fun m hm ↦ Set.sumRepCount_pos_iff.mpr (hc₀ m hm)
  have hδ1 : δ < 1 := lt_trans hC (constC0_bounds.2.trans (by norm_num))
  have h1δ_pos : 0 < 1 + δ := by linarith
  let η₁ : ℝ := ε / (2 * (1 + δ))
  have hη₁_pos : 0 < η₁ := div_pos hε (by linarith)
  let ε₁ : ℝ := min 1 (η₁ / 3)
  have hε₁_pos : 0 < ε₁ := lt_min zero_lt_one (by linarith)
  have hε₁_le1 : ε₁ ≤ 1 := min_le_left _ _
  have hε₁_leη : ε₁ ≤ η₁ / 3 := min_le_right _ _
  have hlt_lim :
      Filter.limsup
        (fun x : ℝ ↦ (((A.realCount x * B.realCount x : ℝ) / x : ℝ) : EReal))
        Filter.atTop < ((1 + δ + ε₁ : ℝ) : EReal) :=
    lt_of_le_of_lt hlim (EReal.coe_lt_coe_iff.mpr (by linarith))
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hlt_lim)
  obtain ⟨K_step, hK_step⟩ := exists_nat_gt ((1 + 3 * (2 + δ)) / (r₂ - r₁))
  let K_A : ℕ := max K_step 1
  obtain ⟨M_A, hM_A⟩ := Filter.eventually_atTop.mp
    ((Set.tendsto_natCount_atTop_iff_infinite.mpr hA) (Filter.Ici_mem_atTop K_A))
  obtain ⟨M_B, hM_B⟩ := Filter.eventually_atTop.mp
    ((Set.tendsto_natCount_atTop_iff_infinite.mpr hB) (Filter.Ici_mem_atTop 1))
  obtain ⟨N_x, hN_x⟩ := exists_nat_ge (2 * max X₀ 1)
  obtain ⟨N_c, hN_c⟩ :=
    exists_nat_ge (max (3 * (c₀ : ℝ) / η₁ + (c₀ : ℝ) + 1) (4 * (c₀ : ℝ) / η₁))
  let N : ℕ := max (max 1 (2 * max M_A M_B + 1)) (max (6 * c₀ + 2) (max N_x N_c))
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hA_pos : ∀ n ≥ N, 0 < A.natCount (n / 2) := fun n hn ↦ by
    have hm : M_A ≤ n / 2 := by
      have h1 : 2 * max M_A M_B + 1 ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
      omega
    exact lt_of_lt_of_le (Nat.lt_of_lt_of_le zero_lt_one (le_max_right K_step 1)) (hM_A (n / 2) hm)
  have hstep : ∀ n ≥ N,
      (A.natCount n : ℝ) / (A.natCount (n / 2) : ℝ) ≤ r₁ ∨
        r₂ ≤ (A.natCount n : ℝ) / (A.natCount (n / 2) : ℝ) := by
    intro n hn
    have hn_M : 2 * max M_A M_B + 1 ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn_c0 : 6 * c₀ + 2 ≤ n :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn_x : N_x ≤ n :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
    have hn_c : N_c ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
    have hma : M_A ≤ n / 2 := by omega
    have hmb : M_B ≤ n / 2 := by omega
    have ha₀_pos : (0 : ℝ) < (A.natCount (n / 2) : ℝ) := Nat.cast_pos.mpr (hA_pos n hn)
    have hb₀_pos : (0 : ℝ) < (B.natCount (n / 2) : ℝ) := Nat.cast_pos.mpr (hM_B (n / 2) hmb)
    have ha₀_le_a₁ : (A.natCount (n / 2) : ℝ) ≤ (A.natCount n : ℝ) :=
      Nat.cast_le.mpr (A.natCount_mono (Nat.div_le_self n 2))
    have hb₀_le_b₁ : (B.natCount (n / 2) : ℝ) ≤ (B.natCount n : ℝ) :=
      Nat.cast_le.mpr (B.natCount_mono (Nat.div_le_self n 2))
    have ha₁_pos : (0 : ℝ) < (A.natCount n : ℝ) := lt_of_lt_of_le ha₀_pos ha₀_le_a₁
    have hb₁_pos : (0 : ℝ) < (B.natCount n : ℝ) := lt_of_lt_of_le hb₀_pos hb₀_le_b₁
    have hz_pos : 0 < (A.natCount n : ℝ) / (A.natCount (n / 2) : ℝ) :=
      div_pos ha₁_pos ha₀_pos
    have hnx_real : 2 * max X₀ 1 ≤ (n : ℝ) := hN_x.trans (Nat.cast_le.mpr hn_x)
    have hn_ge_X0 : max X₀ 1 ≤ (n : ℝ) := by
      have : (0 : ℝ) ≤ max X₀ 1 := le_trans zero_le_one (le_max_right _ _)
      linarith
    have hnh_ge_X0 : max X₀ 1 ≤ (n : ℝ) / 2 := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : (1 : ℝ) ≤ max X₀ 1 := le_max_right _ _
      linarith
    have hprod₁_lt :
        (A.natCount n : ℝ) * (B.natCount n : ℝ) < (1 + δ + ε₁) * (n : ℝ) := by
      have hx := EReal.coe_lt_coe_iff.mp (hX₀ (n : ℝ) ((le_max_left _ _).trans hn_ge_X0))
      rw [Set.realCount_natCast, Set.realCount_natCast] at hx
      exact (div_lt_iff₀ hn_pos).mp hx
    have hprod₀_lt :
        (A.natCount (n / 2) : ℝ) * (B.natCount (n / 2) : ℝ) <
          (1 + δ + ε₁) * ((n : ℝ) / 2) := by
      have hx := EReal.coe_lt_coe_iff.mp (hX₀ ((n : ℝ) / 2) ((le_max_left _ _).trans hnh_ge_X0))
      rw [Set.realCount_eq_natCount_div_two, Set.realCount_eq_natCount_div_two] at hx
      exact (div_lt_iff₀ (by linarith : (0 : ℝ) < (n : ℝ) / 2)).mp hx
    have hc_le_nh : c₀ ≤ n / 2 := by omega
    have hc_le_n : c₀ ≤ n := by omega
    have hprod₁_ge : (n : ℝ) + 1 - (c₀ : ℝ) ≤ (A.natCount n : ℝ) * (B.natCount n : ℝ) := by
      have hreal : ((n + 1 - c₀ : ℕ) : ℝ) ≤ ((A.natCount n * B.natCount n : ℕ) : ℝ) :=
        Nat.cast_le.mpr (natCount_mul_natCount_ge_sub hrep n)
      push_cast [Nat.cast_sub (hc_le_n.trans (Nat.le_succ n))] at hreal
      exact hreal
    have hprod₀_ge :
        (n : ℝ) / 2 + 1 / 2 - (c₀ : ℝ) ≤
          (A.natCount (n / 2) : ℝ) * (B.natCount (n / 2) : ℝ) := by
      have hreal : ((n / 2 + 1 - c₀ : ℕ) : ℝ) ≤
          ((A.natCount (n / 2) * B.natCount (n / 2) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (natCount_mul_natCount_ge_sub hrep (n / 2))
      push_cast [Nat.cast_sub (hc_le_nh.trans (Nat.le_succ (n / 2)))] at hreal
      have hhalf : ((n : ℝ) - 1) / 2 ≤ ((n / 2 : ℕ) : ℝ) := by
        have h2 : n ≤ 2 * (n / 2) + 1 := by omega
        have h2r : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h2
        linarith
      linarith
    have hrect_half :
        (n : ℝ) + 1 - (c₀ : ℝ) +
            ((A.natCount n : ℝ) - (A.natCount (n / 2) : ℝ)) *
              ((B.natCount n : ℝ) - (B.natCount (n / 2) : ℝ)) ≤
          (A.natCount n : ℝ) * (B.natCount n : ℝ) := by
      have hrect := Set.natCount_mul_natCount_eq_sum_add_upperTailCount A B n
      have htail := Set.upper_half_product_le_upperTailCount A B n
      have h1 : ∑ _k ∈ Finset.Ico c₀ (n + 1), 1 ≤
          ∑ k ∈ Finset.Ico c₀ (n + 1), Set.sumRepCount A B k :=
        Finset.sum_le_sum fun k hk ↦ hrep k (Finset.mem_Ico.mp hk).1
      have h2 : ∑ k ∈ Finset.Ico c₀ (n + 1), Set.sumRepCount A B k ≤
          ∑ k ∈ Finset.range (n + 1), Set.sumRepCount A B k :=
        Finset.sum_le_sum_of_subset fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
      simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one] at h1
      have hnat : (n + 1 - c₀) + (A.natCount n - A.natCount (n / 2)) *
          (B.natCount n - B.natCount (n / 2)) ≤ A.natCount n * B.natCount n := by omega
      have hreal :
          ((n + 1 - c₀ + (A.natCount n - A.natCount (n / 2)) *
              (B.natCount n - B.natCount (n / 2)) : ℕ) : ℝ) ≤
            ((A.natCount n * B.natCount n : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      push_cast [Nat.cast_sub (hc_le_n.trans (Nat.le_succ n)),
        Nat.cast_sub (A.natCount_mono (Nat.div_le_self n 2)),
        Nat.cast_sub (B.natCount_mono (Nat.div_le_self n 2))] at hreal
      exact hreal
    have hcross_ge :
        (3 / 2 : ℝ) * (n : ℝ) - 2 * (c₀ : ℝ) ≤
          (A.natCount n : ℝ) * (B.natCount (n / 2) : ℝ) +
            (A.natCount (n / 2) : ℝ) * (B.natCount n : ℝ) := by
      linarith
    have hnc0_real : (6 * c₀ + 2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_c0
    have hNc1 : 3 * (c₀ : ℝ) / η₁ + (c₀ : ℝ) + 1 ≤ (n : ℝ) :=
      (le_max_left _ _).trans (hN_c.trans (Nat.cast_le.mpr hn_c))
    have hNc2 : 4 * (c₀ : ℝ) / η₁ ≤ (n : ℝ) :=
      (le_max_right _ _).trans (hN_c.trans (Nat.cast_le.mpr hn_c))
    have hquad_z := ratio_quad_of_bounds h0 hδ1 hε hε₁_pos hε₁_le1 hε₁_leη rfl
      (Nat.cast_nonneg _) hn_pos (by linarith) (by linarith) hNc1 hNc2
      ha₀_pos ha₁_pos hb₁_pos hprod₁_lt hprod₀_lt (by linarith) hcross_ge
    exact hquad _ hz_pos hquad_z
  have hdiff_lt : ∀ n ≥ N,
      |(A.natCount (n + 1) : ℝ) / (A.natCount ((n + 1) / 2) : ℝ) -
          (A.natCount n : ℝ) / (A.natCount (n / 2) : ℝ)| <
        r₂ - r₁ := by
    intro n hn
    have hn_M : 2 * max M_A M_B + 1 ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn_c0 : 6 * c₀ + 2 ≤ n :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn_x : N_x ≤ n :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
    have hma : M_A ≤ n / 2 := by omega
    have hmb : M_B ≤ n / 2 := by omega
    have ha₀_ge : (K_A : ℝ) ≤ (A.natCount (n / 2) : ℝ) := by
      exact_mod_cast hM_A (n / 2) hma
    have ha₀_pos : (0 : ℝ) < (A.natCount (n / 2) : ℝ) := Nat.cast_pos.mpr (hA_pos n hn)
    have hb₀_pos : (0 : ℝ) < (B.natCount (n / 2) : ℝ) := Nat.cast_pos.mpr (hM_B (n / 2) hmb)
    have hnx_real : 2 * max X₀ 1 ≤ (n : ℝ) := hN_x.trans (by exact_mod_cast hn_x)
    have hn_ge_X0 : max X₀ 1 ≤ (n : ℝ) := by
      have : (0 : ℝ) ≤ max X₀ 1 := le_trans zero_le_one (le_max_right _ _)
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : (1 : ℝ) ≤ max X₀ 1 := le_max_right _ _
      linarith
    have hprod₁_lt : (A.natCount n : ℝ) * (B.natCount n : ℝ) < (1 + δ + ε₁) * (n : ℝ) := by
      have hx := EReal.coe_lt_coe_iff.mp (hX₀ (n : ℝ) ((le_max_left _ _).trans hn_ge_X0))
      rw [Set.realCount_natCast, Set.realCount_natCast] at hx
      exact (div_lt_iff₀ hn_pos).mp hx
    have hc_le_nh : c₀ ≤ n / 2 := by omega
    have hprod₀_ge : (n : ℝ) / 3 ≤ (A.natCount (n / 2) : ℝ) * (B.natCount (n / 2) : ℝ) := by
      have hnat := natCount_mul_natCount_ge_sub hrep (n / 2)
      have hreal : ((n / 2 + 1 - c₀ : ℕ) : ℝ) ≤
          (A.natCount (n / 2) : ℝ) * (B.natCount (n / 2) : ℝ) := by exact_mod_cast hnat
      push_cast [Nat.cast_sub (hc_le_nh.trans (Nat.le_succ (n / 2)))] at hreal
      have hhalf : ((n : ℝ) - 1) / 2 ≤ ((n / 2 : ℕ) : ℝ) := by
        have h2 : n ≤ 2 * (n / 2) + 1 := by omega
        have h2r : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h2
        linarith
      have hc_real : (6 * c₀ + 2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_c0
      linarith
    have hb₀_le_b₁ : (B.natCount (n / 2) : ℝ) ≤ (B.natCount n : ℝ) := by
      exact_mod_cast B.natCount_mono (Nat.div_le_self n 2)
    have hz_le : (A.natCount n : ℝ) / (A.natCount (n / 2) : ℝ) ≤ 3 * (2 + δ) := by
      have hmul :
          ((A.natCount n : ℝ) / (A.natCount (n / 2) : ℝ)) * ((n : ℝ) / 3) ≤
            (A.natCount n : ℝ) * (B.natCount n : ℝ) := by
        calc
          ((A.natCount n : ℝ) / (A.natCount (n / 2) : ℝ)) * ((n : ℝ) / 3)
              ≤ ((A.natCount n : ℝ) / (A.natCount (n / 2) : ℝ)) *
                  ((A.natCount (n / 2) : ℝ) * (B.natCount (n / 2) : ℝ)) :=
                mul_le_mul_of_nonneg_left hprod₀_ge (by positivity)
          _ = (A.natCount n : ℝ) * (B.natCount (n / 2) : ℝ) := by
              field_simp [ha₀_pos.ne']
          _ ≤ (A.natCount n : ℝ) * (B.natCount n : ℝ) :=
              mul_le_mul_of_nonneg_left hb₀_le_b₁ (Nat.cast_nonneg _)
      have hle2 : (A.natCount n : ℝ) * (B.natCount n : ℝ) ≤ (2 + δ) * (n : ℝ) := by
        nlinarith
      have hle3 :
          ((A.natCount n : ℝ) / (A.natCount (n / 2) : ℝ)) * ((n : ℝ) / 3) ≤
            (3 * (2 + δ)) * ((n : ℝ) / 3) := by linarith
      exact le_of_mul_le_mul_right hle3 (by positivity)
    have hKA_gt : (1 + 3 * (2 + δ)) / (r₂ - r₁) < (A.natCount (n / 2) : ℝ) := by
      have h1 : (K_step : ℝ) ≤ (K_A : ℝ) := by exact_mod_cast le_max_left K_step 1
      linarith
    have hquot_lt : (1 + 3 * (2 + δ)) / (A.natCount (n / 2) : ℝ) < r₂ - r₁ :=
      (div_lt_comm₀ (sub_pos.mpr hr₁₂) ha₀_pos).mp hKA_gt
    have hdiff := natCount_step_ratio_diff_le (hA_pos n hn)
    have hle_num :
        (1 + (A.natCount n : ℝ) / (A.natCount (n / 2) : ℝ)) / (A.natCount (n / 2) : ℝ) ≤
          (1 + 3 * (2 + δ)) / (A.natCount (n / 2) : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) ha₀_pos.le
    linarith
  refine ⟨N, hN1, hA_pos, ?_⟩
  rcases hstep N le_rfl with hN_le | hN_ge
  · left
    have hind : ∀ k : ℕ, (A.natCount (N + k) : ℝ) / (A.natCount ((N + k) / 2) : ℝ) ≤ r₁ := by
      intro k
      induction k with
      | zero => simpa using hN_le
      | succ k ih =>
          rcases hstep (N + k + 1) (by omega) with hle | hge
          · exact hle
          · exfalso
            have hd := hdiff_lt (N + k) (by omega)
            have habs :
                r₂ - r₁ ≤
                  |(A.natCount (N + k + 1) : ℝ) / (A.natCount ((N + k + 1) / 2) : ℝ) -
                    (A.natCount (N + k) : ℝ) / (A.natCount ((N + k) / 2) : ℝ)| :=
              le_trans (by linarith) (le_abs_self _)
            linarith
    intro n hn
    simpa [Nat.add_sub_cancel' hn] using hind (n - N)
  · right
    have hind : ∀ k : ℕ, r₂ ≤ (A.natCount (N + k) : ℝ) / (A.natCount ((N + k) / 2) : ℝ) := by
      intro k
      induction k with
      | zero => simpa using hN_ge
      | succ k ih =>
          rcases hstep (N + k + 1) (by omega) with hle | hge
          · exfalso
            have hd := hdiff_lt (N + k) (by omega)
            have habs :
                r₂ - r₁ ≤
                  |(A.natCount (N + k + 1) : ℝ) / (A.natCount ((N + k + 1) / 2) : ℝ) -
                    (A.natCount (N + k) : ℝ) / (A.natCount ((N + k) / 2) : ℝ)| :=
              le_trans (by linarith) (neg_le_abs _)
            linarith
          · exact hge
    intro n hn
    simpa [Nat.add_sub_cancel' hn] using hind (n - N)

private lemma log_min_div_log_eventually_le_of_ratio_le {A B : Set ℕ} {r₁ η : ℝ} {N : ℕ}
    (hAB : A.IsAdditiveComplement B) (hN1 : 1 ≤ N) (hr₁_pos : 0 < r₁)
    (hA_pos : ∀ n ≥ N, 0 < A.natCount (n / 2))
    (hratio : ∀ n ≥ N, (A.natCount n : ℝ) / (A.natCount (n / 2) : ℝ) ≤ r₁)
    (hη : 0 < η) :
    ∀ᶠ x : ℝ in Filter.atTop,
      Real.log (min (A.realCount x) (B.realCount x) : ℝ) / Real.log x ≤
        Real.logb 2 r₁ + η / 2 := by
  have h1_le_r1 : 1 ≤ r₁ := by
    have ha0 : (0 : ℝ) < (A.natCount (N / 2) : ℝ) := Nat.cast_pos.mpr (hA_pos N le_rfl)
    have hle : (A.natCount (N / 2) : ℝ) ≤ (A.natCount N : ℝ) := by
      exact_mod_cast A.natCount_mono (Nat.div_le_self N 2)
    have hz : 1 ≤ (A.natCount N : ℝ) / (A.natCount (N / 2) : ℝ) :=
      (one_le_div ha0).mpr hle
    exact hz.trans (hratio N le_rfl)
  have hpow_ge : N ≤ 2 ^ N := Nat.lt_two_pow_self.le
  have hA2N_pos : 0 < A.natCount (2 ^ N) := by
    have hdiv : 2 ^ N / 2 ≤ 2 ^ N := Nat.div_le_self _ 2
    exact lt_of_lt_of_le (hA_pos (2 ^ N) hpow_ge) (A.natCount_mono hdiv)
  have hpow_bound : ∀ k : ℕ,
      (A.natCount (2 ^ (N + k)) : ℝ) ≤ (A.natCount (2 ^ N) : ℝ) * r₁ ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hge : N ≤ 2 ^ (N + k + 1) :=
          le_trans hpow_ge (Nat.pow_le_pow_right (by decide) (by omega))
        have ha0 : (0 : ℝ) < (A.natCount (2 ^ (N + k + 1) / 2) : ℝ) :=
          Nat.cast_pos.mpr (hA_pos _ hge)
        have hdiv : 2 ^ (N + k + 1) / 2 = 2 ^ (N + k) := by
          rw [pow_succ, Nat.mul_div_left _ (by decide)]
        have hstep := hratio (2 ^ (N + k + 1)) hge
        rw [hdiv] at hstep ha0
        have hmul : (A.natCount (2 ^ (N + k + 1)) : ℝ) ≤
            (A.natCount (2 ^ (N + k)) : ℝ) * r₁ := by
          have := (div_le_iff₀ ha0).mp hstep
          linarith only [this]
        calc
          (A.natCount (2 ^ (N + (k + 1))) : ℝ)
              = (A.natCount (2 ^ (N + k + 1)) : ℝ) := by rw [show N + (k + 1) = N + k + 1 by omega]
          _ ≤ (A.natCount (2 ^ (N + k)) : ℝ) * r₁ := hmul
          _ ≤ ((A.natCount (2 ^ N) : ℝ) * r₁ ^ k) * r₁ :=
            mul_le_mul_of_nonneg_right ih hr₁_pos.le
          _ = (A.natCount (2 ^ N) : ℝ) * r₁ ^ (k + 1) := by rw [pow_succ]; ring
  let C₁ : ℝ := (A.natCount (2 ^ N) : ℝ) * r₁
  have hC₁_pos : 0 < C₁ := mul_pos (Nat.cast_pos.mpr hA2N_pos) hr₁_pos
  have htend : ∀ᶠ x : ℝ in Filter.atTop, Real.log C₁ / Real.log x ≤ η / 2 :=
    (log_div_log_tendsto_zero (Real.log C₁)).eventually_le_const (by linarith)
  filter_upwards [realCount_one_le_eventually hAB.nonempty_left,
    realCount_one_le_eventually hAB.nonempty_right,
    Filter.eventually_ge_atTop (max 2 ((2 ^ N : ℕ) : ℝ)), htend] with x hAx hBx hx_ge hlogC
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx_ge
  have hx2N : ((2 ^ N : ℕ) : ℝ) ≤ x := (le_max_right _ _).trans hx_ge
  have hx0 : 0 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hX_ge : 2 ^ N ≤ ⌊x⌋₊ := Nat.le_floor hx2N
  have hX_ne : ⌊x⌋₊ ≠ 0 := by
    have h2N : 2 ≤ 2 ^ N := Nat.le_self_pow (Nat.ne_of_gt hN1) 2
    omega
  let p : ℕ := Nat.log 2 ⌊x⌋₊
  have hN_le_p : N ≤ p := by
    have := Nat.log_mono_right (b := 2) hX_ge
    rwa [Nat.log_pow (by decide : 1 < 2) N] at this
  have hp_le_X : 2 ^ p ≤ ⌊x⌋₊ := Nat.pow_log_le_self 2 hX_ne
  have hX_lt_p1 : ⌊x⌋₊ < 2 ^ (p + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊x⌋₊
  have hp_le_logb : (p : ℝ) ≤ Real.logb 2 x := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hx_pos]
    have h1 : ((2 ^ p : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hp_le_X
    have h2 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
    simpa [Real.rpow_natCast] using h1.trans h2
  let k : ℕ := p - N
  have hpk : N + k = p := Nat.add_sub_cancel' hN_le_p
  have hA_le_C : (A.realCount x : ℝ) ≤ C₁ * x ^ (Real.logb 2 r₁) := by
    rw [Set.realCount_eq_natCount_floor A hx0]
    have hA_nat : A.natCount ⌊x⌋₊ ≤ A.natCount (2 ^ (N + k + 1)) :=
      A.natCount_mono (by rw [hpk]; exact hX_lt_p1.le)
    have hA_real : (A.natCount ⌊x⌋₊ : ℝ) ≤ (A.natCount (2 ^ N) : ℝ) * r₁ ^ (k + 1) :=
      (Nat.cast_le.mpr hA_nat).trans (hpow_bound (k + 1))
    have hr1_pow_le : r₁ ^ k ≤ x ^ (Real.logb 2 r₁) := by
      have hk_le_p : (k : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p N
      calc
        r₁ ^ k = r₁ ^ (k : ℝ) := (Real.rpow_natCast r₁ k).symm
        _ ≤ r₁ ^ (Real.logb 2 x) :=
            Real.rpow_le_rpow_of_exponent_le h1_le_r1 (hk_le_p.trans hp_le_logb)
        _ = x ^ (Real.logb 2 r₁) := rpow_logb_two_eq hr₁_pos hx_pos
    calc
      (A.natCount ⌊x⌋₊ : ℝ) ≤ (A.natCount (2 ^ N) : ℝ) * r₁ ^ (k + 1) := hA_real
      _ = C₁ * r₁ ^ k := by dsimp only [C₁]; rw [pow_succ]; ring
      _ ≤ C₁ * x ^ (Real.logb 2 r₁) := mul_le_mul_of_nonneg_left hr1_pow_le hC₁_pos.le
  have hmin_ge : (1 : ℝ) ≤ min (A.realCount x : ℝ) (B.realCount x : ℝ) :=
    le_min (by exact_mod_cast hAx) (by exact_mod_cast hBx)
  have hmin_le : min (A.realCount x : ℝ) (B.realCount x : ℝ) ≤ C₁ * x ^ (Real.logb 2 r₁) :=
    (min_le_left _ _).trans hA_le_C
  have hlog_le :
      Real.log (min (A.realCount x) (B.realCount x) : ℝ) ≤
        Real.log C₁ + Real.logb 2 r₁ * Real.log x := by
    have h1 := Real.log_le_log (by linarith) hmin_le
    rw [Real.log_mul hC₁_pos.ne' (Real.rpow_pos_of_pos hx_pos _).ne', Real.log_rpow hx_pos] at h1
    exact h1
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  calc
    Real.log (min (A.realCount x) (B.realCount x) : ℝ) / Real.log x
        ≤ (Real.log C₁ + Real.logb 2 r₁ * Real.log x) / Real.log x :=
          div_le_div_of_nonneg_right hlog_le hlogx_pos.le
    _ = Real.log C₁ / Real.log x + Real.logb 2 r₁ := by
        rw [add_div, mul_div_cancel_right₀ _ hlogx_pos.ne']
    _ ≤ Real.logb 2 r₁ + η / 2 := by linarith

private lemma log_min_div_log_eventually_le_of_ratio_ge {A B : Set ℕ} {δ r₂ η : ℝ} {N : ℕ}
    (hAB : A.IsAdditiveComplement B) (h0 : 0 ≤ δ)
    (hlim : Filter.limsup
      (fun x : ℝ ↦ (((A.realCount x * B.realCount x : ℝ) / x : ℝ) : EReal))
      Filter.atTop ≤ ((1 + δ : ℝ) : EReal))
    (hN1 : 1 ≤ N) (h1_lt_r2 : 1 < r₂) (hA_pos : ∀ n ≥ N, 0 < A.natCount (n / 2))
    (hratio : ∀ n ≥ N, r₂ ≤ (A.natCount n : ℝ) / (A.natCount (n / 2) : ℝ))
    (hη : 0 < η) :
    ∀ᶠ x : ℝ in Filter.atTop,
      Real.log (min (A.realCount x) (B.realCount x) : ℝ) / Real.log x ≤
        (1 - Real.logb 2 r₂) + η / 2 := by
  have hr₂_pos : 0 < r₂ := by linarith
  have hpow_ge : N ≤ 2 ^ N := Nat.lt_two_pow_self.le
  have hA2N_pos : 0 < A.natCount (2 ^ N) := by
    have hdiv : 2 ^ N / 2 ≤ 2 ^ N := Nat.div_le_self _ 2
    exact lt_of_lt_of_le (hA_pos (2 ^ N) hpow_ge) (A.natCount_mono hdiv)
  have hpow_bound : ∀ k : ℕ,
      (A.natCount (2 ^ N) : ℝ) * r₂ ^ k ≤ (A.natCount (2 ^ (N + k)) : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hge : N ≤ 2 ^ (N + k + 1) :=
          le_trans hpow_ge (Nat.pow_le_pow_right (by decide) (by omega))
        have ha0 : (0 : ℝ) < (A.natCount (2 ^ (N + k + 1) / 2) : ℝ) :=
          Nat.cast_pos.mpr (hA_pos _ hge)
        have hdiv : 2 ^ (N + k + 1) / 2 = 2 ^ (N + k) := by
          rw [pow_succ, Nat.mul_div_left _ (by decide)]
        have hstep := hratio (2 ^ (N + k + 1)) hge
        rw [hdiv] at hstep ha0
        have hmul : (A.natCount (2 ^ (N + k)) : ℝ) * r₂ ≤
            (A.natCount (2 ^ (N + k + 1)) : ℝ) := by
          have := (le_div_iff₀ ha0).mp hstep
          linarith
        calc
          (A.natCount (2 ^ N) : ℝ) * r₂ ^ (k + 1)
              = ((A.natCount (2 ^ N) : ℝ) * r₂ ^ k) * r₂ := by rw [pow_succ]; ring
          _ ≤ (A.natCount (2 ^ (N + k)) : ℝ) * r₂ :=
            mul_le_mul_of_nonneg_right ih hr₂_pos.le
          _ ≤ (A.natCount (2 ^ (N + k + 1)) : ℝ) := hmul
          _ = (A.natCount (2 ^ (N + (k + 1))) : ℝ) := by
              rw [show N + k + 1 = N + (k + 1) by omega]
  have hlt_lim :
      Filter.limsup
        (fun x : ℝ ↦ (((A.realCount x * B.realCount x : ℝ) / x : ℝ) : EReal))
        Filter.atTop < ((2 + δ : ℝ) : EReal) :=
    lt_of_le_of_lt hlim (EReal.coe_lt_coe_iff.mpr (by linarith))
  have hev_prod :
      ∀ᶠ x : ℝ in Filter.atTop, (A.realCount x * B.realCount x : ℝ) / x < 2 + δ :=
    (Filter.eventually_lt_of_limsup_lt hlt_lim).mono fun _ h ↦ EReal.coe_lt_coe_iff.mp h
  let c₂ : ℝ := (A.natCount (2 ^ N) : ℝ) * r₂ ^ (-(N : ℝ) - 1)
  have hc₂_pos : 0 < c₂ := mul_pos (Nat.cast_pos.mpr hA2N_pos) (Real.rpow_pos_of_pos hr₂_pos _)
  let C₂ : ℝ := (2 + δ) / c₂
  have hC₂_pos : 0 < C₂ := div_pos (by linarith) hc₂_pos
  have htend : ∀ᶠ x : ℝ in Filter.atTop, Real.log C₂ / Real.log x ≤ η / 2 :=
    (log_div_log_tendsto_zero (Real.log C₂)).eventually_le_const (by linarith)
  filter_upwards [realCount_one_le_eventually hAB.nonempty_left,
    realCount_one_le_eventually hAB.nonempty_right,
    Filter.eventually_ge_atTop (max 2 ((2 ^ N : ℕ) : ℝ)), hev_prod, htend]
    with x hAx hBx hx_ge hprod_lt hlogC
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx_ge
  have hx2N : ((2 ^ N : ℕ) : ℝ) ≤ x := (le_max_right _ _).trans hx_ge
  have hx0 : 0 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hX_ge : 2 ^ N ≤ ⌊x⌋₊ := Nat.le_floor hx2N
  have hX_ne : ⌊x⌋₊ ≠ 0 := by
    have h2N : 2 ≤ 2 ^ N := Nat.le_self_pow (Nat.ne_of_gt hN1) 2
    omega
  let p : ℕ := Nat.log 2 ⌊x⌋₊
  have hN_le_p : N ≤ p := by
    have := Nat.log_mono_right (b := 2) hX_ge
    rwa [Nat.log_pow (by decide : 1 < 2) N] at this
  have hp_le_X : 2 ^ p ≤ ⌊x⌋₊ := Nat.pow_log_le_self 2 hX_ne
  have hX_lt_p1 : ⌊x⌋₊ < 2 ^ (p + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊x⌋₊
  have hlogb_lt_p1 : Real.logb 2 x < (p : ℝ) + 1 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) hx_pos]
    have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have h2 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ ((2 ^ (p + 1) : ℕ) : ℝ) := by exact_mod_cast hX_lt_p1
    push_cast at h2
    have h3 : (2 : ℝ) ^ (p + 1) = (2 : ℝ) ^ ((p : ℝ) + 1) := by
      rw [← Real.rpow_natCast (2 : ℝ) (p + 1), Nat.cast_add, Nat.cast_one]
    linarith
  let k : ℕ := p - N
  have hpk : N + k = p := Nat.add_sub_cancel' hN_le_p
  have hA_ge_c : c₂ * x ^ (Real.logb 2 r₂) ≤ (A.realCount x : ℝ) := by
    rw [Set.realCount_eq_natCount_floor A hx0]
    have hA_nat : A.natCount (2 ^ (N + k)) ≤ A.natCount ⌊x⌋₊ :=
      A.natCount_mono (by rw [hpk]; exact hp_le_X)
    have hA_real : (A.natCount (2 ^ N) : ℝ) * r₂ ^ k ≤ (A.natCount ⌊x⌋₊ : ℝ) :=
      (hpow_bound k).trans (Nat.cast_le.mpr hA_nat)
    have h_exp : Real.logb 2 x - (N : ℝ) - 1 ≤ (k : ℝ) := by
      have : (k : ℝ) = (p : ℝ) - (N : ℝ) := by
        rw [Nat.cast_sub hN_le_p]
      linarith
    have hr₂_pow_ge : r₂ ^ (-(N : ℝ) - 1) * x ^ (Real.logb 2 r₂) ≤ r₂ ^ k := by
      calc
        r₂ ^ (-(N : ℝ) - 1) * x ^ (Real.logb 2 r₂)
            = r₂ ^ (-(N : ℝ) - 1) * r₂ ^ (Real.logb 2 x) := by rw [rpow_logb_two_eq hr₂_pos hx_pos]
        _ = r₂ ^ (Real.logb 2 x - (N : ℝ) - 1) := by
            rw [← Real.rpow_add hr₂_pos]; congr 1; ring
        _ ≤ r₂ ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le h1_lt_r2.le h_exp
        _ = r₂ ^ k := Real.rpow_natCast r₂ k
    calc
      c₂ * x ^ (Real.logb 2 r₂)
          = (A.natCount (2 ^ N) : ℝ) * (r₂ ^ (-(N : ℝ) - 1) * x ^ (Real.logb 2 r₂)) := by
            dsimp only [c₂]; ring
      _ ≤ (A.natCount (2 ^ N) : ℝ) * r₂ ^ k :=
            mul_le_mul_of_nonneg_left hr₂_pow_ge (Nat.cast_nonneg _)
      _ ≤ (A.natCount ⌊x⌋₊ : ℝ) := hA_real
  have hB_le_C : (B.realCount x : ℝ) ≤ C₂ * x ^ (1 - Real.logb 2 r₂) := by
    have hprod_le : (A.realCount x : ℝ) * (B.realCount x : ℝ) ≤ (2 + δ) * x :=
      ((div_lt_iff₀ hx_pos).mp hprod_lt).le
    have hA_pos_x : (0 : ℝ) < (A.realCount x : ℝ) := by exact_mod_cast hAx
    have hB_div : (B.realCount x : ℝ) ≤ ((2 + δ) * x) / (A.realCount x : ℝ) :=
      (le_div_iff₀' hA_pos_x).mpr hprod_le
    have hdiv_le : ((2 + δ) * x) / (A.realCount x : ℝ) ≤
        ((2 + δ) * x) / (c₂ * x ^ (Real.logb 2 r₂)) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hc₂_pos (Real.rpow_pos_of_pos hx_pos _))
        hA_ge_c
    have hpow_sub : x / x ^ (Real.logb 2 r₂) = x ^ (1 - Real.logb 2 r₂) := by
      rw [Real.rpow_sub hx_pos, Real.rpow_one]
    calc
      (B.realCount x : ℝ) ≤ ((2 + δ) * x) / (c₂ * x ^ (Real.logb 2 r₂)) := hB_div.trans hdiv_le
      _ = C₂ * (x / x ^ (Real.logb 2 r₂)) := by dsimp only [C₂]; ring
      _ = C₂ * x ^ (1 - Real.logb 2 r₂) := by rw [hpow_sub]
  have hmin_ge : (1 : ℝ) ≤ min (A.realCount x : ℝ) (B.realCount x : ℝ) :=
    le_min (by exact_mod_cast hAx) (by exact_mod_cast hBx)
  have hmin_le : min (A.realCount x : ℝ) (B.realCount x : ℝ) ≤ C₂ * x ^ (1 - Real.logb 2 r₂) :=
    (min_le_right _ _).trans hB_le_C
  have hlog_le :
      Real.log (min (A.realCount x) (B.realCount x) : ℝ) ≤
        Real.log C₂ + (1 - Real.logb 2 r₂) * Real.log x := by
    have h1 := Real.log_le_log (by linarith) hmin_le
    rw [Real.log_mul hC₂_pos.ne' (Real.rpow_pos_of_pos hx_pos _).ne', Real.log_rpow hx_pos] at h1
    exact h1
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  calc
    Real.log (min (A.realCount x) (B.realCount x) : ℝ) / Real.log x
        ≤ (Real.log C₂ + (1 - Real.logb 2 r₂) * Real.log x) / Real.log x :=
          div_le_div_of_nonneg_right hlog_le hlogx_pos.le
    _ = Real.log C₂ / Real.log x + (1 - Real.logb 2 r₂) := by
        rw [add_div, mul_div_cancel_right₀ _ hlogx_pos.ne']
    _ ≤ (1 - Real.logb 2 r₂) + η / 2 := by linarith

end TheoremOneProof

section TheoremOne

/-- **Theorem 1 (stronger `≤` form, `EReal`)**: if `A, B ⊆ ℕ` are additive complements with
`limsup_{x → ∞} A(x) * B(x) / x ≤ 1 + δ` for some `0 ≤ δ < C₀`, then
`limsup_{x → ∞} log(min(A(x), B(x))) / log x ≤ f(δ)`. -/
theorem limsup_log_min_div_log_le_fDelta_of_limsup_le {A B : Set ℕ} {δ : ℝ}
    (hAB : A.IsAdditiveComplement B) (h0 : 0 ≤ δ) (hC : δ < constC0)
    (hlim : Filter.limsup
      (fun x : ℝ ↦ (((A.realCount x * B.realCount x : ℝ) / x : ℝ) : EReal))
      Filter.atTop ≤ ((1 + δ : ℝ) : EReal)) :
    Filter.limsup
      (fun x : ℝ ↦
        ((Real.log (min (A.realCount x) (B.realCount x) : ℝ) / Real.log x : ℝ) : EReal))
      Filter.atTop ≤ (fDelta δ : EReal) := by
  refine coe_limsup_le_of_forall_add_pos fun η hη ↦ ?_
  by_cases hfin : A.Finite ∨ B.Finite
  · rcases hfin with hAfin | hBfin
    · exact log_min_div_log_eventually_le_of_finite_left hAB h0 hC hAfin hη
    · simpa [min_comm] using
        log_min_div_log_eventually_le_of_finite_left hAB.symm h0 hC hBfin hη
  · rw [not_or, Set.not_finite, Set.not_finite] at hfin
    obtain ⟨hA, hB⟩ := hfin
    obtain ⟨θ, hθ_pos, hlog1, h2_pos, hlog2⟩ := exists_theta_logb_bounds h0 hC hη
    obtain ⟨ε, hε, r₁, r₂, hr₁₂, hr₁_lt, hr₂_gt, h1_lt_r2, hr₁_pos, hquad⟩ :=
      exists_perturbed_quad_dichotomy h0 hC hθ_pos
    obtain ⟨N, hN1, hA_pos, hbranch⟩ :=
      natCount_ratio_dichotomy_eventually hAB hA hB h0 hC hlim hε hr₁₂ hquad
    rcases hbranch with hle | hge
    · filter_upwards [log_min_div_log_eventually_le_of_ratio_le hAB hN1 hr₁_pos hA_pos hle hη]
        with x hx
      have hlog_r1 : Real.logb 2 r₁ ≤ fDelta δ + η / 2 := by
        have hlt : Real.logb 2 r₁ < Real.logb 2 (rootOne δ + θ) :=
          Real.logb_lt_logb (by norm_num) hr₁_pos hr₁_lt
        have hle_f : Real.logb 2 (rootOne δ) ≤ fDelta δ := logb_rootOne_le_fDelta h0 hC.le
        linarith
      linarith
    · filter_upwards [log_min_div_log_eventually_le_of_ratio_ge hAB h0 hlim hN1 h1_lt_r2 hA_pos
        hge hη] with x hx
      have hlog_r2 : 1 - Real.logb 2 r₂ ≤ fDelta δ + η / 2 := by
        have hlt : Real.logb 2 (rootTwo δ - θ) < Real.logb 2 r₂ :=
          Real.logb_lt_logb (by norm_num) h2_pos hr₂_gt
        have heq_f : fDelta δ = 1 - Real.logb 2 (rootTwo δ) :=
          fDelta_eq_one_sub_logb_rootTwo h0 hC.le
        linarith
      linarith

/-- **Theorem 1 (`=` form, `EReal`)**: if `A, B ⊆ ℕ` are additive complements with
`limsup_{x → ∞} A(x) * B(x) / x = 1 + δ` for some `0 ≤ δ < C₀`, then
`limsup_{x → ∞} log(min(A(x), B(x))) / log x ≤ f(δ)`. -/
theorem limsup_log_min_div_log_le_fDelta {A B : Set ℕ} {δ : ℝ}
    (hAB : A.IsAdditiveComplement B) (h0 : 0 ≤ δ) (hC : δ < constC0)
    (hlim : Filter.limsup
      (fun x : ℝ ↦ (((A.realCount x * B.realCount x : ℝ) / x : ℝ) : EReal))
      Filter.atTop = ((1 + δ : ℝ) : EReal)) :
    Filter.limsup
      (fun x : ℝ ↦
        ((Real.log (min (A.realCount x) (B.realCount x) : ℝ) / Real.log x : ℝ) : EReal))
      Filter.atTop ≤ (fDelta δ : EReal) :=
  limsup_log_min_div_log_le_fDelta_of_limsup_le hAB h0 hC hlim.le

/-- **Theorem 1 (real `Filter.limsup` form)**: guarded `ℝ` version under an explicit
upper-boundedness hypothesis on `A(x) * B(x) / x`. -/
theorem limsup_log_min_div_log_le_fDelta_real {A B : Set ℕ} {δ : ℝ}
    (hAB : A.IsAdditiveComplement B) (h0 : 0 ≤ δ) (hC : δ < constC0)
    (hb : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun x : ℝ ↦ (A.realCount x * B.realCount x : ℝ) / x))
    (hlim : Filter.limsup (fun x : ℝ ↦ (A.realCount x * B.realCount x : ℝ) / x)
      Filter.atTop = 1 + δ) :
    Filter.limsup
      (fun x : ℝ ↦ Real.log (min (A.realCount x) (B.realCount x) : ℝ) / Real.log x)
      Filter.atTop ≤ fDelta δ := by
  have hlim_ereal :
      Filter.limsup
        (fun x : ℝ ↦ (((A.realCount x * B.realCount x : ℝ) / x : ℝ) : EReal))
        Filter.atTop = ((1 + δ : ℝ) : EReal) := by
    rw [coe_limsup_eq_limsup_coe hb (prod_div_isCoboundedUnder A B), hlim]
  have hres := limsup_log_min_div_log_le_fDelta hAB h0 hC hlim_ereal
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun x : ℝ ↦ Real.log (min (A.realCount x) (B.realCount x) : ℝ) / Real.log x) :=
    Filter.isCoboundedUnder_le_of_eventually_le
      (Filter.atTop) (log_min_div_log_nonneg_eventually hAB)
  exact real_limsup_le_of_coe_limsup_le hcob hres

end TheoremOne

end Papers.arxiv_2210_09680
