module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, "A counterexample of two
   Romanov type conjectures", arXiv:2205.08511, https://arxiv.org/abs/2205.08511. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_08511.Defs
public import Papers.arxiv_2205_08511.DensityAndConjectures
public import Papers.arxiv_2205_08511.DingSetup
public import Papers.arxiv_2205_08511.UpperBound

import PaperLib.NumberTheory.EulerProduct.MertensProduct
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Asymptotic Upper Bound $\mathscr{C}(x) = o(x)$ and Zero Density for Ding's Sumset

Formalizes Parts 3–5 (`main.tex` lines 138 and 158–164) of the upper-bound analysis for Ding's
counterexample to Chen's Romanov-type conjectures (`Papers.arxiv_2205_08511`), proving
$\mathscr{C}(x) \ll x (\log \log \log x)^{-1} = o(x)$ and zero asymptotic, lower asymptotic,
and upper natural density for $\mathscr{C} = 2^{\mathscr{A}} + \mathscr{B}$:

3. **Bound on $S_2(x)$**: $S_2(x) = O\bigl(x \prod_{p \le p_{j-1}} (1 - 1 / p) + \sqrt{x} \log x +
   2^j\bigr)$.
4. **Growth of $2^{j(x)}$**: $2^{j(x)} \le \exp(3 \sqrt{\log \log x}) \le \sqrt{x}$ eventually.
5. **Mertens and triple-logarithm decay**: Mertens's third theorem and $p_{j-1} >
   \sqrt{\log \log x}$ yield $\mathscr{C}(x) = O\bigl(x (\log \log \log x)^{-1}\bigr) = o(x)$ and
   zero natural densities for $\mathscr{C}$.

## Main declarations

* Estimate for $S_2(x)$:
  `Papers.arxiv_2205_08511.dingS2_le_prev_block_add_tower_mul_log`,
  `Papers.arxiv_2205_08511.dingS2_isBigO_eulerProd_add_sqrt_mul_log_add_two_pow`.
* Growth bounds for $2^{j(x)}$:
  `Papers.arxiv_2205_08511.eventually_two_pow_dingIndex_le_exp_le_sqrt`,
  `Papers.arxiv_2205_08511.two_pow_dingIndex_isBigO_exp_sqrt_log_log`,
  `Papers.arxiv_2205_08511.exp_sqrt_log_log_isBigO_sqrt`.
* Triple-logarithm upper bound and zero density of $\mathscr{C}$:
  `Papers.arxiv_2205_08511.posCount_dingSetC_isBigO_eulerProd_add_sqrt_mul_log`,
  `Papers.arxiv_2205_08511.eulerProd_add_sqrt_mul_log_isBigO_inv_log_oddPrime`,
  `Papers.arxiv_2205_08511.posCount_dingSetC_isBigO_inv_log_oddPrime_add_sqrt_mul_log`,
  `Papers.arxiv_2205_08511.inv_log_oddPrime_add_sqrt_mul_log_isBigO_div_log_log_log`,
  `Papers.arxiv_2205_08511.posCount_dingSetC_isBigO_div_log_log_log`,
  `Papers.arxiv_2205_08511.posCount_dingSetC_isLittleO_self`,
  `Papers.arxiv_2205_08511.hasAsymptoticDensity_dingSetC_zero`,
  `Papers.arxiv_2205_08511.lowerAsymptoticDensity_dingSetC_eq_zero`,
  `Papers.arxiv_2205_08511.upperNaturalDensity_dingSetC_eq_zero`.

## Source correspondence

Corresponds to `main.tex`:
*  (lines 158–161): `dingS2_le_prev_block_add_tower_mul_log`,
  `dingS2_isBigO_eulerProd_add_sqrt_mul_log_add_two_pow`.
* Line 164 ($2^j \ll \exp(3 \sqrt{\log \log x}) \ll \sqrt{x}$):
  `eventually_two_pow_dingIndex_le_exp_le_sqrt`, `two_pow_dingIndex_isBigO_exp_sqrt_log_log`,
  `exp_sqrt_log_log_isBigO_sqrt`.
*  and line 138 ($\mathscr{C}(x) \ll x (\log \log \log x)^{-1}$ and
  $\mathscr{C}(x) = o(x)$): `posCount_dingSetC_isBigO_eulerProd_add_sqrt_mul_log`,
  `eulerProd_add_sqrt_mul_log_isBigO_inv_log_oddPrime`,
  `posCount_dingSetC_isBigO_inv_log_oddPrime_add_sqrt_mul_log`,
  `inv_log_oddPrime_add_sqrt_mul_log_isBigO_div_log_log_log`,
  `posCount_dingSetC_isBigO_div_log_log_log`, `posCount_dingSetC_isLittleO_self`,
  `hasAsymptoticDensity_dingSetC_zero`, `lowerAsymptoticDensity_dingSetC_eq_zero`,
  `upperNaturalDensity_dingSetC_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_08511

open Filter Set
open scoped Topology Asymptotics

/-! ### Part 3: Block-splitting decomposition and estimate for $S_2(x)$ -/

section BoundS2

/-- For every $x \ge 65536$ ($j(x) \ge 2$), $S_2(x)$ is bounded above by the counting function of
$2^{\mathscr{A}} + \mathscr{B}_{j(x)-1}$ up to $x$ plus $2^{2^{(j(x)-1)^2}} (\log x / \log 2)$
accounting for all blocks $\mathscr{B}_t$ with $1 \le t \le j(x) - 2$. -/
theorem dingS2_le_prev_block_add_tower_mul_log {x : ℝ} (hx : 65536 ≤ x) :
    (dingS2 x : ℝ) ≤
      (posCount (romanovSumset dingSetA (dingBlock (dingIndex x - 1))) x : ℝ) +
        (dingTower (dingIndex x - 1) : ℝ) * (Real.log x / Real.log 2) := by
  classical
  let j := dingIndex x
  have hj2 : 2 ≤ j := two_le_dingIndex_iff.mpr hx
  have hx0 : 0 ≤ x := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  let K := ⌊Real.log x / Real.log 2⌋₊; let M := dingTower (j - 1)
  let smallSum : Finset ℕ :=
    (Finset.Icc 1 K ×ˢ Finset.Ico 1 M).image (fun p : ℕ × ℕ ↦ 2 ^ p.1 + p.2)
  have hsmall_card : smallSum.card ≤ M * K := by
    calc smallSum.card ≤ (Finset.Icc 1 K ×ˢ Finset.Ico 1 M).card := Finset.card_image_le
      _ = K * (M - 1) := by
        rw [Finset.card_product, Nat.card_Icc, Nat.card_Ico, Nat.add_sub_cancel]
      _ ≤ K * M := Nat.mul_le_mul_left K (Nat.sub_le M 1)
      _ = M * K := mul_comm K M
  have hlt_next : x < (dingTower (j + 1) : ℝ) := lt_dingTower_dingIndex_add_one x
  have hsub : (Finset.Icc 1 ⌊x⌋₊).filter
        (· ∈ romanovSumset dingSetA (dingSetB \ dingBlock j)) ⊆
      ((Finset.Icc 1 ⌊x⌋₊).filter
          (· ∈ romanovSumset dingSetA (dingBlock (j - 1)))) ∪ smallSum := by
    intro c hc; rw [Finset.mem_filter, Finset.mem_Icc] at hc
    rcases mem_romanovSumset_iff.mp hc.2 with ⟨a, haA, b, hb_diff, rfl⟩
    rw [mem_dingSetA_iff] at haA; rw [Set.mem_sdiff] at hb_diff
    obtain ⟨t, _, hbt⟩ := mem_dingSetB_iff.mp hb_diff.1
    have htj_ne : t ≠ j := fun h ↦ hb_diff.2 (h ▸ hbt)
    have hc_le_x : ((2 ^ a + b : ℕ) : ℝ) ≤ x :=
      (Nat.cast_le.mpr hc.1.2).trans (Nat.floor_le hx0)
    have ht_lt_succ : t < j + 1 := by
      by_contra! hge
      have htow_le : dingTower (j + 1) ≤ b :=
        (strictMono_dingTower.monotone hge).trans (mem_dingBlock_iff.mp hbt).2.2.1
      have hgt : (dingTower (j + 1) : ℝ) ≤ x :=
        (Nat.cast_le.mpr (htow_le.trans (Nat.le_add_left b (2 ^ a)))).trans hc_le_x
      linarith
    have ht_le_prev : t ≤ j - 1 := by omega
    rw [Finset.mem_union]
    rcases eq_or_lt_of_le ht_le_prev with rfl | ht_lt_prev
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hc.1,
        mem_romanovSumset_iff.mpr ⟨a, mem_dingSetA_iff.mpr haA, b, hbt, rfl⟩⟩)
    · right
      have hb_lt_M : b < M := (mem_dingBlock_iff.mp hbt).2.2.2.trans_le
        (strictMono_dingTower.monotone (by omega : t + 1 ≤ j - 1))
      have h2a_le_x : (2 : ℝ) ^ a ≤ x := by
        simpa using (Nat.cast_le.mpr (Nat.le_add_right (2 ^ a) b)).trans hc_le_x
      have ha_le_log : (a : ℝ) ≤ Real.log x / Real.log 2 := by
        rw [le_div_iff₀ hlog2_pos, ← Real.log_pow]; exact Real.log_le_log (by positivity) h2a_le_x
      have ha_le_K := (Nat.le_floor_iff (div_nonneg hlogx_pos.le hlog2_pos.le)).mpr ha_le_log
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨haA, ha_le_K⟩,
          Finset.mem_Ico.mpr ⟨dingBlock_subset_Ici_one t hbt, hb_lt_M⟩⟩, rfl⟩
  have hnat_bound : dingS2 x ≤
      posCount (romanovSumset dingSetA (dingBlock (j - 1))) x + M * K := by
    rw [dingS2_def, posCount_eq_card_filter, posCount_eq_card_filter]
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hsmall_card _))
  have hMK_le : (M : ℝ) * (K : ℝ) ≤ (M : ℝ) * (Real.log x / Real.log 2) :=
    mul_le_mul_of_nonneg_left (Nat.floor_le (div_nonneg hlogx_pos.le hlog2_pos.le))
      (Nat.cast_nonneg M)
  have hcast : (dingS2 x : ℝ) ≤
      (posCount (romanovSumset dingSetA (dingBlock (j - 1))) x : ℝ) + (M : ℝ) * (K : ℝ) := by
    exact_mod_cast hnat_bound
  linarith

/-- Asymptotic upper bound on $S_2(x)$: as $x \to \infty$,
$S_2(x) = O\bigl(x \prod_{p \le p_{j(x)-1}} (1 - 1 / p) + \sqrt{x} \log x + 2^{j(x)}\bigr)$. -/
theorem dingS2_isBigO_eulerProd_add_sqrt_mul_log_add_two_pow :
    (fun x : ℝ ↦ (dingS2 x : ℝ)) =O[Filter.atTop] (fun x : ℝ ↦
      x * (∏ p ∈ Nat.primesLE (oddPrime (dingIndex x - 1)), (1 - 1 / (p : ℝ))) +
        Real.sqrt x * Real.log x + (2 : ℝ) ^ (dingIndex x)) := by
  refine Asymptotics.IsBigO.of_bound 2 ?_
  filter_upwards [Filter.eventually_ge_atTop (65536 : ℝ)] with x hx
  let j := dingIndex x
  have hj2 : 2 ≤ j := two_le_dingIndex_iff.mpr hx
  have hx0 : 0 ≤ x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hstep1 := dingS2_le_prev_block_add_tower_mul_log hx
  have hprev_cop : (posCount (romanovSumset dingSetA (dingBlock (j - 1))) x : ℝ) ≤
      (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun c : ℕ ↦ Nat.Coprime c (oddPrimorial (j - 1)))).card : ℝ) :=
    Nat.cast_le.mpr (posCount_romanovSumset_dingBlock_le_card_coprime_oddPrimorial (j - 1) x)
  have hprev_eul :=
    card_coprime_oddPrimorial_le_two_mul_eulerProd_add_two_pow hx0 (by omega : 1 ≤ j - 1)
  have hpow_le : (2 : ℝ) ^ (j - 1 - 1) ≤ 2 * (2 : ℝ) ^ j := by
    have : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    linarith [pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (by omega : j - 1 - 1 ≤ j)]
  have htow_lt : (dingTower (j - 1) : ℝ) < Real.sqrt x := dingTower_dingIndex_sub_one_lt_sqrt hx
  have hdiv_log2 : Real.log x / Real.log 2 ≤ 2 * Real.log x := by
    have : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hterm2 : (dingTower (j - 1) : ℝ) * (Real.log x / Real.log 2) ≤
      2 * (Real.sqrt x * Real.log x) := by
    linarith [mul_le_mul htow_lt.le hdiv_log2 (by positivity) (Real.sqrt_nonneg x)]
  have hrhs_nn : 0 ≤ x * (∏ p ∈ Nat.primesLE (oddPrime (j - 1)), (1 - 1 / (p : ℝ))) +
      Real.sqrt x * Real.log x + (2 : ℝ) ^ j :=
    add_nonneg (add_nonneg (mul_nonneg hx0 (prod_primesLE_one_sub_one_div_pos _).le)
      (mul_nonneg (Real.sqrt_nonneg x) hlogx_pos.le)) (by positivity)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nn]; linarith

end BoundS2

/-! ### Part 4: Sub-square-root growth bounds on $2^{j(x)}$ -/

section TwoPowDingIndex

/-- For all sufficiently large $x \in \mathbb{R}$,
$2^{j(x)} \le \exp(3 \sqrt{\log \log x}) \le \sqrt{x}$. -/
theorem eventually_two_pow_dingIndex_le_exp_le_sqrt :
    ∀ᶠ x : ℝ in Filter.atTop,
      (2 : ℝ) ^ (dingIndex x) ≤ Real.exp (3 * Real.sqrt (Real.log (Real.log x))) ∧
        Real.exp (3 * Real.sqrt (Real.log (Real.log x))) ≤ Real.sqrt x := by
  filter_upwards [Filter.eventually_ge_atTop (Real.exp 36)] with x hx
  have hx4 : 4 ≤ x := by linarith [Real.add_one_le_exp (36 : ℝ)]
  have hx_pos : 0 < x := by linarith
  have hy_ge : 36 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 36) hx
  have hll_pos : 0 < Real.log (Real.log x) := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsqrt_log2_lt_one : Real.sqrt (Real.log 2) < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hlog2_pos.le (by linarith [Real.log_two_lt_d9])
  constructor
  · have hstep := mul_le_mul_of_nonneg_right
      (dingIndex_le_two_inv_sqrt_log_two_mul_sqrt_log_log hx4) hlog2_pos.le
    rw [show (2 : ℝ) ^ (dingIndex x) = Real.exp ((dingIndex x : ℝ) * Real.log 2) by
      rw [mul_comm, Real.exp_mul, Real.exp_log zero_lt_two, Real.rpow_natCast], Real.exp_le_exp]
    have hsimp : 2 * (Real.sqrt (Real.log 2))⁻¹ * Real.sqrt (Real.log (Real.log x)) *
          Real.log 2 = 2 * Real.sqrt (Real.log 2) * Real.sqrt (Real.log (Real.log x)) := by
      have hnz : Real.sqrt (Real.log 2) ≠ 0 := (Real.sqrt_pos.mpr hlog2_pos).ne'
      field_simp [hnz]; nlinarith [Real.mul_self_sqrt hlog2_pos.le]
    rw [hsimp] at hstep; nlinarith [Real.sqrt_pos.mpr hll_pos]
  · rw [show Real.sqrt x = Real.exp ((1 / 2 : ℝ) * Real.log x) by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_pos]; ring_nf, Real.exp_le_exp]
    have hsqrt_ll_le : Real.sqrt (Real.log (Real.log x)) ≤ Real.sqrt (Real.log x) :=
      Real.sqrt_le_sqrt (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log x)])
    have hsqrt_y_ge_6 : 6 ≤ Real.sqrt (Real.log x) := by
      rw [show (6 : ℝ) = Real.sqrt 36 by
        rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hy_ge
    nlinarith [Real.mul_self_sqrt (by linarith : 0 ≤ Real.log x)]

/-- Asymptotic big-$O$ form $2^{j(x)} = O\bigl(\exp(3 \sqrt{\log \log x})\bigr)$ as
$x \to \infty$. -/
theorem two_pow_dingIndex_isBigO_exp_sqrt_log_log :
    (fun x : ℝ ↦ (2 : ℝ) ^ (dingIndex x)) =O[Filter.atTop]
      (fun x : ℝ ↦ Real.exp (3 * Real.sqrt (Real.log (Real.log x)))) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_two_pow_dingIndex_le_exp_le_sqrt] with x hx
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le]
  exact hx.1

/-- Asymptotic big-$O$ form $\exp(3 \sqrt{\log \log x}) = O(\sqrt{x})$ as $x \to \infty$. -/
theorem exp_sqrt_log_log_isBigO_sqrt :
    (fun x : ℝ ↦ Real.exp (3 * Real.sqrt (Real.log (Real.log x)))) =O[Filter.atTop] Real.sqrt := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_two_pow_dingIndex_le_exp_le_sqrt] with x hx
  rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.sqrt_nonneg x)]
  exact hx.2

end TwoPowDingIndex

/-! ### Part 5: Mertens estimate, triple-logarithm decay, and zero density of $\mathscr{C}$ -/

section MainUpperBound

private lemma prod_primesLE_anti {m n : ℕ} (hmn : m ≤ n) :
    ∏ p ∈ Nat.primesLE n, (1 - 1 / (p : ℝ)) ≤ ∏ p ∈ Nat.primesLE m, (1 - 1 / (p : ℝ)) := by
  have hsub : Nat.primesLE m ⊆ Nat.primesLE n := fun p hp ↦ by
    rw [Nat.mem_primesLE] at hp ⊢; exact ⟨hp.1.trans hmn, hp.2⟩
  rw [← Finset.prod_sdiff hsub]
  have hsdiff_le : ∏ p ∈ Nat.primesLE n \ Nat.primesLE m, (1 - 1 / (p : ℝ)) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun p hp ↦ ?_) (fun p _ ↦ ?_)
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) :=
        by exact_mod_cast (Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1).two_le
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp2]
    · have hp_nn : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
      linarith
  exact mul_le_of_le_one_left (prod_primesLE_one_sub_one_div_pos m).le hsdiff_le

/-- Combining $\mathscr{C}(x) \le S_1(x) + S_2(x)$ with the Euler-product bounds for $S_1(x)$ and
$S_2(x)$ and $2^{j(x)} \le \sqrt{x}$ yields
$\mathscr{C}(x) = O\bigl(x \prod_{p \le p_{j(x)-1}} (1 - 1 / p) + \sqrt{x} \log x\bigr)$. -/
theorem posCount_dingSetC_isBigO_eulerProd_add_sqrt_mul_log :
    (fun x : ℝ ↦ (posCount dingSetC x : ℝ)) =O[Filter.atTop] (fun x : ℝ ↦
      x * (∏ p ∈ Nat.primesLE (oddPrime (dingIndex x - 1)), (1 - 1 / (p : ℝ))) +
        Real.sqrt x * Real.log x) := by
  let g : ℝ → ℝ := fun x ↦
    x * (∏ p ∈ Nat.primesLE (oddPrime (dingIndex x - 1)), (1 - 1 / (p : ℝ))) +
      Real.sqrt x * Real.log x
  have h2pow_O : (fun x : ℝ ↦ (2 : ℝ) ^ (dingIndex x)) =O[Filter.atTop] g := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_two_pow_dingIndex_le_exp_le_sqrt,
      Filter.eventually_ge_atTop (Real.exp 1)] with x hx hexp1
    have hx0 : 0 ≤ x := (Real.exp_pos 1).le.trans hexp1
    have hlog1 : 1 ≤ Real.log x := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp1
    have h2pow_le := (hx.1.trans hx.2).trans (le_mul_of_one_le_right (Real.sqrt_nonneg x) hlog1)
    have hg1_nn : 0 ≤ x * (∏ p ∈ Nat.primesLE (oddPrime (dingIndex x - 1)), (1 - 1 / (p : ℝ))) :=
      mul_nonneg hx0 (prod_primesLE_one_sub_one_div_pos _).le
    have hg_nn : 0 ≤ g x := add_nonneg hg1_nn (mul_nonneg (Real.sqrt_nonneg x) (by linarith))
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hg_nn]
    dsimp only [g]; linarith
  have hS1_O : (fun x : ℝ ↦ (dingS1 x : ℝ)) =O[Filter.atTop] g := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Filter.eventually_ge_atTop (65536 : ℝ),
      eventually_two_pow_dingIndex_le_exp_le_sqrt] with x hx h2pow
    let j := dingIndex x
    have hj2 : 2 ≤ j := two_le_dingIndex_iff.mpr hx
    have hx0 : 0 ≤ x := by linarith
    have hlog1 : 1 ≤ Real.log x := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
        (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ x)
    have hp_le := (oddPrime_le_oddPrime_iff (by omega) (by omega)).mpr (by omega : j - 1 ≤ j)
    have hprod_le := mul_le_mul_of_nonneg_left (prod_primesLE_anti hp_le) hx0
    have h2pow_le := (h2pow.1.trans h2pow.2).trans
      (le_mul_of_one_le_right (Real.sqrt_nonneg x) hlog1)
    have h9 := dingS1_le_eulerProd_add_two_pow hx
    have hg_nn : 0 ≤ g x := add_nonneg (mul_nonneg hx0 (prod_primesLE_one_sub_one_div_pos _).le)
      (mul_nonneg (Real.sqrt_nonneg x) (by linarith))
    rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hg_nn]
    dsimp only [g]; linarith
  have hS2_O : (fun x : ℝ ↦ (dingS2 x : ℝ)) =O[Filter.atTop] g :=
    dingS2_isBigO_eulerProd_add_sqrt_mul_log_add_two_pow.trans
      ((Asymptotics.isBigO_refl g Filter.atTop).add h2pow_O)
  refine (Asymptotics.IsBigO.of_bound 1 ?_).trans (hS1_O.add hS2_O)
  filter_upwards with x
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  exact_mod_cast posCount_dingSetC_le_dingS1_add_dingS2 x

/-- Mertens product transition:
$x \prod_{p \le p_{j(x)-1}} (1 - 1 / p) + \sqrt{x} \log x =
O\bigl(x (\log p_{j(x)-1})^{-1} + \sqrt{x} \log x\bigr)$ as $x \to \infty$. -/
theorem eulerProd_add_sqrt_mul_log_isBigO_inv_log_oddPrime :
    (fun x : ℝ ↦
      x * (∏ p ∈ Nat.primesLE (oddPrime (dingIndex x - 1)), (1 - 1 / (p : ℝ))) +
        Real.sqrt x * Real.log x) =O[Filter.atTop]
      (fun x : ℝ ↦
        x * (Real.log (oddPrime (dingIndex x - 1) : ℝ))⁻¹ + Real.sqrt x * Real.log x) := by
  obtain ⟨C, hC_pos, hC⟩ := EulerProduct.exists_abs_prod_prime_one_sub_one_div_mul_log_sub_le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let K : ℝ := max 1 (Real.exp (-Real.eulerMascheroniConstant) + C / Real.log 2)
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx1
  have hx0 : 0 ≤ x := by linarith
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  let y : ℝ := (oddPrime (dingIndex x - 1) : ℝ)
  have hy2 : 2 ≤ y := by
    have := two_lt_oddPrime (dingIndex x - 1); dsimp only [y]; exact_mod_cast this.le
  have hlogy_ge : Real.log 2 ≤ Real.log y := Real.log_le_log zero_lt_two hy2
  have hlogy_pos : 0 < Real.log y := hlog2_pos.trans_le hlogy_ge
  have hmert := hC y hy2
  rw [show ⌊y⌋₊ = oddPrime (dingIndex x - 1) from Nat.floor_natCast _,
    ← Nat.primesLE_eq_filter_Icc_one] at hmert
  have hprod_le :
      ∏ p ∈ Nat.primesLE (oddPrime (dingIndex x - 1)), (1 - 1 / (p : ℝ)) ≤ K * (Real.log y)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hlogy_pos]
    have h1 : (∏ p ∈ Nat.primesLE (oddPrime (dingIndex x - 1)), (1 - 1 / (p : ℝ))) * Real.log y ≤
        Real.exp (-Real.eulerMascheroniConstant) + C / Real.log y := by
      linarith [(abs_le.mp hmert).2]
    have h2 := div_le_div_of_nonneg_left hC_pos.le hlog2_pos hlogy_ge
    exact (h1.trans (by linarith)).trans (le_max_right 1 _)
  have hlhs_nn : 0 ≤ x * (∏ p ∈ Nat.primesLE (oddPrime (dingIndex x - 1)), (1 - 1 / (p : ℝ))) +
      Real.sqrt x * Real.log x :=
    add_nonneg (mul_nonneg hx0 (prod_primesLE_one_sub_one_div_pos _).le)
      (mul_nonneg (Real.sqrt_nonneg x) hlogx_nn)
  have hrhs_nn : 0 ≤ x * (Real.log y)⁻¹ + Real.sqrt x * Real.log x :=
    add_nonneg (mul_nonneg hx0 (inv_nonneg.mpr hlogy_pos.le))
      (mul_nonneg (Real.sqrt_nonneg x) hlogx_nn)
  rw [Real.norm_of_nonneg hlhs_nn, Real.norm_of_nonneg hrhs_nn]
  have hterm1 : x * (∏ p ∈ Nat.primesLE (oddPrime (dingIndex x - 1)), (1 - 1 / (p : ℝ))) ≤
      K * (x * (Real.log y)⁻¹) := by linarith [mul_le_mul_of_nonneg_left hprod_le hx0]
  have hterm2 : Real.sqrt x * Real.log x ≤ K * (Real.sqrt x * Real.log x) :=
    le_mul_of_one_le_left (mul_nonneg (Real.sqrt_nonneg x) hlogx_nn) (le_max_left 1 _)
  linarith

/-- Combined Mertens bound on $\mathscr{C}(x)$:
$\mathscr{C}(x) = O\bigl(x (\log p_{j(x)-1})^{-1} + \sqrt{x} \log x\bigr)$ as $x \to \infty$. -/
theorem posCount_dingSetC_isBigO_inv_log_oddPrime_add_sqrt_mul_log :
    (fun x : ℝ ↦ (posCount dingSetC x : ℝ)) =O[Filter.atTop] (fun x : ℝ ↦
      x * (Real.log (oddPrime (dingIndex x - 1) : ℝ))⁻¹ + Real.sqrt x * Real.log x) :=
  posCount_dingSetC_isBigO_eulerProd_add_sqrt_mul_log.trans
    eulerProd_add_sqrt_mul_log_isBigO_inv_log_oddPrime

/-- Triple-logarithm transition:
$x (\log p_{j(x)-1})^{-1} + \sqrt{x} \log x = O\bigl(x (\log \log \log x)^{-1}\bigr)$ as
$x \to \infty$. -/
theorem inv_log_oddPrime_add_sqrt_mul_log_isBigO_div_log_log_log :
    (fun x : ℝ ↦
      x * (Real.log (oddPrime (dingIndex x - 1) : ℝ))⁻¹ +
        Real.sqrt x * Real.log x) =O[Filter.atTop]
      (fun x : ℝ ↦ x * (Real.log (Real.log (Real.log x)))⁻¹) := by
  refine Asymptotics.IsBigO.of_bound 3 ?_
  filter_upwards [tendsto_dingIndex_atTop.eventually (Filter.eventually_ge_atTop 5),
    Filter.eventually_ge_atTop (Real.exp 48),
    Filter.eventually_ge_atTop (Real.exp (Real.exp (Real.exp 1)))] with x hj5 hexp48 hlll
  let j := dingIndex x
  have hx_pos : 0 < x := (Real.exp_pos 48).trans_le hexp48
  have hy_ge48 : 48 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 48) hexp48
  have hllx_ge_e1 : Real.exp 1 ≤ Real.log (Real.log x) := by
    have h1 : Real.exp (Real.exp 1) ≤ Real.log x := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlll
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
  have hlllx_pos : 0 < Real.log (Real.log (Real.log x)) := by
    have : 1 ≤ Real.log (Real.log (Real.log x)) := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hllx_ge_e1
    linarith
  have hllx_pos : 0 < Real.log (Real.log x) := (Real.exp_pos 1).trans_le hllx_ge_e1
  have hp_gt_sqrt : Real.sqrt (Real.log (Real.log x)) < (oddPrime (j - 1) : ℝ) :=
    (sqrt_log_log_lt_dingIndex hj5).trans
      (by exact_mod_cast (by have := add_two_le_oddPrime (j - 1); omega : j < oddPrime (j - 1)))
  have hlog_p_gt : (1 / 2 : ℝ) * Real.log (Real.log (Real.log x)) <
      Real.log (oddPrime (j - 1) : ℝ) := by
    have hlt := Real.log_lt_log (Real.sqrt_pos.mpr hllx_pos) hp_gt_sqrt
    rw [Real.log_sqrt hllx_pos.le] at hlt; linarith
  have hinv_p_le : (Real.log (oddPrime (j - 1) : ℝ))⁻¹ ≤
      2 * (Real.log (Real.log (Real.log x)))⁻¹ := by
    have hhalf_pos : 0 < (1 / 2 : ℝ) * Real.log (Real.log (Real.log x)) := by positivity
    have hinv := (inv_le_inv₀ (hhalf_pos.trans hlog_p_gt) hhalf_pos).mpr hlog_p_gt.le
    rwa [show ((1 / 2 : ℝ) * Real.log (Real.log (Real.log x)))⁻¹ =
      2 * (Real.log (Real.log (Real.log x)))⁻¹ by field_simp] at hinv
  have hterm1 : x * (Real.log (oddPrime (j - 1) : ℝ))⁻¹ ≤
      2 * (x * (Real.log (Real.log (Real.log x)))⁻¹) := by
    linarith [mul_le_mul_of_nonneg_left hinv_p_le hx_pos.le]
  have hlll_le_y : Real.log (Real.log (Real.log x)) ≤ Real.log x := by
    linarith [Real.log_le_sub_one_of_pos hllx_pos,
      Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log x)]
  have hy3_le_sqrt : (Real.log x) ^ 2 ≤ Real.sqrt x := by
    have htaylor := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ Real.log x / 2) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at htaylor
    rw [show Real.exp (Real.log x / 2) = Real.sqrt x by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_pos]; ring_nf] at htaylor
    nlinarith
  have hterm2 : Real.sqrt x * Real.log x ≤ x * (Real.log (Real.log (Real.log x)))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hlllx_pos]
    calc Real.sqrt x * Real.log x * Real.log (Real.log (Real.log x))
        ≤ Real.sqrt x * Real.log x * Real.log x :=
          mul_le_mul_of_nonneg_left hlll_le_y (mul_nonneg (Real.sqrt_nonneg x) (by linarith))
      _ = Real.sqrt x * (Real.log x) ^ 2 := by ring
      _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_left hy3_le_sqrt (Real.sqrt_nonneg x)
      _ = x := Real.mul_self_sqrt hx_pos.le
  have hp_log_pos : 0 < Real.log (oddPrime (j - 1) : ℝ) := by linarith
  have hlhs_nn : 0 ≤ x * (Real.log (oddPrime (j - 1) : ℝ))⁻¹ + Real.sqrt x * Real.log x :=
    add_nonneg (mul_nonneg hx_pos.le (inv_nonneg.mpr hp_log_pos.le))
      (mul_nonneg (Real.sqrt_nonneg x) (by linarith))
  have hrhs_nn : 0 ≤ x * (Real.log (Real.log (Real.log x)))⁻¹ :=
    mul_nonneg hx_pos.le (inv_nonneg.mpr hlllx_pos.le)
  rw [Real.norm_of_nonneg hlhs_nn, Real.norm_of_nonneg hrhs_nn]
  linarith

/-- Ding's sumset counting function satisfies the quantitative triple-logarithm upper bound
$\mathscr{C}(x) = O\bigl(x (\log \log \log x)^{-1}\bigr)$ as $x \to \infty$. -/
theorem posCount_dingSetC_isBigO_div_log_log_log :
    (fun x : ℝ ↦ (posCount dingSetC x : ℝ)) =O[Filter.atTop]
      (fun x : ℝ ↦ x * (Real.log (Real.log (Real.log x)))⁻¹) :=
  posCount_dingSetC_isBigO_inv_log_oddPrime_add_sqrt_mul_log.trans
    inv_log_oddPrime_add_sqrt_mul_log_isBigO_div_log_log_log

/-- Little-$o$ growth bound $\mathscr{C}(x) = o(x)$ as $x \to \infty$ for Ding's sumset
$\mathscr{C} = 2^{\mathscr{A}} + \mathscr{B}$. -/
theorem posCount_dingSetC_isLittleO_self :
    (fun x : ℝ ↦ (posCount dingSetC x : ℝ)) =o[Filter.atTop] (fun x : ℝ ↦ x) := by
  have hlll : Filter.Tendsto (fun x : ℝ ↦ Real.log (Real.log (Real.log x))) Filter.atTop
      Filter.atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  have hinv_o :
      (fun x : ℝ ↦ (Real.log (Real.log (Real.log x)))⁻¹) =o[Filter.atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).mpr (tendsto_inv_atTop_zero.comp hlll)
  have hmul_o :
      (fun x : ℝ ↦ x * (Real.log (Real.log (Real.log x)))⁻¹) =o[Filter.atTop] (fun x : ℝ ↦ x) := by
    simpa only [mul_one] using (Asymptotics.isBigO_refl (fun x : ℝ ↦ x) Filter.atTop).mul_isLittleO
      hinv_o
  exact posCount_dingSetC_isBigO_div_log_log_log.trans_isLittleO hmul_o

/-- Ding's sumset $\mathscr{C} = 2^{\mathscr{A}} + \mathscr{B}$ has asymptotic natural density
$0$. -/
theorem hasAsymptoticDensity_dingSetC_zero :
    ProbabilityTheory.HasAsymptoticDensity dingSetC 0 :=
  hasAsymptoticDensity_zero_iff_posCount_isLittleO.mpr posCount_dingSetC_isLittleO_self

/-- Ding's sumset $\mathscr{C} = 2^{\mathscr{A}} + \mathscr{B}$ has lower asymptotic natural density
$0$. -/
theorem lowerAsymptoticDensity_dingSetC_eq_zero :
    ProbabilityTheory.lowerAsymptoticDensity dingSetC = 0 :=
  hasAsymptoticDensity_dingSetC_zero.lowerAsymptoticDensity_eq

/-- Ding's sumset $\mathscr{C} = 2^{\mathscr{A}} + \mathscr{B}$ has upper natural density $0$. -/
theorem upperNaturalDensity_dingSetC_eq_zero :
    Dynamics.upperNaturalDensity dingSetC = 0 :=
  hasAsymptoticDensity_dingSetC_zero.upperNaturalDensity_eq

end MainUpperBound

end Papers.arxiv_2205_08511
