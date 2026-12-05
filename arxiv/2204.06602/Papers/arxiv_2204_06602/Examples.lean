module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasiliki Bitsouni, Nikolaos Gialelis,
   Dan-Stefan Marinescu, "An inequality for completely monotone functions", arXiv:2204.06602,
   https://arxiv.org/abs/2204.06602. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2204_06602.MainTheorem

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Section 4 Examples and Errata Counterexamples

This module formalizes the four parametric families of strictly completely monotone functions in
Section 4 of Bitsouni, Gialelis, and Marinescu
(`arXiv:2204.06602v1`), together with explicit compiling counterexamples documenting three
minor typographical or boundary-case discrepancies in the preprint:
1. Item 1(i): `f(x) = x / (α + x)` for `α > 0` (strictly completely increasing on `(0, ∞)`).
2. Item 1(ii): `f(x) = Real.log (β * (x + α) / (α * (x + β)))` for `0 < α < β` (strictly
   completely increasing on `(0, ∞)`).
3. Item 2(i): `f(x) = Real.exp (-α * x)` for `α > 0` (strictly completely decreasing on `(0, ∞)`).
4. Item 2(ii): `f(x) = (α + β * x) ^ (-γ)` for `α, β, γ > 0` (strictly completely decreasing on
   `(0, ∞)`, with the corrected exponent `-(γ + n - 1)` in the upper bound).
5. Compiling counterexamples (`erratum_rpow_exponent_counterexample`,
   `erratum_log_ratio_top_limit_fin_one`, `erratum_fin_one_empty_open_interval`).

## Main declarations

* `Papers.arxiv_2204_06602.iteratedDeriv_div_add`,
  `Papers.arxiv_2204_06602.isStrictlyCompletelyIncreasingOnIoi_div_add`,
  `Papers.arxiv_2204_06602.tendsto_iteratedDeriv_div_add_nhdsGT_zero`,
  `Papers.arxiv_2204_06602.tendsto_iteratedDeriv_div_add_atTop`,
  `Papers.arxiv_2204_06602.altDividedDiffSum_div_add_bounds`: Section 4, Item 1(i).
* `Papers.arxiv_2204_06602.iteratedDeriv_log_ratio`,
  `Papers.arxiv_2204_06602.isStrictlyCompletelyIncreasingOnIoi_log_ratio`,
  `Papers.arxiv_2204_06602.tendsto_iteratedDeriv_log_ratio_nhdsGT_zero`,
  `Papers.arxiv_2204_06602.tendsto_iteratedDeriv_log_ratio_atTop`,
  `Papers.arxiv_2204_06602.altDividedDiffSum_log_ratio_bounds`: Section 4, Item 1(ii).
* `Papers.arxiv_2204_06602.isStrictlyCompletelyDecreasingOnIoi_exp_neg_mul`,
  `Papers.arxiv_2204_06602.tendsto_iteratedDeriv_exp_neg_mul_nhdsGT_zero`,
  `Papers.arxiv_2204_06602.tendsto_iteratedDeriv_exp_neg_mul_atTop`,
  `Papers.arxiv_2204_06602.altDividedDiffSum_exp_neg_mul_bounds`: Section 4, Item 2(i).
* `Papers.arxiv_2204_06602.iteratedDeriv_add_mul_rpow_neg`,
  `Papers.arxiv_2204_06602.isStrictlyCompletelyDecreasingOnIoi_add_mul_rpow_neg`,
  `Papers.arxiv_2204_06602.tendsto_iteratedDeriv_add_mul_rpow_neg_nhdsGT_zero`,
  `Papers.arxiv_2204_06602.tendsto_iteratedDeriv_add_mul_rpow_neg_atTop`,
  `Papers.arxiv_2204_06602.altDividedDiffSum_add_mul_rpow_neg_bounds`: Section 4, Item 2(ii).
* `Papers.arxiv_2204_06602.erratum_rpow_exponent_counterexample`,
  `Papers.arxiv_2204_06602.erratum_log_ratio_top_limit_fin_one`,
  `Papers.arxiv_2204_06602.erratum_fin_one_empty_open_interval`: counterexamples to preprint
  slips.

## Source correspondence

* `BG2022_arXiv.tex`:
  - Item 1(i) (lines 226–227): `iteratedDeriv_div_add`,
    `isStrictlyCompletelyIncreasingOnIoi_div_add`, `tendsto_iteratedDeriv_div_add_nhdsGT_zero`,
    `tendsto_iteratedDeriv_div_add_atTop`, `altDividedDiffSum_div_add_bounds`.
  - Item 1(ii) (line 228): `iteratedDeriv_log_ratio`,
    `isStrictlyCompletelyIncreasingOnIoi_log_ratio`,
    `tendsto_iteratedDeriv_log_ratio_nhdsGT_zero`, `tendsto_iteratedDeriv_log_ratio_atTop`,
    `altDividedDiffSum_log_ratio_bounds`.
  - Item 2(i) (line 232): `isStrictlyCompletelyDecreasingOnIoi_exp_neg_mul`,
    `tendsto_iteratedDeriv_exp_neg_mul_nhdsGT_zero`, `tendsto_iteratedDeriv_exp_neg_mul_atTop`,
    `altDividedDiffSum_exp_neg_mul_bounds`.
  - Item 2(ii) (line 233): `iteratedDeriv_add_mul_rpow_neg`,
    `isStrictlyCompletelyDecreasingOnIoi_add_mul_rpow_neg`,
    `tendsto_iteratedDeriv_add_mul_rpow_neg_nhdsGT_zero`,
    `tendsto_iteratedDeriv_add_mul_rpow_neg_atTop`, `altDividedDiffSum_add_mul_rpow_neg_bounds`.

## Formalization Notes

* In Section 4, Item 2(ii) (line 233), the preprint prints `\alpha^{\gamma+n-1}` in both the
  `x → 0^+` derivative limit and the upper bound of the divided-difference sum, missing the
  minus sign in the exponent; the true factor is `\alpha^{-(\gamma+n-1)}`
  (`erratum_rpow_exponent_counterexample`).
* In Section 4, Item 1(ii) (line 228), the preprint writes `\lim_{x\to\infty} f^{(n-1)}(x) = 0`
  for all `n ∈ ℕ = {1, 2, …}`; for `n = 1` (`n - 1 = 0`) the limit is `\ln(\beta/\alpha) ≠ 0`
  (`erratum_log_ratio_top_limit_fin_one`), whereas `\lim_{x\to\infty} f^{(n)}(x) = 0` holds for
  all `n ≥ 1` (so `\lim_{x\to\infty} f^{(n-1)}(x) = 0` holds for all `n ≥ 2`).
* For `n = 1` (`m = M = x 0`), the open interval `(m, M)` in Theorem 2 is
  empty (`erratum_fin_one_empty_open_interval`).
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2204_06602

/-! ### Auxiliary binomial and power-derivative identities -/

private lemma ring_choose_succ_mul (r : ℝ) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * Ring.choose r (m + 1) = Ring.choose r m * (r - (m : ℝ)) := by
  have h := Ring.choose_smul_choose r (Nat.le_succ m)
  rw [Nat.choose_succ_self_right, show m.succ - m = 1 by omega, Ring.choose_one_right,
    nsmul_eq_mul] at h
  exact h

private lemma neg_one_pow_mul_ring_choose_neg (γ : ℝ) (m : ℕ) :
    (-1 : ℝ) ^ m * Ring.choose (-γ) m = Ring.choose (γ + (m : ℝ) - 1) m := by
  rw [Ring.choose_neg, Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow]
  simp only [Int.natAbs_natCast]
  rw [← mul_assoc, ← mul_pow]
  norm_num

private lemma ring_choose_pos_of_pos {r : ℝ} (hr : 0 < r) (m : ℕ) :
    0 < Ring.choose (r + (m : ℝ) - 1) m := by
  induction m generalizing r with
  | zero =>
    rw [Ring.choose_zero_right]
    exact zero_lt_one
  | succ m ih =>
    have hrec := ring_choose_succ_mul (r + ((m + 1 : ℕ) : ℝ) - 1) m
    have hdiff : r + ((m + 1 : ℕ) : ℝ) - 1 - (m : ℝ) = r := by
      push_cast
      ring
    have hshift : r + ((m + 1 : ℕ) : ℝ) - 1 = (r + 1) + (m : ℝ) - 1 := by
      push_cast
      ring
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hih := ih (by linarith : 0 < r + 1)
    rw [hdiff, hshift] at hrec
    rw [hshift]
    nlinarith

private lemma hasDerivAt_add_mul_rpow {α β s x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    HasDerivAt (fun t ↦ (α + β * t) ^ s) (s * β * (α + β * x) ^ (s - 1)) x := by
  have hbase_pos : 0 < α + β * x := by nlinarith
  have hlin : HasDerivAt (fun t ↦ α + β * t) β x := by
    simpa using ((hasDerivAt_id x).const_mul β).const_add α
  have hrpow := hlin.rpow_const (p := s) (Or.inl hbase_pos.ne')
  convert hrpow using 1
  ring

private lemma iteratedDeriv_add_mul_rpow {α β r : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∀ (m : ℕ) {x : ℝ}, 0 < x →
      iteratedDeriv m (fun t ↦ (α + β * t) ^ r) x =
        Ring.choose r m * (m.factorial : ℝ) * β ^ m * (α + β * x) ^ (r - (m : ℝ))
  | 0, x, _ => by
    simp
  | m + 1, x, hx => by
    have heq : EqOn (iteratedDeriv m (fun t ↦ (α + β * t) ^ r))
        (fun t ↦ Ring.choose r m * (m.factorial : ℝ) * β ^ m * (α + β * t) ^ (r - (m : ℝ)))
        (Ioi 0) :=
      fun t ht ↦ iteratedDeriv_add_mul_rpow hα hβ m ht
    have hev : iteratedDeriv m (fun t ↦ (α + β * t) ^ r) =ᶠ[𝓝 x]
        (fun t ↦ Ring.choose r m * (m.factorial : ℝ) * β ^ m * (α + β * t) ^ (r - (m : ℝ))) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) heq
    have hd : HasDerivAt
        (fun t ↦ Ring.choose r m * (m.factorial : ℝ) * β ^ m * (α + β * t) ^ (r - (m : ℝ)))
        (Ring.choose r m * (m.factorial : ℝ) * β ^ m *
          ((r - (m : ℝ)) * β * (α + β * x) ^ (r - (m : ℝ) - 1))) x :=
      (hasDerivAt_add_mul_rpow hα hβ hx).const_mul _
    rw [iteratedDeriv_succ, hev.deriv_eq, hd.deriv]
    have hrec := ring_choose_succ_mul r m
    have hexp : r - (m : ℝ) - 1 = r - ((m + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hexp, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    calc Ring.choose r m * (m.factorial : ℝ) * β ^ m *
          ((r - (m : ℝ)) * β * (α + β * x) ^ (r - ((m + 1 : ℕ) : ℝ)))
        = (Ring.choose r m * (r - (m : ℝ))) * (m.factorial : ℝ) * (β ^ m * β) *
            (α + β * x) ^ (r - ((m + 1 : ℕ) : ℝ)) := by ring
      _ = (((m + 1 : ℕ) : ℝ) * Ring.choose r (m + 1)) * (m.factorial : ℝ) * (β ^ m * β) *
            (α + β * x) ^ (r - ((m + 1 : ℕ) : ℝ)) := by rw [hrec]
      _ = Ring.choose r (m + 1) * (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) * (β ^ m * β) *
            (α + β * x) ^ (r - ((m + 1 : ℕ) : ℝ)) := by ring

private lemma iteratedDeriv_inv_add_const {a : ℝ} (ha : 0 < a) (m : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv m (fun t ↦ (t + a)⁻¹) x =
      (-1 : ℝ) ^ m * (m.factorial : ℝ) / (x + a) ^ (m + 1) := by
  have heq : EqOn (fun t ↦ (t + a)⁻¹) (fun t ↦ (a + 1 * t) ^ (-(1 : ℝ))) (Ioi 0) := by
    intro t ht
    dsimp only
    have hpos : 0 < a + 1 * t := by linarith [ht.out]
    rw [Real.rpow_neg hpos.le, Real.rpow_one, add_comm a, one_mul]
  have hev : (fun t ↦ (t + a)⁻¹) =ᶠ[𝓝 x] (fun t ↦ (a + 1 * t) ^ (-(1 : ℝ))) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) heq
  rw [(hev.iteratedDeriv m).eq_of_nhds, iteratedDeriv_add_mul_rpow ha zero_lt_one m hx]
  have hch : Ring.choose (-(1 : ℝ)) m = (-1 : ℝ) ^ m := by
    have h := neg_one_pow_mul_ring_choose_neg 1 m
    have h1 : (1 : ℝ) + (m : ℝ) - 1 = (m : ℝ) := by ring
    rw [h1, ← Nat.cast_one (R := ℝ), Ring.choose_natCast, Nat.choose_self, Nat.cast_one] at h
    calc Ring.choose (-(1 : ℝ)) m
        = (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * Ring.choose (-(1 : ℝ)) m) := by
          rw [← mul_assoc, ← mul_pow]; norm_num
      _ = (-1 : ℝ) ^ m * 1 := by rw [h]
      _ = (-1 : ℝ) ^ m := mul_one _
  have hpos : 0 < a + 1 * x := by linarith
  have hexp : -(1 : ℝ) - (m : ℝ) = -((m + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hch, one_pow, mul_one, hexp, Real.rpow_neg hpos.le, Real.rpow_natCast,
    show a + 1 * x = x + a by ring, div_eq_mul_inv]

private lemma iteratedDeriv_const_zero {c : ℝ} {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    iteratedDeriv k (fun _ : ℝ ↦ c) x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [iteratedDeriv_succ']
  have hd : deriv (fun _ : ℝ ↦ c) = fun _ ↦ (0 : ℝ) := by
    ext t
    exact deriv_const t c
  rw [hd]
  simp

/-! ### Section 4, Item 1(i): `f(x) = x / (α + x)` -/

/-- Explicit `k`-th derivative formula for `f(x) = x / (α + x)` on `(0, ∞)` when `α > 0` and
`1 ≤ k` (Section 4, Item 1(i)). -/
theorem iteratedDeriv_div_add {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k)
    {x : ℝ} (hx : 0 < x) :
    iteratedDeriv k (fun t ↦ t / (α + t)) x =
      (-1 : ℝ) ^ (k + 1) * (k.factorial : ℝ) * α / (α + x) ^ (k + 1) := by
  have heq : EqOn (fun t ↦ t / (α + t)) (fun t ↦ 1 - α * (t + α)⁻¹) (Ioi 0) := by
    intro t ht
    dsimp only
    have hne : α + t ≠ 0 := by linarith [ht.out]
    rw [add_comm t α]
    field_simp
    ring
  have hev : (fun t ↦ t / (α + t)) =ᶠ[𝓝 x] (fun t ↦ 1 - α * (t + α)⁻¹) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) heq
  rw [(hev.iteratedDeriv k).eq_of_nhds]
  have hcd1 : ContDiffAt ℝ k (fun _ : ℝ ↦ (1 : ℝ)) x := contDiffAt_const
  have hcd2 : ContDiffAt ℝ k (fun t ↦ α * (t + α)⁻¹) x :=
    contDiffAt_const.mul
      ((contDiffAt_id.add contDiffAt_const).inv (show x + α ≠ 0 by linarith))
  change iteratedDeriv k ((fun _ : ℝ ↦ (1 : ℝ)) - fun t ↦ α * (t + α)⁻¹) x = _
  rw [iteratedDeriv_sub hcd1 hcd2, iteratedDeriv_const_zero hk x,
    iteratedDeriv_const_mul_field, iteratedDeriv_inv_add_const hα k hx,
    show x + α = α + x by ring, pow_succ]
  ring

/-- For `α > 0`, `f(x) = x / (α + x)` is strictly completely increasing on `(0, ∞)`
(Section 4, Item 1(i)). -/
theorem isStrictlyCompletelyIncreasingOnIoi_div_add {α : ℝ} (hα : 0 < α) :
    IsStrictlyCompletelyIncreasingOnIoi (fun x ↦ x / (α + x)) := by
  refine ⟨contDiffOn_id.div (contDiffOn_const.add contDiffOn_id) fun x hx ↦ by linarith [hx.out],
    fun x hx ↦ div_nonneg hx.out.le (by linarith [hx.out]), fun n hn x hx ↦ ?_⟩
  have hx0 : 0 < x := hx
  rw [iteratedDeriv_div_add hα hn hx0]
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hden : (0 : ℝ) < (α + x) ^ (n + 1) := pow_pos (by linarith) (n + 1)
  have hpos : 0 < (n.factorial : ℝ) * α / (α + x) ^ (n + 1) :=
    div_pos (mul_pos hfac hα) hden
  have hpow : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n + 1) = -1 := by
    calc (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n + 1)
        = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (-1) := by rw [pow_succ]; ring
      _ = 1 * (-1) := by rw [← mul_pow]; norm_num
      _ = -1 := by norm_num
  have hsign : (-1 : ℝ) ^ n * ((-1 : ℝ) ^ (n + 1) * (n.factorial : ℝ) * α / (α + x) ^ (n + 1)) =
      -((n.factorial : ℝ) * α / (α + x) ^ (n + 1)) := by
    calc (-1 : ℝ) ^ n * ((-1 : ℝ) ^ (n + 1) * (n.factorial : ℝ) * α / (α + x) ^ (n + 1))
        = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ (n + 1)) *
            ((n.factorial : ℝ) * α / (α + x) ^ (n + 1)) := by ring
      _ = -((n.factorial : ℝ) * α / (α + x) ^ (n + 1)) := by rw [hpow]; ring
  linarith

/-- Endpoint limit at `0^+` for `f(x) = x / (α + x)` and `1 ≤ n` (Section 4, Item 1(i)). -/
theorem tendsto_iteratedDeriv_div_add_nhdsGT_zero {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (iteratedDeriv n (fun x ↦ x / (α + x))) (𝓝[>] (0 : ℝ))
      (𝓝 ((-1 : ℝ) ^ (n + 1) * (n.factorial : ℝ) / α ^ n)) := by
  have hev : iteratedDeriv n (fun x ↦ x / (α + x)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun x ↦ (-1 : ℝ) ^ (n + 1) * (n.factorial : ℝ) * α / (α + x) ^ (n + 1) :=
    Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun _ hx ↦ iteratedDeriv_div_add hα hn hx
  refine Tendsto.congr' hev.symm ?_
  have hlim : Tendsto (fun x : ℝ ↦ (-1 : ℝ) ^ (n + 1) * (n.factorial : ℝ) * α / (α + x) ^ (n + 1))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((-1 : ℝ) ^ (n + 1) * (n.factorial : ℝ) * α / (α + 0) ^ (n + 1))) := by
    refine tendsto_const_nhds.div ?_ (pow_ne_zero _ (by linarith))
    exact ((tendsto_const_nhds.add tendsto_id).pow (n + 1)).mono_left nhdsWithin_le_nhds
  have heq : (-1 : ℝ) ^ (n + 1) * (n.factorial : ℝ) * α / (α + 0) ^ (n + 1) =
      (-1 : ℝ) ^ (n + 1) * (n.factorial : ℝ) / α ^ n := by
    have hα_ne : α ≠ 0 := hα.ne'
    rw [add_zero, pow_succ]
    field_simp
    ring
  rwa [heq] at hlim

/-- Endpoint limit at `∞` for `f(x) = x / (α + x)` and `1 ≤ n` (Section 4, Item 1(i)). -/
theorem tendsto_iteratedDeriv_div_add_atTop {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (iteratedDeriv n (fun x ↦ x / (α + x))) atTop (𝓝 0) := by
  have hev : iteratedDeriv n (fun x ↦ x / (α + x)) =ᶠ[atTop]
      fun x ↦ (-1 : ℝ) ^ (n + 1) * (n.factorial : ℝ) * α / (α + x) ^ (n + 1) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact iteratedDeriv_div_add hα hn hx
  refine Tendsto.congr' hev.symm ?_
  refine tendsto_const_nhds.div_atTop ?_
  exact (tendsto_pow_atTop (by omega : n + 1 ≠ 0)).comp
    (tendsto_atTop_add_const_left atTop α tendsto_id)

/-- Divided-difference inequality for `f(x) = x / (α + x)` when `2 ≤ n`
(Section 4, Item 1(i)). -/
theorem altDividedDiffSum_div_add_bounds {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx : Function.Injective x) (hx_pos : ∀ i, 0 < x i) :
    0 < -altDividedDiffSum x (fun t ↦ t / (α + t)) ∧
      -altDividedDiffSum x (fun t ↦ t / (α + t)) < 1 / α ^ (n - 1) := by
  have hn1 : 1 ≤ n - 1 := by omega
  obtain ⟨hlow, hhigh⟩ := altDividedDiffSum_real_bounds_of_strictlyCompletelyIncreasing hn
    (isStrictlyCompletelyIncreasingOnIoi_div_add hα)
    (tendsto_iteratedDeriv_div_add_nhdsGT_zero hα hn1)
    (tendsto_iteratedDeriv_div_add_atTop hα hn1) hx hx_pos
  have hfac_ne : (((n - 1).factorial : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
  have hlow_eq : ((-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ)) *
      ((-1 : ℝ) ^ (n - 1 + 1) * ((n - 1).factorial : ℝ) / α ^ (n - 1)) =
      -(1 / α ^ (n - 1)) := by
    rw [pow_succ]
    have hsq : (-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (n - 1) = 1 := by
      rw [← mul_pow]
      norm_num
    calc ((-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ)) *
          ((-1 : ℝ) ^ (n - 1) * -1 * ((n - 1).factorial : ℝ) / α ^ (n - 1))
        = -(((-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (n - 1)) *
            (((n - 1).factorial : ℝ) / ((n - 1).factorial : ℝ)) / α ^ (n - 1)) := by ring
      _ = -(1 * 1 / α ^ (n - 1)) := by rw [hsq, div_self hfac_ne]
      _ = -(1 / α ^ (n - 1)) := by ring
  rw [hlow_eq] at hlow
  rw [mul_zero] at hhigh
  exact ⟨by linarith, by linarith⟩

/-! ### Section 4, Item 1(ii): `f(x) = Real.log (β * (x + α) / (α * (x + β)))` -/

/-- Explicit `k`-th derivative formula for `f(x) = Real.log (β * (x + α) / (α * (x + β)))` on
`(0, ∞)` when `0 < α < β` and `1 ≤ k` (Section 4, Item 1(ii)). -/
theorem iteratedDeriv_log_ratio {α β : ℝ} (hα : 0 < α) (hαβ : α < β)
    {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv k (fun t ↦ Real.log (β * (t + α) / (α * (t + β)))) x =
      (-1 : ℝ) ^ (k + 1) * ((k - 1).factorial : ℝ) * (1 / (x + α) ^ k - 1 / (x + β) ^ k) := by
  have hβ : 0 < β := hα.trans hαβ
  have hlog_eq : EqOn (fun t ↦ Real.log (β * (t + α) / (α * (t + β))))
      (fun t ↦ Real.log β - Real.log α + Real.log (t + α) - Real.log (t + β)) (Ioi 0) := by
    intro t ht
    dsimp only
    have hta : 0 < t + α := by linarith [ht.out]
    have htb : 0 < t + β := by linarith [ht.out]
    rw [Real.log_div (mul_pos hβ hta).ne' (mul_pos hα htb).ne',
      Real.log_mul hβ.ne' hta.ne', Real.log_mul hα.ne' htb.ne']
    ring
  have hev : (fun t ↦ Real.log (β * (t + α) / (α * (t + β)))) =ᶠ[𝓝 x]
      (fun t ↦ Real.log β - Real.log α + Real.log (t + α) - Real.log (t + β)) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) hlog_eq
  rw [(hev.iteratedDeriv k).eq_of_nhds]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [iteratedDeriv_succ']
  have hderiv_eq : EqOn
      (deriv (fun t ↦ Real.log β - Real.log α + Real.log (t + α) - Real.log (t + β)))
      (fun t ↦ (t + α)⁻¹ - (t + β)⁻¹) (Ioi 0) := by
    intro t ht
    dsimp only
    have h1 : HasDerivAt (fun u ↦ Real.log (u + α)) (t + α)⁻¹ t := by
      simpa using (Real.hasDerivAt_log (by linarith [ht.out] : t + α ≠ 0)).comp_add_const t α
    have h2 : HasDerivAt (fun u ↦ Real.log (u + β)) (t + β)⁻¹ t := by
      simpa using (Real.hasDerivAt_log (by linarith [ht.out] : t + β ≠ 0)).comp_add_const t β
    have h3 : HasDerivAt
        (fun u ↦ Real.log β - Real.log α + Real.log (u + α) - Real.log (u + β))
        (0 + (t + α)⁻¹ - (t + β)⁻¹) t :=
      ((hasDerivAt_const t (Real.log β - Real.log α)).add h1).sub h2
    rw [h3.deriv, zero_add]
  have hderiv_ev :
      deriv (fun t ↦ Real.log β - Real.log α + Real.log (t + α) - Real.log (t + β)) =ᶠ[𝓝 x]
        fun t ↦ (t + α)⁻¹ - (t + β)⁻¹ :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) hderiv_eq
  rw [(hderiv_ev.iteratedDeriv m).eq_of_nhds]
  have hcd_a : ContDiffAt ℝ m (fun t ↦ (t + α)⁻¹) x :=
    (contDiffAt_id.add contDiffAt_const).inv (show x + α ≠ 0 by linarith)
  have hcd_b : ContDiffAt ℝ m (fun t ↦ (t + β)⁻¹) x :=
    (contDiffAt_id.add contDiffAt_const).inv (show x + β ≠ 0 by linarith)
  change iteratedDeriv m ((fun t ↦ (t + α)⁻¹) - fun t ↦ (t + β)⁻¹) x = _
  rw [iteratedDeriv_sub hcd_a hcd_b, iteratedDeriv_inv_add_const hα m hx,
    iteratedDeriv_inv_add_const hβ m hx]
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
  rw [pow_succ (a := (-1 : ℝ)) (m + 1), pow_succ (a := (-1 : ℝ)) m]
  ring

/-- For `0 < α < β`, `f(x) = Real.log (β * (x + α) / (α * (x + β)))` is strictly completely
increasing on `(0, ∞)` (Section 4, Item 1(ii)). -/
theorem isStrictlyCompletelyIncreasingOnIoi_log_ratio {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    IsStrictlyCompletelyIncreasingOnIoi (fun x ↦ Real.log (β * (x + α) / (α * (x + β)))) := by
  have hβ : 0 < β := hα.trans hαβ
  refine ⟨?_, ?_, fun n hn x hx ↦ ?_⟩
  · have hnum : ContDiffOn ℝ ∞ (fun x ↦ β * (x + α)) (Ioi 0) :=
      contDiffOn_const.mul (contDiffOn_id.add contDiffOn_const)
    have hden : ContDiffOn ℝ ∞ (fun x ↦ α * (x + β)) (Ioi 0) :=
      contDiffOn_const.mul (contDiffOn_id.add contDiffOn_const)
    refine (hnum.div hden fun x hx ↦ (mul_pos hα (by linarith [hx.out])).ne').log ?_
    intro x hx
    exact (div_pos (mul_pos hβ (by linarith [hx.out])) (mul_pos hα (by linarith [hx.out]))).ne'
  · intro x hx
    refine Real.log_nonneg ?_
    rw [one_le_div (mul_pos hα (by linarith [hx.out]))]
    nlinarith [hx.out]
  · have hx0 : 0 < x := hx
    rw [iteratedDeriv_log_ratio hα hαβ hn hx0]
    have hfac : (0 : ℝ) < ((n - 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (n - 1))
    have hpow : (x + α) ^ n < (x + β) ^ n :=
      pow_lt_pow_left₀ (by linarith) (by linarith) (Nat.ne_of_gt hn)
    have hdiff : 0 < 1 / (x + α) ^ n - 1 / (x + β) ^ n :=
      sub_pos.mpr (one_div_lt_one_div_of_lt (pow_pos (by linarith) n) hpow)
    have hpos : 0 < ((n - 1).factorial : ℝ) * (1 / (x + α) ^ n - 1 / (x + β) ^ n) :=
      mul_pos hfac hdiff
    have hpow_neg : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n + 1) = -1 := by
      calc (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n + 1)
          = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (-1) := by rw [pow_succ]; ring
        _ = 1 * (-1) := by rw [← mul_pow]; norm_num
        _ = -1 := by norm_num
    have hsign : (-1 : ℝ) ^ n *
        ((-1 : ℝ) ^ (n + 1) * ((n - 1).factorial : ℝ) * (1 / (x + α) ^ n - 1 / (x + β) ^ n)) =
        -(((n - 1).factorial : ℝ) * (1 / (x + α) ^ n - 1 / (x + β) ^ n)) := by
      calc (-1 : ℝ) ^ n *
            ((-1 : ℝ) ^ (n + 1) * ((n - 1).factorial : ℝ) *
              (1 / (x + α) ^ n - 1 / (x + β) ^ n))
          = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ (n + 1)) *
              (((n - 1).factorial : ℝ) * (1 / (x + α) ^ n - 1 / (x + β) ^ n)) := by ring
        _ = -(((n - 1).factorial : ℝ) * (1 / (x + α) ^ n - 1 / (x + β) ^ n)) := by
            rw [hpow_neg]; ring
    linarith

/-- Endpoint limit at `0^+` for `f(x) = Real.log (β * (x + α) / (α * (x + β)))` and `1 ≤ n`
(Section 4, Item 1(ii)). -/
theorem tendsto_iteratedDeriv_log_ratio_nhdsGT_zero {α β : ℝ} (hα : 0 < α) (hαβ : α < β)
    {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (iteratedDeriv n (fun x ↦ Real.log (β * (x + α) / (α * (x + β)))))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((-1 : ℝ) ^ (n + 1) * (n.factorial : ℝ) / (n : ℝ) * (1 / α ^ n - 1 / β ^ n))) := by
  have hβ : 0 < β := hα.trans hαβ
  have hev : iteratedDeriv n (fun x ↦ Real.log (β * (x + α) / (α * (x + β)))) =ᶠ[𝓝[>] (0 : ℝ)]
      fun x ↦ (-1 : ℝ) ^ (n + 1) * ((n - 1).factorial : ℝ) *
        (1 / (x + α) ^ n - 1 / (x + β) ^ n) :=
    Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun _ hx ↦
      iteratedDeriv_log_ratio hα hαβ hn hx
  refine Tendsto.congr' hev.symm ?_
  have hlim_a : Tendsto (fun x : ℝ ↦ 1 / (x + α) ^ n) (𝓝[>] (0 : ℝ)) (𝓝 (1 / (0 + α) ^ n)) := by
    refine tendsto_const_nhds.div ?_ (pow_ne_zero _ (by linarith))
    exact ((tendsto_id.add tendsto_const_nhds).pow n).mono_left nhdsWithin_le_nhds
  have hlim_b : Tendsto (fun x : ℝ ↦ 1 / (x + β) ^ n) (𝓝[>] (0 : ℝ)) (𝓝 (1 / (0 + β) ^ n)) := by
    refine tendsto_const_nhds.div ?_ (pow_ne_zero _ (by linarith))
    exact ((tendsto_id.add tendsto_const_nhds).pow n).mono_left nhdsWithin_le_nhds
  have hlim := (tendsto_const_nhds (x := (-1 : ℝ) ^ (n + 1) * ((n - 1).factorial : ℝ))).mul
    (hlim_a.sub hlim_b)
  have hfac_rel : ((n - 1).factorial : ℝ) = (n.factorial : ℝ) / (n : ℝ) := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    have hmul : (n : ℝ) * ((n - 1).factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast Nat.mul_factorial_pred (Nat.ne_of_gt hn)
    rw [eq_div_iff hn_ne, mul_comm]
    exact hmul
  have heq : (-1 : ℝ) ^ (n + 1) * ((n - 1).factorial : ℝ) *
      (1 / (0 + α) ^ n - 1 / (0 + β) ^ n) =
      (-1 : ℝ) ^ (n + 1) * (n.factorial : ℝ) / (n : ℝ) * (1 / α ^ n - 1 / β ^ n) := by
    rw [zero_add, zero_add, hfac_rel]
    ring
  rwa [heq] at hlim

/-- Endpoint limit at `∞` for `f(x) = Real.log (β * (x + α) / (α * (x + β)))` and `1 ≤ n`
(Section 4, Item 1(ii)). -/
theorem tendsto_iteratedDeriv_log_ratio_atTop {α β : ℝ} (hα : 0 < α) (hαβ : α < β)
    {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (iteratedDeriv n (fun x ↦ Real.log (β * (x + α) / (α * (x + β)))))
      atTop (𝓝 0) := by
  have hev : iteratedDeriv n (fun x ↦ Real.log (β * (x + α) / (α * (x + β)))) =ᶠ[atTop]
      fun x ↦ (-1 : ℝ) ^ (n + 1) * ((n - 1).factorial : ℝ) *
        (1 / (x + α) ^ n - 1 / (x + β) ^ n) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact iteratedDeriv_log_ratio hα hαβ hn hx
  refine Tendsto.congr' hev.symm ?_
  have hlim_a : Tendsto (fun x : ℝ ↦ 1 / (x + α) ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (Nat.ne_of_gt hn)).comp
        (tendsto_atTop_add_const_right atTop α tendsto_id))
  have hlim_b : Tendsto (fun x : ℝ ↦ 1 / (x + β) ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (Nat.ne_of_gt hn)).comp
        (tendsto_atTop_add_const_right atTop β tendsto_id))
  simpa using (tendsto_const_nhds (x := (-1 : ℝ) ^ (n + 1) * ((n - 1).factorial : ℝ))).mul
    (hlim_a.sub hlim_b)

/-- Divided-difference inequality for `f(x) = Real.log (β * (x + α) / (α * (x + β)))` when
`2 ≤ n` (Section 4, Item 1(ii)). -/
theorem altDividedDiffSum_log_ratio_bounds {α β : ℝ} (hα : 0 < α) (hαβ : α < β)
    {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : Function.Injective x) (hx_pos : ∀ i, 0 < x i) :
    0 < -altDividedDiffSum x (fun t ↦ Real.log (β * (t + α) / (α * (t + β)))) ∧
      -altDividedDiffSum x (fun t ↦ Real.log (β * (t + α) / (α * (t + β)))) <
        (1 / ((n - 1 : ℕ) : ℝ)) * (1 / α ^ (n - 1) - 1 / β ^ (n - 1)) := by
  have hn1 : 1 ≤ n - 1 := by omega
  obtain ⟨hlow, hhigh⟩ := altDividedDiffSum_real_bounds_of_strictlyCompletelyIncreasing hn
    (isStrictlyCompletelyIncreasingOnIoi_log_ratio hα hαβ)
    (tendsto_iteratedDeriv_log_ratio_nhdsGT_zero hα hαβ hn1)
    (tendsto_iteratedDeriv_log_ratio_atTop hα hαβ hn1) hx hx_pos
  have hfac_ne : (((n - 1).factorial : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
  have hlow_eq : ((-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ)) *
      ((-1 : ℝ) ^ (n - 1 + 1) * ((n - 1).factorial : ℝ) / ((n - 1 : ℕ) : ℝ) *
        (1 / α ^ (n - 1) - 1 / β ^ (n - 1))) =
      -((1 / ((n - 1 : ℕ) : ℝ)) * (1 / α ^ (n - 1) - 1 / β ^ (n - 1))) := by
    rw [pow_succ]
    have hsq : (-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (n - 1) = 1 := by
      rw [← mul_pow]
      norm_num
    calc ((-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ)) *
          ((-1 : ℝ) ^ (n - 1) * -1 * ((n - 1).factorial : ℝ) / ((n - 1 : ℕ) : ℝ) *
            (1 / α ^ (n - 1) - 1 / β ^ (n - 1)))
        = -(((-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (n - 1)) *
            (((n - 1).factorial : ℝ) / ((n - 1).factorial : ℝ)) *
            (1 / ((n - 1 : ℕ) : ℝ)) * (1 / α ^ (n - 1) - 1 / β ^ (n - 1))) := by ring
      _ = -(1 * 1 * (1 / ((n - 1 : ℕ) : ℝ)) * (1 / α ^ (n - 1) - 1 / β ^ (n - 1))) := by
          rw [hsq, div_self hfac_ne]
      _ = -((1 / ((n - 1 : ℕ) : ℝ)) * (1 / α ^ (n - 1) - 1 / β ^ (n - 1))) := by ring
  rw [hlow_eq] at hlow
  rw [mul_zero] at hhigh
  exact ⟨by linarith, by linarith⟩

/-! ### Section 4, Item 2(i): `f(x) = Real.exp (-α * x)` -/

/-- For `α > 0`, `f(x) = Real.exp (-α * x)` is strictly completely decreasing on `(0, ∞)`
(Section 4, Item 2(i)). -/
theorem isStrictlyCompletelyDecreasingOnIoi_exp_neg_mul {α : ℝ} (hα : 0 < α) :
    IsStrictlyCompletelyDecreasingOnIoi (fun x ↦ Real.exp (-α * x)) := by
  refine ⟨(Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn,
    fun x _ ↦ (Real.exp_pos _).le, fun n _ x _ ↦ ?_⟩
  rw [congrFun (iteratedDeriv_exp_const_mul n (-α)) x]
  have hsign : (-1 : ℝ) ^ n * ((-α) ^ n * Real.exp (-α * x)) = α ^ n * Real.exp (-α * x) := by
    rw [← mul_assoc, ← mul_pow]
    ring
  rw [hsign]
  exact mul_pos (pow_pos hα n) (Real.exp_pos _)

/-- Endpoint limit at `0^+` for `f(x) = Real.exp (-α * x)` and `1 ≤ n`
(Section 4, Item 2(i)). -/
theorem tendsto_iteratedDeriv_exp_neg_mul_nhdsGT_zero {α : ℝ} (_hα : 0 < α) {n : ℕ} (_hn : 1 ≤ n) :
    Tendsto (iteratedDeriv (n - 1) (fun x ↦ Real.exp (-α * x))) (𝓝[>] (0 : ℝ))
      (𝓝 ((-1 : ℝ) ^ (n - 1) * α ^ (n - 1))) := by
  rw [iteratedDeriv_exp_const_mul (n - 1) (-α)]
  have hcont : Continuous (fun x : ℝ ↦ (-α) ^ (n - 1) * Real.exp (-α * x)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hlim : Tendsto (fun x : ℝ ↦ (-α) ^ (n - 1) * Real.exp (-α * x)) (𝓝[>] (0 : ℝ))
      (𝓝 ((-α) ^ (n - 1) * Real.exp (-α * 0))) :=
    hcont.continuousWithinAt
  have heq : (-α) ^ (n - 1) * Real.exp (-α * 0) = (-1 : ℝ) ^ (n - 1) * α ^ (n - 1) := by
    rw [mul_zero, Real.exp_zero, mul_one, neg_eq_neg_one_mul, mul_pow]
  rwa [heq] at hlim

/-- Endpoint limit at `∞` for `f(x) = Real.exp (-α * x)` and `1 ≤ n`
(Section 4, Item 2(i)). -/
theorem tendsto_iteratedDeriv_exp_neg_mul_atTop {α : ℝ} (hα : 0 < α) {n : ℕ} (_hn : 1 ≤ n) :
    Tendsto (iteratedDeriv (n - 1) (fun x ↦ Real.exp (-α * x))) atTop (𝓝 0) := by
  rw [iteratedDeriv_exp_const_mul (n - 1) (-α)]
  have hbot : Tendsto (fun x : ℝ ↦ -α * x) atTop atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) tendsto_id
  simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hbot)

/-- Divided-difference inequality for `f(x) = Real.exp (-α * x)` for all `1 ≤ n`
(Section 4, Item 2(i)). -/
theorem altDividedDiffSum_exp_neg_mul_bounds {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → ℝ} (hx : Function.Injective x) (hx_pos : ∀ i, 0 < x i) :
    0 < altDividedDiffSum x (fun t ↦ Real.exp (-α * t)) ∧
      altDividedDiffSum x (fun t ↦ Real.exp (-α * t)) <
        α ^ (n - 1) / ((n - 1).factorial : ℝ) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hsum : altDividedDiffSum x (fun t ↦ Real.exp (-α * t)) = Real.exp (-α * x 0) := by
      simp [altDividedDiffSum_apply]
    rw [hsum]
    simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith [hx_pos 0])⟩
  · obtain ⟨hlow, hhigh⟩ := altDividedDiffSum_real_bounds_of_strictlyCompletelyDecreasing hn2
      (isStrictlyCompletelyDecreasingOnIoi_exp_neg_mul hα)
      (tendsto_iteratedDeriv_exp_neg_mul_nhdsGT_zero hα hn)
      (tendsto_iteratedDeriv_exp_neg_mul_atTop hα hn) hx hx_pos
    have hhigh_eq : ((-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ)) *
        ((-1 : ℝ) ^ (n - 1) * α ^ (n - 1)) = α ^ (n - 1) / ((n - 1).factorial : ℝ) := by
      have hsq : (-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (n - 1) = 1 := by
        rw [← mul_pow]
        norm_num
      calc ((-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ)) * ((-1 : ℝ) ^ (n - 1) * α ^ (n - 1))
          = ((-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (n - 1)) * α ^ (n - 1) /
              ((n - 1).factorial : ℝ) := by ring
        _ = α ^ (n - 1) / ((n - 1).factorial : ℝ) := by rw [hsq, one_mul]
    rw [mul_zero] at hlow
    rw [hhigh_eq] at hhigh
    exact ⟨hlow, hhigh⟩

/-! ### Section 4, Item 2(ii): `f(x) = (α + β * x) ^ (-γ)` -/

/-- Explicit `m`-th derivative formula for `f(x) = (α + β * x) ^ (-γ)` on `(0, ∞)` when `α > 0`
and `β > 0` (Section 4, Item 2(ii)). -/
theorem iteratedDeriv_add_mul_rpow_neg {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (m : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv m (fun t ↦ (α + β * t) ^ (-γ)) x =
      Ring.choose (-γ) m * (m.factorial : ℝ) * β ^ m * (α + β * x) ^ (-γ - (m : ℝ)) :=
  iteratedDeriv_add_mul_rpow hα hβ m hx

/-- For `α > 0`, `β > 0`, `γ > 0`, `f(x) = (α + β * x) ^ (-γ)` is strictly completely decreasing
on `(0, ∞)` (Section 4, Item 2(ii)). -/
theorem isStrictlyCompletelyDecreasingOnIoi_add_mul_rpow_neg {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    IsStrictlyCompletelyDecreasingOnIoi (fun x ↦ (α + β * x) ^ (-γ)) := by
  refine ⟨?_, fun x hx ↦ Real.rpow_nonneg (by nlinarith [hx.out]) (-γ), fun n _ x hx ↦ ?_⟩
  · refine (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)).rpow_const_of_ne ?_
    intro x hx
    exact (show 0 < α + β * x by nlinarith [hx.out]).ne'
  · have hx0 : 0 < x := hx
    rw [iteratedDeriv_add_mul_rpow_neg hα hβ n hx0]
    have hsign : (-1 : ℝ) ^ n *
        (Ring.choose (-γ) n * (n.factorial : ℝ) * β ^ n * (α + β * x) ^ (-γ - (n : ℝ))) =
        Ring.choose (γ + (n : ℝ) - 1) n * (n.factorial : ℝ) * β ^ n *
          (α + β * x) ^ (-γ - (n : ℝ)) := by
      rw [← neg_one_pow_mul_ring_choose_neg γ n]
      ring
    rw [hsign]
    exact mul_pos (mul_pos (mul_pos (ring_choose_pos_of_pos hγ n)
      (Nat.cast_pos.mpr (Nat.factorial_pos n))) (pow_pos hβ n))
      (Real.rpow_pos_of_pos (by nlinarith) _)

/-- Endpoint limit at `0^+` for `f(x) = (α + β * x) ^ (-γ)` and `1 ≤ n`
(Section 4, Item 2(ii), with corrected exponent `-(γ + n - 1)`). -/
theorem tendsto_iteratedDeriv_add_mul_rpow_neg_nhdsGT_zero {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) {n : ℕ} (_hn : 1 ≤ n) :
    Tendsto (iteratedDeriv (n - 1) (fun x ↦ (α + β * x) ^ (-γ))) (𝓝[>] (0 : ℝ))
      (𝓝 (α ^ (-(γ + ((n - 1 : ℕ) : ℝ))) * β ^ (n - 1) * Ring.choose (-γ) (n - 1) *
        ((n - 1).factorial : ℝ))) := by
  have hev : iteratedDeriv (n - 1) (fun x ↦ (α + β * x) ^ (-γ)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun x ↦ Ring.choose (-γ) (n - 1) * ((n - 1).factorial : ℝ) * β ^ (n - 1) *
        (α + β * x) ^ (-γ - ((n - 1 : ℕ) : ℝ)) :=
    Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun _ hx ↦
      iteratedDeriv_add_mul_rpow_neg hα hβ (n - 1) hx
  refine Tendsto.congr' hev.symm ?_
  have hbase : Tendsto (fun x : ℝ ↦ α + β * x) (𝓝[>] (0 : ℝ)) (𝓝 (α + β * 0)) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id)).mono_left nhdsWithin_le_nhds
  have hrpow := (hbase.rpow_const (p := -γ - ((n - 1 : ℕ) : ℝ)) (Or.inl (by linarith)))
  have hlim := (tendsto_const_nhds (x := Ring.choose (-γ) (n - 1) *
    ((n - 1).factorial : ℝ) * β ^ (n - 1))).mul hrpow
  have heq : Ring.choose (-γ) (n - 1) * ((n - 1).factorial : ℝ) * β ^ (n - 1) *
      (α + β * 0) ^ (-γ - ((n - 1 : ℕ) : ℝ)) =
      α ^ (-(γ + ((n - 1 : ℕ) : ℝ))) * β ^ (n - 1) * Ring.choose (-γ) (n - 1) *
        ((n - 1).factorial : ℝ) := by
    rw [mul_zero, add_zero, show -γ - ((n - 1 : ℕ) : ℝ) = -(γ + ((n - 1 : ℕ) : ℝ)) by ring]
    ring
  rwa [heq] at hlim

/-- Endpoint limit at `∞` for `f(x) = (α + β * x) ^ (-γ)` and `1 ≤ n`
(Section 4, Item 2(ii)). -/
theorem tendsto_iteratedDeriv_add_mul_rpow_neg_atTop {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) {n : ℕ} (_hn : 1 ≤ n) :
    Tendsto (iteratedDeriv (n - 1) (fun x ↦ (α + β * x) ^ (-γ))) atTop (𝓝 0) := by
  have hev : iteratedDeriv (n - 1) (fun x ↦ (α + β * x) ^ (-γ)) =ᶠ[atTop]
      fun x ↦ Ring.choose (-γ) (n - 1) * ((n - 1).factorial : ℝ) * β ^ (n - 1) *
        (α + β * x) ^ (-γ - ((n - 1 : ℕ) : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact iteratedDeriv_add_mul_rpow_neg hα hβ (n - 1) hx
  refine Tendsto.congr' hev.symm ?_
  have hbase : Tendsto (fun x : ℝ ↦ α + β * x) atTop atTop :=
    tendsto_atTop_add_const_left atTop α (tendsto_id.const_mul_atTop hβ)
  have hexp_pos : 0 < γ + ((n - 1 : ℕ) : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) (n - 1)]
  have hrpow : Tendsto (fun x : ℝ ↦ (α + β * x) ^ (-γ - ((n - 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    refine ((tendsto_rpow_neg_atTop hexp_pos).comp hbase).congr fun x ↦ ?_
    dsimp only [Function.comp_apply]
    congr 1
    ring
  simpa using (tendsto_const_nhds (x := Ring.choose (-γ) (n - 1) *
    ((n - 1).factorial : ℝ) * β ^ (n - 1))).mul hrpow

/-- Divided-difference inequality for `f(x) = (α + β * x) ^ (-γ)` for all `1 ≤ n`
(Section 4, Item 2(ii), with corrected upper bound exponent `-(γ + n - 1)`). -/
theorem altDividedDiffSum_add_mul_rpow_neg_bounds {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → ℝ} (hx : Function.Injective x) (hx_pos : ∀ i, 0 < x i) :
    0 < altDividedDiffSum x (fun t ↦ (α + β * t) ^ (-γ)) ∧
      altDividedDiffSum x (fun t ↦ (α + β * t) ^ (-γ)) <
        α ^ (-(γ + ((n - 1 : ℕ) : ℝ))) * β ^ (n - 1) *
          Ring.choose (γ + ((n - 1 : ℕ) : ℝ) - 1) (n - 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hsum : altDividedDiffSum x (fun t ↦ (α + β * t) ^ (-γ)) = (α + β * x 0) ^ (-γ) := by
      simp [altDividedDiffSum_apply]
    rw [hsum]
    simp only [Nat.sub_self, Nat.cast_zero, add_zero, pow_zero, Ring.choose_zero_right, mul_one]
    exact ⟨Real.rpow_pos_of_pos (by nlinarith [hx_pos 0]) _,
      Real.rpow_lt_rpow_of_neg hα (by nlinarith [hx_pos 0]) (neg_lt_zero.mpr hγ)⟩
  · obtain ⟨hlow, hhigh⟩ := altDividedDiffSum_real_bounds_of_strictlyCompletelyDecreasing hn2
      (isStrictlyCompletelyDecreasingOnIoi_add_mul_rpow_neg hα hβ hγ)
      (tendsto_iteratedDeriv_add_mul_rpow_neg_nhdsGT_zero hα hβ hn)
      (tendsto_iteratedDeriv_add_mul_rpow_neg_atTop hα hβ hγ hn) hx hx_pos
    have hfac_ne : (((n - 1).factorial : ℝ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
    have hhigh_eq : ((-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ)) *
        (α ^ (-(γ + ((n - 1 : ℕ) : ℝ))) * β ^ (n - 1) * Ring.choose (-γ) (n - 1) *
          ((n - 1).factorial : ℝ)) =
        α ^ (-(γ + ((n - 1 : ℕ) : ℝ))) * β ^ (n - 1) *
          Ring.choose (γ + ((n - 1 : ℕ) : ℝ) - 1) (n - 1) := by
      rw [← neg_one_pow_mul_ring_choose_neg γ (n - 1)]
      calc ((-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ)) *
            (α ^ (-(γ + ((n - 1 : ℕ) : ℝ))) * β ^ (n - 1) * Ring.choose (-γ) (n - 1) *
              ((n - 1).factorial : ℝ))
          = α ^ (-(γ + ((n - 1 : ℕ) : ℝ))) * β ^ (n - 1) *
              ((-1 : ℝ) ^ (n - 1) * Ring.choose (-γ) (n - 1)) *
              (((n - 1).factorial : ℝ) / ((n - 1).factorial : ℝ)) := by ring
        _ = α ^ (-(γ + ((n - 1 : ℕ) : ℝ))) * β ^ (n - 1) *
              ((-1 : ℝ) ^ (n - 1) * Ring.choose (-γ) (n - 1)) * 1 := by rw [div_self hfac_ne]
        _ = α ^ (-(γ + ((n - 1 : ℕ) : ℝ))) * β ^ (n - 1) *
              ((-1 : ℝ) ^ (n - 1) * Ring.choose (-γ) (n - 1)) := mul_one _
    rw [mul_zero] at hlow
    rw [hhigh_eq] at hhigh
    exact ⟨hlow, hhigh⟩

/-! ### Compiling errata counterexamples -/

/-- Counterexample showing that the literal preprint upper bound in Section 4, Item 2(ii) with
positive exponent `γ + (n - 1)` fails: for `α = 1/2`, `β = 1`, `γ = 1`, `n = 1`, and `x 0 = 1/4`,
the preprint bound equals `1/2` whereas the divided-difference sum equals `4/3`. -/
theorem erratum_rpow_exponent_counterexample :
    let α : ℝ := 1 / 2
    let β : ℝ := 1
    let γ : ℝ := 1
    let n : ℕ := 1
    let x : Fin n → ℝ := fun _ ↦ 1 / 4
    α ^ (γ + ((n - 1 : ℕ) : ℝ)) * β ^ (n - 1) *
      Ring.choose (γ + ((n - 1 : ℕ) : ℝ) - 1) (n - 1) <
      altDividedDiffSum x (fun t ↦ (α + β * t) ^ (-γ)) := by
  dsimp only
  simp only [altDividedDiffSum_apply, Nat.sub_self, Nat.cast_zero, add_zero, pow_zero,
    Ring.choose_zero_right, mul_one, Real.rpow_one, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton]
  norm_num

/-- Counterexample showing that in Section 4, Item 1(ii), `\lim_{x \to \infty} f^{(n-1)}(x) = 0`
fails at `n = 1`: for `α = 1` and `β = 2`, `iteratedDeriv (1 - 1) f` tends to `Real.log 2 ≠ 0`
as `x → ∞`. -/
theorem erratum_log_ratio_top_limit_fin_one :
    Tendsto
        (iteratedDeriv (1 - 1) (fun x : ℝ ↦ Real.log (2 * (x + 1) / (1 * (x + 2)))))
        atTop (𝓝 (Real.log 2)) ∧
      Real.log 2 ≠ 0 := by
  refine ⟨?_, ne_of_gt (Real.log_pos (by norm_num))⟩
  simp only [Nat.sub_self, iteratedDeriv_zero]
  have hev : (fun x : ℝ ↦ 2 * (x + 1) / (1 * (x + 2))) =ᶠ[atTop]
      fun x : ℝ ↦ 2 - 2 / (x + 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hne : x + 2 ≠ 0 := by linarith
    field_simp
    ring
  have hlim : Tendsto (fun x : ℝ ↦ 2 * (x + 1) / (1 * (x + 2))) atTop (𝓝 2) := by
    refine Tendsto.congr' hev.symm ?_
    have hsub : Tendsto (fun x : ℝ ↦ 2 - 2 / (x + 2)) atTop (𝓝 (2 - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 2 tendsto_id))
    simpa using hsub
  exact (Real.continuousAt_log (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp hlim

/-- For a single node `x : Fin 1 → ℝ`, the open interval `(min x, max x)` in Theorem 2 is empty. -/
theorem erratum_fin_one_empty_open_interval (x : Fin 1 → ℝ) :
    Set.Ioo (Finset.univ.inf' Finset.univ_nonempty x)
      (Finset.univ.sup' Finset.univ_nonempty x) = ∅ := by
  have hinf : Finset.univ.inf' Finset.univ_nonempty x = x 0 := by
    refine le_antisymm (Finset.inf'_le x (Finset.mem_univ 0))
      (Finset.le_inf' _ _ fun i _ ↦ ?_)
    rw [Subsingleton.elim i 0]
  have hsup : Finset.univ.sup' Finset.univ_nonempty x = x 0 := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
      (Finset.le_sup' x (Finset.mem_univ 0))
    rw [Subsingleton.elim i 0]
  rw [hinf, hsup, Set.Ioo_self]

end Papers.arxiv_2204_06602
