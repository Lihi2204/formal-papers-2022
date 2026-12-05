module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George A. Anastassiou, "Algebraic function based Banach space valued ordinary and fractional
neural network approximations", arXiv:2202.07425 (v1), https://arxiv.org/abs/2202.07425.
Original paper copyright (c) 2022 the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2202_07425.IteratedFractional
public import TauCeti.Analysis.SpecialFunctions.CantorFunction

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prod

/-!
# $C^1 / W^{1,\infty}$ Counterexample for Iterated Caputo Fractional Theorems 36–38

Provides a $C^1([-1, 1])$ (hence $W^{1, \infty}([-1, 1])$ and absolutely continuous)
counterexample showing that Theorem 36 (, eq. ), Theorem 37
(, eq. ), and Corollary 38 (, eq. ) in
George A. Anastassiou, *"Algebraic function based Banach space valued ordinary and fractional
neural network approximations"* (`arXiv:2202.07425v1`), require an additional absolute-continuity
hypothesis on the intermediate iterated Caputo derivatives $D_{\ast x}^{j\alpha} f$ and
$D_{x-}^{j\alpha} f$ for $1 \le j \le \overline{n}$ (not implied even by $f \in C^1([a, b])$),
together with a companion neural-network disproof for `TauCeti.cantorFunction`.

## Main declarations

- `Papers.arxiv_2202_07425.cantorFunction_intervalNeuralNet_counterexample`
- `Papers.arxiv_2202_07425.one_half_lt_log_two_div_log_three`,
  `Papers.arxiv_2202_07425.log_two_div_log_three_lt_one`,
  `Papers.arxiv_2202_07425.cantorFunction_holder`
- `Papers.arxiv_2202_07425.cantorHalfDeriv`, `Papers.arxiv_2202_07425.cantorHalfIntegral`,
  `Papers.arxiv_2202_07425.contDiff_cantorHalfIntegral`,
  `Papers.arxiv_2202_07425.cantorHalfIntegral_eq_riemannLiouvilleIntegral`
- `Papers.arxiv_2202_07425.caputoLeft_cantorHalfIntegral`,
  `Papers.arxiv_2202_07425.iteratedCaputoLeft_two_cantorHalfIntegral`,
  `Papers.arxiv_2202_07425.iteratedCaputoRight_cantorHalfIntegral_of_nonpos`
- `Papers.arxiv_2202_07425.iteratedCaputo_C1_counterexample`,
  `Papers.arxiv_2202_07425.absolutelyContinuousOnInterval_cantorHalfIntegral`,
  `Papers.arxiv_2202_07425.not_absolutelyContinuousOnInterval_caputoLeft_cantorHalfIntegral`

## Source correspondence

- Companion neural-network disproof for the `TauCeti.cantorFunction` sharpness check:
  `cantorFunction_intervalNeuralNet_counterexample`.
- Theorems 36–37 (, , eqs. –) and
  Corollary 38 (, eq. ): $C^1([-1, 1])$ / $W^{1, \infty}([-1, 1])$
  counterexample `iteratedCaputo_C1_counterexample` built from the half-order Riemann–Liouville
  integral `cantorHalfIntegral` of `TauCeti.cantorFunction` via its Marchaud representation
  `cantorHalfDeriv`.

## Formalization Notes

None (companion counterexample module for the erratum documented in `IteratedFractional.lean`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff

namespace Papers.arxiv_2202_07425

/-! ### Shared Helpers and Cantor Neural-Network Counterexample -/

section NeuralNetDisproof

private lemma ceil_one_half : Nat.ceil (1 / 2 : ℝ) = 1 :=
  (Nat.ceil_eq_iff (by omega : 1 ≠ 0)).mpr ⟨by norm_num, by norm_num⟩

private lemma modulusOn_eq_zero_of_const {f : ℝ → ℝ} {a b : ℝ} (c δ : ℝ)
    (hf : ∀ u ∈ Icc a b, f u = c) : modulusOn f a b δ = 0 :=
  le_antisymm (modulusOn_le le_rfl fun u hu v hv _ ↦ by
    rw [hf u hu, hf v hv, sub_self, norm_zero]) (modulusOn_nonneg _ _ _ _)

private lemma iteratedCaputoLeft_half_eq_zero {f : ℝ → ℝ}
    (hf : caputoLeft (1 / 2) 0 f = 0) (j : ℕ) :
    iteratedCaputoLeft (j + 1) (1 / 2) 0 f = 0 := by
  have hnot : (1 / 2 : ℝ) ≠ (Nat.ceil (1 / 2 : ℝ) : ℝ) := by
    rw [ceil_one_half, Nat.cast_one]; norm_num
  induction j with
  | zero => ext y; rw [iteratedCaputoLeft_succ, iteratedCaputoLeft_zero, hf]
  | succ j ih =>
    ext y; rw [iteratedCaputoLeft_succ, ih]
    rcases lt_or_ge y 0 with hy | hy
    · exact caputoLeft_of_lt hy _
    · rw [caputoLeft_of_not_nat hy hnot, MeasureTheory.caputoDerivOrder_zero]; rfl

private lemma intervalNeuralNet_pos_at_zero {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {a b : ℝ} (ha : a ≤ 0) (hb : 1 ≤ b) {f : ℝ → ℝ}
    (hf0 : f 0 = 0) (hf_nn : ∀ t : ℝ, 0 ≤ f t) (hf1 : 0 < f 1) :
    0 < |intervalNeuralNet m n a b f 0 - f 0| := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hceil_le : Int.ceil ((n : ℝ) * a) ≤ 0 :=
    Int.ceil_le.mpr (by simpa using mul_nonpos_of_nonneg_of_nonpos hn_pos.le ha)
  have hn_le_floor : (n : ℤ) ≤ Int.floor ((n : ℝ) * b) := by
    refine Int.le_floor.mpr ?_; push_cast; exact le_mul_of_one_le_right hn_pos.le hb
  have hceil : Int.ceil ((n : ℝ) * a) ≤ Int.floor ((n : ℝ) * b) :=
    hceil_le.trans (le_trans (Int.natCast_nonneg n) hn_le_floor)
  have hdenom : 0 < intervalNeuralNetDenom m n a b 0 := by
    rw [intervalNeuralNetDenom_def]
    exact sum_algebraicActivation_pos hm n hceil ⟨ha, zero_le_one.trans hb⟩
  have hterm_pos : 0 < algebraicActivation m ((n : ℝ) * 0 - ((n : ℤ) : ℝ)) •
      f (((n : ℤ) : ℝ) / n) := by
    rw [smul_eq_mul, Int.cast_natCast, div_self hn_pos.ne']
    exact mul_pos (algebraicActivation_pos hm _) hf1
  have hterm_le : algebraicActivation m ((n : ℝ) * 0 - ((n : ℤ) : ℝ)) •
      f (((n : ℤ) : ℝ) / n) ≤ intervalNeuralNetNum m n a b f 0 := by
    rw [intervalNeuralNetNum_def]
    refine Finset.single_le_sum (f := fun k : ℤ ↦
      algebraicActivation m ((n : ℝ) * 0 - k) • f ((k : ℝ) / n))
      (fun k _ ↦ by
        rw [smul_eq_mul]; exact mul_nonneg (algebraicActivation_nonneg hm _) (hf_nn _))
      (Finset.mem_Icc.mpr ⟨hceil_le.trans (Int.natCast_nonneg n), hn_le_floor⟩)
  have hnet_pos : 0 < intervalNeuralNet m n a b f 0 :=
    (intervalNeuralNet_eq_div m n a b f 0).symm ▸ div_pos (hterm_pos.trans_le hterm_le) hdenom
  rw [hf0, sub_zero, abs_of_pos hnet_pos]; exact hnet_pos

private lemma iteratedCaputoLeft_cantorFunction_succ (j : ℕ) :
    iteratedCaputoLeft (j + 1) (1 / 2) 0 TauCeti.cantorFunction = 0 := by
  have hnot : (1 / 2 : ℝ) ≠ (Nat.ceil (1 / 2 : ℝ) : ℝ) := by
    rw [ceil_one_half, Nat.cast_one]; norm_num
  refine iteratedCaputoLeft_half_eq_zero ?_ j
  ext y; rcases lt_or_ge y 0 with hy | hy
  · exact caputoLeft_of_lt hy _
  · rw [caputoLeft_of_not_nat hy hnot, MeasureTheory.caputoDerivOrder_def, ceil_one_half,
      Nat.cast_one, iteratedDeriv_one, riemannLiouvilleIntegral_def]
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [TauCeti.ae_hasDerivAt_cantorFunction] with s hs _; simp [hs.deriv]

/-- Companion neural-network disproof for `cantorFunction_iteratedCaputo_counterexample`: on
$[0, 1]$ at $x = 0$ and $\alpha = 1/2$, `TauCeti.cantorFunction` has identically zero
`iteratedCaputoModulus` for all $\overline{n} \in \mathbb{N}$ and $\delta \in \mathbb{R}$, yet
$|A_n(f, 0) - f(0)| > 0$ for all $m \ge 1$ and $n \ge 1$. -/
theorem cantorFunction_intervalNeuralNet_counterexample (m n nbar : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (δ : ℝ) :
    iteratedCaputoModulus nbar (1 / 2) 0 1 0 TauCeti.cantorFunction δ = 0 ∧
      0 < |intervalNeuralNet m n 0 1 TauCeti.cantorFunction 0 - TauCeti.cantorFunction 0| := by
  refine ⟨?_, intervalNeuralNet_pos_at_zero hm hn le_rfl le_rfl TauCeti.cantorFunction_zero
    TauCeti.cantorFunction_nonneg (by rw [TauCeti.cantorFunction_one]; exact zero_lt_one)⟩
  rw [iteratedCaputoModulus_def, iteratedCaputoLeft_cantorFunction_succ nbar,
    modulusOn_eq_zero_of_const (f := (0 : ℝ → ℝ)) 0 δ fun _ _ ↦ rfl,
    modulusOn_eq_zero_of_const
      (iteratedCaputoRight (nbar + 1) (1 / 2) 0 TauCeti.cantorFunction 0) δ
      fun u hu ↦ by rw [le_antisymm hu.2 hu.1], max_self]

end NeuralNetDisproof

/-! ### Hölder Continuity of the Cantor Function -/

section CantorHolder

/-- Lower bound $\frac{1}{2} < \frac{\log 2}{\log 3}$ for the Hausdorff/Hölder exponent of the
Cantor function. -/
theorem one_half_lt_log_two_div_log_three : (1 / 2 : ℝ) < Real.log 2 / Real.log 3 := by
  rw [lt_div_iff₀ (Real.log_pos (by norm_num)), one_div_mul_eq_div, div_lt_iff₀ (by norm_num)]
  have hlog4 : Real.log 2 * 2 = Real.log 4 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; ring
  rw [hlog4]; exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Upper bound $\frac{\log 2}{\log 3} < 1$ for the Hölder exponent of the Cantor function. -/
theorem log_two_div_log_three_lt_one : Real.log 2 / Real.log 3 < 1 :=
  (div_lt_one (Real.log_pos (by norm_num))).mpr (Real.log_lt_log (by norm_num) (by norm_num))

private lemma cantorFunction_sub_le_inv_two_pow {x y : ℝ} {k : ℕ}
    (hdist : y - x < ((3 : ℝ) ^ k)⁻¹) :
    TauCeti.cantorFunction y - TauCeti.cantorFunction x ≤ ((2 : ℝ) ^ k)⁻¹ := by
  classical
  by_contra! hlt
  let ε : ℝ := (TauCeti.cantorFunction y - TauCeti.cantorFunction x - ((2 : ℝ) ^ k)⁻¹) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  have h2k_pos : (0 : ℝ) < ((2 : ℝ) ^ k)⁻¹ := by positivity
  have hmem_x : TauCeti.cantorFunction x + ε ∈ Icc (0 : ℝ) 1 := ⟨add_nonneg
    (TauCeti.cantorFunction_nonneg x) hε.le, (show TauCeti.cantorFunction x + ε <
    TauCeti.cantorFunction y by dsimp [ε]; linarith).le.trans (TauCeti.cantorFunction_le_one y)⟩
  have hmem_y : TauCeti.cantorFunction y - ε ∈ Icc (0 : ℝ) 1 := ⟨(TauCeti.cantorFunction_nonneg
    x).trans (show TauCeti.cantorFunction x < TauCeti.cantorFunction y - ε by
      dsimp [ε]; linarith).le, (sub_le_self _ hε.le).trans (TauCeti.cantorFunction_le_one y)⟩
  obtain ⟨p, hp_mem, hp_eq⟩ := TauCeti.image_cantorFunction_cantorSet.symm ▸ hmem_x
  obtain ⟨q, hq_mem, hq_eq⟩ := TauCeti.image_cantorFunction_cantorSet.symm ▸ hmem_y
  have hxp : x < p := by by_contra! hpx; linarith [TauCeti.monotone_cantorFunction hpx, hp_eq]
  have hqy : q < y := by by_contra! hyq; linarith [TauCeti.monotone_cantorFunction hyq, hq_eq]
  have hpq : p < q := by
    by_contra! hqp; dsimp [ε] at hp_eq hq_eq
    linarith [TauCeti.monotone_cantorFunction hqp, hp_eq, hq_eq]
  have hqp_dist : q - p < ((3 : ℝ) ^ k)⁻¹ := by linarith
  let sp : ℕ → Bool := cantorSetEquivNatToBool ⟨p, hp_mem⟩
  let sq : ℕ → Bool := cantorSetEquivNatToBool ⟨q, hq_mem⟩
  let ap : ℕ → Fin 3 := fun i ↦ cond (sp i) 2 0
  let aq : ℕ → Fin 3 := fun i ↦ cond (sq i) 2 0
  have hp_dig : p = Real.ofDigits ap :=
    (congrArg Subtype.val (cantorSetEquivNatToBool.symm_apply_apply ⟨p, hp_mem⟩)).symm
  have hq_dig : q = Real.ofDigits aq :=
    (congrArg Subtype.val (cantorSetEquivNatToBool.symm_apply_apply ⟨q, hq_mem⟩)).symm
  have hagree : ∀ i < k, sp i = sq i := by
    by_contra! hex; let n : ℕ := Nat.find hex
    have hn_spec : n < k ∧ sp n ≠ sq n := Nat.find_spec hex
    have ha_min : ∀ i < n, ap i = aq i := fun i hi ↦ by
      simp [ap, aq, (by by_contra hne; exact Nat.find_min hex hi ⟨hi.trans hn_spec.1, hne⟩ :
        sp i = sq i)]
    cases hspn : sp n <;> cases hsqn : sq n
    · exact hn_spec.2 (by simp [hspn, hsqn])
    · have hle := Real.ofDigits_add_le_ofDigits (n := n) ha_min
      rw [show ((aq n : ℝ) - (ap n : ℝ) - 1) = 1 by simp [ap, aq, hspn, hsqn]; norm_num,
        one_mul, ← hp_dig, ← hq_dig] at hle
      have hinv_le : ((3 : ℝ) ^ k)⁻¹ ≤ ((3 : ℝ) ^ (n + 1))⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hn_spec.1)
      linarith
    · have hlt_val := Real.ofDigits_lt_ofDigits_of_add_one_lt (n := n)
        (fun i hi ↦ (ha_min i hi).symm) (by simp [ap, aq, hspn, hsqn] : (aq n : ℕ) + 1 < ap n)
      rw [← hp_dig, ← hq_dig] at hlt_val; linarith
    · exact hn_spec.2 (by simp [hspn, hsqn])
  let bp : ℕ → Fin 2 := fun i ↦ cond (sp i) 1 0
  let bq : ℕ → Fin 2 := fun i ↦ cond (sq i) 1 0
  have hsum_eq : ∑ i ∈ Finset.range k, Real.ofDigitsTerm bp i =
      ∑ i ∈ Finset.range k, Real.ofDigitsTerm bq i := Finset.sum_congr rfl fun i hi ↦ by
    simp [bp, bq, Real.ofDigitsTerm, hagree i (Finset.mem_range.mp hi)]
  have h1 := Real.sum_ofDigitsTerm_le_ofDigits bp k
  have h2 := Real.ofDigits_le_sum_ofDigitsTerm_add bq k
  rw [← TauCeti.cantorFunction_of_mem_cantorSet hp_mem] at h1
  rw [← TauCeti.cantorFunction_of_mem_cantorSet hq_mem, ← hsum_eq] at h2
  dsimp [ε] at hp_eq hq_eq; linarith [hp_eq, hq_eq]

/-- Global $(\log 2 / \log 3)$-Hölder continuity of `TauCeti.cantorFunction`:
$|C(x) - C(y)| \le 2 |x - y|^{\log 2 / \log 3}$ for all $x, y \in \mathbb{R}$. -/
theorem cantorFunction_holder :
    ∀ x y : ℝ,
      |TauCeti.cantorFunction x - TauCeti.cantorFunction y| ≤
        2 * |x - y| ^ (Real.log 2 / Real.log 3) := by
  let lam : ℝ := Real.log 2 / Real.log 3
  have hlam_pos : 0 < lam := lt_trans (by norm_num) one_half_lt_log_two_div_log_three
  have h3lam : (3 : ℝ) ^ lam = 2 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]; dsimp [lam]
    rw [mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne', Real.exp_log (by norm_num)]
  have h_lt : ∀ {u v : ℝ}, u < v →
      |TauCeti.cantorFunction u - TauCeti.cantorFunction v| ≤ 2 * |u - v| ^ lam := by
    intro u v huv; have huv_pos : 0 < v - u := sub_pos.mpr huv
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (TauCeti.monotone_cantorFunction huv.le)),
      abs_sub_comm u v, abs_of_pos huv_pos]
    rcases le_or_gt 1 (v - u) with h1 | h1
    · have hle1 : TauCeti.cantorFunction v - TauCeti.cantorFunction u ≤ 1 := by
        linarith [TauCeti.cantorFunction_le_one v, TauCeti.cantorFunction_nonneg u]
      linarith [Real.one_le_rpow h1 hlam_pos.le]
    · have hinv_gt : 1 < (v - u)⁻¹ := (one_lt_inv₀ huv_pos).mpr h1
      have hex : ∃ m : ℕ, (v - u)⁻¹ ≤ (3 : ℝ) ^ m :=
        let ⟨m, hm⟩ := pow_unbounded_of_one_lt (v - u)⁻¹ (by norm_num : (1 : ℝ) < 3); ⟨m, hm.le⟩
      classical
      let m : ℕ := Nat.find hex
      have hm_spec : (v - u)⁻¹ ≤ (3 : ℝ) ^ m := Nat.find_spec hex
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by
        intro hm0; rw [hm0, pow_zero] at hm_spec; linarith : m ≠ 0)
      have hk_lt : (3 : ℝ) ^ k < (v - u)⁻¹ := by
        by_contra! hle; exact Nat.find_min hex (by omega : k < m) hle
      have hupper : v - u < ((3 : ℝ) ^ k)⁻¹ := by
        simpa [inv_inv] using inv_strictAnti₀ (by positivity) hk_lt
      have hlower : ((3 : ℝ) ^ (k + 1))⁻¹ ≤ v - u := by
        rw [show k + 1 = m from hk.symm]
        simpa [inv_inv] using inv_anti₀ (inv_pos.mpr huv_pos) hm_spec
      have hc_le := cantorFunction_sub_le_inv_two_pow hupper
      have h3k_le : ((3 : ℝ) ^ k)⁻¹ ≤ 3 * (v - u) := by
        rw [show ((3 : ℝ) ^ k)⁻¹ = 3 * ((3 : ℝ) ^ (k + 1))⁻¹ by rw [pow_succ']; field_simp]
        linarith
      have h2k_eq : ((2 : ℝ) ^ k)⁻¹ = (((3 : ℝ) ^ k)⁻¹) ^ lam := by
        rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast (3 : ℝ) k,
          ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ) lam,
          Real.rpow_mul (by norm_num), h3lam, Real.rpow_natCast]
      have hrpow_le := Real.rpow_le_rpow (by positivity : 0 ≤ ((3 : ℝ) ^ k)⁻¹) h3k_le hlam_pos.le
      rw [Real.mul_rpow (by norm_num) huv_pos.le, h3lam] at hrpow_le; linarith
  intro x y; rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact h_lt hxy
  · simp [show (0 : ℝ) ^ (Real.log 2 / Real.log 3) = 0 from Real.zero_rpow hlam_pos.ne']
  · simpa [abs_sub_comm] using h_lt hyx

end CantorHolder

/-! ### Marchaud Half-Derivative and $C^1$ Fractional-Integral Counterexample -/

section MarchaudCounterexample

/-- Marchaud fractional derivative of order $1/2$ of the Cantor function:
$$g(t) = \frac{1}{2\sqrt{\pi}} \int_0^\infty u^{-3/2} (C(t) - C(t - u))\,\mathrm{d}u.$$ -/
noncomputable def cantorHalfDeriv (t : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt Real.pi)) *
    ∫ u in Ioi (0 : ℝ),
      u ^ (-3 / 2 : ℝ) * (TauCeti.cantorFunction t - TauCeti.cantorFunction (t - u))

/-- Definitional equation for `cantorHalfDeriv`. -/
lemma cantorHalfDeriv_def (t : ℝ) :
    cantorHalfDeriv t =
      (1 / (2 * Real.sqrt Real.pi)) *
        ∫ u in Ioi (0 : ℝ),
          u ^ (-3 / 2 : ℝ) * (TauCeti.cantorFunction t - TauCeti.cantorFunction (t - u)) := by
  unfold cantorHalfDeriv; rfl

/-- `cantorHalfDeriv t` vanishes for all $t \le 0$. -/
theorem cantorHalfDeriv_of_nonpos {t : ℝ} (ht : t ≤ 0) : cantorHalfDeriv t = 0 := by
  rw [cantorHalfDeriv_def, setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
    rw [TauCeti.cantorFunction_of_nonpos ht,
      TauCeti.cantorFunction_of_nonpos (by linarith [mem_Ioi.mp hu]), sub_self, mul_zero],
    mul_zero]

/-- `cantorHalfDeriv t` is nonnegative everywhere. -/
theorem cantorHalfDeriv_nonneg (t : ℝ) : 0 ≤ cantorHalfDeriv t := by
  rw [cantorHalfDeriv_def]
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun u hu ↦
    mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hu).le _)
      (sub_nonneg.mpr (TauCeti.monotone_cantorFunction (by linarith [mem_Ioi.mp hu]))))

private noncomputable def cantorMarchaudBound (u : ℝ) : ℝ :=
  if u ≤ 1 then 2 * u ^ (Real.log 2 / Real.log 3 - 3 / 2) else u ^ (-3 / 2 : ℝ)

private lemma integrableOn_cantorMarchaudBound :
    IntegrableOn cantorMarchaudBound (Ioi (0 : ℝ)) := by
  have h0 := intervalIntegral.intervalIntegrable_rpow'
    (by linarith [one_half_lt_log_two_div_log_three] :
      (-1 : ℝ) < Real.log 2 / Real.log 3 - 3 / 2) (a := 0) (b := 1)
  have hIoc : IntegrableOn (fun u : ℝ ↦ 2 * u ^ (Real.log 2 / Real.log 3 - 3 / 2)) (Ioc 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h0).const_mul 2
  have h1 : IntegrableOn cantorMarchaudBound (Ioc 0 1) :=
    hIoc.congr_fun (fun u hu ↦ by simp [cantorMarchaudBound, hu.2]) measurableSet_Ioc
  have h2 : IntegrableOn cantorMarchaudBound (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (a := -3 / 2) (by norm_num) zero_lt_one).congr_fun
      (fun u hu ↦ by simp [cantorMarchaudBound, not_le.mpr (mem_Ioi.mp hu)]) measurableSet_Ioi
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; exact h1.union h2

private lemma norm_marchaudIntegrand_le (t : ℝ) {u : ℝ} (hu : 0 < u) :
    ‖u ^ (-3 / 2 : ℝ) * (TauCeti.cantorFunction t - TauCeti.cantorFunction (t - u))‖ ≤
      cantorMarchaudBound u := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu.le _)]
  dsimp [cantorMarchaudBound]
  split_ifs with hu1
  · have hhold := cantorFunction_holder t (t - u)
    rw [show t - (t - u) = u by ring, abs_of_pos hu] at hhold
    calc u ^ (-3 / 2 : ℝ) * |TauCeti.cantorFunction t - TauCeti.cantorFunction (t - u)|
        ≤ u ^ (-3 / 2 : ℝ) * (2 * u ^ (Real.log 2 / Real.log 3)) :=
          mul_le_mul_of_nonneg_left hhold (Real.rpow_nonneg hu.le _)
      _ = 2 * (u ^ (Real.log 2 / Real.log 3) * u ^ (-3 / 2 : ℝ)) := by ring
      _ = 2 * u ^ (Real.log 2 / Real.log 3 - 3 / 2) := by
          rw [← Real.rpow_add hu]; congr 2; ring
  · have hdiff : |TauCeti.cantorFunction t - TauCeti.cantorFunction (t - u)| ≤ 1 := abs_le.mpr
      ⟨by linarith [TauCeti.cantorFunction_nonneg t, TauCeti.cantorFunction_le_one (t - u)],
       by linarith [TauCeti.cantorFunction_le_one t, TauCeti.cantorFunction_nonneg (t - u)]⟩
    simpa using mul_le_mul_of_nonneg_left hdiff (Real.rpow_nonneg hu.le _)

private lemma aestronglyMeasurable_marchaudIntegrand (t : ℝ) :
    AEStronglyMeasurable
      (fun u : ℝ ↦
        u ^ (-3 / 2 : ℝ) * (TauCeti.cantorFunction t - TauCeti.cantorFunction (t - u)))
      (volume.restrict (Ioi (0 : ℝ))) :=
  ((continuousOn_id.rpow_const fun _ hu ↦ Or.inl (mem_Ioi.mp hu).ne').mul
    (continuous_const.sub (TauCeti.continuous_cantorFunction.comp
      (continuous_const.sub continuous_id))).continuousOn).aestronglyMeasurable measurableSet_Ioi

private lemma integrableOn_marchaudIntegrand (t : ℝ) :
    IntegrableOn
      (fun u : ℝ ↦
        u ^ (-3 / 2 : ℝ) * (TauCeti.cantorFunction t - TauCeti.cantorFunction (t - u)))
      (Ioi (0 : ℝ)) :=
  integrableOn_cantorMarchaudBound.mono' (aestronglyMeasurable_marchaudIntegrand t) <| by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact norm_marchaudIntegrand_le t hu

/-- Continuity of `cantorHalfDeriv` on $\mathbb{R}$. -/
theorem continuous_cantorHalfDeriv : Continuous cantorHalfDeriv := by
  have hint : Continuous fun t : ℝ ↦ ∫ u in Ioi (0 : ℝ),
      u ^ (-3 / 2 : ℝ) * (TauCeti.cantorFunction t - TauCeti.cantorFunction (t - u)) :=
    MeasureTheory.continuous_of_dominated aestronglyMeasurable_marchaudIntegrand
      (fun t ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact norm_marchaudIntegrand_le t hu)
      integrableOn_cantorMarchaudBound
      (Eventually.of_forall fun u ↦ continuous_const.mul (TauCeti.continuous_cantorFunction.sub
        (TauCeti.continuous_cantorFunction.comp (continuous_id.sub continuous_const))))
  rw [show cantorHalfDeriv = _ from funext cantorHalfDeriv_def]
  exact continuous_const.mul hint

/-- Antiderivative of `cantorHalfDeriv` anchored at $0$:
$$f(t) = \int_0^t g(\tau)\,\mathrm{d}\tau.$$ -/
noncomputable def cantorHalfIntegral (t : ℝ) : ℝ := ∫ τ in (0 : ℝ)..t, cantorHalfDeriv τ

/-- Definitional equation for `cantorHalfIntegral`. -/
lemma cantorHalfIntegral_def (t : ℝ) :
    cantorHalfIntegral t = ∫ τ in (0 : ℝ)..t, cantorHalfDeriv τ := by
  unfold cantorHalfIntegral; rfl

/-- `cantorHalfIntegral t` vanishes for all $t \le 0$. -/
theorem cantorHalfIntegral_of_nonpos {t : ℝ} (ht : t ≤ 0) : cantorHalfIntegral t = 0 := by
  rw [cantorHalfIntegral_def, intervalIntegral.integral_congr (g := fun _ ↦ 0) fun τ hτ ↦ by
    rw [uIcc_of_ge ht] at hτ; exact cantorHalfDeriv_of_nonpos hτ.2,
    intervalIntegral.integral_zero]

/-- `cantorHalfIntegral t` is nonnegative everywhere. -/
theorem cantorHalfIntegral_nonneg (t : ℝ) : 0 ≤ cantorHalfIntegral t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [cantorHalfIntegral_of_nonpos ht]
  · rw [cantorHalfIntegral_def]
    exact intervalIntegral.integral_nonneg ht.le fun τ _ ↦ cantorHalfDeriv_nonneg τ

/-- `cantorHalfIntegral` is everywhere differentiable with derivative `cantorHalfDeriv`. -/
theorem hasDerivAt_cantorHalfIntegral (t : ℝ) :
    HasDerivAt cantorHalfIntegral (cantorHalfDeriv t) t :=
  intervalIntegral.integral_hasDerivAt_right (continuous_cantorHalfDeriv.intervalIntegrable 0 t)
    (continuous_cantorHalfDeriv.stronglyMeasurableAtFilter _ _)
    continuous_cantorHalfDeriv.continuousAt

/-- Global $C^1$ regularity of `cantorHalfIntegral`. -/
theorem contDiff_cantorHalfIntegral : ContDiff ℝ 1 cantorHalfIntegral := by
  rw [contDiff_one_iff_deriv, show deriv cantorHalfIntegral = cantorHalfDeriv from
    funext fun t ↦ (hasDerivAt_cantorHalfIntegral t).deriv]
  exact ⟨fun t ↦ (hasDerivAt_cantorHalfIntegral t).differentiableAt, continuous_cantorHalfDeriv⟩

/-- The derivative of `cantorHalfIntegral` belongs to $L^\infty([-1, 1])$. -/
theorem memLp_deriv_cantorHalfIntegral :
    MemLp (deriv cantorHalfIntegral) ⊤ (volume.restrict (Icc (-1) 1)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    continuous_cantorHalfDeriv.continuousOn
  rw [show deriv cantorHalfIntegral = cantorHalfDeriv from
    funext fun t ↦ (hasDerivAt_cantorHalfIntegral t).deriv]
  exact memLp_top_of_bound continuous_cantorHalfDeriv.aestronglyMeasurable C
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ hC t ht)

private lemma integral_Ioo_cantor_sub_shift {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    (∫ τ in Ioo 0 t,
        u ^ (-3 / 2 : ℝ) * (TauCeti.cantorFunction τ - TauCeti.cantorFunction (τ - u))) =
      ∫ s in Ioo 0 t,
        if t - u < s then u ^ (-3 / 2 : ℝ) * TauCeti.cantorFunction s else 0 := by
  have hsub : (∫ τ in Ioo 0 t, TauCeti.cantorFunction τ - TauCeti.cantorFunction (τ - u)) =
      (∫ τ in (0 : ℝ)..t, TauCeti.cantorFunction τ) -
        (∫ s in (-u)..(t - u), TauCeti.cantorFunction s) := by
    have hint_shift :
        IntervalIntegrable (fun τ : ℝ ↦ TauCeti.cantorFunction (τ - u)) volume 0 t :=
      (TauCeti.continuous_cantorFunction.comp
        (continuous_id.sub continuous_const)).intervalIntegrable 0 t
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
      intervalIntegral.integral_sub (TauCeti.continuous_cantorFunction.intervalIntegrable 0 t)
        hint_shift, intervalIntegral.integral_comp_sub_right TauCeti.cantorFunction u, zero_sub]
  have hneg_zero : ∀ b, -u ≤ b → b ≤ 0 →
      (∫ s in (-u)..b, TauCeti.cantorFunction s) = 0 := fun b hlb hb ↦ by
    rw [intervalIntegral.integral_congr (a := -u) (b := b) (μ := volume) (g := fun _ ↦ 0)
        fun s hs ↦ by
          rw [uIcc_of_le hlb] at hs; exact TauCeti.cantorFunction_of_nonpos (hs.2.trans hb),
      intervalIntegral.integral_zero]
  rw [integral_const_mul, hsub]
  rcases le_or_gt t u with htu | hut
  · rw [hneg_zero (t - u) (by linarith) (sub_nonpos.mpr htu), sub_zero,
      intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      simp [show t - u < s by linarith [hs.1]]
  · have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (TauCeti.continuous_cantorFunction.intervalIntegrable (μ := volume) (-u) 0)
      (TauCeti.continuous_cantorFunction.intervalIntegrable (μ := volume) 0 (t - u))).symm
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (TauCeti.continuous_cantorFunction.intervalIntegrable (μ := volume) 0 (t - u))
      (TauCeti.continuous_cantorFunction.intervalIntegrable (μ := volume) (t - u) t)
    have h1 : (∫ τ in (0 : ℝ)..t, TauCeti.cantorFunction τ) -
        (∫ s in (0 : ℝ)..(t - u), TauCeti.cantorFunction s) =
        ∫ s in Ioo 0 t, (Ioo (t - u) t).indicator TauCeti.cantorFunction s := by
      rw [← hsplit2, add_sub_cancel_left, intervalIntegral.integral_of_le (by linarith),
        integral_Ioc_eq_integral_Ioo,
        ← Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left (sub_pos.mpr hut).le),
        ← integral_indicator measurableSet_Ioo]
    rw [hsplit, hneg_zero 0 (by linarith) le_rfl, zero_add, h1, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    split_ifs with hlt
    · rw [indicator_of_mem (mem_Ioo.mpr ⟨hlt, hs.2⟩)]
    · rw [indicator_of_notMem (fun h ↦ hlt (mem_Ioo.mp h).1), mul_zero]

/-- Exact Riemann–Liouville half-integral representation: for all $t \ge 0$,
`cantorHalfIntegral t = riemannLiouvilleIntegral (1 / 2) 0 TauCeti.cantorFunction t`. -/
theorem cantorHalfIntegral_eq_riemannLiouvilleIntegral {t : ℝ} (ht : 0 ≤ t) :
    cantorHalfIntegral t = riemannLiouvilleIntegral (1 / 2) 0 TauCeti.cantorFunction t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [cantorHalfIntegral_of_nonpos le_rfl]
  let c : ℝ → ℝ := TauCeti.cantorFunction
  let μ₁ : Measure ℝ := volume.restrict (Ioo 0 t)
  let μ₂ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let f : ℝ → ℝ → ℝ := fun τ u ↦ u ^ (-3 / 2 : ℝ) * (c τ - c (τ - u))
  let g : ℝ → ℝ → ℝ := fun u s ↦ if t - u < s then u ^ (-3 / 2 : ℝ) * c s else 0
  have hsqrt : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hf_nn : ∀ τ : ℝ, 0 ≤ᵐ[μ₂] f τ := fun τ ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hu).le _)
      (sub_nonneg.mpr (TauCeti.monotone_cantorFunction (by linarith [mem_Ioi.mp hu])))
  have hf_τ_nn : ∀ τ : ℝ, 0 ≤ ∫ u, f τ u ∂μ₂ := fun τ ↦ integral_nonneg_of_ae (hf_nn τ)
  have hinner_int : Integrable (fun τ ↦ ∫ u, f τ u ∂μ₂) μ₁ := by
    have hcont : Continuous fun τ : ℝ ↦ ∫ u, f τ u ∂μ₂ := by
      have hcongr : (fun τ : ℝ ↦ ∫ u, f τ u ∂μ₂) =
          fun τ ↦ (2 * Real.sqrt Real.pi) * cantorHalfDeriv τ := by
        ext τ; rw [cantorHalfDeriv_def, ← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
      rw [hcongr]; exact continuous_const.mul continuous_cantorHalfDeriv
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht_pos.le).mp
      (hcont.intervalIntegrable 0 t)
  have hf_meas :
      AEMeasurable (Function.uncurry fun τ u ↦ ENNReal.ofReal (f τ u)) (μ₁.prod μ₂) :=
    Measurable.aemeasurable <| ENNReal.measurable_ofReal.comp <| (measurable_snd.pow_const _).mul
      ((TauCeti.measurable_cantorFunction.comp measurable_fst).sub
        (TauCeti.measurable_cantorFunction.comp (measurable_fst.sub measurable_snd)))
  have hg_meas :
      AEMeasurable (Function.uncurry fun u s ↦ ENNReal.ofReal (g u s)) (μ₂.prod μ₁) :=
    Measurable.aemeasurable <| ENNReal.measurable_ofReal.comp <| Measurable.ite
      (isOpen_lt (continuous_const.sub continuous_fst) continuous_snd).measurableSet
      ((measurable_fst.pow_const _).mul (TauCeti.measurable_cantorFunction.comp measurable_snd))
      measurable_const
  have h1 : ENNReal.ofReal (∫ τ, (∫ u, f τ u ∂μ₂) ∂μ₁) =
      ∫⁻ u, (∫⁻ τ, ENNReal.ofReal (f τ u) ∂μ₁) ∂μ₂ := by
    rw [ofReal_integral_eq_lintegral_ofReal hinner_int (Eventually.of_forall hf_τ_nn),
      ← lintegral_lintegral_swap hf_meas]
    exact lintegral_congr_ae (Eventually.of_forall fun τ ↦
      ofReal_integral_eq_lintegral_ofReal (integrableOn_marchaudIntegrand τ) (hf_nn τ))
  have h3 : ∫⁻ u, (∫⁻ τ, ENNReal.ofReal (f τ u) ∂μ₁) ∂μ₂ =
      ∫⁻ s, (∫⁻ u, ENNReal.ofReal (g u s) ∂μ₂) ∂μ₁ := by
    rw [← lintegral_lintegral_swap hg_meas]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := mem_Ioi.mp hu
    have hf_u_int : Integrable (fun τ ↦ f τ u) μ₁ :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht_pos.le).mp
        ((continuous_const.mul (TauCeti.continuous_cantorFunction.sub
          (TauCeti.continuous_cantorFunction.comp
            (continuous_id.sub continuous_const)))).intervalIntegrable 0 t)
    have hg_u_int : Integrable (g u) μ₁ := by
      have hcongr : g u = (Ioi (t - u)).indicator fun s ↦ u ^ (-3 / 2 : ℝ) * c s := by
        ext s; dsimp [g]; split_ifs with h
        · rw [indicator_of_mem (mem_Ioi.mpr h)]
        · rw [indicator_of_notMem (mt mem_Ioi.mp h)]
      have hint_sub : Integrable (fun s ↦ u ^ (-3 / 2 : ℝ) * c s) μ₁ :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le ht_pos.le).mp
          ((continuous_const.mul TauCeti.continuous_cantorFunction).intervalIntegrable
            (μ := volume) 0 t)
      rw [hcongr, integrable_indicator_iff measurableSet_Ioi]
      exact hint_sub.mono_measure Measure.restrict_le_self
    rw [← ofReal_integral_eq_lintegral_ofReal hf_u_int (Eventually.of_forall fun τ ↦
          mul_nonneg (Real.rpow_nonneg hu_pos.le _)
            (sub_nonneg.mpr (TauCeti.monotone_cantorFunction (by linarith)))),
      ← ofReal_integral_eq_lintegral_ofReal hg_u_int (Eventually.of_forall fun s ↦ by
        dsimp [g]; split_ifs
        · exact mul_nonneg (Real.rpow_nonneg hu_pos.le _) (TauCeti.cantorFunction_nonneg s)
        · exact le_rfl)]
    congr 1; exact integral_Ioo_cantor_sub_shift ht_pos hu_pos
  have h5 : ∫⁻ s, (∫⁻ u, ENNReal.ofReal (g u s) ∂μ₂) ∂μ₁ =
      ∫⁻ s, ENNReal.ofReal (2 * (t - s) ^ (-1 / 2 : ℝ) * c s) ∂μ₁ := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hsub : Ioi (t - s) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hts.le
    have hcongr : (fun u ↦ g u s) = (Ioi (t - s)).indicator (fun u ↦ u ^ (-3 / 2 : ℝ) * c s) := by
      ext u; dsimp [g]; split_ifs with h
      · rw [indicator_of_mem (mem_Ioi.mpr (by linarith))]
      · rw [indicator_of_notMem (fun h' ↦ h (by linarith [mem_Ioi.mp h']))]
    have hg_s_int : Integrable (fun u ↦ g u s) μ₂ := by
      rw [hcongr, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
        Measure.restrict_restrict_of_subset hsub]
      exact (integrableOn_Ioi_rpow_of_lt (by norm_num) hts).mul_const (c s)
    have hg_s_nn : 0 ≤ᵐ[μ₂] fun u ↦ g u s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      dsimp [g]; split_ifs
      · exact mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hu).le _) (TauCeti.cantorFunction_nonneg s)
      · exact le_rfl
    rw [← ofReal_integral_eq_lintegral_ofReal hg_s_int hg_s_nn, hcongr,
      integral_indicator measurableSet_Ioi, Measure.restrict_restrict_of_subset hsub,
      integral_mul_const, integral_Ioi_rpow_of_lt (by norm_num) hts,
      show (-3 / 2 : ℝ) + 1 = -1 / 2 by norm_num]
    congr 1; ring
  have hnn : 0 ≤ᵐ[μ₁] fun s ↦ 2 * (t - s) ^ (-1 / 2 : ℝ) * c s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (sub_pos.mpr hs.2).le _))
      (TauCeti.cantorFunction_nonneg s)
  have h6 : ∫⁻ s, ENNReal.ofReal (2 * (t - s) ^ (-1 / 2 : ℝ) * c s) ∂μ₁ =
      ENNReal.ofReal (∫ s, 2 * (t - s) ^ (-1 / 2 : ℝ) * c s ∂μ₁) := by
    have hrl := (riemannLiouvilleIntegrable_iff (α := 1 / 2) (a := 0) (x := t)).mp
      (ContinuousOn.riemannLiouvilleIntegrable (by norm_num)
        TauCeti.continuous_cantorFunction.continuousOn)
    have hG : 0 < Real.Gamma (1 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
    refine (ofReal_integral_eq_lintegral_ofReal ((hrl.const_mul (2 * Real.Gamma (1 / 2))).congr
      (Eventually.of_forall fun s ↦ ?_)) hnn).symm
    dsimp only [c]; rw [smul_eq_mul, show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num]
    field_simp [hG.ne']
  have heq_real : (∫ τ, (∫ u, f τ u ∂μ₂) ∂μ₁) = ∫ s, 2 * (t - s) ^ (-1 / 2 : ℝ) * c s ∂μ₁ :=
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hf_τ_nn) (integral_nonneg_of_ae hnn)).mp
      (h1.trans (h3.trans (h5.trans h6)))
  have hleft : cantorHalfIntegral t =
      (1 / (2 * Real.sqrt Real.pi)) * ∫ τ, (∫ u, f τ u ∂μ₂) ∂μ₁ := by
    rw [cantorHalfIntegral_def, intervalIntegral.integral_of_le ht_pos.le,
      integral_Ioc_eq_integral_Ioo, ← integral_const_mul]; rfl
  have hright : riemannLiouvilleIntegral (1 / 2) 0 c t =
      (1 / (2 * Real.sqrt Real.pi)) * ∫ s, 2 * (t - s) ^ (-1 / 2 : ℝ) * c s ∂μ₁ := by
    rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [smul_eq_mul, Real.Gamma_one_half_eq, show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num]
    field_simp [hsqrt.ne']
  rw [hleft, hright, heq_real]

/-- Strict positivity `0 < cantorHalfIntegral 1`. -/
theorem cantorHalfIntegral_one_pos : 0 < cantorHalfIntegral 1 := by
  rw [cantorHalfIntegral_eq_riemannLiouvilleIntegral zero_le_one, riemannLiouvilleIntegral_def]
  have hG : 0 < Real.Gamma (1 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
    TauCeti.continuous_cantorFunction.continuousAt (1 / 2) (by norm_num)
  let a : ℝ := max (1 / 2) (1 - δ / 2)
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ha1 : a < 1 := max_lt (by norm_num) (by linarith)
  have hsub : Ioo a 1 ⊆ Ioo 0 1 := Ioo_subset_Ioo_left ha0.le
  have hrl := (riemannLiouvilleIntegrable_iff (α := 1 / 2) (a := 0) (x := 1)).mp
    (ContinuousOn.riemannLiouvilleIntegrable (by norm_num)
      TauCeti.continuous_cantorFunction.continuousOn)
  have h1 : 0 < ∫ _ in Ioo a 1, (1 / (2 * Real.Gamma (1 / 2))) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_pos.mpr ha1).le]
    exact mul_pos (sub_pos.mpr ha1) (by positivity)
  refine h1.trans_le ((setIntegral_mono_on (continuousOn_const.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self) (hrl.mono_set hsub) measurableSet_Ioo fun s hs ↦ ?_).trans
    (setIntegral_mono_set hrl ?_ hsub.eventuallySubset))
  · have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
    have hdist : dist s 1 < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos hs1]
      linarith [hs.1, le_max_right (1 / 2) (1 - δ / 2)]
    have hlt := hball hdist
    rw [TauCeti.cantorFunction_one, Real.dist_eq, abs_lt] at hlt
    have hrpow : 1 ≤ (1 - s) ^ ((1 / 2 : ℝ) - 1) := by
      simpa using Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs1 (by linarith [ha0, hs.1])
        (by norm_num)
    rw [smul_eq_mul]
    calc 1 / (2 * Real.Gamma (1 / 2)) = (1 / Real.Gamma (1 / 2)) * (1 / 2) := by ring
      _ ≤ ((1 - s) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2)) * TauCeti.cantorFunction s := by
          gcongr; linarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [smul_eq_mul]
    exact mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) hG.le)
      (TauCeti.cantorFunction_nonneg s)

/-- On $[0, 1]$, the half-order left Caputo derivative of `cantorHalfIntegral` recovers
`TauCeti.cantorFunction`. -/
theorem caputoLeft_cantorHalfIntegral {t : ℝ} (ht : t ∈ Icc 0 1) :
    caputoLeft (1 / 2) 0 cantorHalfIntegral t = TauCeti.cantorFunction t := by
  have hcd : ContDiffOn ℝ (Nat.ceil (1 / 2 : ℝ)) cantorHalfIntegral (Ici 0) := by
    rw [ceil_one_half]; exact contDiff_cantorHalfIntegral.contDiffOn
  have hcap_cont := continuousOn_caputoLeft_left hcd zero_le_one
  have hrep_cap : ∀ s ∈ Icc (0 : ℝ) 1, cantorHalfIntegral s =
      riemannLiouvilleIntegral (1 / 2) 0 (caputoLeft (1 / 2) 0 cantorHalfIntegral) s := by
    intro s hs
    have htay := taylor_left_caputo_within (α := 1 / 2) (a := 0) (b := 1) (by norm_num)
      (hcd.mono Icc_subset_Ici_self) hs
    rw [ceil_one_half, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, one_smul, iteratedDerivWithin_zero,
      cantorHalfIntegral_of_nonpos le_rfl, zero_add] at htay
    exact htay
  let g : ℝ → ℝ := caputoLeft (1 / 2) 0 cantorHalfIntegral - TauCeti.cantorFunction
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    hcap_cont.sub TauCeti.continuous_cantorFunction.continuousOn
  have hrl_g_zero : ∀ s ∈ Icc (0 : ℝ) 1, riemannLiouvilleIntegral (1 / 2) 0 g s = 0 :=
    fun s hs ↦ by
      rw [riemannLiouvilleIntegral_sub (ContinuousOn.riemannLiouvilleIntegrable (by norm_num)
            (hcap_cont.mono (Icc_subset_Icc_right hs.2)))
          (ContinuousOn.riemannLiouvilleIntegrable (by norm_num)
            TauCeti.continuous_cantorFunction.continuousOn),
        ← hrep_cap s hs, ← cantorHalfIntegral_eq_riemannLiouvilleIntegral hs.1, sub_self]
  have hint_g_zero : ∀ s ∈ Icc (0 : ℝ) 1, ∫ u in (0 : ℝ)..s, g u = 0 := fun s hs ↦ by
    have hsg := riemannLiouvilleIntegral_riemannLiouvilleIntegral (α := 1 / 2) (β := 1 / 2)
      (by norm_num) (by norm_num) hg_cont hs
    have hcongr :
        riemannLiouvilleIntegral (1 / 2) 0 (riemannLiouvilleIntegral (1 / 2) 0 g) s = 0 := by
      rw [riemannLiouvilleIntegral_congr fun u hu ↦ hrl_g_zero u ⟨hu.1.le, hu.2.le.trans hs.2⟩]
      change riemannLiouvilleIntegral (1 / 2) 0 (0 : ℝ → ℝ) s = 0; simp
    rw [hcongr, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, riemannLiouvilleIntegral_one] at hsg
    rw [intervalIntegral.integral_of_le hs.1, integral_Ioc_eq_integral_Ioo, ← hsg]
  let gext : ℝ → ℝ := fun u ↦ g (max 0 (min 1 u))
  have hgext_cont : Continuous gext :=
    hg_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun u ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hgext_eq : ∀ u ∈ Icc (0 : ℝ) 1, gext u = g u := fun u hu ↦ by
    simp [gext, min_eq_right hu.2, max_eq_right hu.1]
  have hg_Ioo : ∀ u ∈ Ioo (0 : ℝ) 1, g u = 0 := fun u hu ↦ by
    have hd1 := intervalIntegral.integral_hasDerivAt_right (hgext_cont.intervalIntegrable 0 u)
      (hgext_cont.stronglyMeasurableAtFilter _ _) hgext_cont.continuousAt
    have hev : (fun x ↦ ∫ s in (0 : ℝ)..x, gext s) =ᶠ[𝓝 u] 0 := by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with x hx
      rw [intervalIntegral.integral_congr (a := 0) (b := x) (μ := volume) (g := g) fun s hs ↦ by
          rw [uIcc_of_le hx.1.le] at hs; exact hgext_eq s ⟨hs.1, hs.2.trans hx.2.le⟩,
        hint_g_zero x (Ioo_subset_Icc_self hx), Pi.zero_apply]
    rw [← hgext_eq u (Ioo_subset_Icc_self hu)]
    exact hd1.unique ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev)
  have hne : (𝓝[Ioo (0 : ℝ) 1] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    (by rwa [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)])
  exact sub_eq_zero.mp <| tendsto_nhds_unique
    ((hg_cont.continuousWithinAt ht).mono_left (nhdsWithin_mono t Ioo_subset_Icc_self))
    (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun _ hu ↦ (hg_Ioo _ hu).symm))

/-- On $[0, 1]$, the twice-iterated half-order left Caputo derivative of `cantorHalfIntegral`
vanishes identically. -/
theorem iteratedCaputoLeft_two_cantorHalfIntegral {t : ℝ} (ht : t ∈ Icc 0 1) :
    iteratedCaputoLeft 2 (1 / 2) 0 cantorHalfIntegral t = 0 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · exact iteratedCaputoLeft_self_of_pos (by omega) (by norm_num) (by norm_num) 0
      cantorHalfIntegral
  · have hnot : (1 / 2 : ℝ) ≠ (Nat.ceil (1 / 2 : ℝ) : ℝ) := by
      rw [ceil_one_half, Nat.cast_one]; norm_num
    rw [iteratedCaputoLeft_succ, iteratedCaputoLeft_succ, iteratedCaputoLeft_zero,
      caputoLeft_of_not_nat ht0.le hnot, MeasureTheory.caputoDerivOrder_def, ceil_one_half,
      Nat.cast_one, iteratedDeriv_one, riemannLiouvilleIntegral_def]
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [TauCeti.ae_hasDerivAt_cantorFunction] with s hds hs
    have hev : caputoLeft (1 / 2) 0 cantorHalfIntegral =ᶠ[𝓝 s] TauCeti.cantorFunction :=
      eventuallyEq_of_mem (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)) fun _ hy ↦
        caputoLeft_cantorHalfIntegral hy
    rw [hev.deriv_eq, hds.deriv, smul_zero]

/-- For every $k \in \mathbb{N}$ and $t \le 0$, the right iterated half-order Caputo derivative of
`cantorHalfIntegral` vanishes. -/
theorem iteratedCaputoRight_cantorHalfIntegral_of_nonpos (k : ℕ) {t : ℝ} (ht : t ≤ 0) :
    iteratedCaputoRight k (1 / 2) 0 cantorHalfIntegral t = 0 := by
  cases k with
  | zero => rw [iteratedCaputoRight_zero]; exact cantorHalfIntegral_of_nonpos ht
  | succ j =>
    rw [iteratedCaputoRight_eq_left_comp_sub]
    have hnot : (1 / 2 : ℝ) ≠ (Nat.ceil (1 / 2 : ℝ) : ℝ) := by
      rw [ceil_one_half, Nat.cast_one]; norm_num
    let g : ℝ → ℝ := fun s ↦ cantorHalfIntegral (2 * 0 - s)
    have hg1 : caputoLeft (1 / 2) 0 g = 0 := by
      ext y; rcases lt_or_ge y 0 with hy | hy
      · exact caputoLeft_of_lt hy _
      · rw [caputoLeft_of_not_nat hy hnot, MeasureTheory.caputoDerivOrder_def, ceil_one_half,
          Nat.cast_one, iteratedDeriv_one, riemannLiouvilleIntegral_def]
        refine setIntegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards with s hs
        have hev : g =ᶠ[𝓝 s] 0 := eventuallyEq_of_mem (Ioi_mem_nhds hs.1) fun u hu ↦ by
          dsimp [g]; exact cantorHalfIntegral_of_nonpos (by linarith [mem_Ioi.mp hu])
        simp [hev.deriv_eq]
    change iteratedCaputoLeft (j + 1) (1 / 2) 0 g (2 * 0 - t) = 0
    rw [iteratedCaputoLeft_half_eq_zero hg1 j]; rfl

/-- $C^1([-1, 1])$ / $W^{1, \infty}([-1, 1])$ counterexample to Theorems 36–37 (,
, eqs. `(158)`–`(159)`) and Corollary 38 (, eq. `(164)`) in
`arXiv:2202.07425v1`: `cantorHalfIntegral` is $C^1(\mathbb{R})$ with $f' \in L^\infty([-1, 1])$,
its iterated half-order Caputo derivatives up to order $2$ are continuous on $[0, 1]$ and
$[-1, 0]$ respectively, its order-$2$ iterates vanish at $0$, and `iteratedCaputoModulus` vanishes
identically for all $\delta \in \mathbb{R}$, yet $f(0) = 0 < f(1)$ and $|A_n(f, 0) - f(0)| > 0$
for all $m, n \ge 1$. -/
theorem iteratedCaputo_C1_counterexample :
    ContDiff ℝ 1 cantorHalfIntegral ∧
      MemLp (deriv cantorHalfIntegral) ⊤ (volume.restrict (Icc (-1) 1)) ∧
      (∀ k ≤ 2, ContinuousOn (iteratedCaputoLeft k (1 / 2) 0 cantorHalfIntegral) (Icc 0 1)) ∧
      (∀ k ≤ 2, ContinuousOn (iteratedCaputoRight k (1 / 2) 0 cantorHalfIntegral) (Icc (-1) 0)) ∧
      (∀ i ∈ Finset.Icc 2 2,
        iteratedCaputoLeft i (1 / 2) 0 cantorHalfIntegral 0 = 0 ∧
        iteratedCaputoRight i (1 / 2) 0 cantorHalfIntegral 0 = 0) ∧
      (∀ δ : ℝ, iteratedCaputoModulus 1 (1 / 2) (-1) 1 0 cantorHalfIntegral δ = 0) ∧
      cantorHalfIntegral 0 = 0 ∧
      0 < cantorHalfIntegral 1 ∧
      (∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
        0 < |intervalNeuralNet m n (-1) 1 cantorHalfIntegral 0 - cantorHalfIntegral 0|) := by
  refine ⟨contDiff_cantorHalfIntegral, memLp_deriv_cantorHalfIntegral, ?_, ?_, ?_, ?_,
    cantorHalfIntegral_of_nonpos le_rfl, cantorHalfIntegral_one_pos, ?_⟩
  · intro k hk; interval_cases k
    · rw [iteratedCaputoLeft_zero]; exact contDiff_cantorHalfIntegral.continuous.continuousOn
    · rw [iteratedCaputoLeft_succ, iteratedCaputoLeft_zero]
      exact TauCeti.continuous_cantorFunction.continuousOn.congr fun t ht ↦
        caputoLeft_cantorHalfIntegral ht
    · exact continuousOn_const.congr fun t ht ↦ iteratedCaputoLeft_two_cantorHalfIntegral ht
  · intro k _; exact continuousOn_const.congr fun t ht ↦
      iteratedCaputoRight_cantorHalfIntegral_of_nonpos k ht.2
  · intro i hi; obtain rfl : i = 2 := by rw [Finset.mem_Icc] at hi; omega
    exact ⟨iteratedCaputoLeft_two_cantorHalfIntegral ⟨le_rfl, zero_le_one⟩,
      iteratedCaputoRight_cantorHalfIntegral_of_nonpos 2 le_rfl⟩
  · intro δ; rw [iteratedCaputoModulus_def,
      modulusOn_eq_zero_of_const 0 δ fun _ hu ↦ iteratedCaputoLeft_two_cantorHalfIntegral hu,
      modulusOn_eq_zero_of_const 0 δ fun _ hu ↦
        iteratedCaputoRight_cantorHalfIntegral_of_nonpos 2 hu.2, max_self]
  · intro m n hm hn
    exact intervalNeuralNet_pos_at_zero hm hn (by norm_num) le_rfl
      (cantorHalfIntegral_of_nonpos le_rfl) cantorHalfIntegral_nonneg cantorHalfIntegral_one_pos

/-- Since `cantorHalfIntegral` is $C^1(\mathbb{R})$, it is also absolutely continuous on
$[-1, 1]$. -/
theorem absolutelyContinuousOnInterval_cantorHalfIntegral :
    AbsolutelyContinuousOnInterval cantorHalfIntegral (-1) 1 :=
  contDiff_cantorHalfIntegral.contDiffOn.absolutelyContinuousOnInterval

/-- The intermediate iterate `iteratedCaputoLeft 1 (1 / 2) 0 cantorHalfIntegral` equals
`TauCeti.cantorFunction` on $[0, 1]$ and therefore fails `AbsolutelyContinuousOnInterval` on
$[0, 1]$, pinpointing the exact missing hypothesis in Theorems 36–37 and Corollary 38. -/
theorem not_absolutelyContinuousOnInterval_caputoLeft_cantorHalfIntegral :
    ¬ AbsolutelyContinuousOnInterval (iteratedCaputoLeft 1 (1 / 2) 0 cantorHalfIntegral) 0 1 := by
  intro hac; apply TauCeti.not_absolutelyContinuousOnInterval_cantorFunction
  refine hac.congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht; rw [iteratedCaputoLeft_succ, iteratedCaputoLeft_zero]
  exact caputoLeft_cantorHalfIntegral ht

end MarchaudCounterexample

end Papers.arxiv_2202_07425
